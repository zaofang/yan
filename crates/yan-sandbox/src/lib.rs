//! Child-process confinement from a capability ceiling (RFC 0065 D5, R998).
//!
//! The ceiling lists the paths a child may read and write and whether it may use the network.
//! Read grants must cover the executable and any files it needs at startup. `confine` applies
//! the ceiling between fork and exec, or reports `Unavailable` if the OS cannot enforce it (R998).

use std::path::PathBuf;
use std::process::Command;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Ceiling {
    pub read: Vec<PathBuf>,
    pub write: Vec<PathBuf>,
    pub net: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Unavailable(pub &'static str);

/// Restrict `cmd`'s child to `ceiling`, or say why the OS cannot.
pub fn confine(cmd: &mut Command, ceiling: &Ceiling) -> Result<(), Unavailable> {
    imp::confine(cmd, ceiling)
}

#[cfg(not(target_os = "linux"))]
mod imp {
    use super::*;
    pub fn confine(_: &mut Command, _: &Ceiling) -> Result<(), Unavailable> {
        Err(Unavailable("no OS confinement on this platform"))
    }
}

#[cfg(target_os = "linux")]
#[allow(unsafe_code)]
mod imp {
    use super::*;
    use std::ffi::CString;
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::process::CommandExt;
    use std::path::Path;

    const CREATE_RULESET: libc::c_long = 444;
    const ADD_RULE: libc::c_long = 445;
    const RESTRICT_SELF: libc::c_long = 446;
    const VERSION_FLAG: libc::c_ulong = 1;
    const RULE_PATH_BENEATH: libc::c_int = 1;

    const EXECUTE: u64 = 1 << 0;
    const WRITE_FILE: u64 = 1 << 1;
    const READ_FILE: u64 = 1 << 2;
    const READ_DIR: u64 = 1 << 3;
    const REFER: u64 = 1 << 13;
    const TRUNCATE: u64 = 1 << 14;
    const FILE_RIGHTS: u64 = EXECUTE | WRITE_FILE | READ_FILE | TRUNCATE;
    const HANDLED_FS: u64 = ((1u64 << 13) - 1) | REFER | TRUNCATE;
    const READ_ACCESS: u64 = READ_FILE | READ_DIR | EXECUTE;
    const WRITE_ACCESS: u64 = HANDLED_FS & !READ_ACCESS;

    #[repr(C, packed)]
    struct PathBeneath {
        allowed: u64,
        parent: i32,
    }

    fn abi() -> libc::c_long {
        // SAFETY: a version query takes no pointer.
        unsafe { libc::syscall(CREATE_RULESET, std::ptr::null::<u8>(), 0usize, VERSION_FLAG) }
    }

    fn check_support(abi: libc::c_long, ceiling: &Ceiling) -> Result<(), Unavailable> {
        if abi < 1 {
            return Err(Unavailable("Landlock is unavailable"));
        }
        if abi < 3 {
            return Err(Unavailable(
                "Landlock ABI 3 is required to restrict truncation",
            ));
        }
        if !ceiling.net {
            return Err(Unavailable(
                "Landlock cannot enforce network denial including UDP",
            ));
        }
        // Landlock does not mediate metadata writes such as chmod. A root write grant
        // has no excluded paths; a narrower write ceiling needs another OS control.
        if !ceiling.write.iter().any(|path| path == Path::new("/")) {
            return Err(Unavailable(
                "Landlock cannot restrict file metadata writes outside write grants",
            ));
        }
        Ok(())
    }

    fn path_grants(ceiling: &Ceiling) -> impl Iterator<Item = (&Path, u64)> {
        ceiling
            .read
            .iter()
            .map(|path| (path.as_path(), READ_ACCESS))
            .chain(
                ceiling
                    .write
                    .iter()
                    .map(|path| (path.as_path(), WRITE_ACCESS)),
            )
    }

    fn allow(ruleset: &OwnedFd, path: &Path, access: u64) -> Result<(), Unavailable> {
        let c = CString::new(path.as_os_str().as_bytes())
            .map_err(|_| Unavailable("Landlock grant path contains a NUL byte"))?;
        // SAFETY: `c` is a NUL-terminated path; the fd is closed below.
        let raw = unsafe { libc::open(c.as_ptr(), libc::O_PATH | libc::O_CLOEXEC) };
        if raw < 0 {
            return Err(Unavailable("Landlock could not open a grant path"));
        }
        // SAFETY: `raw` is a fresh descriptor owned here.
        let fd = unsafe { OwnedFd::from_raw_fd(raw) };
        let mut st = std::mem::MaybeUninit::<libc::stat>::uninit();
        // SAFETY: `st` is writable and `fd` is open.
        if unsafe { libc::fstat(fd.as_raw_fd(), st.as_mut_ptr()) } != 0 {
            return Err(Unavailable("Landlock could not inspect a grant path"));
        }
        // SAFETY: a successful fstat initialized `st`.
        let is_dir = unsafe { st.assume_init() }.st_mode & libc::S_IFMT == libc::S_IFDIR;
        let rule = PathBeneath {
            allowed: if is_dir { access } else { access & FILE_RIGHTS },
            parent: fd.as_raw_fd(),
        };
        // SAFETY: `rule` matches the kernel's `landlock_path_beneath_attr`.
        let result = unsafe {
            libc::syscall(
                ADD_RULE,
                ruleset.as_raw_fd(),
                RULE_PATH_BENEATH,
                &rule as *const PathBeneath,
                0u32,
            )
        };
        if result != 0 {
            return Err(Unavailable("Landlock could not install a path grant"));
        }
        Ok(())
    }

    pub fn confine(cmd: &mut Command, ceiling: &Ceiling) -> Result<(), Unavailable> {
        check_support(abi(), ceiling)?;
        // SAFETY: the ABI 3 ruleset attribute contains one u64 filesystem mask.
        let raw = unsafe {
            libc::syscall(
                CREATE_RULESET,
                &HANDLED_FS as *const u64,
                size_of::<u64>(),
                0u32,
            )
        };
        if raw < 0 {
            return Err(Unavailable(
                "Landlock could not create a filesystem ruleset",
            ));
        }
        // SAFETY: a fresh descriptor owned here.
        let ruleset = unsafe { OwnedFd::from_raw_fd(raw as i32) };
        for (path, access) in path_grants(ceiling) {
            allow(&ruleset, path, access)?;
        }
        // SAFETY: only async-signal-safe calls between fork and exec.
        unsafe {
            cmd.pre_exec(move || {
                if libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0
                    || libc::syscall(RESTRICT_SELF, ruleset.as_raw_fd(), 0u32) != 0
                {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn root_write() -> Ceiling {
            Ceiling {
                read: Vec::new(),
                write: vec![PathBuf::from("/")],
                net: true,
            }
        }

        #[test]
        fn truncation_requires_abi_three() {
            let ceiling = root_write();
            for abi in [1, 2] {
                assert!(
                    check_support(abi, &ceiling)
                        .unwrap_err()
                        .0
                        .contains("truncation")
                );
            }
            assert_eq!(check_support(3, &ceiling), Ok(()));
        }

        #[test]
        fn network_denial_requires_udp_enforcement() {
            let ceiling = Ceiling {
                net: false,
                ..root_write()
            };
            assert!(check_support(4, &ceiling).unwrap_err().0.contains("UDP"));
        }

        #[test]
        fn scoped_writes_require_metadata_enforcement() {
            let ceiling = Ceiling {
                write: vec![PathBuf::from("/tmp")],
                ..root_write()
            };
            assert!(
                check_support(3, &ceiling)
                    .unwrap_err()
                    .0
                    .contains("metadata")
            );
        }

        #[test]
        fn startup_reads_are_granted_only_for_explicit_paths() {
            let exe = PathBuf::from("/bin/example");
            let ceiling = Ceiling {
                read: vec![exe.clone()],
                ..root_write()
            };
            let readable: Vec<_> = path_grants(&ceiling)
                .filter(|&(_, access)| access & (READ_FILE | READ_DIR | EXECUTE) != 0)
                .collect();
            assert_eq!(readable, [(exe.as_path(), READ_FILE | READ_DIR | EXECUTE)]);
        }

        #[test]
        fn write_grant_does_not_allow_file_or_directory_reads() {
            let ceiling = root_write();
            let [(path, access)] = path_grants(&ceiling).collect::<Vec<_>>()[..] else {
                panic!("expected only the root write grant");
            };
            assert_eq!(path, Path::new("/"));
            assert_eq!(access & (READ_FILE | READ_DIR | EXECUTE), 0);
            assert_eq!(access & (WRITE_FILE | TRUNCATE), WRITE_FILE | TRUNCATE);
        }
    }
}
