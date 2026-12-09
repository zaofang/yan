//! Deadline-aware pipe I/O for a child spawned as its own process-group leader.

use std::io;
#[cfg(unix)]
use std::io::{ErrorKind, Read, Write};
#[cfg(unix)]
use std::os::fd::{AsFd, AsRawFd};
#[cfg(unix)]
use std::os::unix::process::CommandExt;
use std::process::Output;
#[cfg(unix)]
use std::process::{Child, Command};
#[cfg(unix)]
use std::time::{Duration, Instant};

/// Outcome of collecting a child's pipes.
pub enum Collected {
    Output(Output),
    Timeout,
    Heap,
}

/// Reserve capacity for pipe data against a common allowance, including the
/// eventual copy into the interpreter's reference counted byte strings.
pub fn append(out: &mut Vec<u8>, bytes: &[u8], left: &mut usize) -> io::Result<bool> {
    let needed = out.len().saturating_add(bytes.len());
    let growth = needed.saturating_sub(out.capacity());
    let Some(after) = left
        .checked_sub(bytes.len())
        .and_then(|n| n.checked_sub(growth))
    else {
        return Ok(false);
    };
    if growth > 0 {
        // Geometric growth while there is room, with an exact reservation near the limit.
        let extra = out.capacity().max(growth).min(after + growth);
        out.try_reserve_exact(out.capacity() - out.len() + extra)
            .map_err(io::Error::other)?;
        *left = after - (extra - growth);
    } else {
        *left = after;
    }
    out.extend_from_slice(bytes);
    Ok(true)
}

#[cfg(unix)]
fn nonblocking(pipe: &impl AsFd) -> io::Result<()> {
    let fd = pipe.as_fd().as_raw_fd();
    // SAFETY: the pipe owns this open descriptor for the duration of both calls.
    unsafe {
        let flags = libc::fcntl(fd, libc::F_GETFL);
        if flags < 0 || libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) < 0 {
            return Err(io::Error::last_os_error());
        }
    }
    Ok(())
}

#[cfg(unix)]
fn read_some<R: Read>(
    pipe: &mut Option<R>,
    out: &mut Vec<u8>,
    left: &mut usize,
) -> io::Result<Option<bool>> {
    let Some(r) = pipe else {
        return Ok(Some(false));
    };
    let mut buf = [0; 8192];
    match r.read(&mut buf) {
        Ok(0) => *pipe = None,
        Ok(n) => {
            if !append(out, &buf[..n], left)? {
                return Ok(None);
            }
        }
        Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {
            return Ok(Some(false));
        }
        Err(e) => return Err(e),
    }
    Ok(Some(true))
}

/// Collect the child's status and all pipe I/O up to the same absolute deadline. On refusal or
/// pipe failure, close our descriptors and terminate the group before returning.
#[cfg(unix)]
pub fn output_until(
    cmd: &mut Command,
    input: &[u8],
    end: Option<Instant>,
    heap: usize,
) -> io::Result<Collected> {
    if end.is_some_and(|end| Instant::now() >= end) {
        return Ok(Collected::Timeout);
    }
    let mut child = cmd.process_group(0).spawn()?;
    let result = collect(&mut child, input, end, heap);
    if !matches!(result, Ok(Collected::Output(_))) {
        // Do not reap the group leader before all pipes finish. Until then its ID is held,
        // even if the leader has exited, so signalling the group cannot target a reused ID.
        if let Ok(pid) = libc::pid_t::try_from(child.id()) {
            // SAFETY: the caller spawned the child as its own group leader and has not reaped it.
            unsafe { libc::killpg(pid, libc::SIGKILL) };
        }
        let _ = child.kill();
        let _ = child.wait();
    }
    result
}

#[cfg(unix)]
fn collect(
    child: &mut Child,
    mut input: &[u8],
    end: Option<Instant>,
    mut heap: usize,
) -> io::Result<Collected> {
    let mut stdin = child.stdin.take();
    let mut stdout = child.stdout.take();
    let mut stderr = child.stderr.take();
    if let Some(p) = &stdin {
        nonblocking(p)?;
    }
    if let Some(p) = &stdout {
        nonblocking(p)?;
    }
    if let Some(p) = &stderr {
        nonblocking(p)?;
    }
    let (mut out, mut err) = (Vec::new(), Vec::new());
    loop {
        let left = end.map_or(Duration::from_millis(1), |end| {
            end.saturating_duration_since(Instant::now())
        });
        if left.is_zero() {
            return Ok(Collected::Timeout);
        }
        let Some(o) = read_some(&mut stdout, &mut out, &mut heap)? else {
            return Ok(Collected::Heap);
        };
        let Some(e) = read_some(&mut stderr, &mut err, &mut heap)? else {
            return Ok(Collected::Heap);
        };
        let mut progress = o || e;
        if let Some(p) = &mut stdin {
            match p.write(input) {
                Ok(n) => {
                    input = &input[n..];
                    progress |= n != 0;
                    if input.is_empty() || n == 0 {
                        stdin = None;
                    }
                }
                Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {}
                Err(_) => stdin = None,
            }
        }
        if stdin.is_none()
            && stdout.is_none()
            && stderr.is_none()
            && let Some(status) = child.try_wait()?
        {
            return Ok(Collected::Output(Output {
                status,
                stdout: out,
                stderr: err,
            }));
        }
        if !progress {
            std::thread::sleep(left.min(Duration::from_millis(1)));
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::os::unix::net::UnixStream;

    #[test]
    fn pipes_can_yield_until_data_or_eof_without_blocking() {
        let (a, mut b) = UnixStream::pair().unwrap();
        nonblocking(&a).unwrap();
        let mut a = Some(a);
        let mut output = Vec::new();
        assert!(!read_some(&mut a, &mut output, &mut 32).unwrap().unwrap());
        b.write_all(b"ok").unwrap();
        drop(b);
        assert!(read_some(&mut a, &mut output, &mut 32).unwrap().unwrap());
        assert!(read_some(&mut a, &mut output, &mut 32).unwrap().unwrap());
        assert!(a.is_none());
        assert_eq!(output, b"ok");
    }
}

#[cfg(all(test, unix))]
#[test]
fn child_output_uses_one_allowance_for_both_pipes() {
    use std::process::Stdio;
    let mut cmd = Command::new("sh");
    cmd.args(["-c", "printf abc; printf def >&2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    assert!(matches!(
        output_until(&mut cmd, &[], None, 10).unwrap(),
        Collected::Heap
    ));
    assert!(
        matches!(output_until(&mut cmd, &[], None, 12).unwrap(), Collected::Output(out) if out.stdout == b"abc" && out.stderr == b"def")
    );
}
