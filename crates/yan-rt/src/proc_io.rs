//! Deadline-aware pipe I/O for a child spawned as its own process-group leader.

use std::io::{self, ErrorKind, Read, Write};
use std::os::fd::{AsFd, AsRawFd};
use std::os::unix::process::CommandExt;
use std::process::{Child, Command, Output};
use std::time::{Duration, Instant};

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

fn read_some<R: Read>(pipe: &mut Option<R>, out: &mut Vec<u8>) -> io::Result<bool> {
    let Some(r) = pipe else { return Ok(false) };
    let mut buf = [0; 8192];
    match r.read(&mut buf) {
        Ok(0) => *pipe = None,
        Ok(n) => out.extend_from_slice(&buf[..n]),
        Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {
            return Ok(false);
        }
        Err(e) => return Err(e),
    }
    Ok(true)
}

/// Collect the child's status and all pipe I/O up to the same absolute deadline. On refusal or
/// pipe failure, close our descriptors and terminate the group before returning.
pub fn output_until(cmd: &mut Command, input: &[u8], end: Instant) -> io::Result<Option<Output>> {
    if Instant::now() >= end {
        return Ok(None);
    }
    let mut child = cmd.process_group(0).spawn()?;
    let result = collect(&mut child, input, end);
    if !matches!(result, Ok(Some(_))) {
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

fn collect(child: &mut Child, mut input: &[u8], end: Instant) -> io::Result<Option<Output>> {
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
        let left = end.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Ok(None);
        }
        let mut progress = read_some(&mut stdout, &mut out)?;
        progress |= read_some(&mut stderr, &mut err)?;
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
            return Ok(Some(Output {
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::net::UnixStream;

    #[test]
    fn pipes_can_yield_until_data_or_eof_without_blocking() {
        let (a, mut b) = UnixStream::pair().unwrap();
        nonblocking(&a).unwrap();
        let mut a = Some(a);
        let mut output = Vec::new();
        assert!(!read_some(&mut a, &mut output).unwrap());
        b.write_all(b"ok").unwrap();
        drop(b);
        assert!(read_some(&mut a, &mut output).unwrap());
        assert!(read_some(&mut a, &mut output).unwrap());
        assert!(a.is_none());
        assert_eq!(output, b"ok");
    }
}
