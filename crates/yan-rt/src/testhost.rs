//! What a test that runs as native code says to the `yan test` that started it (RFC 0128 D6),
//! which may end its process at any point, as a panic does. The parent gives the process one end
//! of a socket pair as its standard input. The entry of a test program takes it with its first
//! [`TEST`] choice, and from then on the program's own standard input is empty.

use std::fs::File;
use std::io::{self, Read, Write};
#[cfg(unix)]
use std::os::fd::{AsFd, AsRawFd};
#[cfg(unix)]
use std::os::unix::net::UnixStream as Socket;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Mutex, OnceLock};

use crate::tracewire::Build;

/// No program runs as a test's process where there is no socket pair, so there is none.
#[cfg(not(unix))]
type Socket = File;

/// The `prop_choice` kind by which a test program asks which of its `bound` tests to run.
pub const TEST: u64 = 16;
/// The `prop_choice` kind by which a test program says that its test returned a failure. It does
/// not return.
pub const FAILED: u64 = 17;
/// The `prop_choice` kind by which it says that its test returned and did not fail, so that a
/// process which ends before that is no pass. It does not return.
pub const RETURNED: u64 = 18;

/// What the process tells its parent.
#[derive(Clone, Debug, PartialEq)]
pub enum Message {
    /// `prop_choice(kind, bound)`; the parent answers.
    Choice(u64, u64),
    /// `target(score)`; the parent answers when it takes the score.
    Target(f64),
    /// A `par concurrent` block began: its handle and its count of tasks. Under the explorer.
    Tasks(u64, u64),
    /// Which task of the block runs next, of those that can, after the one that ran last; the
    /// parent answers. Under the explorer.
    Pick(u64, Vec<bool>, Option<usize>),
    /// `assume(False)`: the last message.
    Discarded,
    /// The test returned a failure: the last message.
    Failed,
    /// The test returned: the last message.
    Returned,
    /// The kind and message of a panic: the last message.
    Panic(String, String),
}

impl Message {
    pub fn write(&self, to: &mut impl Write) -> io::Result<()> {
        let mut out = Vec::new();
        match self {
            Message::Choice(kind, bound) => {
                out.push(b'c');
                out.extend(kind.to_le_bytes());
                out.extend(bound.to_le_bytes());
            }
            Message::Target(score) => {
                out.push(b't');
                out.extend(score.to_bits().to_le_bytes());
            }
            Message::Tasks(block, tasks) => {
                out.push(b'b');
                out.extend(block.to_le_bytes());
                out.extend(tasks.to_le_bytes());
            }
            Message::Pick(block, runnable, last) => {
                out.push(b'n');
                out.extend(block.to_le_bytes());
                out.extend(last.map_or(u64::MAX, |l| l as u64).to_le_bytes());
                out.extend((runnable.len() as u64).to_le_bytes());
                out.extend(runnable.iter().map(|r| u8::from(*r)));
            }
            Message::Discarded => out.push(b'd'),
            Message::Failed => out.push(b'f'),
            Message::Returned => out.push(b'r'),
            Message::Panic(kind, message) => {
                out.push(b'p');
                write_text(&mut out, kind);
                write_text(&mut out, message);
            }
        }
        to.write_all(&out)
    }

    /// The next message of `from`, or none when the process has ended.
    pub fn read(from: &mut impl Read) -> io::Result<Option<Message>> {
        let mut tag = [0];
        if from.read(&mut tag)? == 0 {
            return Ok(None);
        }
        Ok(Some(match tag[0] {
            b'c' => Message::Choice(read_u64(from)?, read_u64(from)?),
            b't' => Message::Target(f64::from_bits(read_u64(from)?)),
            b'b' => Message::Tasks(read_u64(from)?, read_u64(from)?),
            b'n' => {
                let block = read_u64(from)?;
                let last = usize::try_from(read_u64(from)?).ok();
                let last = last.filter(|l| *l != usize::MAX);
                let runnable = read_bytes(from)?.iter().map(|b| *b != 0).collect();
                Message::Pick(block, runnable, last)
            }
            b'd' => Message::Discarded,
            b'f' => Message::Failed,
            b'r' => Message::Returned,
            b'p' => Message::Panic(read_text(from)?, read_text(from)?),
            t => {
                let why = format!("no message starts with {t}");
                return Err(io::Error::new(io::ErrorKind::InvalidData, why));
            }
        }))
    }
}

/// The parent's answer to a [`TEST`] choice: the test's number, what the explorer does
/// ([`crate::explore`]), and the build that a trace it records names (7.6).
pub fn write_start(
    to: &mut impl Write,
    number: u64,
    explore: u64,
    build: &Build,
) -> io::Result<()> {
    let mut out = number.to_le_bytes().to_vec();
    out.extend(explore.to_le_bytes());
    write_text(&mut out, &build.edition);
    out.extend((build.roots.len() as u64).to_le_bytes());
    for root in &build.roots {
        write_text(&mut out, root);
    }
    to.write_all(&out)
}

#[cfg(any(unix, test))]
fn read_start(from: &mut impl Read) -> io::Result<(u64, u64, Build)> {
    let (number, explore) = (read_u64(from)?, read_u64(from)?);
    let edition = read_text(from)?;
    let roots = read_u64(from)?;
    let roots = (0..roots)
        .map(|_| read_text(from))
        .collect::<io::Result<_>>()?;
    Ok((number, explore, Build { edition, roots }))
}

fn write_text(to: &mut Vec<u8>, text: &str) {
    to.extend((text.len() as u64).to_le_bytes());
    to.extend(text.as_bytes());
}

fn read_bytes(from: &mut impl Read) -> io::Result<Vec<u8>> {
    let len = read_u64(from)?;
    let mut bytes = Vec::new();
    if from.take(len).read_to_end(&mut bytes)? as u64 != len {
        return Err(io::ErrorKind::UnexpectedEof.into());
    }
    Ok(bytes)
}

fn read_text(from: &mut impl Read) -> io::Result<String> {
    String::from_utf8(read_bytes(from)?).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

fn read_u64(from: &mut impl Read) -> io::Result<u64> {
    let mut bytes = [0; 8];
    from.read_exact(&mut bytes)?;
    Ok(u64::from_le_bytes(bytes))
}

/// Ends the process group that `leader` started as, with whatever processes its test left behind.
#[cfg(unix)]
pub fn end(leader: u32) {
    // SAFETY: it takes no memory. A group that is empty already is no matter.
    unsafe { libc::kill(-(leader as i32), libc::SIGKILL) };
}

static HOST: OnceLock<Mutex<Socket>> = OnceLock::new();
/// The descriptor of [`HOST`], for a signal handler, which takes no lock; -1 outside a test.
#[cfg(unix)]
static DESCRIPTOR: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(-1);

/// The process that runs the test.
static PROCESS: AtomicU32 = AtomicU32::new(0);

/// Whether this process speaks for the test: a copy of it that C code forked does not.
fn speaks() -> bool {
    std::process::id() == PROCESS.load(Ordering::SeqCst)
}

/// The descriptor of the parent's socket in a test's process.
#[cfg(target_os = "linux")]
pub(crate) fn descriptor() -> Option<i32> {
    let fd = DESCRIPTOR.load(Ordering::SeqCst);
    (fd >= 0 && speaks()).then_some(fd)
}

/// Takes the parent's socket, asks which of `tests` to run, and starts the run as `yan test`
/// starts each test: a local debug run (8.3), whose clock is the test clock of 7.3.
#[cfg(unix)]
fn start(tests: u64) -> io::Result<(Socket, u64)> {
    let mut host = Socket::from(io::stdin().as_fd().try_clone_to_owned()?);
    // An interrupt from the terminal reaches the parent alone, since the test has a process group
    // of its own.
    #[cfg(target_os = "linux")]
    // SAFETY: it sets a flag of this process.
    unsafe {
        libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL)
    };
    let empty = File::open("/dev/null")?;
    // SAFETY: both are open descriptors, and nothing has read standard input yet.
    if unsafe { libc::dup2(empty.as_raw_fd(), 0) } < 0 {
        return Err(io::Error::last_os_error());
    }
    Message::Choice(TEST, tests).write(&mut host)?;
    let (number, explore, build) = read_start(&mut host)?;
    crate::explore::begin(explore);
    crate::tracewire::set_build(build);
    std::mem::forget(crate::panic_text::LocalDebugRun::start());
    crate::civil::test_clock();
    DESCRIPTOR.store(host.as_raw_fd(), Ordering::SeqCst);
    Ok((host, number))
}

#[cfg(not(unix))]
fn start(_: u64) -> io::Result<(Socket, u64)> {
    Err(io::ErrorKind::Unsupported.into())
}

/// Sends `m` and, for one that the parent answers, gives its answer. A parent that is gone, or
/// that ends the test there, closes the socket: the process ends with it.
fn say(m: &Message) -> u64 {
    let Some(host) = HOST.get() else {
        crate::actor::unsupported("a property test case's choice outside a test's own process")
    };
    if !speaks() {
        std::process::exit(1)
    }
    let mut host = host.lock().expect("the test host");
    let answer = m.write(&mut *host).and_then(|()| match m {
        Message::Choice(..) | Message::Target(_) | Message::Pick(..) => read_u64(&mut *host),
        _ => Ok(0),
    });
    answer.unwrap_or_else(|_| std::process::exit(1))
}

fn last(m: &Message) -> ! {
    crate::os::flush();
    if speaks() {
        say(m);
    }
    std::process::exit(0)
}

/// `prop_choice(kind, bound)`.
pub fn choice(kind: u64, bound: u64) -> u64 {
    match kind {
        TEST => match start(bound) {
            Ok((host, number)) => {
                PROCESS.store(std::process::id(), Ordering::SeqCst);
                let _ = HOST.set(Mutex::new(host));
                number
            }
            Err(e) => {
                crate::os::eprintln!("yan: this program runs under `yan test` alone: {e}");
                std::process::exit(1)
            }
        },
        FAILED => last(&Message::Failed),
        RETURNED => last(&Message::Returned),
        _ => say(&Message::Choice(kind, bound)),
    }
}

/// Says that `par concurrent` block `block` of `tasks` tasks began.
pub(crate) fn tasks(block: u64, tasks: u64) {
    say(&Message::Tasks(block, tasks));
}

/// Asks the explorer for the task of `block` to run.
pub(crate) fn pick(block: u64, runnable: &[bool], last: Option<usize>) -> usize {
    say(&Message::Pick(block, runnable.to_vec(), last)) as usize
}

/// `std.test.target(score)` in a property test case.
pub fn target(score: f64) {
    say(&Message::Target(score));
}

/// `std.test.assume(holds)` in a property test case.
pub fn assume(holds: bool) {
    if !holds {
        last(&Message::Discarded)
    }
}

/// Reports a panic of a test's process, which ends next; whether this is one.
pub(crate) fn panicked(kind: &str, message: &str) -> bool {
    let test = HOST.get().is_some() && speaks();
    if test {
        say(&Message::Panic(kind.to_owned(), message.to_owned()));
    }
    test
}

#[cfg(test)]
mod tests {
    use super::{Message, read_start, write_start};
    use crate::tracewire::Build;

    #[test]
    fn a_start_reads_back() {
        let build = Build {
            edition: "2027".into(),
            roots: vec!["a".into(), "é".into()],
        };
        let mut bytes = Vec::new();
        write_start(&mut bytes, 7, 1, &build).unwrap();
        assert_eq!(read_start(&mut &bytes[..]).unwrap(), (7, 1, build));
    }

    #[test]
    fn a_message_reads_back_and_a_cut_one_does_not() {
        for m in [
            Message::Choice(3, u64::MAX),
            Message::Target(-0.5),
            Message::Tasks(1, 2),
            Message::Pick(1, vec![true, false], None),
            Message::Pick(1, vec![true, true], Some(1)),
            Message::Discarded,
            Message::Failed,
            Message::Returned,
            Message::Panic("bounds".into(), "a\npanic(x): é".into()),
        ] {
            let mut bytes = Vec::new();
            m.write(&mut bytes).unwrap();
            assert_eq!(Message::read(&mut &bytes[..]).unwrap(), Some(m));
            if bytes.len() > 1 {
                assert!(Message::read(&mut &bytes[..bytes.len() - 1]).is_err());
            }
        }
        assert_eq!(Message::read(&mut &b""[..]).unwrap(), None);
    }
}
