//! RFC 0094: the channel-constructor names models write instead of `Channel[T](capacity)`.

/// The E200 hint for a channel-constructor habit name.
pub(crate) fn channel_hint() -> String {
    yan_diag::message("E200.channel_hint", &[])
}

pub(crate) const HABIT_NAMES: [&str; 7] = [
    "Chan",
    "chan",
    "channel",
    "make_chan",
    "Queue",
    "sync.Channel",
    "nondet.channel",
];

pub(crate) const HABIT_PATHS: [&str; 3] = ["queue.Queue", "asyncio.Queue", "queue.SimpleQueue"];

pub(crate) fn is_habit(n: &str) -> bool {
    HABIT_NAMES.contains(&n) || HABIT_PATHS.contains(&n)
}
