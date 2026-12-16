//! std.regex patterns; the builder lives in yan-rt so stage 0 and run time agree (E545).

pub use yan_rt::regex::{SIZE_LIMIT, build, groups, replacement};
