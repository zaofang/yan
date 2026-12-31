# C headers with no C library

CORE-MATH, the correctly rounded kernels of `std.math`, is C. Its sources name headers of a C library
that a target with no operating system does not have. These hold what the sources use of them, for the
environment that Yan has everywhere: rounding to nearest, and no exception flags or `errno` to read.
`.cargo/config.toml` gives them to the C compiler for such a target.
