//! What CORE-MATH's C expects of a library, for a machine whose rounding mode never changes and
//! where nothing reads the floating-point flags.

/// To the nearest, the mode that every kernel starts in.
#[unsafe(no_mangle)]
extern "C" fn fegetround() -> i32 {
    0
}

macro_rules! flags {
    ($($name:ident)*) => {
        $(
            /// No flag is raised, kept or read.
            #[unsafe(no_mangle)]
            extern "C" fn $name() -> i32 {
                0
            }
        )*
    };
}

flags!(feclearexcept fegetexceptflag feholdexcept feraiseexcept fesetexceptflag fetestexcept
    fesetround fegetenv fesetenv feupdateenv);

#[unsafe(no_mangle)]
extern "C" fn ldexp(x: f64, n: i32) -> f64 {
    libm::ldexp(x, n)
}

/// What a kernel prints before it gives up has nowhere to go.
#[unsafe(no_mangle)]
extern "C" fn printf() -> i32 {
    0
}
#[unsafe(no_mangle)]
extern "C" fn puts() -> i32 {
    0
}

/// A kernel that finds an argument whose result it cannot round gives up, which its authors have
/// shown of none.
#[unsafe(no_mangle)]
extern "C" fn exit(_status: i32) -> ! {
    crate::abort::end("internal", "no correctly rounded result", 101)
}
