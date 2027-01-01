//! The processor that a program built by `yan build` needs (11.1): x86-64-v3, which has fused
//! multiply-add. Both code generators use its instructions, whatever machine builds the program.
//! The runtime is built for any x86-64, so that this check can run and speak on an older one. Every
//! 64-bit ARM processor has the instruction.

/// The features of x86-64-v3 that this processor, or its system, lacks.
#[cfg(all(feature = "hosted", target_arch = "x86_64"))]
fn missing() -> Vec<&'static str> {
    macro_rules! lacks {
        ($($name:tt)*) => {
            [$(($name, std::arch::is_x86_feature_detected!($name))),*]
        };
    }
    lacks!("sse3" "ssse3" "sse4.1" "sse4.2" "popcnt" "cmpxchg16b" "avx" "avx2" "bmi1" "bmi2" "f16c" "fma" "lzcnt" "movbe")
        .into_iter()
        .filter(|(_, has)| !has)
        .map(|(name, _)| name)
        .collect()
}

#[cfg(not(all(feature = "hosted", target_arch = "x86_64")))]
fn missing() -> Vec<&'static str> {
    Vec::new()
}

/// What to say where `missing` are missing.
fn refusal(missing: &[&str]) -> Option<String> {
    (!missing.is_empty()).then(|| {
        format!(
            "yan: this program needs an x86-64-v3 processor; this one lacks {}",
            missing.join(", ")
        )
    })
}

/// Ends the program with a message on a processor that lacks an instruction it may use. An
/// executable calls it first.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_processor() {
    if let Some(why) = refusal(&missing()) {
        crate::os::eprintln!("{why}");
        crate::os::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::refusal;

    #[test]
    fn an_older_processor_gets_the_features_it_lacks() {
        assert_eq!(refusal(&[]), None);
        let why = refusal(&["avx2", "fma"]).expect("a refusal");
        assert!(
            why.ends_with("x86-64-v3 processor; this one lacks avx2, fma"),
            "{why}"
        );
    }
}
