//! Checks that return the reason a property failed, for a
//! [`Spec::check`](crate::spec::Spec::check) to report, in place of
//! `assert!`, which would stop the explorer at the first failure instead
//! of reporting it with its path.
//!
//! A reason is a [`Why`](crate::spec::Why). In the binaries that are
//! proved it is the check's own text, a `&'static str`, and nothing is
//! formatted at run time. With the `reasons` feature, which the explorer
//! and libFuzzer builds turn on, it is that text formatted with the
//! values it names.

/// The reason, written as a format string and its arguments.
macro_rules! why {
    (@text $text:literal $($rest:tt)*) => {
        $text
    };
    ($($why:tt)+) => {{
        #[cfg(feature = "reasons")]
        let why: $crate::spec::Why = format!($($why)+);
        // The values the reason names count as used, in a closure that is
        // never called, so no formatting is built into the binary.
        #[cfg(not(feature = "reasons"))]
        let why: $crate::spec::Why = {
            let _named = || format!($($why)+);
            why!(@text $($why)+)
        };
        why
    }};
}

/// Fails the enclosing function with the reason when `cond` is false.
macro_rules! ensure {
    ($cond:expr, $($why:tt)+) => {
        if !$cond {
            return Err(why!($($why)+));
        }
    };
}

/// Fails the enclosing function with the reason, and with the `reasons`
/// feature both values, when they differ.
macro_rules! ensure_eq {
    ($left:expr, $right:expr, $($why:tt)+) => {
        match (&$left, &$right) {
            (left, right) => {
                if *left != *right {
                    #[cfg(feature = "reasons")]
                    return Err(format!(
                        "{}\n  left: {:?}\n right: {:?}",
                        format_args!($($why)+),
                        left,
                        right
                    ));
                    #[cfg(not(feature = "reasons"))]
                    return Err(why!($($why)+));
                }
            }
        }
    };
}

/// Fails the enclosing function with the reason.
macro_rules! fail {
    ($($why:tt)+) => {
        return Err(why!($($why)+))
    };
}
