//! Checks that return the reason a property failed, for a
//! [`Spec::check`](crate::spec::Spec::check) to report, in place of
//! `assert!`, which would stop the explorer at the first failure instead
//! of reporting it with its path.

/// Fails the enclosing function with the reason when `cond` is false.
macro_rules! ensure {
    ($cond:expr, $($why:tt)+) => {
        if !$cond {
            return Err(format!($($why)+));
        }
    };
}

/// Fails the enclosing function with the reason and both values when
/// they differ.
macro_rules! ensure_eq {
    ($left:expr, $right:expr, $($why:tt)+) => {
        match (&$left, &$right) {
            (left, right) => {
                if *left != *right {
                    return Err(format!(
                        "{}\n  left: {:?}\n right: {:?}",
                        format_args!($($why)+),
                        left,
                        right
                    ));
                }
            }
        }
    };
}

/// Fails the enclosing function with the reason.
macro_rules! fail {
    ($($why:tt)+) => {
        return Err(format!($($why)+))
    };
}
