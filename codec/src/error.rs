//! The one error a codec gives.

use core::fmt;

/// Why bytes are not what a parser reads, or why a value cannot be written.
/// The text names the rule that was broken.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Invalid(pub &'static str);

impl fmt::Display for Invalid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

impl core::error::Error for Invalid {}
