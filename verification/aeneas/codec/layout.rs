#![no_std]

use fictionet_codec::layout;

layout! {
    /// The bits of a number of two bytes.
    pub struct Split: u16 le {
        top: 4,
        low: 12,
    }
}
