//! Two small machines, translated with the crate, that the composition
//! proof in `verification/Settle.lean` is instantiated with. Nothing in
//! Rust calls them.
#![allow(dead_code)]

use crate::{SM, Source, Time};

/// Holds at most one even byte. An odd byte is taken and dropped.
pub(super) struct Evens {
    held: Option<u8>,
}

impl SM<u8> for Evens {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.held.is_some() {
            return None;
        }
        match inputs.next() {
            Some(byte) => {
                if byte & 1 == 0 {
                    self.held = Some(byte);
                }
                Some(now)
            }
            None => None,
        }
    }
}

impl Source<u8> for Evens {
    fn next(&mut self) -> Option<u8> {
        let held = self.held;
        self.held = None;
        held
    }
}

/// Holds at most one byte.
pub(super) struct Slot {
    held: Option<u8>,
}

impl SM<u8> for Slot {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.held.is_some() {
            return None;
        }
        match inputs.next() {
            Some(byte) => {
                self.held = Some(byte);
                Some(now)
            }
            None => None,
        }
    }
}

impl Source<u8> for Slot {
    fn next(&mut self) -> Option<u8> {
        let held = self.held;
        self.held = None;
        held
    }
}
