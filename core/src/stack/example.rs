//! Two small two-way machines and an adapter, translated with the crate,
//! that the composition proof in `verification/Stack.lean` is instantiated
//! with as a stack of three layers. Nothing in Rust calls them.
#![allow(dead_code)]

use super::{Adapter, Convert, Down, Stack, Up};
use crate::{Holds, Room, SM, Source, Time, Wake};

/// Holds at most one byte going each way. Going up, it keeps only even
/// bytes: an odd byte is taken and dropped.
pub(super) struct Evens {
    up: Option<u8>,
    down: Option<u8>,
}

impl Evens {
    fn new() -> Self {
        Self {
            up: None,
            down: None,
        }
    }
}

impl SM<Up<u8>> for Evens {
    fn step<I: Source<Up<u8>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.up.is_some() {
            return None;
        }
        match inputs.next() {
            Some(Up(byte)) => {
                if byte & 1 == 0 {
                    self.up = Some(byte);
                }
                Some(now)
            }
            None => None,
        }
    }
}

impl SM<Down<u8>> for Evens {
    fn step<I: Source<Down<u8>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.down.is_some() {
            return None;
        }
        match inputs.next() {
            Some(Down(byte)) => {
                self.down = Some(byte);
                Some(now)
            }
            None => None,
        }
    }
}

impl Source<Up<u8>> for Evens {
    fn next(&mut self) -> Option<Up<u8>> {
        let held = self.up;
        self.up = None;
        match held {
            Some(byte) => Some(Up(byte)),
            None => None,
        }
    }
}

impl Source<Down<u8>> for Evens {
    fn next(&mut self) -> Option<Down<u8>> {
        let held = self.down;
        self.down = None;
        match held {
            Some(byte) => Some(Down(byte)),
            None => None,
        }
    }
}

impl Room<Up<u8>> for Evens {
    fn room(&self) -> bool {
        self.up.is_none()
    }
}

impl Room<Down<u8>> for Evens {
    fn room(&self) -> bool {
        self.down.is_none()
    }
}

impl Holds<Up<u8>> for Evens {
    fn holds(&self) -> bool {
        self.up.is_some()
    }
}

impl Holds<Down<u8>> for Evens {
    fn holds(&self) -> bool {
        self.down.is_some()
    }
}

/// It has no timers.
impl Wake for Evens {
    fn wake(&self) -> Option<Time> {
        None
    }
}

/// Holds at most one byte going each way.
pub(super) struct Slot {
    up: Option<u8>,
    down: Option<u8>,
}

impl Slot {
    fn new() -> Self {
        Self {
            up: None,
            down: None,
        }
    }
}

impl SM<Up<u8>> for Slot {
    fn step<I: Source<Up<u8>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.up.is_some() {
            return None;
        }
        match inputs.next() {
            Some(Up(byte)) => {
                self.up = Some(byte);
                Some(now)
            }
            None => None,
        }
    }
}

impl SM<Down<u8>> for Slot {
    fn step<I: Source<Down<u8>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.down.is_some() {
            return None;
        }
        match inputs.next() {
            Some(Down(byte)) => {
                self.down = Some(byte);
                Some(now)
            }
            None => None,
        }
    }
}

impl Source<Up<u8>> for Slot {
    fn next(&mut self) -> Option<Up<u8>> {
        let held = self.up;
        self.up = None;
        match held {
            Some(byte) => Some(Up(byte)),
            None => None,
        }
    }
}

impl Source<Down<u8>> for Slot {
    fn next(&mut self) -> Option<Down<u8>> {
        let held = self.down;
        self.down = None;
        match held {
            Some(byte) => Some(Down(byte)),
            None => None,
        }
    }
}

impl Room<Up<u8>> for Slot {
    fn room(&self) -> bool {
        self.up.is_none()
    }
}

impl Room<Down<u8>> for Slot {
    fn room(&self) -> bool {
        self.down.is_none()
    }
}

impl Holds<Up<u8>> for Slot {
    fn holds(&self) -> bool {
        self.up.is_some()
    }
}

impl Holds<Down<u8>> for Slot {
    fn holds(&self) -> bool {
        self.down.is_some()
    }
}

/// It has no timers.
impl Wake for Slot {
    fn wake(&self) -> Option<Time> {
        None
    }
}

/// An adapter of the example's own: it clears the lowest bit of every byte,
/// both ways.
pub(super) struct Clear;

impl Adapter for Clear {
    type LowerGives = u8;
    type UpperTakes = u8;
    type UpperGives = u8;
    type LowerTakes = u8;

    fn up(item: u8) -> u8 {
        item & 0xfe
    }

    fn down(item: u8) -> u8 {
        item & 0xfe
    }
}

/// `Evens` under a `Slot`, joined by `From`.
pub(super) type Two = Stack<Evens, Slot, Convert<u8, u8, u8, u8>>;

/// `Two` under another `Slot`, joined by `Clear`.
pub(super) type Three = Stack<Two, Slot, Clear>;

fn three() -> Three {
    Stack::with_adapter(Stack::new(Evens::new(), Slot::new()), Slot::new(), Clear)
}

/// The four ways a world uses the stack, so the translation holds each
/// trait instance at the stack's own types.
fn below<S: Source<Up<u8>>>(layers: &mut Three, now: Time, inputs: &mut S) -> Option<Time> {
    layers.step(now, inputs)
}

fn above<S: Source<Down<u8>>>(layers: &mut Three, now: Time, inputs: &mut S) -> Option<Time> {
    layers.step(now, inputs)
}

fn up(layers: &mut Three) -> Option<Up<u8>> {
    layers.next()
}

fn down(layers: &mut Three) -> Option<Down<u8>> {
    layers.next()
}
