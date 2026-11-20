//! Three small two-way machines and an adapter, translated with the crate,
//! as a stack of three layers. Each machine reads the item its neighbor
//! shows where that item sits, and then has the neighbor drop it: nothing
//! is moved out of a source.
#![allow(dead_code)]

use super::{Adapter, Convert, Down, Stack, Up};
use crate::{Holds, Room, SM, Source, Time, Wake};

/// Holds at most one byte going each way. Going up, it keeps only even
/// bytes: an odd byte is taken and dropped.
pub(super) struct Evens {
    up: Option<Up<u8>>,
    down: Option<Down<u8>>,
}

impl Evens {
    const fn new() -> Self {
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
        let byte = match inputs.front() {
            Some(item) => item.0,
            None => return None,
        };
        inputs.discard();
        if byte & 1 == 0 {
            self.up = Some(Up(byte));
        }
        Some(now)
    }
}

impl SM<Down<u8>> for Evens {
    fn step<I: Source<Down<u8>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.down.is_some() {
            return None;
        }
        let byte = match inputs.front() {
            Some(item) => item.0,
            None => return None,
        };
        inputs.discard();
        self.down = Some(Down(byte));
        Some(now)
    }
}

impl Source<Up<u8>> for Evens {
    fn next(&mut self) -> Option<Up<u8>> {
        self.up.take()
    }

    fn front(&self) -> Option<&Up<u8>> {
        // `Option::as_ref` is an axiom in Aeneas's library.
        match &self.up {
            Some(item) => Some(item),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.up = None;
    }
}

impl Source<Down<u8>> for Evens {
    fn next(&mut self) -> Option<Down<u8>> {
        self.down.take()
    }

    fn front(&self) -> Option<&Down<u8>> {
        match &self.down {
            Some(item) => Some(item),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.down = None;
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
    up: Option<Up<u8>>,
    down: Option<Down<u8>>,
}

impl Slot {
    const fn new() -> Self {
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
        let byte = match inputs.front() {
            Some(item) => item.0,
            None => return None,
        };
        inputs.discard();
        self.up = Some(Up(byte));
        Some(now)
    }
}

impl SM<Down<u8>> for Slot {
    fn step<I: Source<Down<u8>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.down.is_some() {
            return None;
        }
        let byte = match inputs.front() {
            Some(item) => item.0,
            None => return None,
        };
        inputs.discard();
        self.down = Some(Down(byte));
        Some(now)
    }
}

impl Source<Up<u8>> for Slot {
    fn next(&mut self) -> Option<Up<u8>> {
        self.up.take()
    }

    fn front(&self) -> Option<&Up<u8>> {
        match &self.up {
            Some(item) => Some(item),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.up = None;
    }
}

impl Source<Down<u8>> for Slot {
    fn next(&mut self) -> Option<Down<u8>> {
        self.down.take()
    }

    fn front(&self) -> Option<&Down<u8>> {
        match &self.down {
            Some(item) => Some(item),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.down = None;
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

/// Holds at most one byte going each way, and clears the lowest bit of
/// every byte it takes, from below or from above. An adapter reads an item
/// where it sits and cannot make a new one, so the conversion is a machine.
pub(super) struct Clear {
    up: Option<Up<u8>>,
    down: Option<Down<u8>>,
}

impl Clear {
    const fn new() -> Self {
        Self {
            up: None,
            down: None,
        }
    }
}

impl SM<Up<u8>> for Clear {
    fn step<I: Source<Up<u8>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.up.is_some() {
            return None;
        }
        let byte = match inputs.front() {
            Some(item) => item.0,
            None => return None,
        };
        inputs.discard();
        self.up = Some(Up(byte & 0xfe));
        Some(now)
    }
}

impl SM<Down<u8>> for Clear {
    fn step<I: Source<Down<u8>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.down.is_some() {
            return None;
        }
        let byte = match inputs.front() {
            Some(item) => item.0,
            None => return None,
        };
        inputs.discard();
        self.down = Some(Down(byte & 0xfe));
        Some(now)
    }
}

impl Source<Up<u8>> for Clear {
    fn next(&mut self) -> Option<Up<u8>> {
        self.up.take()
    }

    fn front(&self) -> Option<&Up<u8>> {
        match &self.up {
            Some(item) => Some(item),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.up = None;
    }
}

impl Source<Down<u8>> for Clear {
    fn next(&mut self) -> Option<Down<u8>> {
        self.down.take()
    }

    fn front(&self) -> Option<&Down<u8>> {
        match &self.down {
            Some(item) => Some(item),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.down = None;
    }
}

impl Room<Up<u8>> for Clear {
    fn room(&self) -> bool {
        self.up.is_none()
    }
}

impl Room<Down<u8>> for Clear {
    fn room(&self) -> bool {
        self.down.is_none()
    }
}

impl Holds<Up<u8>> for Clear {
    fn holds(&self) -> bool {
        self.up.is_some()
    }
}

impl Holds<Down<u8>> for Clear {
    fn holds(&self) -> bool {
        self.down.is_some()
    }
}

/// It has no timers.
impl Wake for Clear {
    fn wake(&self) -> Option<Time> {
        None
    }
}

/// A byte with the port it came in on, going up, and with the port it
/// leaves by, going down.
pub(super) struct Tagged {
    port: u8,
    byte_up: Up<u8>,
    byte_down: Down<u8>,
}

/// An adapter that is not the identity: the lower machine's items are
/// `Tagged`, and its neighbor reads only the byte inside one. Downward the
/// upper machine's byte is the one the lower takes.
pub(super) struct Inner;

impl Adapter for Inner {
    type LowerGives = Tagged;
    type UpperTakes = u8;
    type UpperGives = u8;
    type LowerTakes = u8;

    fn up(item: Tagged) -> u8 {
        item.byte_up.0
    }

    fn down(item: u8) -> u8 {
        item
    }

    fn up_ref(item: &Up<Tagged>) -> &Up<u8> {
        &item.0.byte_up
    }

    fn down_ref(item: &Down<u8>) -> &Down<u8> {
        item
    }
}

/// `Evens` under a `Slot`, joined by `Convert`.
pub(super) type Two = Stack<Evens, Slot, Convert<u8, u8, u8, u8>>;

/// `Two` under a `Clear`, joined by `Convert`.
pub(super) type Three = Stack<Two, Clear, Convert<u8, u8, u8, u8>>;

const fn three() -> Three {
    Stack::new(Stack::new(Evens::new(), Slot::new()), Clear::new())
}

/// The ways a world uses the stack, so the translation holds each trait
/// instance at the stack's own types.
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

/// The byte the stack would give up, read where the top layer holds it.
fn up_front(layers: &Three) -> Option<&Up<u8>> {
    layers.front()
}

fn up_discard(layers: &mut Three) {
    Source::<Up<u8>>::discard(layers);
}

/// The byte the stack would give down, read where the bottom layer holds
/// it.
fn down_front(layers: &Three) -> Option<&Down<u8>> {
    layers.front()
}

fn down_discard(layers: &mut Three) {
    Source::<Down<u8>>::discard(layers);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Queue;

    /// Steps the stack from below until the wire is empty and the stack has
    /// nothing more to do, taking every byte it gives up with `take`.
    fn run_up(wire: &[u8], take: fn(&mut Three) -> Option<u8>) -> ([Option<u8>; 8], usize) {
        let mut inputs: Queue<Up<u8>, 8> = Queue::new();
        for byte in wire {
            assert!(inputs.push(Up(*byte)).is_ok());
        }
        let mut layers = three();
        let mut out = [None; 8];
        let mut count = 0;
        let now = Time(1);
        loop {
            let answer = below(&mut layers, now, &mut inputs);
            while let Some(byte) = take(&mut layers) {
                out[count] = Some(byte);
                count += 1;
            }
            if answer != Some(now) {
                break;
            }
        }
        assert!(inputs.is_empty());
        (out, count)
    }

    fn by_next(layers: &mut Three) -> Option<u8> {
        up(layers).map(|Up(byte)| byte)
    }

    fn in_place(layers: &mut Three) -> Option<u8> {
        let byte = up_front(layers)?.0;
        up_discard(layers);
        Some(byte)
    }

    #[test]
    fn even_bytes_cross_three_layers_read_in_place() {
        let wire = [2, 3, 4, 7, 8, 10, 11, 12];
        let (out, count) = run_up(&wire, in_place);
        let mut evens = wire.iter().filter(|byte| *byte % 2 == 0);
        for got in &out[..count] {
            assert_eq!(*got, evens.next().copied());
        }
        assert!(evens.next().is_none());
    }

    #[test]
    fn front_then_discard_gives_what_next_gives() {
        let wire = [2, 3, 4, 7, 8, 10, 11, 12];
        assert_eq!(run_up(&wire, in_place), run_up(&wire, by_next));
    }

    #[test]
    fn bytes_go_down_three_layers_read_in_place_with_the_lowest_bit_cleared() {
        let mut inputs: Queue<Down<u8>, 4> = Queue::new();
        for byte in [5, 6, 9] {
            assert!(inputs.push(Down(byte)).is_ok());
        }
        let mut layers = three();
        let now = Time(1);
        for byte in [4, 6, 8] {
            assert_eq!(above(&mut layers, now, &mut inputs), Some(now));
            assert_eq!(down_front(&layers).map(|item| item.0), Some(byte));
            down_discard(&mut layers);
            assert!(down_front(&layers).is_none());
        }
        assert!(inputs.is_empty());
    }

    #[test]
    fn a_projection_reads_the_byte_inside_the_item() {
        let item = Up(Tagged {
            port: 4,
            byte_up: Up(9),
            byte_down: Down(1),
        });
        assert!(core::ptr::eq(
            Inner::up_ref(&item),
            &raw const item.0.byte_up
        ));
        let seen = Inner::up_ref(&item).0;
        assert_eq!(seen, Inner::up(item.0));
    }
}
