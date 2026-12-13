//! A four-layer stack whose upper layers keep quiet, as one constructor
//! builds it.
//!
//! The stack is [`Discard`] at the bottom, a [`Middle`] layer over it, and two
//! [`Top`] layers side by side over the middle one:
//! `Chain<Discard, Chain<Middle, Pair<Top, Top>>>`, the shape of a link, a
//! network layer and two transports. Each layer takes every record handed
//! to it, counts it and keeps nothing of it, and sends nothing; its one call
//! answers how many records it took. The stack exists to show the shape of a
//! stack's top theorem, which `#stack_shape` accepts: the start state is
//! what [`new`] built, and the conclusion is the stack form. The theorem is
//! in `verification/QuietStackExample.lean`.

use fictionet_core::layer::{
    Arrival, Chain, Header, Holds, Layer, Learns, NoLesson, NoUnit, Pair, PairRefusal, Pulled,
    Routed, Sending, Takes, Told,
};

use crate::discard::{Discard, Ports};

/// A record the middle layer hands up: it names the protocol it belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Packet {
    protocol: u8,
}

impl Routed for Packet {
    fn protocol(&self) -> u8 {
        self.protocol
    }
}

/// A quiet layer's call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Count {
    /// How many records the layer took so far.
    Taken,
}

/// The middle layer: it takes what the bottom layer hands up (which has no
/// value: the bottom layer hands nothing up) and hands up [`Packet`]s.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Middle {
    taken: u64,
}

/// An upper layer: it takes [`Packet`]s.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Top {
    taken: u64,
}

impl Middle {
    /// Answers `call`.
    #[must_use]
    pub const fn call(&self, _now: u64, call: Count) -> u64 {
        match call {
            Count::Taken => self.taken,
        }
    }
}

impl Top {
    /// Answers `call`.
    #[must_use]
    pub const fn call(&self, _now: u64, call: Count) -> u64 {
        match call {
            Count::Taken => self.taken,
        }
    }
}

impl Layer for Middle {
    type Request = NoUnit;
    type Requested = NoUnit;
    type Unsendable = NoUnit;

    fn header(&mut self, _request: &NoUnit) -> Sending<NoUnit, NoUnit> {
        Sending::Later
    }

    fn want(&mut self, _now: u64, _request: &NoUnit) {}

    fn prepare(&mut self, _now: u64) -> Option<Header<NoUnit>> {
        None
    }

    fn emit(&mut self, _now: u64, _out: &mut [u8]) {}

    fn unsent(&mut self, _now: u64, _why: NoUnit) {}

    fn wrap(&mut self, _now: u64, _request: &NoUnit, _out: &mut [u8]) {}

    fn wake(&self) -> u64 {
        u64::MAX
    }
}

impl Layer for Top {
    type Request = NoUnit;
    type Requested = NoUnit;
    type Unsendable = NoUnit;

    fn header(&mut self, _request: &NoUnit) -> Sending<NoUnit, NoUnit> {
        Sending::Later
    }

    fn want(&mut self, _now: u64, _request: &NoUnit) {}

    fn prepare(&mut self, _now: u64) -> Option<Header<NoUnit>> {
        None
    }

    fn emit(&mut self, _now: u64, _out: &mut [u8]) {}

    fn unsent(&mut self, _now: u64, _why: NoUnit) {}

    fn wrap(&mut self, _now: u64, _request: &NoUnit, _out: &mut [u8]) {}

    fn wake(&self) -> u64 {
        u64::MAX
    }
}

impl Holds for Middle {
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<()>) {}
}

impl Holds for Top {
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<()>) {}
}

impl<'a> Takes<'a> for Middle {
    type Below = NoUnit;
    type Above = Packet;
    type Refusal = NoUnit;
    type UpperRefusal = PairRefusal<Packet, NoUnit>;

    /// The record is counted and thrown away.
    fn arrive(&mut self, _now: u64, _below: NoUnit) -> Arrival<Packet, NoUnit> {
        self.taken = self.taken.saturating_add(1);
        Arrival::Done
    }

    fn refused(&mut self, _now: u64, _why: PairRefusal<Packet, NoUnit>) {}

    fn held(&'a self) -> Option<Packet> {
        None
    }

    fn held_refused(&self, _why: PairRefusal<Packet, NoUnit>) {}

    fn pull(&mut self, _now: u64) -> Pulled<Packet> {
        Pulled::Nothing
    }
}

impl<'a> Takes<'a> for Top {
    type Below = Packet;
    type Above = NoUnit;
    type Refusal = NoUnit;
    type UpperRefusal = NoUnit;

    /// The record is counted and thrown away.
    fn arrive(&mut self, _now: u64, _below: Packet) -> Arrival<NoUnit, NoUnit> {
        self.taken = self.taken.saturating_add(1);
        Arrival::Done
    }

    fn refused(&mut self, _now: u64, _why: NoUnit) {}

    fn held(&'a self) -> Option<NoUnit> {
        None
    }

    fn held_refused(&self, _why: NoUnit) {}

    fn pull(&mut self, _now: u64) -> Pulled<NoUnit> {
        Pulled::Nothing
    }
}

/// Middle learns nothing for the layer below.
impl Learns for Middle {
    type Lesson = NoLesson;

    fn learned(&mut self) -> Option<NoLesson> {
        None
    }
}

/// Middle is told nothing.
impl Told<NoLesson> for Middle {
    fn told(&mut self, _now: u64, lesson: NoLesson) {
        match lesson {}
    }
}

/// Top learns nothing for the layer below.
impl Learns for Top {
    type Lesson = NoLesson;

    fn learned(&mut self) -> Option<NoLesson> {
        None
    }
}

/// The stack: Discard at the bottom, the middle layer over it, and two upper
/// layers over that, numbered 6 and 17.
pub type Quiet = Chain<Discard, Chain<Middle, Pair<Top, Top>>>;

/// The stack with its bottom layer on `port`; `None` when `P` reserves the
/// port.
#[must_use]
pub fn new<P: Ports>(port: u16) -> Option<Quiet> {
    let Some(bottom) = Discard::new::<P>(port) else {
        return None;
    };
    let upper = Pair::new(Top { taken: 0 }, 6, Top { taken: 0 }, 17);
    Some(Chain::new(bottom, Chain::new(Middle { taken: 0 }, upper)))
}

#[cfg(test)]
mod tests {
    use super::{Count, Packet, new};
    use crate::discard::Rfc6335;
    use fictionet_core::layer::{Arrival, Layer, Takes};

    #[test]
    fn builds_and_takes() {
        assert!(new::<Rfc6335>(0).is_none());
        let mut stack = new::<Rfc6335>(9).expect("port 9");
        assert!(matches!(stack.arrive(1, b"abc"), Arrival::Done));
        let mut top = stack.upper.upper.first;
        assert!(matches!(
            top.arrive(2, Packet { protocol: 6 }),
            Arrival::Done
        ));
        assert_eq!(top.call(3, Count::Taken), 1);
        assert_eq!(stack.upper.lower.call(3, Count::Taken), 0);
        assert!(stack.prepare(4).is_none());
        assert_eq!(stack.wake(), u64::MAX);
    }
}
