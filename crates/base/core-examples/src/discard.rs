//! RFC 863's Discard service as the top layer of a stack.
//!
//! "Any data received is thrown away. No response is sent." It takes every
//! record the layer below hands it, keeps nothing of it, and hands nothing
//! up or down. Its one call answers how many records it has thrown away.
//!
//! It exists to show the shape a layer's top theorem takes: the start state
//! is what [`Discard::new`] built, and nothing is assumed of the records or
//! the calls. The theorem is in `verification/DiscardExample.lean`.

use fictionet_core::layer::{
    Arrival, Header, Holds, Layer, Learns, NoLesson, NoUnit, Pulled, Sending, Takes, Told,
};

/// The service: how many records it has thrown away, counted up to
/// `u64::MAX`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Discard {
    discarded: u64,
}

/// A call of the service's own.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Call {
    /// How many records were thrown away so far.
    Discarded,
}

/// Which ports a service may listen on.
pub trait Ports {
    /// Whether `port` is reserved, so no service listens on it.
    fn reserved(port: u16) -> bool;
}

/// The ports as RFC 6335 assigns them: section 6 reserves port 0.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Rfc6335;

impl Ports for Rfc6335 {
    fn reserved(port: u16) -> bool {
        port == 0
    }
}

impl Discard {
    /// The service on `port`. A port `P` reserves has no service on it:
    /// `None`. RFC 863 gives the Discard service port 9.
    #[must_use]
    pub fn new<P: Ports>(port: u16) -> Option<Self> {
        if P::reserved(port) {
            return None;
        }
        Some(Self { discarded: 0 })
    }

    /// Answers `call`.
    #[must_use]
    pub const fn call(&self, _now: u64, call: Call) -> u64 {
        match call {
            Call::Discarded => self.discarded,
        }
    }
}

impl Layer for Discard {
    type Request = NoUnit;
    type Requested = NoUnit;
    type Unsendable = NoUnit;

    fn header(&mut self, _request: &NoUnit) -> Sending<NoUnit, NoUnit> {
        Sending::Later
    }

    fn want(&mut self, _now: u64, _request: &NoUnit) {}

    /// No response is sent.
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

impl Holds for Discard {
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<()>) {}
}

impl<'a> Takes<'a> for Discard {
    type Below = &'a [u8];
    type Above = NoUnit;
    type Refusal = NoUnit;
    type UpperRefusal = NoUnit;

    /// The record is thrown away.
    fn arrive(&mut self, _now: u64, _below: &'a [u8]) -> Arrival<NoUnit, NoUnit> {
        self.discarded = self.discarded.saturating_add(1);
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

/// Discard learns nothing for the layer below.
impl Learns for Discard {
    type Lesson = NoLesson;

    fn learned(&mut self) -> Option<NoLesson> {
        None
    }
}

/// Discard is told nothing.
impl Told<NoLesson> for Discard {
    fn told(&mut self, _now: u64, lesson: NoLesson) {
        match lesson {}
    }
}

#[cfg(test)]
mod tests {
    use super::{Call, Discard, Rfc6335};
    use fictionet_core::layer::{Arrival, Layer, Takes};

    #[test]
    fn throws_away_and_counts() {
        assert!(Discard::new::<Rfc6335>(0).is_none());
        let mut d = Discard::new::<Rfc6335>(9).expect("port 9");
        assert_eq!(d.call(0, Call::Discarded), 0);
        assert!(matches!(d.arrive(1, b"abc"), Arrival::Done));
        assert!(matches!(d.arrive(2, b""), Arrival::Done));
        assert_eq!(d.call(3, Call::Discarded), 2);
        assert!(d.prepare(4).is_none());
        assert_eq!(d.wake(), u64::MAX);
    }
}
