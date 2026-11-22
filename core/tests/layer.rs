//! Core's joins on two toy layers: a lower one that puts one octet of
//! header on what it carries, two upper ones that keep what they get and
//! send one octet each. The chain takes a unit up in one call, read in
//! place, and writes a unit down top first.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Routed;
use fictionet_core::layer::{Arrival, Chain, Either, Header, Layer, Pair, PairRefusal, Range};

/// What the lower says of a unit: the number in its header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Tag(u8);

impl Routed for Tag {
    fn protocol(&self) -> u8 {
        self.0
    }
}

/// One octet of header: the upper's number. Answers a refusal by owing a
/// one-octet unit of its own, 0xee.
#[derive(Default)]
struct Lower {
    refusals: usize,
    owed: bool,
}

impl Layer for Lower {
    type Below = ();
    type Above = Tag;
    type Request = u8;
    type Requested = ();
    type Refusal = ();
    type UpperRefusal = PairRefusal<()>;

    fn arrive(&mut self, _: u64, _: &(), octets: &[u8]) -> Arrival<Tag, ()> {
        if octets.is_empty() {
            return Arrival::Done;
        }
        Arrival::Up(Range {
            start: 1,
            end: octets.len(),
            said: Tag(octets[0]),
        })
    }
    fn refused(&mut self, _: u64, _: &(), _: &[u8], _: PairRefusal<()>) {
        self.refusals += 1;
        self.owed = true;
    }
    fn header(&self, _: &u8) -> Option<Header<()>> {
        Some(Header {
            len: 1,
            requested: (),
        })
    }
    fn want(&mut self, _: u64, _: &u8) {}
    fn prepare(&mut self, _: u64) -> Option<Header<()>> {
        if self.owed {
            Some(Header {
                len: 1,
                requested: (),
            })
        } else {
            None
        }
    }
    fn emit(&mut self, _: u64, out: &mut [u8]) {
        out[0] = 0xee;
        self.owed = false;
    }
    fn wrap(&mut self, _: u64, number: &u8, out: &mut [u8]) {
        out[0] = *number;
    }
    fn wake(&self) -> u64 {
        if self.owed { 0 } else { u64::MAX }
    }
}

/// Keeps every unit it gets; owes `owes` one-octet units of `octet`.
struct Upper {
    number: u8,
    got: Vec<u8>,
    owes: usize,
    octet: u8,
}

impl Layer for Upper {
    type Below = Tag;
    type Above = ();
    type Request = ();
    type Requested = u8;
    type Refusal = ();
    type UpperRefusal = ();

    fn arrive(&mut self, _: u64, _: &Tag, octets: &[u8]) -> Arrival<(), ()> {
        if octets == b"no" {
            return Arrival::Refused(());
        }
        self.got.extend_from_slice(octets);
        Arrival::Done
    }
    fn refused(&mut self, _: u64, _: &Tag, _: &[u8], _: ()) {}
    fn header(&self, _: &()) -> Option<Header<u8>> {
        None
    }
    fn want(&mut self, _: u64, _: &()) {}
    fn prepare(&mut self, _: u64) -> Option<Header<u8>> {
        if self.owes > 0 {
            Some(Header {
                len: 1,
                requested: self.number,
            })
        } else {
            None
        }
    }
    fn emit(&mut self, _: u64, out: &mut [u8]) {
        out[0] = self.octet;
        self.owes -= 1;
    }
    fn wrap(&mut self, _: u64, _: &(), _: &mut [u8]) {}
    fn wake(&self) -> u64 {
        if self.owes > 0 { 0 } else { u64::MAX }
    }
}

fn upper(number: u8, owes: usize, octet: u8) -> Upper {
    Upper {
        number,
        got: Vec::new(),
        owes,
        octet,
    }
}

type Stack = Chain<Lower, Pair<Upper, Upper>>;

fn stack(a_owes: usize, b_owes: usize) -> Stack {
    Chain::new(
        Lower::default(),
        Pair::new(upper(6, a_owes, b'a'), 6, upper(17, b_owes, b'b'), 17),
    )
}

/// Every frame the stack sends now.
fn drain(s: &mut Stack) -> Vec<Vec<u8>> {
    let mut frames = Vec::new();
    while let Some(h) = s.prepare(0) {
        let mut out = vec![0u8; h.len];
        s.emit(0, &mut out);
        frames.push(out);
    }
    frames
}

#[test]
fn a_unit_goes_up_to_the_layer_its_number_names() {
    let mut s = stack(0, 0);
    assert_eq!(s.arrive(0, &(), &[17, 1, 2, 3]), Arrival::Done);
    assert_eq!(s.arrive(0, &(), &[6, 9]), Arrival::Done);
    assert_eq!(s.upper.second.got, vec![1, 2, 3]);
    assert_eq!(s.upper.first.got, vec![9]);
}

#[test]
fn a_refusal_from_above_is_answered_below() {
    let mut s = stack(0, 0);
    s.arrive(0, &(), &[6, b'n', b'o']);
    s.arrive(0, &(), &[99, 1]);
    assert_eq!(s.lower.refusals, 2);
    assert_eq!(drain(&mut s), vec![vec![0xee]]);
}

#[test]
fn units_go_down_top_first_under_the_lower_header_in_turn() {
    let mut s = stack(2, 1);
    assert_eq!(s.wake(), 0);
    let frames = drain(&mut s);
    assert_eq!(frames, vec![vec![6, b'a'], vec![17, b'b'], vec![6, b'a']]);
    assert_eq!(s.wake(), u64::MAX);
}

#[test]
fn the_lower_layer_own_unit_goes_first() {
    let mut s = stack(1, 0);
    s.lower.owed = true;
    assert_eq!(drain(&mut s), vec![vec![0xee], vec![6, b'a']]);
}

/// Hands every unit on up whole, saying nothing new; answers a refusal by
/// counting it.
#[derive(Default)]
struct Pass {
    refused: usize,
}

impl Layer for Pass {
    type Below = Tag;
    type Above = Tag;
    type Request = ();
    type Requested = u8;
    type Refusal = PairRefusal<()>;
    type UpperRefusal = ();

    fn arrive(&mut self, _: u64, below: &Tag, octets: &[u8]) -> Arrival<Tag, PairRefusal<()>> {
        Arrival::Up(Range {
            start: 0,
            end: octets.len(),
            said: *below,
        })
    }
    fn refused(&mut self, _: u64, _: &Tag, octets: &[u8], _: ()) {
        assert_eq!(octets, b"no", "the octets this layer handed on");
        self.refused += 1;
    }
    fn header(&self, _: &()) -> Option<Header<u8>> {
        Some(Header {
            len: 0,
            requested: 6,
        })
    }
    fn want(&mut self, _: u64, _: &()) {}
    fn prepare(&mut self, _: u64) -> Option<Header<u8>> {
        None
    }
    fn emit(&mut self, _: u64, _: &mut [u8]) {}
    fn wrap(&mut self, _: u64, _: &(), _: &mut [u8]) {}
    fn wake(&self) -> u64 {
        u64::MAX
    }
}

#[test]
fn a_refusal_from_above_a_chain_reaches_the_layer_that_handed_the_unit_on() {
    let mut chain: Chain<Lower, Pass> = Chain::new(Lower::default(), Pass::default());
    let mut top = upper(6, 0, 0);
    let mut passed = None;
    let answer = fictionet_core::layer::arrive_through(
        &mut chain,
        &mut top,
        &mut passed,
        0,
        &(),
        &[6, b'n', b'o'],
    );
    assert_eq!(answer, Arrival::Done);
    assert_eq!(chain.upper.refused, 1);
    assert_eq!(chain.lower.refusals, 0);
}

#[test]
fn a_pair_hands_a_refusal_to_the_layer_the_unit_went_to_and_drops_one_naming_the_other() {
    let mut pair = Pair::new(Pass::default(), 6, Pass::default(), 17);
    pair.refused(0, &Tag(6), b"no", Either::First(()));
    pair.refused(0, &Tag(6), b"no", Either::Second(()));
    pair.refused(0, &Tag(17), b"no", Either::Second(()));
    pair.refused(0, &Tag(17), b"no", Either::First(()));
    assert_eq!(pair.first.refused, 1);
    assert_eq!(pair.second.refused, 1);
}
