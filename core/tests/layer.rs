//! Core's joins on two toy layers: a lower one that puts one octet of
//! header on what it carries, two upper ones that keep what they get and
//! send one octet each. The chain takes a unit up in one call, read in
//! place, and writes a unit down top first.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Routed;
use fictionet_core::layer::{
    Arrival, Chain, Either, Header, Holder, Layer, Pair, PairRefusal, Range,
};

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
    fn held(&self) -> &[u8] {
        &[]
    }
    fn refused_held(&mut self, _: u64, _: PairRefusal<()>) {}
    fn release(&mut self) {}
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
    fn held(&self) -> &[u8] {
        &[]
    }
    fn refused_held(&mut self, _: u64, _: ()) {}
    fn release(&mut self) {}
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
    fn held(&self) -> &[u8] {
        &[]
    }
    fn refused_held(&mut self, _: u64, _: ()) {}
    fn release(&mut self) {}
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
    let mut holder = Holder::Arrival;
    let answer = fictionet_core::layer::arrive_through(
        &mut chain,
        &mut top,
        &mut passed,
        &mut holder,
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

/// Gathers a unit from two arrivals into its own memory, as reassembly
/// does: an arrival `[tag, 0, x...]` is the first half, kept; `[tag, 1,
/// y...]` the second, which completes the unit `[tag, x..., y...]` and
/// hands up all but the tag from there. Counts refusals of the unit it
/// holds and releases.
#[derive(Default)]
struct Gather {
    unit: Vec<u8>,
    holds: bool,
    refused_held: usize,
    released: usize,
}

impl Layer for Gather {
    type Below = ();
    type Above = Tag;
    type Request = u8;
    type Requested = ();
    type Refusal = ();
    type UpperRefusal = PairRefusal<()>;

    fn arrive(&mut self, _: u64, _: &(), octets: &[u8]) -> Arrival<Tag, ()> {
        assert!(
            !self.holds,
            "a held unit was released before the next arrival"
        );
        if octets[1] == 0 {
            self.unit = vec![octets[0]];
            self.unit.extend_from_slice(&octets[2..]);
            return Arrival::Done;
        }
        self.unit.extend_from_slice(&octets[2..]);
        self.holds = true;
        Arrival::Held(Range {
            start: 1,
            end: self.unit.len(),
            said: Tag(self.unit[0]),
        })
    }
    fn refused(&mut self, _: u64, _: &(), _: &[u8], _: PairRefusal<()>) {
        panic!("a refusal of a held unit came as one of the arriving octets");
    }
    fn held(&self) -> &[u8] {
        if self.holds { &self.unit } else { &[] }
    }
    fn refused_held(&mut self, _: u64, _: PairRefusal<()>) {
        assert!(self.holds);
        self.refused_held += 1;
    }
    fn release(&mut self) {
        assert!(self.holds, "released twice");
        self.holds = false;
        self.released += 1;
    }
    fn header(&self, _: &u8) -> Option<Header<()>> {
        Some(Header {
            len: 1,
            requested: (),
        })
    }
    fn want(&mut self, _: u64, _: &u8) {}
    fn prepare(&mut self, _: u64) -> Option<Header<()>> {
        None
    }
    fn emit(&mut self, _: u64, _: &mut [u8]) {}
    fn wrap(&mut self, _: u64, number: &u8, out: &mut [u8]) {
        out[0] = *number;
    }
    fn wake(&self) -> u64 {
        u64::MAX
    }
}

#[test]
fn a_unit_a_layer_holds_goes_up_from_its_memory_and_is_released() {
    let mut s: Chain<Gather, Pair<Upper, Upper>> = Chain::new(
        Gather::default(),
        Pair::new(upper(6, 0, 0), 6, upper(17, 0, 0), 17),
    );
    assert_eq!(s.arrive(0, &(), &[17, 0, 1, 2]), Arrival::Done);
    assert_eq!(s.lower.released, 0);
    assert_eq!(s.arrive(0, &(), &[17, 1, 3]), Arrival::Done);
    assert_eq!(s.upper.second.got, vec![1, 2, 3]);
    assert_eq!(s.lower.released, 1, "released once the upper layer is done");
    assert!(s.lower.held().is_empty());
}

#[test]
fn a_refusal_of_a_held_unit_is_answered_by_the_layer_that_holds_it() {
    let mut s: Chain<Gather, Pair<Upper, Upper>> = Chain::new(
        Gather::default(),
        Pair::new(upper(6, 0, 0), 6, upper(17, 0, 0), 17),
    );
    s.arrive(0, &(), &[6, 0, b'n']);
    assert_eq!(s.arrive(0, &(), &[6, 1, b'o']), Arrival::Done);
    assert_eq!((s.lower.refused_held, s.lower.released), (1, 1));
    s.arrive(0, &(), &[99, 0]);
    s.arrive(0, &(), &[99, 1, 5]);
    assert_eq!(
        (s.lower.refused_held, s.lower.released),
        (2, 2),
        "no layer takes it"
    );
}

#[test]
fn a_held_unit_handed_on_up_a_chain_stays_held_until_the_top_releases_it() {
    let mut chain: Chain<Gather, Pass> = Chain::new(Gather::default(), Pass::default());
    assert_eq!(chain.arrive(0, &(), &[6, 0, b'n']), Arrival::Done);
    let answer = chain.arrive(0, &(), &[6, 1, b'o']);
    assert_eq!(
        answer,
        Arrival::Held(Range {
            start: 1,
            end: 3,
            said: Tag(6),
        })
    );
    assert_eq!(chain.holder, Holder::Lower);
    assert_eq!(&chain.held()[1..3], b"no", "read through the chain");
    assert_eq!(chain.lower.released, 0, "held while the unit is up");
    chain.refused_held(0, ());
    assert_eq!(
        chain.upper.refused, 1,
        "the layer that handed it on answers"
    );
    chain.release();
    assert_eq!(chain.lower.released, 1);
    assert_eq!(chain.holder, Holder::Arrival);
}

#[test]
fn a_held_unit_reaches_the_top_through_arrive_through() {
    let mut chain: Chain<Gather, Pass> = Chain::new(Gather::default(), Pass::default());
    let mut top = upper(6, 0, 0);
    let mut passed = None;
    let mut holder = Holder::Arrival;
    let mut go = |chain: &mut Chain<Gather, Pass>, octets: &[u8]| {
        fictionet_core::layer::arrive_through(
            chain,
            &mut top,
            &mut passed,
            &mut holder,
            0,
            &(),
            octets,
        )
    };
    go(&mut chain, &[6, 0, 7]);
    assert_eq!(go(&mut chain, &[6, 1, 8]), Arrival::Done);
    assert_eq!(chain.lower.released, 1, "the chain let it go after the top");
    go(&mut chain, &[6, 0, b'n']);
    assert_eq!(go(&mut chain, &[6, 1, b'o']), Arrival::Done);
    assert_eq!(
        chain.upper.refused, 1,
        "a refusal from the top reached Pass"
    );
    assert_eq!(chain.lower.released, 2);
}
