//! Core's joins on two toy layers: a lower one that puts one octet of
//! header on what it carries, two upper ones that keep what they get and
//! send one octet each. The chain takes a unit up in one call, read in
//! place in records that carry their octets, and writes a unit down top
//! first.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::Routed;
use fictionet_core::layer::{
    Arrival, Chain, Either, Header, Holds, Layer, Learns, NoLesson, Pair, PairRefusal, Pulled,
    Sending, Takes, Told, arrive_through,
};

/// The toy layers learn nothing for the layer below and are told nothing.
macro_rules! no_lessons {
    ($($layer:ty),*) => {$(
        impl Learns for $layer {
            type Lesson = NoLesson;
            fn learned(&mut self) -> Option<NoLesson> {
                None
            }
        }
        impl Told<NoLesson> for $layer {
            fn told(&mut self, _now: u64, lesson: NoLesson) {
                match lesson {}
            }
        }
    )*};
}

no_lessons!(Lower, Upper, Pass, Gather);

/// The frame the lower layer takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Frame<'a>(&'a [u8]);

/// What the lower hands up: the octets after its header and the number in
/// it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Tagged<'a> {
    number: u8,
    bytes: &'a [u8],
}

impl Routed for Tagged<'_> {
    fn protocol(&self) -> u8 {
        self.number
    }
}

/// One octet of header: the upper's number. Answers a refusal by owing a
/// one-octet unit of its own, 0xee. Asks outputs of at least `least`
/// octets, as a medium with a minimum frame does.
#[derive(Default)]
struct Lower {
    refusals: usize,
    owed: bool,
    least: usize,
    /// Records it owes up with no frame: a number and octets.
    owes_up: Vec<(u8, &'static [u8])>,
}

impl<'a> Takes<'a> for Lower {
    type Below = Frame<'a>;
    type Above = Tagged<'a>;
    type Refusal = ();
    type UpperRefusal = PairRefusal<Tagged<'a>, Tagged<'a>>;

    fn arrive(&mut self, _: u64, below: Frame<'a>) -> Arrival<Tagged<'a>, ()> {
        let Some((&number, bytes)) = below.0.split_first() else {
            return Arrival::Done;
        };
        Arrival::Up(Tagged { number, bytes })
    }
    fn refused(&mut self, _: u64, _: PairRefusal<Tagged<'a>, Tagged<'a>>) {
        self.refusals += 1;
        self.owed = true;
    }
    fn held(&'a self) -> Option<Tagged<'a>> {
        None
    }
    fn held_refused(&self, _: PairRefusal<Tagged<'a>, Tagged<'a>>) {}
    fn pull(&mut self, _: u64) -> Pulled<Tagged<'a>> {
        if self.owes_up.is_empty() {
            return Pulled::Nothing;
        }
        let (number, bytes) = self.owes_up.remove(0);
        Pulled::Up(Tagged { number, bytes })
    }
}

impl Layer for Lower {
    type Request = u8;
    type Requested = ();
    type Unsendable = u8;

    /// A unit for number 99 can never go.
    fn header(&mut self, number: &u8) -> Sending<(), u8> {
        if *number == 99 {
            return Sending::Never(99);
        }
        Sending::Now(Header {
            len: 1,
            requested: (),
            least: self.least,
        })
    }
    fn want(&mut self, _: u64, _: &u8) {}
    fn prepare(&mut self, _: u64) -> Option<Header<()>> {
        if self.owed {
            Some(Header {
                len: 1,
                requested: (),
                least: 0,
            })
        } else {
            None
        }
    }
    fn emit(&mut self, _: u64, out: &mut [u8]) {
        out[0] = 0xee;
        self.owed = false;
    }
    fn unsent(&mut self, _: u64, _: u8) {
        self.owed = false;
    }
    fn wrap(&mut self, _: u64, number: &u8, out: &mut [u8]) {
        assert_eq!(out.len(), 2, "the header and the unit, without padding");
        out[0] = *number;
    }
    fn wake(&self) -> u64 {
        if self.owed { 0 } else { u64::MAX }
    }
}

impl Holds for Lower {
    type Answer = ();
    fn release(&mut self, _: u64, _: Option<()>) {}
}

/// Keeps every unit it gets; owes `owes` one-octet units of `octet`.
struct Upper {
    number: u8,
    got: Vec<u8>,
    owes: usize,
    octet: u8,
    unsent: Vec<u8>,
}

impl<'a> Takes<'a> for Upper {
    type Below = Tagged<'a>;
    type Above = ();
    type Refusal = Tagged<'a>;
    type UpperRefusal = ();

    fn arrive(&mut self, _: u64, below: Tagged<'a>) -> Arrival<(), Tagged<'a>> {
        if below.bytes == b"no" {
            return Arrival::Refused(below);
        }
        self.got.extend_from_slice(below.bytes);
        Arrival::Done
    }
    fn refused(&mut self, _: u64, _: ()) {}
    fn held(&'a self) -> Option<()> {
        None
    }
    fn held_refused(&self, _: ()) {}
    fn pull(&mut self, _: u64) -> Pulled<()> {
        Pulled::Nothing
    }
}

impl Layer for Upper {
    type Request = ();
    type Requested = u8;
    type Unsendable = u8;

    fn header(&mut self, _: &()) -> Sending<u8, u8> {
        Sending::Later
    }
    fn want(&mut self, _: u64, _: &()) {}
    fn prepare(&mut self, _: u64) -> Option<Header<u8>> {
        if self.owes > 0 {
            Some(Header {
                len: 1,
                requested: self.number,
                least: 0,
            })
        } else {
            None
        }
    }
    fn emit(&mut self, _: u64, out: &mut [u8]) {
        assert_eq!(out.len(), 1, "the unit alone, without padding");
        out[0] = self.octet;
        self.owes -= 1;
    }
    /// The unit is dropped, the error kept.
    fn unsent(&mut self, _: u64, why: u8) {
        self.unsent.push(why);
        self.owes -= 1;
    }
    fn wrap(&mut self, _: u64, _: &(), _: &mut [u8]) {}
    fn wake(&self) -> u64 {
        if self.owes > 0 { 0 } else { u64::MAX }
    }
}

impl Holds for Upper {
    type Answer = ();
    fn release(&mut self, _: u64, _: Option<()>) {}
}

fn upper(number: u8, owes: usize, octet: u8) -> Upper {
    Upper {
        number,
        got: Vec::new(),
        owes,
        octet,
        unsent: Vec::new(),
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
    assert_eq!(s.arrive(0, Frame(&[17, 1, 2, 3])), Arrival::Done);
    assert_eq!(s.arrive(0, Frame(&[6, 9])), Arrival::Done);
    assert_eq!(s.upper.second.got, vec![1, 2, 3]);
    assert_eq!(s.upper.first.got, vec![9]);
}

#[test]
fn a_refusal_from_above_is_answered_below() {
    let mut s = stack(0, 0);
    s.arrive(0, Frame(&[6, b'n', b'o']));
    s.arrive(0, Frame(&[99, 1]));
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

impl<'a> Takes<'a> for Pass {
    type Below = Tagged<'a>;
    type Above = Tagged<'a>;
    type Refusal = PairRefusal<Tagged<'a>, Tagged<'a>>;
    type UpperRefusal = Tagged<'a>;

    fn arrive(
        &mut self,
        _: u64,
        below: Tagged<'a>,
    ) -> Arrival<Tagged<'a>, PairRefusal<Tagged<'a>, Tagged<'a>>> {
        Arrival::Up(below)
    }
    fn refused(&mut self, _: u64, handed: Tagged<'a>) {
        assert_eq!(handed.bytes, b"no", "the record this layer handed on");
        self.refused += 1;
    }
    fn held(&'a self) -> Option<Tagged<'a>> {
        None
    }
    fn held_refused(&self, _: Tagged<'a>) {}
    fn pull(&mut self, _: u64) -> Pulled<Tagged<'a>> {
        Pulled::Nothing
    }
}

impl Layer for Pass {
    type Request = ();
    type Requested = u8;
    type Unsendable = u8;

    fn header(&mut self, _: &()) -> Sending<u8, u8> {
        Sending::Now(Header {
            len: 0,
            requested: 6,
            least: 0,
        })
    }
    fn want(&mut self, _: u64, _: &()) {}
    fn prepare(&mut self, _: u64) -> Option<Header<u8>> {
        None
    }
    fn emit(&mut self, _: u64, _: &mut [u8]) {}
    fn unsent(&mut self, _: u64, _: u8) {}
    fn wrap(&mut self, _: u64, _: &(), _: &mut [u8]) {}
    fn wake(&self) -> u64 {
        u64::MAX
    }
}

impl Holds for Pass {
    type Answer = ();
    fn release(&mut self, _: u64, _: Option<()>) {}
}

#[test]
fn a_refusal_from_above_a_chain_reaches_the_layer_that_handed_the_unit_on() {
    let mut chain: Chain<Lower, Pass> = Chain::new(Lower::default(), Pass::default());
    let mut top = upper(6, 0, 0);
    let answer = arrive_through(&mut chain, &mut top, 0, Frame(&[6, b'n', b'o']));
    assert_eq!(answer, Arrival::Done);
    assert_eq!(chain.upper.refused, 1);
    assert_eq!(chain.lower.refusals, 0);
}

#[test]
fn a_pair_hands_a_refusal_to_the_layer_that_handed_the_record_up() {
    let mut pair = Pair::new(Pass::default(), 6, Pass::default(), 17);
    let no = Tagged {
        number: 6,
        bytes: b"no",
    };
    pair.refused(0, Either::First(no));
    pair.refused(0, Either::Second(no));
    pair.refused(0, Either::Second(no));
    assert_eq!(pair.first.refused, 1);
    assert_eq!(pair.second.refused, 2);
}

#[test]
fn a_short_output_is_padded_with_zeros_to_the_least_length_its_header_asks() {
    let mut s = stack(1, 1);
    s.lower.least = 4;
    let first = s.prepare(0).expect("a unit");
    assert_eq!(first.len, 4);
    let mut out = vec![0xaa; first.len];
    s.emit(0, &mut out);
    assert_eq!(out, vec![6, b'a', 0, 0]);
    s.lower.least = 2;
    assert_eq!(drain(&mut s), vec![vec![17, b'b']]);
}

#[test]
fn a_chain_header_asks_the_larger_least_length() {
    let mut chain: Chain<Lower, Pass> = Chain::new(Lower::default(), Pass::default());
    chain.lower.least = 60;
    let Sending::Now(h) = chain.header(&()) else {
        panic!("a header")
    };
    assert_eq!((h.len, h.least), (1, 60));
    chain.lower.least = 0;
    let Sending::Now(h) = chain.header(&()) else {
        panic!("a header")
    };
    assert_eq!((h.len, h.least), (1, 1));
}

/// Gathers a unit from two arrivals into its own memory, as reassembly
/// does: a record `[0, x...]` is the first half, kept; `[1, y...]` the
/// second, which completes the unit `x... y...` it hands up from there,
/// under the record's number. Counts the refusals of the unit it held and
/// the units it let go.
#[derive(Default)]
struct Gather {
    number: u8,
    memory: Vec<u8>,
    holds: bool,
    refusals: usize,
    released: usize,
}

impl<'a> Takes<'a> for Gather {
    type Below = Tagged<'a>;
    type Above = Tagged<'a>;
    type Refusal = PairRefusal<Tagged<'a>, Tagged<'a>>;
    type UpperRefusal = PairRefusal<Tagged<'a>, Tagged<'a>>;

    fn arrive(
        &mut self,
        _: u64,
        below: Tagged<'a>,
    ) -> Arrival<Tagged<'a>, PairRefusal<Tagged<'a>, Tagged<'a>>> {
        let Some((&half, rest)) = below.bytes.split_first() else {
            return Arrival::Done;
        };
        self.number = below.number;
        if half == 0 {
            self.memory = rest.to_vec();
            return Arrival::Done;
        }
        self.memory.extend_from_slice(rest);
        self.holds = true;
        Arrival::Held
    }
    fn refused(&mut self, _: u64, _: PairRefusal<Tagged<'a>, Tagged<'a>>) {}
    fn held(&'a self) -> Option<Tagged<'a>> {
        if !self.holds {
            return None;
        }
        Some(Tagged {
            number: self.number,
            bytes: &self.memory,
        })
    }
    /// The unit refused is the one held: whether it was refused is all
    /// that is kept.
    fn held_refused(&self, _: PairRefusal<Tagged<'a>, Tagged<'a>>) {}
    fn pull(&mut self, _: u64) -> Pulled<Tagged<'a>> {
        Pulled::Nothing
    }
}

impl Layer for Gather {
    type Request = u8;
    type Requested = u8;
    type Unsendable = u8;

    fn header(&mut self, _: &u8) -> Sending<u8, u8> {
        Sending::Later
    }
    fn want(&mut self, _: u64, _: &u8) {}
    fn prepare(&mut self, _: u64) -> Option<Header<u8>> {
        None
    }
    fn emit(&mut self, _: u64, _: &mut [u8]) {}
    fn unsent(&mut self, _: u64, _: u8) {}
    fn wrap(&mut self, _: u64, _: &u8, _: &mut [u8]) {}
    fn wake(&self) -> u64 {
        u64::MAX
    }
}

impl Holds for Gather {
    type Answer = ();
    fn release(&mut self, _: u64, refused: Option<()>) {
        assert!(self.holds, "a release of a unit held");
        if refused.is_some() {
            self.refusals += 1;
        }
        self.holds = false;
        self.memory.clear();
        self.released += 1;
    }
}

#[test]
fn a_unit_a_layer_holds_goes_up_from_its_memory_and_is_let_go() {
    let mut lower: Chain<Lower, Gather> = Chain::new(Lower::default(), Gather::default());
    let mut top = Pair::new(upper(6, 0, 0), 6, upper(17, 0, 0), 17);
    let first = [6, 0, b'a', b'b'];
    let done = arrive_through(&mut lower, &mut top, 0, Frame(&first));
    assert!(matches!(done, Arrival::Done));
    assert!(top.first.got.is_empty(), "half a unit stays below");
    let second = [6, 1, b'c'];
    let done = arrive_through(&mut lower, &mut top, 0, Frame(&second));
    assert!(matches!(done, Arrival::Done));
    assert_eq!(top.first.got, b"abc", "the whole unit, from the holder");
    assert_eq!(lower.upper.released, 1);
    assert_eq!(lower.upper.refusals, 0);
    assert!(lower.upper.held().is_none());
}

#[test]
fn a_refusal_of_a_held_unit_is_answered_by_the_layer_that_holds_it() {
    let mut lower: Chain<Lower, Gather> = Chain::new(Lower::default(), Gather::default());
    let mut top = Pair::new(upper(6, 0, 0), 6, upper(17, 0, 0), 17);
    let _ = arrive_through(&mut lower, &mut top, 0, Frame(&[17, 0, b'n']));
    let _ = arrive_through(&mut lower, &mut top, 0, Frame(&[17, 1, b'o']));
    assert!(top.second.got.is_empty(), "\"no\" is refused");
    assert_eq!(lower.upper.refusals, 1, "the holder answers");
    assert_eq!(lower.lower.refusals, 0, "not the layer below it");
    assert_eq!(lower.upper.released, 1);
}

#[test]
fn a_unit_held_inside_a_chain_goes_up_in_the_same_call() {
    let mut chain: Chain<Lower, Chain<Gather, Pair<Upper, Upper>>> = Chain::new(
        Lower::default(),
        Chain::new(
            Gather::default(),
            Pair::new(upper(6, 0, 0), 6, upper(17, 0, 0), 17),
        ),
    );
    let _ = chain.arrive(0, Frame(&[6, 0, b'x']));
    let done = chain.arrive(0, Frame(&[6, 1, b'y']));
    assert!(matches!(done, Arrival::Done));
    assert_eq!(chain.upper.upper.first.got, b"xy");
    assert_eq!(chain.upper.lower.released, 1);
}

#[test]
fn a_unit_the_layer_below_can_never_send_is_dropped_with_its_error() {
    let mut s: Stack = Chain::new(
        Lower::default(),
        Pair::new(upper(99, 1, b'a'), 6, upper(17, 1, b'b'), 17),
    );
    assert!(
        drain(&mut s).is_empty(),
        "the call that drops a unit sends none"
    );
    assert_eq!(s.upper.first.unsent, vec![99], "dropped, with the error");
    assert_eq!(s.wake(), 0, "the other unit is still owed");
    assert_eq!(drain(&mut s), vec![vec![17, b'b']]);
    assert_eq!(s.upper.first.owes, 0);
    assert!(s.upper.second.unsent.is_empty());
}

#[test]
fn a_chain_answers_never_for_a_unit_its_lower_layer_can_never_send() {
    let mut chain: Chain<Lower, Pass> = Chain::new(Lower::default(), Pass::default());
    assert!(matches!(chain.header(&()), Sending::Now(_)));
    let mut lower = Lower::default();
    assert_eq!(lower.header(&99), Sending::Never(99));
}

#[test]
fn records_the_lower_layer_owes_up_go_to_the_layer_their_number_names() {
    let mut s = stack(0, 0);
    s.lower.owes_up = vec![(17, b"up"), (6, b"no"), (99, b"x")];
    assert_eq!(s.pull(0), Pulled::Taken, "kept above");
    assert_eq!(s.pull(0), Pulled::Taken, "refused by its layer");
    assert_eq!(s.pull(0), Pulled::Taken, "refused by none");
    assert_eq!(s.pull(0), Pulled::Nothing);
    assert_eq!(s.upper.second.got, b"up".to_vec());
    assert_eq!(s.lower.refusals, 2);
}

#[test]
fn a_record_owed_up_through_a_chain_comes_out_of_it() {
    let mut chain: Chain<Lower, Pass> = Chain::new(Lower::default(), Pass::default());
    chain.lower.owes_up = vec![(6, b"one"), (6, b"two")];
    assert_eq!(
        chain.pull(0),
        Pulled::Up(Tagged {
            number: 6,
            bytes: b"one"
        })
    );
    assert_eq!(
        chain.pull(0),
        Pulled::Up(Tagged {
            number: 6,
            bytes: b"two"
        })
    );
    assert_eq!(chain.pull(0), Pulled::Nothing);
}

/// A lower layer that hands each frame's octets up whole (a frame whose
/// first octet is zero it takes itself), owes up the records in
/// `owes_up`, and keeps every lesson it is told.
#[derive(Default)]
struct Hearer {
    told: Vec<u8>,
    owes_up: Vec<&'static [u8]>,
}

impl<'a> Takes<'a> for Hearer {
    type Below = Frame<'a>;
    type Above = &'a [u8];
    type Refusal = ();
    type UpperRefusal = ();

    fn arrive(&mut self, _: u64, below: Frame<'a>) -> Arrival<&'a [u8], ()> {
        match below.0.first() {
            Some(0) | None => Arrival::Done,
            Some(_) => Arrival::Up(below.0),
        }
    }
    fn refused(&mut self, _: u64, _: ()) {}
    fn held(&'a self) -> Option<&'a [u8]> {
        None
    }
    fn held_refused(&self, _: ()) {}
    fn pull(&mut self, _: u64) -> Pulled<&'a [u8]> {
        if self.owes_up.is_empty() {
            return Pulled::Nothing;
        }
        Pulled::Up(self.owes_up.remove(0))
    }
}

impl Layer for Hearer {
    type Request = ();
    type Requested = ();
    type Unsendable = ();
    fn header(&mut self, _: &()) -> Sending<(), ()> {
        Sending::Now(Header {
            len: 0,
            requested: (),
            least: 0,
        })
    }
    fn want(&mut self, _: u64, _: &()) {}
    fn prepare(&mut self, _: u64) -> Option<Header<()>> {
        None
    }
    fn emit(&mut self, _: u64, _: &mut [u8]) {}
    fn unsent(&mut self, _: u64, _: ()) {}
    fn wrap(&mut self, _: u64, _: &(), _: &mut [u8]) {}
    fn wake(&self) -> u64 {
        u64::MAX
    }
}

impl Holds for Hearer {
    type Answer = ();
    fn release(&mut self, _: u64, _: Option<()>) {}
}

impl Told<u8> for Hearer {
    fn told(&mut self, _: u64, lesson: u8) {
        self.told.push(lesson);
    }
}

/// An upper layer that takes every record; from one that starts with `!`
/// it learns the octet after it. It counts the times it is unblocked, and
/// keeps every lesson it is told.
#[derive(Default)]
struct Learner {
    learned: Option<u8>,
    unblocked: usize,
    told: Vec<u8>,
}

impl<'a> Takes<'a> for Learner {
    type Below = &'a [u8];
    type Above = &'a [u8];
    type Refusal = ();
    type UpperRefusal = ();

    fn arrive(&mut self, _: u64, below: &'a [u8]) -> Arrival<&'a [u8], ()> {
        if let [b'!', lesson, ..] = below {
            self.learned = Some(*lesson);
        }
        Arrival::Done
    }
    fn refused(&mut self, _: u64, _: ()) {}
    fn held(&'a self) -> Option<&'a [u8]> {
        None
    }
    fn held_refused(&self, _: ()) {}
    fn pull(&mut self, _: u64) -> Pulled<&'a [u8]> {
        Pulled::Nothing
    }
}

impl Layer for Learner {
    type Request = ();
    type Requested = ();
    type Unsendable = ();
    fn header(&mut self, _: &()) -> Sending<(), ()> {
        Sending::Later
    }
    fn want(&mut self, _: u64, _: &()) {}
    fn prepare(&mut self, _: u64) -> Option<Header<()>> {
        None
    }
    fn emit(&mut self, _: u64, _: &mut [u8]) {}
    fn unsent(&mut self, _: u64, _: ()) {}
    fn unblocked(&mut self) {
        self.unblocked += 1;
    }
    fn wrap(&mut self, _: u64, _: &(), _: &mut [u8]) {}
    fn wake(&self) -> u64 {
        u64::MAX
    }
}

impl Holds for Learner {
    type Answer = ();
    fn release(&mut self, _: u64, _: Option<()>) {}
}

impl Learns for Learner {
    type Lesson = u8;
    fn learned(&mut self) -> Option<u8> {
        self.learned.take()
    }
}

impl Told<u8> for Learner {
    fn told(&mut self, _: u64, lesson: u8) {
        self.told.push(lesson);
    }
}

/// What the upper layer learned from a record it took the lower layer is
/// told, once, in the same call (RFC 1191 section 3: the host lowers its
/// path MTU estimate when its transport takes a Datagram Too Big).
#[test]
fn the_lower_layer_is_told_what_the_upper_learned() {
    let mut chain: Chain<Hearer, Learner> = Chain::new(Hearer::default(), Learner::default());
    assert_eq!(chain.arrive(0, Frame(b"!7")), Arrival::Done);
    assert_eq!(chain.lower.told, vec![b'7']);
    assert_eq!(chain.arrive(0, Frame(b"x")), Arrival::Done);
    assert_eq!(chain.lower.told, vec![b'7'], "told once");
    chain.lower.owes_up.push(b"!9");
    assert_eq!(chain.pull(0), Pulled::Taken);
    assert_eq!(chain.lower.told, vec![b'7', b'9'], "a pulled record too");
}

/// A record a lower layer took itself, by arrival or owed up, lets the
/// layer above it send what it was told to wait for.
#[test]
fn a_record_taken_below_unblocks_the_layer_above() {
    let mut chain: Chain<Chain<Hearer, Learner>, Learner> = Chain::new(
        Chain::new(Hearer::default(), Learner::default()),
        Learner::default(),
    );
    assert_eq!(chain.arrive(0, Frame(&[0])), Arrival::Done);
    assert_eq!(chain.lower.upper.unblocked, 1, "the link took it");
    assert_eq!(chain.upper.unblocked, 1);
    assert_eq!(chain.arrive(0, Frame(b"x")), Arrival::Done);
    assert_eq!(chain.upper.unblocked, 2, "IP took it");
    chain.lower.lower.owes_up.push(b"x");
    assert_eq!(chain.pull(0), Pulled::Taken);
    assert_eq!(chain.upper.unblocked, 3, "taken on the way up from a pull");
    assert_eq!(chain.pull(0), Pulled::Nothing);
    assert_eq!(chain.upper.unblocked, 3);
}

/// The outer chain's upper layer learns; the inner chain's upper layer,
/// the one that handed it the record, is told.
#[test]
fn a_chain_is_told_through_its_upper_layer() {
    let mut chain: Chain<Chain<Hearer, Learner>, Learner> = Chain::new(
        Chain::new(Hearer::default(), Learner::default()),
        Learner::default(),
    );
    chain.upper.learned = Some(4);
    fictionet_core::layer::teach(&mut chain.lower, &mut chain.upper, 0);
    assert_eq!(chain.lower.upper.told, vec![4]);
    assert!(chain.lower.lower.told.is_empty());
}
