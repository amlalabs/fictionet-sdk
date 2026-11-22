//! HPACK and QPACK prefix integers, as specified by RFC 7541 section 5.1.
//!
//! An integer is an N-bit prefix in the low bits of its first octet. A value
//! below 2^N-1 is the prefix itself. Otherwise every prefix bit is 1 and the
//! value less 2^N-1 follows in base-128 groups, least significant first, with
//! the high bit of each octet set on every octet but the last.

use fictionet_codec::Emit;
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Fed, Parse};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{SM, Source};
use fictionet_core::Time;

/// The prefix octet followed by at most ten base-128 groups: the longest
/// minimal representation of any `u64`, whatever the prefix size.
pub const MAX_BYTES: usize = 11;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// RFC 7541 section 5.1: the decoding error. The representation exceeds
    /// the decoder's limit on its value or on its length in octets, or will
    /// exceed one however it ends.
    Overflow,
    /// The input ended inside a representation.
    Cut,
    /// The encoder's flag bits overlap the prefix.
    Flags,
}

/// The prefix size kept between 1 and 8 bits (RFC 7541 section 5.1).
#[inline]
const fn prefix_size(prefix: u8) -> u8 {
    if prefix == 0 {
        return 1;
    }
    if prefix > 8 {
        return 8;
    }
    prefix
}

/// 2^N-1: the N low bits set.
#[inline]
const fn mask(prefix: u8) -> u8 {
    let size = prefix_size(prefix);
    if size == 8 {
        return 255;
    }
    (1u8 << size) - 1
}

#[derive(Clone, Copy, Debug)]
enum Phase {
    /// No octet taken yet.
    Prefix,
    /// The prefix was all ones; base-128 groups follow.
    Rest,
    /// The integer, or the decoding error, is decided.
    Done,
}

/// Reads one prefix integer without retaining its wire bytes.
///
/// The limits are the decoder's, as RFC 7541 sections 5.1 and 7.4 require:
/// the largest value it accepts and the largest representation, in octets,
/// counting the prefix octet. A representation within both is accepted,
/// including one padded with zero groups. One that exceeds either, or that
/// will exceed one however it ends, is the decoding error as soon as that is
/// known.
#[derive(Clone, Copy, Debug)]
pub struct Integer {
    prefix: u8,
    max_value: u64,
    max_octets: usize,
    /// 2^N-1 plus the groups taken so far, each at its weight.
    value: u64,
    /// Seven times the groups taken, kept no higher than 70: from 64 on, a
    /// group other than zero puts the value past `u64::MAX`.
    shift: u32,
    /// Octets taken, the prefix octet included.
    octets: usize,
    phase: Phase,
    out: Option<Result<Fed<u64>, Error>>,
}

impl Integer {
    /// A reader for prefix size `prefix` that accepts every `u64` in at most
    /// [`MAX_BYTES`] octets.
    #[inline]
    pub const fn new(prefix: u8) -> Self {
        Self::with_limits(prefix, u64::MAX, MAX_BYTES)
    }

    /// A reader for prefix size `prefix` that accepts values up to
    /// `max_value` in representations of up to `max_octets` octets.
    #[inline]
    pub const fn with_limits(prefix: u8, max_value: u64, max_octets: usize) -> Self {
        let start = Self {
            prefix: prefix_size(prefix),
            max_value,
            max_octets,
            value: 0,
            shift: 0,
            octets: 0,
            phase: Phase::Prefix,
            out: None,
        };
        if max_octets == 0 {
            // Every representation has at least one octet.
            return Self {
                phase: Phase::Done,
                out: Some(Err(Error::Overflow)),
                ..start
            };
        }
        start
    }

    #[inline]
    fn fail(&mut self) {
        self.phase = Phase::Done;
        self.out = Some(Err(Error::Overflow));
    }

    #[inline]
    fn give(&mut self, value: u64) {
        self.phase = Phase::Done;
        self.out = Some(Ok(Fed::Last(value)));
    }

    #[inline]
    fn first(&mut self, byte: u8) {
        let mask = mask(self.prefix);
        let low = byte & mask;
        self.octets = 1;
        self.value = u64::from(low);
        if self.value > self.max_value {
            return self.fail();
        }
        if low < mask {
            return self.give(self.value);
        }
        // The shortest way to finish is one 0x00 group.
        if self.max_octets < 2 {
            return self.fail();
        }
        self.shift = 0;
        self.phase = Phase::Rest;
    }

    /// The value with `digit` added at the weight of the next group, or
    /// `None` past `u64::MAX`.
    #[inline]
    fn added(&self, digit: u64) -> Option<u64> {
        if digit == 0 {
            return Some(self.value);
        }
        if self.shift >= 64 {
            return None;
        }
        if digit > u64::MAX >> self.shift {
            return None;
        }
        self.value.checked_add(digit << self.shift)
    }

    #[inline]
    fn group(&mut self, byte: u8) {
        // Below `max_octets` here, so it never saturates; saturating keeps
        // the step total in any state.
        self.octets = self.octets.saturating_add(1);
        let Some(value) = self.added(u64::from(byte & 127)) else {
            return self.fail();
        };
        self.value = value;
        // Later groups only add to the value.
        if self.value > self.max_value {
            return self.fail();
        }
        if byte & 128 == 0 {
            return self.give(self.value);
        }
        // The shortest way to finish is one more octet.
        if self.octets >= self.max_octets {
            return self.fail();
        }
        if self.shift < 64 {
            self.shift += 7;
        }
    }
}

impl Bytewise for Integer {
    #[inline]
    fn full(&self) -> bool {
        match self.phase {
            Phase::Done => true,
            Phase::Prefix => false,
            Phase::Rest => false,
        }
    }

    #[inline]
    fn byte(&mut self, byte: u8) {
        match self.phase {
            Phase::Prefix => self.first(byte),
            Phase::Rest => self.group(byte),
            Phase::Done => {}
        }
    }

    /// Takes octets from `bytes` until the integer is decided, in one loop
    /// over the visible run.
    #[inline]
    fn run(&mut self, bytes: &[u8]) -> usize {
        let mut taken = 0usize;
        while taken < bytes.len() {
            if self.full() {
                return taken;
            }
            self.byte(bytes[taken]);
            taken += 1;
        }
        taken
    }
}

impl SM<u8> for Integer {
    #[inline]
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}

impl Source<Result<Fed<u64>, Error>> for Integer {
    #[inline]
    fn next(&mut self) -> Option<Result<Fed<u64>, Error>> {
        self.out.take()
    }
}

impl Parse for Integer {
    type Out = u64;
    type Error = Error;
    #[inline]
    fn end(&mut self) -> Result<(), Error> {
        match self.phase {
            Phase::Rest => Err(Error::Cut),
            Phase::Prefix => Ok(()),
            Phase::Done => Ok(()),
        }
    }
    #[inline]
    fn reset(&mut self) {
        *self = Self::with_limits(self.prefix, self.max_value, self.max_octets);
    }
    #[inline]
    fn show<V: View>(&self, found: &u64, place: Place<'_>, view: &mut V) {
        view.field(
            Name::Is("integer"),
            place.at,
            Value::Number(u128::from(*found)),
        );
    }
}

/// Writes the shortest representation under the caller's high bits: the RFC
/// 7541 section 5.1 encoding pseudocode.
#[derive(Clone, Copy, Debug)]
pub struct PutInteger {
    first: Option<u8>,
    rest: Option<u64>,
}

impl PutInteger {
    /// `flags` are the enclosing representation's bits above the prefix, in
    /// place; they may not overlap the prefix.
    pub const fn new(prefix: u8, flags: u8, value: u64) -> Result<Self, Error> {
        let mask = mask(prefix);
        if flags & mask != 0 {
            return Err(Error::Flags);
        }
        if value < mask as u64 {
            return Ok(Self {
                first: Some(flags | value as u8),
                rest: None,
            });
        }
        Ok(Self {
            first: Some(flags | mask),
            rest: Some(value - mask as u64),
        })
    }

    /// The length in octets of the representation `new` writes.
    pub const fn size(prefix: u8, value: u64) -> usize {
        let mask = mask(prefix) as u64;
        if value < mask {
            return 1;
        }
        let mut rest = value - mask;
        let mut size = 2usize;
        while rest >= 128 {
            rest >>= 7;
            size += 1;
        }
        size
    }

    fn next(&mut self) -> Option<u8> {
        if let Some(first) = self.first {
            self.first = None;
            return Some(first);
        }
        let Some(rest) = self.rest else {
            return None;
        };
        if rest < 128 {
            self.rest = None;
            return Some(rest as u8);
        }
        self.rest = Some(rest >> 7);
        Some((rest & 127) as u8 | 128)
    }
}

impl Emit for PutInteger {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        while written < out.len() {
            let Some(byte) = self.next() else {
                break;
            };
            out[written] = byte;
            written += 1;
        }
        (written, self.first.is_none() & self.rest.is_none())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_core::Piece;
    use std::vec::Vec;

    fn encode(prefix: u8, flags: u8, value: u64) -> Result<Vec<u8>, Error> {
        let mut encoder = PutInteger::new(prefix, flags, value)?;
        let mut wire = [0; MAX_BYTES];
        let (size, done) = encoder.emit(&mut wire);
        assert!(done);
        Ok(wire[..size].to_vec())
    }

    /// Feeds `wire` in two pieces cut at `cut`; gives what the parser said
    /// and how many octets it took.
    fn decode(
        parser: Integer,
        wire: &[u8],
        cut: usize,
    ) -> (Option<Result<Fed<u64>, Error>>, usize) {
        let mut parser = parser;
        let (before, after) = wire.split_at(cut);
        let mut first = Piece::new(before);
        parser.step(Time(0), &mut first);
        let left_first = first.as_ref().len();
        let mut second = Piece::new(after);
        parser.step(Time(0), &mut second);
        let taken = wire.len() - left_first - second.as_ref().len();
        (parser.next(), taken)
    }

    #[test]
    fn appendix_c1_examples_decode() {
        // C.1.1, C.1.2 and C.1.3, each followed by an octet of the next
        // field, which the parser must leave.
        for (prefix, wire, value) in [
            (5, &[0x0a, 0xff][..], 10),
            (5, &[0x1f, 0x9a, 0x0a, 0xff][..], 1337),
            (8, &[0x2a, 0xff][..], 42),
        ] {
            for cut in 0..=wire.len() {
                let (found, taken) = decode(Integer::new(prefix), wire, cut);
                assert!(found == Some(Ok(Fed::Last(value))));
                assert!(taken == wire.len() - 1);
            }
        }
    }

    #[test]
    fn every_prefix_round_trips_at_every_cut() -> Result<(), Error> {
        for prefix in 1..=8 {
            for value in [
                0,
                1,
                30,
                31,
                127,
                128,
                255,
                1337,
                16384,
                u64::MAX - 1,
                u64::MAX,
            ] {
                let mut wire = encode(prefix, 0, value)?;
                assert!(wire.len() == PutInteger::size(prefix, value));
                wire.push(0xff);
                for cut in 0..=wire.len() {
                    let (found, taken) = decode(Integer::new(prefix), &wire, cut);
                    assert!(found == Some(Ok(Fed::Last(value))));
                    assert!(taken == wire.len() - 1);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn flag_bits_sit_above_the_prefix_and_do_not_change_the_value() -> Result<(), Error> {
        let wire = encode(5, 0xe0, 1337)?;
        assert!(wire[0] & 0xe0 == 0xe0);
        assert!(decode(Integer::new(5), &wire, 0).0 == Some(Ok(Fed::Last(1337))));
        assert!(PutInteger::new(5, 0x10, 1).is_err());
        Ok(())
    }

    #[test]
    fn zero_padding_is_accepted_within_the_octet_limit() {
        // Section 5.1: an encoder may send zero groups.
        let padded = [0x1f, 0x80, 0x80, 0x00];
        let (found, taken) = decode(Integer::with_limits(5, 31, 4), &padded, 2);
        assert!(found == Some(Ok(Fed::Last(31))));
        assert!(taken == 4);
        let (found, _) = decode(Integer::with_limits(5, 31, 3), &padded, 2);
        assert!(found == Some(Err(Error::Overflow)));
    }

    #[test]
    fn an_unfinished_run_past_the_octet_limit_fails_at_once() {
        // Sections 5.1 and 7.4: with three octets allowed, 0x1f 0x80 0x80
        // cannot finish in time, so the parser fails without more input and
        // takes nothing after it.
        let wire = [0x1f, 0x80, 0x80, 0x00];
        let (found, taken) = decode(Integer::with_limits(5, u64::MAX, 3), &wire, 3);
        assert!(found == Some(Err(Error::Overflow)));
        assert!(taken == 3);
    }

    #[test]
    fn values_past_the_limit_fail_as_soon_as_they_are_known() {
        let wire = [0x1f, 0x9a, 0x0a];
        let mut cut_off = Integer::with_limits(5, 1336, MAX_BYTES);
        cut_off.step(Time(0), &mut Piece::new(&wire[..]));
        assert!(cut_off.next() == Some(Err(Error::Overflow)));
        // A partial value already past the limit fails before it ends.
        let mut early = Integer::with_limits(5, 100, MAX_BYTES);
        early.step(Time(0), &mut Piece::new(&[0x1f, 0xff][..]));
        assert!(early.next() == Some(Err(Error::Overflow)));
        // The limit itself is accepted.
        let mut at = Integer::with_limits(5, 1337, 3);
        at.step(Time(0), &mut Piece::new(&wire[..]));
        assert!(at.next() == Some(Ok(Fed::Last(1337))));
    }

    #[test]
    fn values_past_u64_fail() {
        for prefix in 1..=8 {
            let mut parser = Integer::with_limits(prefix, u64::MAX, 100);
            parser.step(Time(0), &mut Piece::new([255; 12]));
            assert!(parser.next() == Some(Err(Error::Overflow)));
        }
    }

    #[test]
    fn an_unfinished_integer_needs_more_and_ends_cut() {
        for prefix in 1..=8 {
            let mut parser = Integer::new(prefix);
            parser.step(Time(0), &mut Piece::new([255]));
            assert!(parser.next().is_none());
            assert!(parser.end() == Err(Error::Cut));
        }
    }

    #[test]
    fn a_zero_octet_limit_refuses_everything() {
        let mut parser = Integer::with_limits(5, u64::MAX, 0);
        let mut input = Piece::new([0x01]);
        parser.step(Time(0), &mut input);
        assert!(parser.next() == Some(Err(Error::Overflow)));
        assert!(!input.as_ref().is_empty());
    }

    #[test]
    fn small_buffers_receive_the_whole_representation() -> Result<(), Error> {
        let whole = encode(3, 0, 1 << 40)?;
        let mut encoder = PutInteger::new(3, 0, 1 << 40)?;
        let mut pieces = Vec::new();
        loop {
            let mut one = [0; 1];
            let (size, done) = encoder.emit(&mut one);
            pieces.extend_from_slice(&one[..size]);
            if done {
                break;
            }
        }
        assert!(pieces == whole);
        Ok(())
    }
}
