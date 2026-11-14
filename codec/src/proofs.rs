//! Proofs, checked by Kani. For each parser: from any state its fields can
//! hold, one next byte of any value, then the end of input and an empty
//! input, do not panic, and no more than the one byte is used. For each
//! emitter: from any state, room of any size up to three bytes does not
//! panic, and no more than the room is written.
//!
//! The states are every value of the fields, not only the ones a run can
//! reach, so the proofs do not lean on any invariant. A parser's loops run
//! at most once over one byte, and the other loops here at most nine
//! times. Each harness checks that bound too.

use core::marker::PhantomData;

use crate::ascii::PercentDecode;
use crate::base64::{Decode, Encode};
use crate::ber::{Base128, Length, PutBase128};
use crate::checksum::{Crc32, Crc32c, Internet};
use crate::emit::{Emit, PutArray, PutBytes, PutLine, PutUint};
use crate::layout::{Counted, Int, Layout};
use crate::leb128::{Leb128, PutLeb128};
use crate::parse::{Alt, Arm, Array, Be, Bytes, Le, Parse, Repeat, Seq, Side, Span, Uint, Until};

impl<const N: usize, E, T> kani::Arbitrary for Uint<N, E, T> {
    fn any() -> Self {
        Uint {
            so_far: kani::any(),
            have: kani::any(),
            kind: PhantomData,
        }
    }
}

impl kani::Arbitrary for Span {
    fn any() -> Self {
        Span {
            start: kani::any(),
            end: kani::any(),
        }
    }
}

impl<const N: usize> kani::Arbitrary for Array<N> {
    fn any() -> Self {
        Array {
            held: kani::any(),
            have: kani::any(),
        }
    }
}

impl kani::Arbitrary for Bytes {
    fn any() -> Self {
        Bytes {
            count: kani::any(),
            left: kani::any(),
        }
    }
}

impl<const DELIM: u8, const CAP: usize> kani::Arbitrary for Until<DELIM, CAP> {
    fn any() -> Self {
        Until {
            scratch: kani::any(),
            len: kani::any(),
            given: kani::any(),
        }
    }
}

impl<A: kani::Arbitrary, B: kani::Arbitrary> kani::Arbitrary for Seq<A, B> {
    fn any() -> Self {
        Seq {
            first: kani::any(),
            second: kani::any(),
            on_second: kani::any(),
        }
    }
}

impl<P: kani::Arbitrary> kani::Arbitrary for Repeat<P> {
    fn any() -> Self {
        Repeat {
            part: kani::any(),
            count: kani::any(),
            done: kani::any(),
        }
    }
}

impl<P: Layout> kani::Arbitrary for Counted<P>
where
    P::Parser: kani::Arbitrary,
{
    fn any() -> Self {
        Counted {
            length: kani::any(),
            head: kani::any(),
            count: kani::any(),
            left: kani::any(),
        }
    }
}

impl kani::Arbitrary for Length {
    fn any() -> Self {
        Length {
            most_octets: kani::any(),
            shortest: kani::any(),
            left: kani::any(),
            first: kani::any(),
            value: kani::any(),
        }
    }
}

impl kani::Arbitrary for Base128 {
    fn any() -> Self {
        Base128 {
            most: kani::any(),
            value: kani::any(),
            inside: kani::any(),
        }
    }
}

impl kani::Arbitrary for Leb128 {
    fn any() -> Self {
        Leb128 {
            most_bytes: kani::any(),
            most: kani::any(),
            value: kani::any(),
            have: kani::any(),
        }
    }
}

impl<const N: usize, E> kani::Arbitrary for PutUint<N, E> {
    fn any() -> Self {
        PutUint {
            value: kani::any(),
            at: kani::any(),
            order: PhantomData,
        }
    }
}

impl<const N: usize> kani::Arbitrary for PutArray<N> {
    fn any() -> Self {
        PutArray {
            bytes: kani::any(),
            at: kani::any(),
        }
    }
}

/// From any state, one byte of any value, the end, and an empty input.
fn one_byte<P: Parse>(mut parser: P) {
    let byte: u8 = kani::any();
    if let Ok((used, _)) = parser.feed(&[byte]) {
        assert!(used <= 1);
    }
    let _ = parser.end();
    if let Ok((used, _)) = parser.feed(&[]) {
        assert!(used == 0);
    }
}

/// From any state, room of any size up to three bytes.
fn any_room<E: Emit>(mut emitter: E) {
    let mut out = [0u8; 3];
    let size: usize = kani::any();
    kani::assume(size <= out.len());
    let (written, _) = emitter.emit(&mut out[..size]);
    assert!(written <= size);
}

/// Any run of up to `N` bytes from an array of any contents.
fn any_run<const N: usize>(bytes: &[u8; N]) -> &[u8] {
    let len: usize = kani::any();
    kani::assume(len <= N);
    &bytes[..len]
}

macro_rules! parsers {
    ($($name:ident: $parser:ty;)*) => {$(
        #[kani::proof]
        #[kani::unwind(3)]
        fn $name() {
            one_byte(kani::any::<$parser>());
        }
    )*};
}

parsers! {
    uint_1: Uint<1, Be, u8>;
    uint_2_le: Uint<2, Le, u16>;
    uint_3_be: Uint<3, Be, u32>;
    uint_4_be: Uint<4, Be, u32>;
    uint_4_narrow: Uint<4, Le, u16>;
    uint_5_le: Uint<5, Le, u64>;
    uint_8_be: Uint<8, Be, u64>;
    uint_8_le: Uint<8, Le, u64>;
    array_1: Array<1>;
    array_4: Array<4>;
    bytes: Bytes;
    until: Until<b'\n', 8>;
    until_no_scratch: Until<0, 0>;
    seq: Seq<Uint<2, Be, u16>, Bytes>;
    seq_of_seq: Seq<Seq<Uint<1, Be, u8>, Array<2>>, Until<b'\n', 4>>;
    repeat: Repeat<Uint<2, Le, u16>>;
    repeat_of_bytes: Repeat<Bytes>;
    counted_u8: Counted<u8>;
    counted_u16: Counted<Int<u16, Be>>;
    counted_u64: Counted<Int<u64, Le>>;
    ber_length: Length;
    ber_base128: Base128;
    leb128: Leb128;
}

fn pick(first: u8) -> Option<Side> {
    match first {
        0..=0x3f => Some(Side::A),
        0x40..=0x7f => Some(Side::B),
        _ => None,
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn alt() {
    let side = match kani::any::<u8>() {
        0 => None,
        1 => Some(Side::A),
        _ => Some(Side::B),
    };
    let parser: Alt<Uint<2, Be, u16>, Until<0xff, 4>, _> = Alt {
        a: kani::any(),
        b: kani::any(),
        pick,
        side,
    };
    one_byte(parser);
}

macro_rules! emitters {
    ($($name:ident: $emitter:ty;)*) => {$(
        #[kani::proof]
        #[kani::unwind(10)]
        fn $name() {
            any_room(kani::any::<$emitter>());
        }
    )*};
}

emitters! {
    put_uint_1: PutUint<1, Be>;
    put_uint_3_le: PutUint<3, Le>;
    put_uint_8_be: PutUint<8, Be>;
    put_uint_8_le: PutUint<8, Le>;
    put_array: PutArray<4>;
    put_seq: Seq<PutUint<2, Be>, PutArray<2>>;
    put_arm: ArmOfTwo;
}

type ArmOfTwo = Arm<PutUint<2, Be>, PutArray<2>>;

impl kani::Arbitrary for ArmOfTwo {
    fn any() -> Self {
        if kani::any() {
            Arm::A(kani::any())
        } else {
            Arm::B(kani::any())
        }
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn put_bytes() {
    let bytes: [u8; 4] = kani::any();
    any_room(PutBytes {
        rest: any_run(&bytes),
    });
}

#[kani::proof]
#[kani::unwind(10)]
fn put_line() {
    let bytes: [u8; 4] = kani::any();
    any_room(PutLine::<b'\n'> {
        line: PutBytes {
            rest: any_run(&bytes),
        },
        ended: kani::any(),
    });
}

#[kani::proof]
#[kani::unwind(10)]
fn put_leb128() {
    any_room(PutLeb128 {
        value: kani::any(),
        done: kani::any(),
    });
}

#[kani::proof]
#[kani::unwind(10)]
fn put_base128() {
    any_room(PutBase128 {
        value: kani::any(),
        left: kani::any(),
    });
    let (value, most): (u128, u128) = (kani::any(), kani::any());
    if let Ok(emitter) = PutBase128::new(value, most) {
        any_room(emitter);
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn base64_encode() {
    let bytes: [u8; 4] = kani::any();
    any_room(Encode {
        rest: any_run(&bytes),
        group: kani::any(),
        at: kani::any(),
    });
}

#[kani::proof]
#[kani::unwind(10)]
fn base64_decode() {
    let text: [u8; 5] = kani::any();
    any_room(Decode {
        rest: any_run(&text),
        bits: kani::any(),
        have: kani::any(),
        left: kani::any(),
    });
}

#[kani::proof]
#[kani::unwind(10)]
fn percent_decode() {
    let bytes: [u8; 4] = kani::any();
    any_room(PercentDecode {
        rest: any_run(&bytes),
        plus_is_space: kani::any(),
    });
}

#[kani::proof]
#[kani::unwind(10)]
fn internet_checksum() {
    let mut state = Internet {
        sum: kani::any(),
        odd: kani::any(),
    };
    let bytes: [u8; 9] = kani::any();
    state.feed(any_run(&bytes));
    let _ = state.value();
}

#[kani::proof]
#[kani::unwind(10)]
fn cyclic_checks() {
    let bytes: [u8; 9] = kani::any();
    let run = any_run(&bytes);
    let mut ieee = Crc32 { state: kani::any() };
    ieee.feed(run);
    let mut castagnoli = Crc32c { state: kani::any() };
    castagnoli.feed(run);
}

// Three layouts. `layout!` writes a harness for each, named for it.

crate::layout! {
    pub struct Fixed {
        kind: u8,
        flags: u16 be,
        serial: u32 le,
        stamp: u64 be,
        station: [u8; 6],
    }
}

crate::layout! {
    pub struct Counts {
        fixed: Fixed,
        name: bytes(u8),
        body: bytes(u16 be),
        tail: bytes(u32 le),
    }
}

crate::layout! {
    pub enum Choice: u16 be {
        Fixed(Fixed) = 1,
        Counts(Counts) = 2,
        Byte(u8) = 0x0304,
    }
}
