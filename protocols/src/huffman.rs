//! The Huffman code that HPACK and QPACK write strings in, with no I/O.
//!
//! Messages, after RFC 7541 section 5.2 and Appendix B:
//!
//! - One coded string: the code of each byte, most significant bit first,
//!   then the most significant bits of the end-of-string code, to fill the
//!   last byte.
//!
//! [`Decode`] reads a coded string, cut anywhere, and gives the bytes it
//! stands for a few at a time. The string ends where its input does, so
//! the padding is checked when the reader is told the input is over.
//! [`Encode`] writes one. The length before the string and the flag that
//! says it is coded belong to the format around it.

use fictionet_codec::Emit;
use fictionet_codec::emit::PutBytes;
use fictionet_codec::parse::{Fed, Parse};
use fictionet_codec::view::{Name, Place, Value, View};

/// Why bytes are not a Huffman-coded string.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Bits that are no symbol's code, or the end-of-string code inside
    /// the string.
    Code,
    /// The string ends in eight bits or more of padding, or in padding
    /// that is not all ones.
    Padding,
}

/// The length in bits of each symbol's Huffman code, 256 being the
/// end-of-string code. The code is canonical, so the lengths fix the codes.
#[rustfmt::skip]
static HUFFMAN_LENGTHS: [u8; 257] = [
    13, 23, 28, 28, 28, 28, 28, 28, 28, 24, 30, 28, 28, 30, 28, 28, 28, 28, 28, 28, 28, 28, 30, 28, 28, 28, 28, 28, 28,
    28, 28, 28, 6, 10, 10, 12, 13, 6, 8, 11, 10, 10, 8, 11, 8, 6, 6, 6, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 8, 15, 6, 12,
    10, 13, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 7, 8, 13, 19, 13, 14, 6, 15, 5, 6,
    5, 6, 5, 6, 6, 6, 5, 7, 7, 6, 6, 6, 5, 6, 7, 6, 5, 5, 6, 7, 7, 7, 7, 7, 15, 11, 14, 13, 28, 20, 22, 20, 20, 22, 22,
    22, 23, 22, 23, 23, 23, 23, 23, 24, 23, 24, 24, 22, 23, 24, 23, 23, 23, 23, 21, 22, 23, 22, 23, 23, 24, 22, 21, 20,
    22, 22, 23, 23, 21, 23, 22, 22, 24, 21, 22, 23, 23, 21, 21, 22, 21, 23, 22, 23, 23, 20, 22, 22, 22, 23, 22, 22, 23,
    26, 26, 20, 19, 22, 23, 22, 25, 26, 26, 26, 27, 27, 26, 24, 25, 19, 21, 26, 27, 27, 26, 27, 24, 21, 21, 26, 26, 28,
    27, 27, 27, 20, 24, 20, 21, 22, 21, 21, 23, 22, 22, 25, 25, 24, 24, 26, 23, 26, 27, 26, 26, 27, 27, 27, 27, 27, 28,
    27, 27, 27, 27, 27, 26, 30,
];

/// The canonical code, worked out from the lengths at compile time.
struct Huffman {
    /// Each symbol's code, in its low bits.
    codes: [u32; 257],
    /// For each length: the first code of that length, how many codes
    /// have it, and where its symbols start in `symbols`.
    first: [u32; 31],
    count: [u32; 31],
    start: [u16; 31],
    /// The symbols, shortest code first.
    symbols: [u16; 257],
}

static HUFFMAN: Huffman = build_huffman();

const fn build_huffman() -> Huffman {
    let mut h = Huffman {
        codes: [0; 257],
        first: [0; 31],
        count: [0; 31],
        start: [0; 31],
        symbols: [0; 257],
    };
    let mut code = 0u32;
    let mut index = 0usize;
    let mut len = 1usize;
    while len <= 30 {
        h.first[len] = code;
        h.start[len] = index as u16;
        let mut s = 0usize;
        while s < 257 {
            if HUFFMAN_LENGTHS[s] as usize == len {
                h.codes[s] = code;
                h.symbols[index] = s as u16;
                h.count[len] += 1;
                index += 1;
                code += 1;
            }
            s += 1;
        }
        code <<= 1;
        len += 1;
    }
    h
}

/// The symbol whose code is the low `len` bits of `code`, if one has that
/// code.
fn symbol(code: u32, len: u8) -> Option<u16> {
    let len = usize::from(len);
    let offset = code.checked_sub(*HUFFMAN.first.get(len)?)?;
    if offset >= *HUFFMAN.count.get(len)? {
        return None;
    }
    let place = usize::from(*HUFFMAN.start.get(len)?).checked_add(usize::try_from(offset).ok()?)?;
    HUFFMAN.symbols.get(place).copied()
}

/// The count of bytes `plain` is coded in, padding included.
pub fn encoded_len(plain: &[u8]) -> usize {
    let bits = plain.iter().fold(0usize, |bits, &byte| {
        match HUFFMAN_LENGTHS.get(usize::from(byte)) {
            Some(&length) => bits.saturating_add(usize::from(length)),
            None => bits,
        }
    });
    bits.div_ceil(8)
}

/// A few bytes a [`Decode`] found: at most sixteen.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Decoded {
    bytes: [u8; 16],
    len: u8,
}

impl Decoded {
    /// No bytes: what the end of a well-formed string gives.
    pub const EMPTY: Decoded = Decoded {
        bytes: [0; 16],
        len: 0,
    };

    /// The bytes.
    pub fn as_slice(&self) -> &[u8] {
        match self.bytes.get(..usize::from(self.len)) {
            Some(bytes) => bytes,
            None => &self.bytes,
        }
    }

    fn push(&mut self, byte: u8) {
        if let Some(slot) = self.bytes.get_mut(usize::from(self.len)) {
            *slot = byte;
            self.len = self.len.saturating_add(1);
        }
    }
}

/// Reads one coded string. Each feed gives the bytes its input completed,
/// and the end of the input gives the last, empty output if the padding is
/// right.
#[derive(Clone, Copy, Debug, Default)]
pub struct Decode {
    /// The bits of a code read so far, and how many they are.
    code: u32,
    len: u8,
    given: bool,
}

impl Decode {
    /// A reader at the start of a string.
    pub const fn new() -> Self {
        Decode {
            code: 0,
            len: 0,
            given: false,
        }
    }
}

impl Parse for Decode {
    type Out<'a> = Decoded;
    type Error = Error;

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Decoded>), Error> {
        if self.given {
            return Ok((0, Fed::Nothing));
        }
        let mut found = Decoded::EMPTY;
        let mut used = 0usize;
        // A byte completes at most two codes, so fourteen found leave room.
        for &byte in input {
            if found.len > 14 {
                break;
            }
            used = used.saturating_add(1);
            for bit in (0..8u32).rev() {
                self.code = self.code << 1 | u32::from(byte >> bit & 1);
                self.len = self.len.saturating_add(1);
                match symbol(self.code, self.len) {
                    Some(256) => return Err(Error::Code),
                    Some(symbol) => {
                        found.push(symbol as u8);
                        self.code = 0;
                        self.len = 0;
                    }
                    None if self.len >= 30 => return Err(Error::Code),
                    None => {}
                }
            }
        }
        if found.len == 0 {
            Ok((used, Fed::Nothing))
        } else {
            Ok((used, Fed::More(found)))
        }
    }

    fn end(&mut self) -> Result<Option<Decoded>, Error> {
        if self.given {
            return Ok(None);
        }
        let ones = 1u32
            .checked_shl(u32::from(self.len))
            .map(|above| above.wrapping_sub(1));
        if self.len >= 8 || Some(self.code) != ones {
            return Err(Error::Padding);
        }
        self.given = true;
        Ok(Some(Decoded::EMPTY))
    }

    fn reset(&mut self) {
        *self = Decode::new();
    }

    /// Shows the text completed by these bytes. A code may start in an
    /// earlier input; an empty output ending the string shows nothing.
    fn show<V: View>(&self, found: &Decoded, place: Place<'_>, view: &mut V) {
        let text = found.as_slice();
        if !text.is_empty() {
            view.field(Name::Is("text"), place.at, Value::Text(text));
        }
    }
}

/// Writes the code of a string, padded to a whole byte.
#[derive(Clone, Copy, Debug)]
pub struct Encode<'a> {
    rest: &'a [u8],
    /// Bits made and not yet written, in the low `bits` bits.
    pending: u64,
    bits: u32,
}

impl<'a> Encode<'a> {
    /// An emitter with all of the code of `plain` left to write.
    pub const fn new(plain: &'a [u8]) -> Self {
        Encode {
            rest: plain,
            pending: 0,
            bits: 0,
        }
    }
}

impl Emit for Encode<'_> {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        for slot in out {
            // Make bits until there is a byte of them, or no more to make.
            while self.bits < 8 {
                let Some((&byte, rest)) = self.rest.split_first() else {
                    break;
                };
                let place = usize::from(byte);
                let (Some(&code), Some(&length)) =
                    (HUFFMAN.codes.get(place), HUFFMAN_LENGTHS.get(place))
                else {
                    break;
                };
                self.pending = self.pending << length | u64::from(code);
                self.bits = self.bits.saturating_add(u32::from(length));
                self.rest = rest;
            }
            if self.bits >= 8 {
                self.bits = self.bits.saturating_sub(8);
                *slot = (self.pending >> self.bits) as u8;
            } else if self.bits > 0 {
                // The last bits, then ones: the start of the end-of-string
                // code.
                let pad = 8u32.saturating_sub(self.bits);
                *slot = (self.pending << pad) as u8 | (0xffu8 >> self.bits);
                self.bits = 0;
            } else {
                break;
            }
            self.pending &= (1u64 << self.bits).wrapping_sub(1);
            written = written.saturating_add(1);
        }
        (written, self.rest.is_empty() && self.bits == 0)
    }
}

/// A string's octets as they go on the wire: as they are, or in the
/// Huffman code. HPACK and QPACK both write a string one of these two ways.
#[derive(Clone, Copy, Debug)]
pub enum Body<'a> {
    /// The octets as they are.
    Plain(PutBytes<'a>),
    /// The octets in the Huffman code.
    Huffman(Encode<'a>),
}

impl Emit for Body<'_> {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Body::Plain(plain) => plain.emit(out),
            Body::Huffman(coded) => coded.emit(out),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Token, Varied, emit_in, run, same_however_cut};
    use std::vec::Vec;

    fn hex(text: &str) -> Vec<u8> {
        let digits: Vec<u8> = text.bytes().filter(u8::is_ascii_hexdigit).collect();
        digits
            .chunks(2)
            .map(|pair| {
                u8::from_str_radix(std::str::from_utf8(pair).expect("hex"), 16).expect("hex")
            })
            .collect()
    }

    /// The code of `plain`: the same into rooms of 1, 2, 7 and 4096 bytes.
    fn coded(plain: &[u8]) -> Vec<u8> {
        let whole = emit_in(Encode::new(plain), 4096);
        for room in [1, 2, 7] {
            assert_eq!(emit_in(Encode::new(plain), room), whole, "rooms of {room}");
        }
        whole
    }

    /// The bytes a coded string stands for, read however it is cut.
    fn plain(coded: &[u8]) -> Result<Vec<u8>, Error> {
        let tokens = same_however_cut(Decode::new, coded, |_, _, found, _, tokens| {
            tokens.push(Token::Data(found.as_slice().to_vec()))
        })?;
        Ok(match tokens.as_slice() {
            [] => Vec::new(),
            [Token::Data(bytes)] => bytes.clone(),
            other => panic!("more than the bytes of one string: {other:?}"),
        })
    }

    #[test]
    fn huffman_the_examples_of_rfc_7541_read_and_write() {
        // Appendix C.4 and C.6: strings and their codes.
        for (text, code) in [
            ("www.example.com", "f1e3 c2e5 f23a 6ba0 ab90 f4ff"),
            ("no-cache", "a8eb 1064 9cbf"),
            ("custom-key", "25a8 49e9 5ba9 7d7f"),
            ("custom-value", "25a8 49e9 5bb8 e8b4 bf"),
            ("302", "6402"),
            ("private", "aec3 771a 4b"),
            (
                "Mon, 21 Oct 2013 20:13:21 GMT",
                "d07a be94 1054 d444 a820 0595 040b 8166 e082 a62d 1bff",
            ),
            (
                "https://www.example.com",
                "9d29 ad17 1863 c78f 0b97 c8e9 ae82 ae43 d3",
            ),
        ] {
            assert_eq!(coded(text.as_bytes()), hex(code), "{text}");
            assert_eq!(plain(&hex(code)), Ok(text.as_bytes().to_vec()), "{text}");
        }
    }

    #[test]
    fn huffman_the_code_is_a_whole_prefix_code() {
        // Kraft's sum over every code, end of string included, is exactly
        // one: no code is a prefix of another and no bits are left over.
        let sum: u64 = HUFFMAN_LENGTHS
            .iter()
            .map(|&length| 1u64 << (30 - u32::from(length)))
            .sum();
        assert_eq!(sum, 1 << 30);
        // Each symbol is found from its own code, and from no shorter
        // start of it.
        for (place, (&code, &length)) in HUFFMAN.codes.iter().zip(&HUFFMAN_LENGTHS).enumerate() {
            assert_eq!(symbol(code, length), Some(place as u16));
            for shorter in 1..length {
                assert_eq!(symbol(code >> (length - shorter), shorter), None);
            }
        }
    }

    #[test]
    fn huffman_what_is_written_reads_back_however_cut() {
        let mut varied = Varied(72);
        let every: Vec<u8> = (0..=255).collect();
        assert_eq!(plain(&coded(&every)), Ok(every));
        for round in 0..300 {
            let length = (varied.next() % 60) as usize;
            // Text mostly, and some rounds any bytes.
            let bytes: Vec<u8> = if round % 3 == 0 {
                varied.bytes(length)
            } else {
                varied.bytes(length).iter().map(|b| b' ' + b % 95).collect()
            };
            let code = coded(&bytes);
            assert_eq!(code.len(), encoded_len(&bytes));
            assert_eq!(plain(&code), Ok(bytes));
        }
        assert_eq!(coded(b""), b"");
        assert_eq!(plain(b""), Ok(Vec::new()));
    }

    #[test]
    fn huffman_padding_is_under_eight_bits_and_all_ones() {
        // "a" is 00011, so its byte is padded with three ones.
        assert_eq!(coded(b"a"), [0x1f]);
        assert_eq!(plain(&[0x1f]), Ok(b"a".to_vec()));
        // A zero in the padding.
        assert_eq!(plain(&[0x1e]), Err(Error::Padding));
        assert_eq!(plain(&[0x1b]), Err(Error::Padding));
        // A whole byte of ones after the string is eight bits of padding.
        assert_eq!(plain(&[0x1f, 0xff]), Err(Error::Padding));
        assert_eq!(plain(&[0xff]), Err(Error::Padding));
    }

    #[test]
    fn huffman_the_end_of_string_code_is_refused_inside_a_string() {
        // Thirty ones are the end-of-string code.
        assert_eq!(plain(&[0xff, 0xff, 0xff, 0xff]), Err(Error::Code));
        let mut after = coded(b"abc");
        after.extend([0xff, 0xff, 0xff, 0xff]);
        assert_eq!(plain(&after), Err(Error::Code));
    }

    #[test]
    fn huffman_a_finished_string_gives_nothing_more_until_reset() {
        let mut reader = Decode::new();
        let found = run(
            &mut reader,
            &[&coded(b"hello")],
            |_, _, found, _, tokens| tokens.push(Token::Data(found.as_slice().to_vec())),
        );
        assert_eq!(found, Ok(vec![Token::Data(b"hello".to_vec())]));
        assert_eq!(reader.feed(&[0x1f]), Ok((0, Fed::Nothing)));
        assert_eq!(reader.end(), Ok(None));
        reader.reset();
        assert!(matches!(reader.feed(&[0x1f]), Ok((1, Fed::More(_)))));
    }
}
