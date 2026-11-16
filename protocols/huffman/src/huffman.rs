//! The canonical Huffman code of RFC 7541 Appendix B.

use core::fmt;

use fictionet_codec::Emit;
use fictionet_codec::emit::PutBytes;
use fictionet_core::{SM, Source, Time};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Code,
    Padding,
}

#[rustfmt::skip]
const LENGTHS: [u8; 257] = [
    13,23,28,28,28,28,28,28,28,24,30,28,28,30,28,28,28,28,28,28,28,28,30,28,28,28,28,28,28,28,28,28,
    6,10,10,12,13,6,8,11,10,10,8,11,8,6,6,6,5,5,5,6,6,6,6,6,6,6,7,8,15,6,12,10,
    13,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,7,8,13,19,13,14,6,
    15,5,6,5,6,5,6,6,6,5,7,7,6,6,6,5,6,7,6,5,5,6,7,7,7,7,7,15,11,14,13,28,
    20,22,20,20,22,22,22,23,22,23,23,23,23,23,24,23,24,24,22,23,24,23,23,23,23,21,22,23,22,23,23,24,
    22,21,20,22,22,23,23,21,23,22,22,24,21,22,23,23,21,21,22,21,23,22,23,23,20,22,22,22,23,22,22,23,
    26,26,20,19,22,23,22,25,26,26,26,27,27,26,24,25,19,21,26,27,27,26,27,24,21,21,26,26,28,27,27,27,
    20,24,20,21,22,21,21,23,22,22,25,25,24,24,26,23,26,27,26,26,27,27,27,27,27,28,27,27,27,27,27,26,
    30,
];

struct Huffman {
    codes: [u32; 257],
    first: [u32; 31],
    count: [u16; 31],
    start: [u16; 31],
    symbols: [u16; 257],
}

// Every subscript is bounded by its loop, and the code has at most 30 bits.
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
    while len < 31 {
        h.first[len] = code;
        h.start[len] = index as u16;
        let mut symbol = 0usize;
        while symbol < 257 {
            if LENGTHS[symbol] as usize == len {
                h.codes[symbol] = code;
                if index < 257 {
                    h.symbols[index] = symbol as u16;
                }
                h.count[len] = h.count[len].saturating_add(1);
                index = index.saturating_add(1);
                code = code.saturating_add(1);
            }
            symbol = symbol.saturating_add(1);
        }
        code <<= 1;
        len = len.saturating_add(1);
    }
    h
}

const HUFFMAN: Huffman = build_huffman();

fn symbol(code: u32, len: u8) -> Option<u16> {
    let len = usize::from(len);
    let offset = code.checked_sub(*HUFFMAN.first.get(len)?)?;
    if offset >= u32::from(*HUFFMAN.count.get(len)?) {
        return None;
    }
    let index = usize::from(*HUFFMAN.start.get(len)?).checked_add(offset as usize)?;
    HUFFMAN.symbols.get(index).copied()
}

pub fn encoded_len(plain: &[u8]) -> usize {
    let mut bits = 0usize;
    for &byte in plain {
        let length = match LENGTHS.get(usize::from(byte)).copied() {
            Some(length) => usize::from(length),
            None => 0,
        };
        bits = bits.saturating_add(length);
    }
    bits.div_ceil(8)
}

/// Transforms coded octets into symbols, stopping until its output is taken.
#[derive(Clone, Copy, Debug)]
pub struct Decode {
    code: u32,
    len: u8,
    bits: u8,
    pending: u8,
    out: Option<Result<u8, Error>>,
    failed: bool,
    ended: bool,
}

impl Decode {
    pub const fn new() -> Self {
        Self {
            code: 0,
            len: 0,
            bits: 0,
            pending: 0,
            out: None,
            failed: false,
            ended: false,
        }
    }
    pub fn end(&mut self) -> Result<(), Error> {
        if self.failed {
            return Err(Error::Code);
        }
        // Callers drain outputs before ending the coded string.
        if self.bits != 0 || self.out.is_some() {
            return Err(Error::Padding);
        }
        if self.len >= 8 {
            return Err(Error::Padding);
        }
        let ones = (1u32 << self.len).wrapping_sub(1);
        if self.code != ones {
            return Err(Error::Padding);
        }
        self.ended = true;
        Ok(())
    }
    pub fn reset(&mut self) {
        *self = Self::new();
    }
}

impl Default for Decode {
    fn default() -> Self {
        Self::new()
    }
}

impl Decode {
    fn drain(&mut self) {
        while self.bits != 0 && self.out.is_none() && !self.failed {
            self.bits = self.bits.saturating_sub(1);
            self.code = self.code.wrapping_shl(1)
                | u32::from(
                    match self.pending.checked_shr(u32::from(self.bits)) {
                        Some(bits) => bits,
                        None => 0,
                    } & 1,
                );
            self.len = self.len.saturating_add(1);
            match symbol(self.code, self.len) {
                Some(256) => {
                    self.out = Some(Err(Error::Code));
                    self.failed = true;
                }
                Some(symbol) => {
                    self.out = Some(Ok(symbol as u8));
                    self.code = 0;
                    self.len = 0;
                }
                None if self.len >= 30 => {
                    self.out = Some(Err(Error::Code));
                    self.failed = true;
                }
                None => {}
            }
        }
    }
}

impl fictionet_codec::parse::Bytewise for Decode {
    fn full(&self) -> bool {
        self.out.is_some() || self.bits != 0 || self.failed || self.ended
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        self.pending = byte;
        self.bits = 8;
        self.drain();
    }
}

impl SM<u8> for Decode {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}

impl Source<Result<u8, Error>> for Decode {
    fn next(&mut self) -> Option<Result<u8, Error>> {
        self.drain();
        let out = self.out.take();
        self.drain();
        out
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Encode<'a> {
    rest: &'a [u8],
    pending: u64,
    bits: u32,
}

impl<'a> Encode<'a> {
    pub const fn new(plain: &'a [u8]) -> Self {
        Self {
            rest: plain,
            pending: 0,
            bits: 0,
        }
    }
}

impl Encode<'_> {
    fn fill(&mut self) {
        let mut exhausted = false;
        while self.bits < 8 && !exhausted {
            match self.rest.split_first() {
                Some((&byte, rest)) => {
                    let index = usize::from(byte);
                    match (
                        HUFFMAN.codes.get(index).copied(),
                        LENGTHS.get(index).copied(),
                    ) {
                        (Some(code), Some(length)) => {
                            self.pending = self.pending << length | u64::from(code);
                            self.bits = self.bits.saturating_add(u32::from(length));
                            self.rest = rest;
                        }
                        _ => exhausted = true,
                    }
                }
                None => exhausted = true,
            }
        }
    }
}
impl Emit for Encode<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        let mut exhausted = false;
        while written < out.len() && !exhausted {
            self.fill();
            if self.bits == 0 {
                exhausted = true;
            } else if let Some(slot) = out.get_mut(written) {
                if self.bits >= 8 {
                    self.bits = self.bits.saturating_sub(8);
                    *slot = (self.pending >> self.bits) as u8;
                } else {
                    *slot = (self.pending << 8u32.saturating_sub(self.bits)) as u8
                        | (255u8 >> self.bits);
                    self.bits = 0;
                }
                self.pending &= (1u64 << self.bits).wrapping_sub(1);
                written = written.saturating_add(1);
            }
        }
        (written, self.rest.is_empty() && self.bits == 0)
    }
}

#[derive(Clone, Copy)]
pub enum Body<'a> {
    Plain(PutBytes<'a>),
    Huffman(Encode<'a>),
}

impl fmt::Debug for Body<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fn debug_body(body: Body<'_>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match body {
                Body::Plain(part) => {
                    f.write_str("Plain(")?;
                    fmt::Debug::fmt(&part, f)?;
                    f.write_str(")")
                }
                Body::Huffman(part) => {
                    f.write_str("Huffman(")?;
                    fmt::Debug::fmt(&part, f)?;
                    f.write_str(")")
                }
            }
        }

        debug_body(*self, f)
    }
}

impl Emit for Body<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Self::Plain(p) => p.emit(out),
            Self::Huffman(p) => p.emit(out),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_core::Piece;
    use std::vec::Vec;

    #[test]
    fn every_symbol_round_trips_in_every_room() -> Result<(), Error> {
        let plain: Vec<_> = (0..=255).collect();
        for room in 1..=16 {
            let mut encoder = Encode::new(&plain);
            let mut decoder = Decode::new();
            let mut output = Vec::new();
            let mut wire = Vec::new();
            loop {
                let mut buffer = [0; 16];
                let Some(buffer) = buffer.get_mut(..room) else {
                    return Err(Error::Code);
                };
                let (n, done) = encoder.emit(buffer);
                let Some(bytes) = buffer.get(..n) else {
                    return Err(Error::Code);
                };
                wire.extend_from_slice(bytes);
                let mut input = Piece::new(bytes);
                loop {
                    let progress = decoder.step(Time(0), &mut input).is_some();
                    let mut emitted = false;
                    while let Some(symbol) = decoder.next() {
                        emitted = true;
                        output.push(symbol?);
                    }
                    if !progress && !emitted {
                        break;
                    }
                }
                assert!(input.as_ref().is_empty());
                if done {
                    break;
                }
            }
            decoder.end()?;
            assert!(output == plain);
            assert!(wire.len() == encoded_len(&plain));
            let mut independent = Vec::new();
            let result = httlib_huffman::decode(
                &wire,
                &mut independent,
                httlib_huffman::DecoderSpeed::FourBits,
            );
            assert!(result.is_ok());
            assert!(independent == plain);
        }
        Ok(())
    }

    #[test]
    fn eos_and_excessive_padding_are_refused() {
        let mut decoder = Decode::new();
        decoder.step(Time(0), &mut Piece::new([255; 4]));
        assert!(matches!(decoder.next(), Some(Err(Error::Code))));
        let mut decoder = Decode::new();
        decoder.step(Time(0), &mut Piece::new([255]));
        assert!(decoder.end().is_err());
    }
}
