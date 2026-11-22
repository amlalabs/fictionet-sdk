//! Reading the QPACK Offline Interop format and the QIF files of the
//! qpackers/qifs corpus, and driving the decoder through a file.
//!
//! Interop format: a sequence of blocks, each a 64-bit big-endian stream
//! ID, a 32-bit big-endian length, and that many octets. Stream 0 carries
//! encoder stream octets; any other stream one encoded field section.
//! QIF: one header list per paragraph, one `name<TAB>value` line per
//! field, `#` lines comments.

#![allow(dead_code)]

pub mod encoder;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use fictionet_proto_qpack::decoder::{Excess, Fail, Limits, Outcome};

/// A field line: name and value octets.
pub type Field = (Vec<u8>, Vec<u8>);

/// The part of the corpus kept in this tree: the netbsd QIF, every
/// encoder's files for it, and the malformed inputs (qpackers/qifs at
/// da52cd936b3e, MIT, see `tests/data/qifs/LICENSE.md`).
pub fn vendored() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/data/qifs")
}

/// The whole corpus: the checkout `FICTIONET_QIFS` names.
pub fn corpus() -> PathBuf {
    let Some(dir) = std::env::var_os("FICTIONET_QIFS") else {
        panic!("set FICTIONET_QIFS to a checkout of https://github.com/qpackers/qifs");
    };
    PathBuf::from(dir)
}

/// The header lists of a QIF file, in order.
pub fn qif(path: &Path) -> Vec<Vec<Field>> {
    let text = std::fs::read(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    let mut lists = Vec::new();
    let mut list = Vec::new();
    for line in text.split(|&octet| octet == b'\n') {
        if line.first() == Some(&b'#') {
            continue;
        }
        if line.is_empty() {
            if !list.is_empty() {
                lists.push(std::mem::take(&mut list));
            }
            continue;
        }
        let tab = line
            .iter()
            .position(|&octet| octet == b'\t')
            .unwrap_or_else(|| panic!("{}: a line with no tab", path.display()));
        list.push((line[..tab].to_vec(), line[tab + 1..].to_vec()));
    }
    if !list.is_empty() {
        lists.push(list);
    }
    lists
}

/// The blocks of an interop file, in file order.
pub fn blocks(path: &Path) -> Vec<(u64, Vec<u8>)> {
    let bytes = std::fs::read(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    let mut found = Vec::new();
    let mut at = 0;
    while at < bytes.len() {
        assert!(
            at + 12 <= bytes.len(),
            "{}: a cut block header",
            path.display()
        );
        let stream = u64::from_be_bytes(bytes[at..at + 8].try_into().unwrap());
        let length = u32::from_be_bytes(bytes[at + 8..at + 12].try_into().unwrap()) as usize;
        at += 12;
        assert!(
            at + length <= bytes.len(),
            "{}: a cut block",
            path.display()
        );
        found.push((stream, bytes[at..at + length].to_vec()));
        at += length;
    }
    found
}

/// Writes blocks in the interop format.
pub fn write_blocks(blocks: &[(u64, Vec<u8>)]) -> Vec<u8> {
    let mut out = Vec::new();
    for (stream, data) in blocks {
        out.extend_from_slice(&stream.to_be_bytes());
        out.extend_from_slice(&u32::try_from(data.len()).unwrap().to_be_bytes());
        out.extend_from_slice(data);
    }
    out
}

/// What a file decodes to: each stream's field lines, or why it failed.
#[derive(Debug)]
pub enum Run {
    Decoded(BTreeMap<u64, Vec<Field>>),
    Failed(String),
}

/// The order blocks reach the decoder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    /// File order. Some encoders write a section before the encoder
    /// octets it references, so the section is held until they arrive.
    File,
    /// Each section that follows encoder octets arrives before them, so a
    /// section that references them is held, then resumed (section 2.1.2).
    /// This adds at most one blocked stream to file order.
    Swapped,
}

/// An integer with an `n`-bit prefix whose high bits are `flags`
/// (RFC 9204 section 4.1.1, RFC 7541 section 5.1).
pub fn integer(flags: u8, n: u32, value: u64, out: &mut Vec<u8>) {
    let max = (1u64 << n) - 1;
    if value < max {
        out.push(flags | value as u8);
        return;
    }
    out.push(flags | max as u8);
    let mut rest = value - max;
    while rest >= 128 {
        out.push((rest % 128) as u8 | 128);
        rest /= 128;
    }
    out.push(rest as u8);
}

/// Set Dynamic Table Capacity (section 4.3.1).
pub fn set_capacity(capacity: u64) -> Vec<u8> {
    let mut out = Vec::new();
    integer(0x20, 5, capacity, &mut out);
    out
}

/// The decoder of one interop file, and the sections it holds.
pub struct Interop {
    pub decoder: super::memory::VecDecoder,
    lines: super::memory::VecLines,
    pending: Vec<u8>,
    held: Vec<(u64, Vec<u8>)>,
    decoded: BTreeMap<u64, Vec<Field>>,
    /// How many sections were held and then resumed.
    pub resumed: usize,
}

pub const LIMITS: Limits = Limits {
    octets_max: 9,
    string_max: 1 << 20,
};

impl Interop {
    /// A decoder that advertised `capacity` and `blocked`, with the dynamic
    /// table at the RFC's initial capacity of zero (section 3.2.3).
    pub fn new(capacity: usize, blocked: usize, excess: Excess) -> Self {
        Self {
            decoder: super::memory::decoder(capacity, blocked, 128, LIMITS, excess)
                .expect("decoder"),
            lines: super::memory::lines(1 << 20),
            pending: Vec::new(),
            held: Vec::new(),
            decoded: BTreeMap::new(),
            resumed: 0,
        }
    }

    /// As `new`, with the table already at `capacity`. The corpus was
    /// encoded under draft-ietf-quic-qpack-05, whose table started at the
    /// maximum capacity; RFC 9204 section 3.2.3 starts it at zero, so the
    /// encoders send no Set Dynamic Table Capacity. This applies that
    /// instruction before the file's octets, as an RFC encoder sends it.
    pub fn draft(capacity: usize, blocked: usize, excess: Excess) -> Self {
        let mut interop = Self::new(capacity, blocked, excess);
        if capacity > 0 {
            let instruction = set_capacity(capacity as u64);
            assert_eq!(
                interop.decoder.encoder_stream(&instruction),
                Ok(instruction.len())
            );
        }
        interop
    }

    fn take(&mut self, stream: u64) -> Result<(), String> {
        let mut list = Vec::with_capacity(self.lines.len());
        for index in 0..self.lines.len() {
            let row = self.lines.row(index).expect("row");
            let octets = self.lines.octets(index);
            list.push((octets[..row.name].to_vec(), octets[row.name..].to_vec()));
        }
        if self.decoded.insert(stream, list).is_some() {
            return Err(format!("stream {stream} has two sections"));
        }
        Ok(())
    }

    fn section(&mut self, stream: u64, data: &[u8]) -> Result<(), String> {
        match self.decoder.decode_section(stream, data, &mut self.lines) {
            Outcome::Decoded { .. } => self.take(stream),
            Outcome::Blocked { at, .. } => {
                self.held.push((stream, data[at..].to_vec()));
                Ok(())
            }
            other => Err(format!(
                "stream {stream}: {other:?} at insert count {}, section {:02x?}",
                self.decoder.insert_count(),
                &data[..data.len().min(8)]
            )),
        }
    }

    fn encoder(&mut self, data: &[u8]) -> Result<(), String> {
        self.pending.extend_from_slice(data);
        let mut at = 0;
        while at < self.pending.len() {
            let pending = &self.pending;
            match self.decoder.read(pending, at) {
                Ok((parsed, next)) => {
                    let instruction = parsed.instruction();
                    if self.decoder.apply(parsed).is_err() {
                        return Err(format!(
                            "encoder stream error: {instruction:?} at insert {} with capacity {} and size {}",
                            self.decoder.insert_count(),
                            self.decoder.capacity(),
                            self.decoder.table().size()
                        ));
                    }
                    at = next;
                }
                Err(Fail::Truncated) => break,
                Err(fail) => {
                    return Err(format!(
                        "encoder stream error: {fail:?} at octet {at} of {:02x?}",
                        &pending[at..pending.len().min(at + 12)]
                    ));
                }
            }
        }
        self.pending.drain(..at);
        // Resume, oldest first, every held section the inserts unblocked.
        let mut index = 0;
        while index < self.held.len() {
            let (stream, body) = self.held[index].clone();
            match self.decoder.resume(stream, &body, &mut self.lines) {
                None => index += 1,
                Some(Outcome::Decoded { .. }) => {
                    self.held.remove(index);
                    self.resumed += 1;
                    self.take(stream)?;
                }
                Some(other) => return Err(format!("stream {stream} resumed: {other:?}")),
            }
        }
        Ok(())
    }

    fn feed(&mut self, stream: u64, data: &[u8]) -> Result<(), String> {
        if stream == 0 {
            self.encoder(data)
        } else {
            self.section(stream, data)
        }
    }

    fn finish(&mut self) -> Run {
        if !self.pending.is_empty() {
            return Run::Failed(format!("{} encoder octets left", self.pending.len()));
        }
        if !self.held.is_empty() {
            let streams: Vec<u64> = self.held.iter().map(|held| held.0).collect();
            return Run::Failed(format!("streams {streams:?} still blocked"));
        }
        Run::Decoded(std::mem::take(&mut self.decoded))
    }

    /// Decodes the blocks in file order.
    pub fn run(&mut self, blocks: &[(u64, Vec<u8>)]) -> Run {
        self.run_in(blocks, Order::File)
    }

    /// Decodes the blocks in `order`.
    pub fn run_in(&mut self, blocks: &[(u64, Vec<u8>)], order: Order) -> Run {
        let mut index = 0;
        while index < blocks.len() {
            let (stream, data) = &blocks[index];
            let swap = order == Order::Swapped
                && *stream == 0
                && blocks.get(index + 1).is_some_and(|next| next.0 != 0);
            let step = if swap {
                let (next, section) = &blocks[index + 1];
                index += 2;
                self.section(*next, section)
                    .and_then(|()| self.encoder(data))
            } else {
                index += 1;
                self.feed(*stream, data)
            };
            if let Err(why) = step {
                return Run::Failed(why);
            }
        }
        self.finish()
    }
}
