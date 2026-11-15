//! Messages: the TCP header, End of Option List, No Operation, Maximum
//! Segment Size, Window Scale, Timestamps and unknown options, after
//! RFC 9293 and RFC 7323.
//!
//! A header ends at its Data Offset, leaving payload unconsumed. Its
//! options remain a codec span into the original bytes. Feed that span
//! to `Options` to inspect options in their original order, including
//! repetitions and unknown kinds. Unknown data spans count from the
//! first byte fed to that option list. For a standalone `OptionParser`,
//! they count from the option's Kind byte.
//!
//! Emitters derive lengths and Data Offset, and send reserved bits as
//! zero. Readers ignore reserved bits. Window Scale retains the received
//! shift for inspection, even above fourteen; only shifts up to fourteen
//! may be sent. Applying the shift, SYN negotiation, timestamps, and
//! checksums over the IP pseudo-header and payload belong to the engine.
//! The checksum field is carried unchanged, so an engine can sum emitted
//! bytes with the codec's incremental Internet checksum.

use fictionet_codec::emit::{PutArray, PutBytes};
use fictionet_codec::parse::{Seq, Span, rest};
use fictionet_codec::view::{Name, Place, Show, Value, View};
use fictionet_codec::{Emit, Fed, Parse};

/// The fixed header length.
pub const HEADER_LEN: usize = 20;
/// The most option bytes in a header.
pub const MAX_OPTIONS: usize = 40;

/// TCP control bits in the order specified by the header.
pub mod flags {
    #![allow(missing_docs)]
    pub const FIN: u8 = 0x01;
    pub const SYN: u8 = 0x02;
    pub const RST: u8 = 0x04;
    pub const PSH: u8 = 0x08;
    pub const ACK: u8 = 0x10;
    pub const URG: u8 = 0x20;
    pub const ECE: u8 = 0x40;
    pub const CWR: u8 = 0x80;
}

/// Why a header or an option has no encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Input ended inside a header or option.
    Cut,
    /// An offset or length is outside the header, misaligned or wrong
    /// for the option kind.
    Length,
    /// Data after End of Option List is not zero padding.
    Padding,
    /// A value has no permitted encoding.
    Value,
    /// A span is outside the supplied bytes.
    Span,
}

/// Header fields, with options at their original positions. `options`
/// covers the header's bytes after the first twenty, including padding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub source: u16,
    pub destination: u16,
    pub sequence: u32,
    pub acknowledgment: u32,
    pub flags: u8,
    pub window: u16,
    pub checksum: u16,
    pub urgent_pointer: u16,
    pub options: Span,
}

impl Header {
    /// A parser at the start of a header.
    pub const fn parser() -> HeaderParser {
        HeaderParser {
            value: Header {
                source: 0,
                destination: 0,
                sequence: 0,
                acknowledgment: 0,
                flags: 0,
                window: 0,
                checksum: 0,
                urgent_pointer: 0,
                options: Span {
                    start: HEADER_LEN,
                    end: HEADER_LEN,
                },
            },
            at: 0,
            length: HEADER_LEN,
            options: Options::new(),
            done: false,
        }
    }

    /// Writes this header and its options. Payload is not part of this
    /// emitter; the checksum is supplied by the caller.
    pub fn emitter<'a>(&self, bytes: &'a [u8]) -> Result<Seq<PutArray<20>, PutBytes<'a>>, Error> {
        let options = self.options.of(bytes).ok_or(Error::Span)?;
        if options.len() > MAX_OPTIONS || !options.len().is_multiple_of(4) {
            return Err(Error::Length);
        }
        let mut parser = Options::new();
        let mut left = options;
        while !left.is_empty() {
            let (used, fed) = parser.feed(left)?;
            if let Fed::More(OptionEvent::Option(option)) = fed {
                match option {
                    TcpOption::MaximumSegmentSize(_) | TcpOption::WindowScale(_)
                        if self.flags & flags::SYN == 0 =>
                    {
                        return Err(Error::Value);
                    }
                    TcpOption::WindowScale(shift) if shift > 14 => return Err(Error::Value),
                    TcpOption::Timestamp { echo, .. }
                        if self.flags & flags::ACK == 0 && echo != 0 =>
                    {
                        return Err(Error::Value);
                    }
                    _ => {}
                }
            }
            left = rest(left, used);
        }
        parser.end()?;
        let length = HEADER_LEN.checked_add(options.len()).ok_or(Error::Length)?;
        let offset = u8::try_from(length / 4).map_err(|_| Error::Length)?;
        let [s0, s1] = self.source.to_be_bytes();
        let [d0, d1] = self.destination.to_be_bytes();
        let [q0, q1, q2, q3] = self.sequence.to_be_bytes();
        let [a0, a1, a2, a3] = self.acknowledgment.to_be_bytes();
        let [w0, w1] = self.window.to_be_bytes();
        let [c0, c1] = self.checksum.to_be_bytes();
        let [u0, u1] = self.urgent_pointer.to_be_bytes();
        Ok(Seq::new(
            PutArray::new([
                s0,
                s1,
                d0,
                d1,
                q0,
                q1,
                q2,
                q3,
                a0,
                a1,
                a2,
                a3,
                offset << 4,
                self.flags,
                w0,
                w1,
                c0,
                c1,
                u0,
                u1,
            ]),
            PutBytes::new(options),
        ))
    }
}

/// Reads a header and validates the option list it describes.
#[derive(Clone, Copy, Debug)]
pub struct HeaderParser {
    value: Header,
    at: usize,
    length: usize,
    options: Options,
    done: bool,
}

impl HeaderParser {
    fn fixed(&mut self, byte: u8) -> Result<(), Error> {
        match self.at {
            0..=1 => self.value.source = (self.value.source << 8) | u16::from(byte),
            2..=3 => self.value.destination = (self.value.destination << 8) | u16::from(byte),
            4..=7 => self.value.sequence = (self.value.sequence << 8) | u32::from(byte),
            8..=11 => {
                self.value.acknowledgment = (self.value.acknowledgment << 8) | u32::from(byte)
            }
            12 => {
                let words = byte >> 4;
                if words < 5 {
                    return Err(Error::Length);
                }
                self.length = usize::from(words).checked_mul(4).ok_or(Error::Length)?;
                self.value.options.end = self.length;
            }
            13 => self.value.flags = byte,
            14..=15 => self.value.window = (self.value.window << 8) | u16::from(byte),
            16..=17 => self.value.checksum = (self.value.checksum << 8) | u16::from(byte),
            18..=19 => {
                self.value.urgent_pointer = (self.value.urgent_pointer << 8) | u16::from(byte)
            }
            _ => return Err(Error::Length),
        }
        Ok(())
    }
}

impl Parse for HeaderParser {
    type Out<'a> = Header;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Header>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        while self.at < HEADER_LEN {
            let Some(&byte) = input.get(used) else {
                return Ok((used, Fed::Nothing));
            };
            self.fixed(byte)?;
            self.at = self.at.checked_add(1).ok_or(Error::Length)?;
            used = used.checked_add(1).ok_or(Error::Length)?;
        }
        while self.at < self.length {
            let more = rest(input, used);
            if more.is_empty() {
                return Ok((used, Fed::Nothing));
            }
            let count = more.len().min(self.length.saturating_sub(self.at));
            let (taken, _) = self.options.feed(more.get(..count).ok_or(Error::Length)?)?;
            used = used.checked_add(taken).ok_or(Error::Length)?;
            self.at = self.at.checked_add(taken).ok_or(Error::Length)?;
        }
        self.options.end()?;
        self.done = true;
        Ok((used, Fed::Last(self.value)))
    }

    fn end(&mut self) -> Result<Option<Header>, Error> {
        if self.done || self.at == 0 {
            Ok(None)
        } else {
            Err(Error::Cut)
        }
    }

    fn reset(&mut self) {
        *self = Header::parser();
    }
}

/// An option. Unknown data is a codec span; duplicates are kept by the
/// list parser, rather than being collapsed into one field per kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TcpOption {
    End,
    Nop,
    MaximumSegmentSize(u16),
    WindowScale(u8),
    Timestamp { value: u32, echo: u32 },
    Other { kind: u8, data: Span },
}

impl TcpOption {
    /// A parser for one standalone option, including its kind and length.
    pub const fn parser() -> OptionParser {
        OptionParser {
            at: 0,
            length: 0,
            value: Self::End,
            done: false,
        }
    }

    /// Writes one option. Unknown data is borrowed from `bytes`.
    pub fn emitter<'a>(&self, bytes: &'a [u8]) -> Result<OptionEncoder<'a>, Error> {
        Ok(match *self {
            Self::End => OptionEncoder::Single(PutArray::new([0])),
            Self::Nop => OptionEncoder::Single(PutArray::new([1])),
            Self::MaximumSegmentSize(value) => {
                let [a, b] = value.to_be_bytes();
                OptionEncoder::MaximumSegmentSize(PutArray::new([2, 4, a, b]))
            }
            Self::WindowScale(shift) => {
                if shift > 14 {
                    return Err(Error::Value);
                }
                OptionEncoder::WindowScale(PutArray::new([3, 3, shift]))
            }
            Self::Timestamp { value, echo } => {
                let [a, b, c, d] = value.to_be_bytes();
                let [e, f, g, h] = echo.to_be_bytes();
                OptionEncoder::Timestamp(PutArray::new([8, 10, a, b, c, d, e, f, g, h]))
            }
            Self::Other { kind, data } => {
                if matches!(kind, 0..=3 | 8) {
                    return Err(Error::Value);
                }
                let data = data.of(bytes).ok_or(Error::Span)?;
                let length = data.len().checked_add(2).ok_or(Error::Length)?;
                if length > MAX_OPTIONS {
                    return Err(Error::Length);
                }
                let length = u8::try_from(length).map_err(|_| Error::Length)?;
                OptionEncoder::Other(Seq::new(PutArray::new([kind, length]), PutBytes::new(data)))
            }
        })
    }
}

/// The emitter's alternatives have only fixed fields and borrowed data.
pub enum OptionEncoder<'a> {
    Single(PutArray<1>),
    MaximumSegmentSize(PutArray<4>),
    WindowScale(PutArray<3>),
    Timestamp(PutArray<10>),
    Other(Seq<PutArray<2>, PutBytes<'a>>),
}

impl Emit for OptionEncoder<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Self::Single(e) => e.emit(out),
            Self::MaximumSegmentSize(e) => e.emit(out),
            Self::WindowScale(e) => e.emit(out),
            Self::Timestamp(e) => e.emit(out),
            Self::Other(e) => e.emit(out),
        }
    }
}

/// Reads a single option, retaining unknown data by position.
#[derive(Clone, Copy, Debug)]
pub struct OptionParser {
    at: u8,
    length: u8,
    value: TcpOption,
    done: bool,
}

impl Parse for OptionParser {
    type Out<'a> = TcpOption;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<TcpOption>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        for (used, byte) in input.iter().copied().enumerate() {
            match self.at {
                0 => {
                    self.value = match byte {
                        0 => TcpOption::End,
                        1 => TcpOption::Nop,
                        2 => TcpOption::MaximumSegmentSize(0),
                        3 => TcpOption::WindowScale(0),
                        8 => TcpOption::Timestamp { value: 0, echo: 0 },
                        kind => TcpOption::Other {
                            kind,
                            data: Span { start: 2, end: 2 },
                        },
                    };
                    if byte <= 1 {
                        self.length = 1;
                    }
                }
                1 => {
                    if !(2..=40).contains(&byte) {
                        return Err(Error::Length);
                    }
                    let valid = match &mut self.value {
                        TcpOption::MaximumSegmentSize(_) => byte == 4,
                        TcpOption::WindowScale(_) => byte == 3,
                        TcpOption::Timestamp { .. } => byte == 10,
                        TcpOption::Other { data, .. } => {
                            data.end = usize::from(byte);
                            true
                        }
                        _ => false,
                    };
                    if !valid {
                        return Err(Error::Length);
                    }
                    self.length = byte;
                }
                _ => match &mut self.value {
                    TcpOption::MaximumSegmentSize(v) => *v = (*v << 8) | u16::from(byte),
                    TcpOption::WindowScale(v) => *v = byte,
                    TcpOption::Timestamp { value, echo } => {
                        let field = if self.at < 6 { value } else { echo };
                        *field = (*field << 8) | u32::from(byte);
                    }
                    TcpOption::Other { .. } => {}
                    _ => return Err(Error::Length),
                },
            }
            self.at = self.at.checked_add(1).ok_or(Error::Length)?;
            if self.at == self.length {
                self.done = true;
                return Ok((used.saturating_add(1), Fed::Last(self.value)));
            }
        }
        Ok((input.len(), Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<TcpOption>, Error> {
        if self.done || self.at == 0 {
            Ok(None)
        } else {
            Err(Error::Cut)
        }
    }

    fn reset(&mut self) {
        *self = TcpOption::parser();
    }
}

/// What an ordered option list gives its inspector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptionEvent {
    Option(TcpOption),
    End,
}

/// Reads options to the end of the supplied header's option area.
/// `end` validates the last option and returns the final event. After an
/// End of Option List, all remaining bytes must be zero padding.
#[derive(Clone, Copy, Debug)]
pub struct Options {
    option: OptionParser,
    at: usize,
    start: usize,
    padding: bool,
    done: bool,
}

impl Options {
    pub const fn new() -> Self {
        Self {
            option: TcpOption::parser(),
            at: 0,
            start: 0,
            padding: false,
            done: false,
        }
    }
}

impl Default for Options {
    fn default() -> Self {
        Self::new()
    }
}

impl Parse for Options {
    type Out<'a> = OptionEvent;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<OptionEvent>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        if self.padding {
            if input.iter().any(|&byte| byte != 0) {
                return Err(Error::Padding);
            }
            self.at = self.at.checked_add(input.len()).ok_or(Error::Length)?;
            if self.at > MAX_OPTIONS {
                return Err(Error::Length);
            }
            return Ok((input.len(), Fed::Nothing));
        }
        let (used, fed) = self.option.feed(input)?;
        self.at = self.at.checked_add(used).ok_or(Error::Length)?;
        if self.at > MAX_OPTIONS {
            return Err(Error::Length);
        }
        let Fed::Last(mut option) = fed else {
            return Ok((used, Fed::Nothing));
        };
        if let TcpOption::Other { data, .. } = &mut option {
            *data = data.shifted(self.start).ok_or(Error::Length)?;
        }
        self.start = self.at;
        self.padding = matches!(option, TcpOption::End);
        self.option.reset();
        Ok((used, Fed::More(OptionEvent::Option(option))))
    }

    fn end(&mut self) -> Result<Option<OptionEvent>, Error> {
        if self.done {
            return Ok(None);
        }
        self.option.end()?;
        self.done = true;
        Ok(Some(OptionEvent::End))
    }

    fn reset(&mut self) {
        *self = Self::new();
    }
}

impl Show for HeaderParser {
    fn show<V: View>(&self, found: &Header, place: Place<'_>, view: &mut V) {
        let start = place.at.start;
        view.open(Name::Is("header"), place.at);
        for (name, from, to, value) in [
            ("source", 0, 2, u128::from(found.source)),
            ("destination", 2, 4, u128::from(found.destination)),
            ("sequence", 4, 8, u128::from(found.sequence)),
            ("acknowledgment", 8, 12, u128::from(found.acknowledgment)),
        ] {
            view.field(
                Name::Is(name),
                Span {
                    start: start.saturating_add(from),
                    end: start.saturating_add(to),
                },
                Value::Number(value),
            );
        }
        let offset = Span {
            start: start.saturating_add(12),
            end: start.saturating_add(13),
        };
        view.field(
            Name::Is("data_offset"),
            offset,
            Value::Bits {
                value: (HEADER_LEN.saturating_add(found.options.len()) / 4) as u64,
                below: 4,
                width: 4,
            },
        );
        let reserved = match offset.of(place.input).and_then(|bytes| bytes.first()) {
            Some(byte) => Value::Bits {
                value: u64::from(byte & 15),
                below: 0,
                width: 4,
            },
            None => Value::Missing,
        };
        view.field(Name::Is("reserved"), offset, reserved);
        for (name, from, to, value) in [
            ("flags", 13, 14, u128::from(found.flags)),
            ("window", 14, 16, u128::from(found.window)),
            ("checksum", 16, 18, u128::from(found.checksum)),
            ("urgent_pointer", 18, 20, u128::from(found.urgent_pointer)),
        ] {
            view.field(
                Name::Is(name),
                Span {
                    start: start.saturating_add(from),
                    end: start.saturating_add(to),
                },
                Value::Number(value),
            );
        }
        let options = Span {
            start: start.saturating_add(HEADER_LEN),
            end: place.at.end,
        };
        view.field(Name::Is("options"), options, place.bytes(options));
        view.close();
    }
}

impl TcpOption {
    fn show<V: View>(&self, place: Place<'_>, view: &mut V) {
        let start = place.at.start;
        let span = |from: usize, to: usize| Span {
            start: start.saturating_add(from),
            end: start.saturating_add(to),
        };
        let kind = match self {
            Self::End => 0,
            Self::Nop => 1,
            Self::MaximumSegmentSize(_) => 2,
            Self::WindowScale(_) => 3,
            Self::Timestamp { .. } => 8,
            Self::Other { kind, .. } => *kind,
        };
        view.open(Name::Is("option"), place.at);
        view.field(
            Name::Is("kind"),
            span(0, 1),
            Value::Number(u128::from(kind)),
        );
        if !matches!(self, Self::End | Self::Nop) {
            view.field(
                Name::Is("length"),
                span(1, 2),
                Value::Number(place.at.len() as u128),
            );
        }
        match self {
            Self::MaximumSegmentSize(value) => view.field(
                Name::Is("maximum_segment_size"),
                span(2, 4),
                Value::Number(u128::from(*value)),
            ),
            Self::WindowScale(value) => view.field(
                Name::Is("window_scale"),
                span(2, 3),
                Value::Number(u128::from(*value)),
            ),
            Self::Timestamp { value, echo } => {
                view.field(
                    Name::Is("timestamp"),
                    span(2, 6),
                    Value::Number(u128::from(*value)),
                );
                view.field(
                    Name::Is("echo"),
                    span(6, 10),
                    Value::Number(u128::from(*echo)),
                );
            }
            Self::Other { .. } => {
                let data = Span {
                    start: start.saturating_add(2),
                    end: place.at.end,
                };
                view.field(Name::Is("data"), data, place.bytes(data));
            }
            Self::End | Self::Nop => {}
        }
        view.close();
    }
}

impl Show for OptionParser {
    fn show<V: View>(&self, found: &TcpOption, place: Place<'_>, view: &mut V) {
        found.show(place, view);
    }
}

impl Show for Options {
    fn show<V: View>(&self, found: &OptionEvent, place: Place<'_>, view: &mut V) {
        match found {
            OptionEvent::Option(option) => option.show(place, view),
            OptionEvent::End => view.field(Name::Is("padding"), place.at, place.bytes(place.at)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Token, emit_in, same_however_cut};
    use fictionet_codec::checksum::Internet;
    use std::string::String;
    use std::vec::Vec;

    #[test]
    fn packet_views_name_each_header_and_option_field_on_its_wire_bytes() -> Result<(), Error> {
        use crate::drive::{Kept, Tree};
        use etherparse::{TcpHeader, TcpHeaderSlice, TcpOptionElement};
        use fictionet_codec::view::{Print, read};

        for variant in 0..3 {
            let mut packet = TcpHeader::new(49152, 443, 0x1234abcd, 32768);
            packet.acknowledgment_number = 0x87654321;
            packet.syn = true;
            packet.ack = true;
            packet.checksum = 0xabcd;
            packet.urgent_pointer = 17;
            if variant == 0 {
                packet
                    .set_options_raw(&[1, 253, 5, 7, 8, 9, 0, 0])
                    .map_err(|_| Error::Length)?;
            } else if variant == 1 {
                packet
                    .set_options(&[
                        TcpOptionElement::MaximumSegmentSize(1440),
                        TcpOptionElement::Noop,
                        TcpOptionElement::WindowScale(7),
                        TcpOptionElement::Timestamp(0x12345678, 0xabcdef01),
                    ])
                    .map_err(|_| Error::Length)?;
            }
            let encoded = packet.to_bytes();
            let theirs = TcpHeaderSlice::from_slice(&encoded).map_err(|_| Error::Length)?;
            for base in [0usize, 7] {
                let mut wire = vec![0; base];
                wire.extend_from_slice(&encoded);
                let mut header = Tree::default();
                assert_eq!(
                    read(&mut Header::parser(), &wire, base, &mut header)?,
                    wire.len()
                );
                header.closed();
                header.covers(Span {
                    start: base,
                    end: wire.len(),
                });
                let fields = [
                    ("source", 0, 2),
                    ("destination", 2, 4),
                    ("sequence", 4, 8),
                    ("acknowledgment", 8, 12),
                    ("data_offset", 12, 13),
                    ("reserved", 12, 13),
                    ("flags", 13, 14),
                    ("window", 14, 16),
                    ("checksum", 16, 18),
                    ("urgent_pointer", 18, 20),
                    ("options", HEADER_LEN, theirs.slice().len()),
                ];
                assert_eq!(header.leaves.len(), fields.len());
                for (leaf, (name, from, to)) in header.leaves.iter().zip(fields) {
                    assert_eq!(leaf.path, [Name::Is("header"), Name::Is(name)]);
                    assert_eq!(
                        leaf.span,
                        Span {
                            start: base + from,
                            end: base + to
                        }
                    );
                    let bytes = leaf.span.of(&wire).ok_or(Error::Span)?;
                    match &leaf.value {
                        Kept::Number(value) => assert_eq!(
                            *value,
                            bytes.iter().fold(0u128, |n, b| n << 8 | u128::from(*b))
                        ),
                        Kept::Bits {
                            value,
                            below,
                            width,
                        } => {
                            let byte = *bytes.first().ok_or(Error::Span)?;
                            assert_eq!(*value, u64::from(byte) >> below & ((1u64 << width) - 1));
                        }
                        value => assert_eq!(*value, Kept::Bytes(bytes.to_vec())),
                    }
                }

                let mut options = Tree::default();
                let first = base + HEADER_LEN;
                assert_eq!(
                    read(&mut Options::new(), &wire, first, &mut options)?,
                    wire.len()
                );
                options.closed();
                options.covers(Span {
                    start: first,
                    end: wire.len(),
                });
                let mut expected = Vec::new();
                let mut at = first;
                while at < wire.len() {
                    let kind = *wire.get(at).ok_or(Error::Span)?;
                    let length = if kind <= 1 {
                        1
                    } else {
                        usize::from(*wire.get(at + 1).ok_or(Error::Span)?)
                    };
                    let first_field = expected.len();
                    expected.push(("kind", at, at + 1));
                    if kind > 1 {
                        expected.push(("length", at + 1, at + 2));
                    }
                    match kind {
                        2 => expected.push(("maximum_segment_size", at + 2, at + 4)),
                        3 => expected.push(("window_scale", at + 2, at + 3)),
                        8 => {
                            expected.push(("timestamp", at + 2, at + 6));
                            expected.push(("echo", at + 6, at + 10));
                        }
                        0 | 1 => {}
                        _ => expected.push(("data", at + 2, at + length)),
                    }
                    let mut single = Tree::default();
                    assert_eq!(
                        read(&mut TcpOption::parser(), &wire, at, &mut single)?,
                        at + length
                    );
                    single.closed();
                    single.covers(Span {
                        start: at,
                        end: at + length,
                    });
                    let fields = expected.get(first_field..).ok_or(Error::Span)?;
                    assert_eq!(single.leaves.len(), fields.len());
                    for (leaf, &(name, start, end)) in single.leaves.iter().zip(fields) {
                        assert_eq!(leaf.path, [Name::Is("option"), Name::Is(name)]);
                        assert_eq!(leaf.span, Span { start, end });
                        let bytes = leaf.span.of(&wire).ok_or(Error::Span)?;
                        match &leaf.value {
                            Kept::Number(value) => assert_eq!(
                                *value,
                                bytes.iter().fold(0u128, |n, b| n << 8 | u128::from(*b))
                            ),
                            value => assert_eq!(*value, Kept::Bytes(bytes.to_vec())),
                        }
                    }
                    at += length;
                    if kind == 0 {
                        break;
                    }
                }
                expected.push(("padding", at, wire.len()));
                assert_eq!(options.leaves.len(), expected.len());
                for (leaf, (name, start, end)) in options.leaves.iter().zip(expected) {
                    let path = if name == "padding" {
                        vec![Name::Is(name)]
                    } else {
                        vec![Name::Is("option"), Name::Is(name)]
                    };
                    assert_eq!(leaf.path, path);
                    assert_eq!(leaf.span, Span { start, end });
                    let bytes = leaf.span.of(&wire).ok_or(Error::Span)?;
                    match &leaf.value {
                        Kept::Number(value) => assert_eq!(
                            *value,
                            bytes.iter().fold(0u128, |n, b| n << 8 | u128::from(*b))
                        ),
                        value => assert_eq!(*value, Kept::Bytes(bytes.to_vec())),
                    }
                }
                let mut print = Print::new(String::new());
                read(&mut Header::parser(), &wire, base, &mut print)?;
                read(&mut Options::new(), &wire, first, &mut print)?;
                println!("{}", print.finish().map_err(|_| Error::Value)?);
            }
        }
        Ok(())
    }

    fn option_samples() -> Vec<(TcpOption, Vec<u8>)> {
        let mut values = vec![(TcpOption::End, vec![]), (TcpOption::Nop, vec![])];
        for n in [0, 1, 0x1234_5678, u32::MAX] {
            values.push((TcpOption::MaximumSegmentSize(n as u16), vec![]));
            values.push((TcpOption::Timestamp { value: n, echo: !n }, vec![]));
        }
        for shift in [0, 1, 7, 14] {
            values.push((TcpOption::WindowScale(shift), vec![]));
        }
        for kind in [4, 5, 30, 253, 254, 255] {
            for count in [0, 1, 7, 38] {
                let mut source = vec![0; 2];
                source.extend((0..count).map(|i| (i * 7) as u8));
                values.push((
                    TcpOption::Other {
                        kind,
                        data: Span {
                            start: 2,
                            end: source.len(),
                        },
                    },
                    source,
                ));
            }
        }
        values
    }

    fn list(values: &[TcpOption]) -> Vec<u8> {
        let mut bytes = Vec::new();
        for value in values {
            bytes.extend(emit_in(value.emitter(&[]).expect("option fields"), 7));
        }
        bytes
    }

    fn header(options: &[u8], n: u32, flags: u8) -> (Header, Vec<u8>) {
        let mut source = vec![0; HEADER_LEN];
        source.extend_from_slice(options);
        (
            Header {
                source: n as u16,
                destination: !n as u16,
                sequence: n,
                acknowledgment: !n,
                flags,
                window: n as u16,
                checksum: !n as u16,
                urgent_pointer: n as u16,
                options: Span {
                    start: HEADER_LEN,
                    end: source.len(),
                },
            },
            source,
        )
    }

    fn header_samples() -> Vec<(Header, Vec<u8>)> {
        let mut values = Vec::new();
        for n in [0, 1, 0x1234_5678, u32::MAX] {
            for flags in 0..=u8::MAX {
                values.push(header(&[], n, flags));
            }
            for options in [
                vec![1; MAX_OPTIONS],
                vec![0; MAX_OPTIONS],
                list(&[TcpOption::Nop, TcpOption::WindowScale(14)]),
                list(&[
                    TcpOption::Nop,
                    TcpOption::Timestamp { value: n, echo: !n },
                    TcpOption::End,
                ]),
                list(&[
                    TcpOption::MaximumSegmentSize(n as u16),
                    TcpOption::MaximumSegmentSize(!n as u16),
                ]),
            ] {
                values.push(header(&options, n, flags::SYN | flags::ACK));
            }
        }
        values
    }

    fn read_header(bytes: &[u8]) -> Result<Header, Error> {
        let mut p = Header::parser();
        match p.feed(bytes)? {
            (used, Fed::Last(value)) if used == bytes.len() => Ok(value),
            _ => {
                p.end()?;
                Err(Error::Length)
            }
        }
    }

    fn events(bytes: &[u8]) -> Result<Vec<TcpOption>, Error> {
        let mut p = Options::new();
        let mut values = Vec::new();
        let mut left = bytes;
        while !left.is_empty() {
            let (used, fed) = p.feed(left)?;
            if let Fed::More(OptionEvent::Option(value)) = fed {
                values.push(value);
            }
            left = &left[used..];
        }
        assert_eq!(p.end()?, Some(OptionEvent::End));
        Ok(values)
    }

    #[test]
    fn tcp_options_round_trip_and_are_independent_of_input_and_output_partitions() {
        for (value, source) in option_samples() {
            let bytes = emit_in(value.emitter(&source).expect("valid option"), 4096);
            for room in [1, 2, 7, 4096] {
                assert_eq!(
                    emit_in(value.emitter(&source).expect("valid option"), room),
                    bytes
                );
            }
            assert_eq!(
                TcpOption::parser().feed(&bytes).expect("whole option").1,
                Fed::Last(value)
            );
            same_however_cut(TcpOption::parser, &bytes, |_, _, value, _, out| {
                out.push(Token::Mark(format!("{value:?}")));
            })
            .expect("all cuts");
            if !matches!(value, TcpOption::End | TcpOption::Nop) {
                assert_eq!(usize::from(bytes[1]), bytes.len());
            }
        }
    }

    #[test]
    fn tcp_headers_round_trip_and_are_independent_of_input_and_output_partitions() {
        for (value, source) in header_samples() {
            let bytes = emit_in(value.emitter(&source).expect("valid header"), 4096);
            assert_eq!(read_header(&bytes), Ok(value));
            assert_eq!(usize::from(bytes[12] >> 4) * 4, bytes.len());
            assert_eq!(value.options.len(), bytes.len() - HEADER_LEN);
            for room in [1, 2, 7, 4096] {
                assert_eq!(
                    emit_in(value.emitter(&source).expect("valid header"), room),
                    bytes
                );
            }
            same_however_cut(Header::parser, &bytes, |_, _, value, _, out| {
                out.push(Token::Mark(format!("{value:?}")));
            })
            .expect("all cuts");
        }
    }

    #[test]
    fn tcp_options_preserve_duplicates_unaligned_fields_and_original_order() {
        let values = [
            TcpOption::Nop,
            TcpOption::Timestamp { value: 7, echo: 8 },
            TcpOption::WindowScale(0),
            TcpOption::MaximumSegmentSize(1400),
            TcpOption::MaximumSegmentSize(1200),
            TcpOption::Nop,
            TcpOption::End,
        ];
        let bytes = list(&values);
        assert_eq!(events(&bytes).expect("ordered list"), values);
        same_however_cut(Options::new, &bytes, |_, _, value, _, out| {
            out.push(Token::Mark(format!("{value:?}")));
        })
        .expect("list partitions");
    }

    #[test]
    fn tcp_unknown_option_spans_borrow_the_original_list_data() {
        for (value, source) in option_samples() {
            let TcpOption::Other { kind, data } = value else {
                continue;
            };
            let bytes = emit_in(value.emitter(&source).expect("unknown option"), 7);
            let mut prefixed = vec![1, 1];
            prefixed.extend_from_slice(&bytes);
            if prefixed.len() > MAX_OPTIONS {
                continue;
            }
            let found = events(&prefixed).expect("options");
            let Some(TcpOption::Other {
                kind: read_kind,
                data: read_data,
            }) = found.last()
            else {
                panic!("unknown option");
            };
            assert_eq!(*read_kind, kind);
            assert_eq!(read_data.of(&prefixed), data.of(&source));
            same_however_cut(Options::new, &prefixed, |_, _, value, _, out| {
                out.push(Token::Mark(format!("{value:?}")));
            })
            .expect("borrowed span partitions");
        }
    }

    #[test]
    fn tcp_header_completion_leaves_payload_unconsumed() {
        for options in [vec![], vec![1; 4], vec![0; 40]] {
            let (value, source) = header(&options, 8, flags::ACK);
            let mut bytes = emit_in(value.emitter(&source).expect("header"), 7);
            let header_len = bytes.len();
            bytes.extend_from_slice(&[1, 2, 3, 4, 5]);
            let mut p = Header::parser();
            assert_eq!(p.feed(&bytes), Ok((header_len, Fed::Last(value))));
            assert!(matches!(
                p.feed(&bytes[header_len..]),
                Ok((0, Fed::Nothing))
            ));
            assert!(p.end().expect("finished header").is_none());
        }
    }

    #[test]
    fn tcp_every_truncated_header_and_option_is_incomplete() {
        for (value, source) in header_samples().into_iter().step_by(31) {
            let bytes = emit_in(value.emitter(&source).expect("header"), 7);
            for cut in 1..bytes.len() {
                let mut p = Header::parser();
                assert!(matches!(p.feed(&bytes[..cut]), Ok((_, Fed::Nothing))));
                assert!(p.end().is_err());
                p.reset();
                assert_eq!(p.feed(&bytes).expect("reset").1, Fed::Last(value));
            }
        }
        for (value, source) in option_samples() {
            let bytes = emit_in(value.emitter(&source).expect("option"), 7);
            for cut in 1..bytes.len() {
                let mut p = TcpOption::parser();
                assert!(matches!(p.feed(&bytes[..cut]), Ok((_, Fed::Nothing))));
                assert!(p.end().is_err());
            }
        }
    }

    #[test]
    fn tcp_data_offset_requires_twenty_bytes_and_four_byte_alignment() {
        let (value, source) = header(&[], 1, flags::ACK);
        let bytes = emit_in(value.emitter(&source).expect("header"), 7);
        for offset in 0..5 {
            let mut bad = bytes.clone();
            bad[12] = offset << 4;
            assert!(read_header(&bad).is_err());
        }
        for count in 0..=44 {
            let (value, source) = header(&vec![1; count], 1, flags::ACK);
            assert_eq!(
                value.emitter(&source).is_ok(),
                count <= MAX_OPTIONS && count % 4 == 0
            );
        }
    }

    #[test]
    fn tcp_reserved_bits_are_zero_when_sent_and_ignored_when_received() {
        let (value, source) = header(&[], u32::MAX, u8::MAX);
        let mut bytes = emit_in(value.emitter(&source).expect("header"), 7);
        assert_eq!(bytes[12] & 15, 0);
        for bits in 0..16 {
            bytes[12] = (bytes[12] & 0xf0) | bits;
            assert_eq!(read_header(&bytes), Ok(value));
        }
    }

    #[test]
    fn tcp_end_of_option_list_requires_zero_padding() {
        for count in 1..=MAX_OPTIONS {
            let mut bytes = vec![0; count];
            assert!(events(&bytes).is_ok());
            for index in 1..count {
                bytes[index] = 1;
                assert!(events(&bytes).is_err());
                bytes[index] = 0;
            }
        }
        assert!(events(&[1; MAX_OPTIONS + 1]).is_err());
        assert!(events(&[0; MAX_OPTIONS + 1]).is_err());
    }

    #[test]
    fn tcp_option_lengths_include_kind_and_length_and_match_the_kind() {
        for kind in [2, 3, 8, 30] {
            for length in 0..=u8::MAX {
                let mut p = TcpOption::parser();
                let allowed = match kind {
                    2 => length == 4,
                    3 => length == 3,
                    8 => length == 10,
                    _ => (2..=40).contains(&length),
                };
                assert_eq!(p.feed(&[kind, length]).is_ok(), allowed);
            }
        }
    }

    #[test]
    fn tcp_incomplete_final_options_and_invalid_spans_are_refused() {
        for bytes in [&[2][..], &[2, 4, 0], &[3, 3], &[8, 10, 0], &[30, 4, 0]] {
            assert!(events(bytes).is_err());
        }
        for span in [
            Span { start: 2, end: 1 },
            Span {
                start: 0,
                end: usize::MAX,
            },
            Span {
                start: usize::MAX,
                end: usize::MAX,
            },
        ] {
            assert!(
                TcpOption::Other {
                    kind: 30,
                    data: span
                }
                .emitter(&[])
                .is_err()
            );
            let (mut value, _) = header(&[], 0, 0);
            value.options = span;
            assert!(value.emitter(&[]).is_err());
        }
        for kind in [0, 1, 2, 3, 8] {
            assert!(
                TcpOption::Other {
                    kind,
                    data: Span::EMPTY
                }
                .emitter(&[])
                .is_err()
            );
        }
        assert!(
            TcpOption::Other {
                kind: 30,
                data: Span { start: 0, end: 39 }
            }
            .emitter(&[0; 39])
            .is_err()
        );
    }

    #[test]
    fn tcp_window_scale_preserves_received_shift_but_sends_at_most_fourteen() {
        for shift in 0..=u8::MAX {
            let value = TcpOption::WindowScale(shift);
            assert_eq!(value.emitter(&[]).is_ok(), shift <= 14);
            assert_eq!(
                TcpOption::parser()
                    .feed(&[3, 3, shift])
                    .expect("received shift")
                    .1,
                Fed::Last(value)
            );
            let (head, source) = header(&[1, 3, 3, shift], 0, flags::SYN);
            assert_eq!(head.emitter(&source).is_ok(), shift <= 14);
        }
    }

    #[test]
    fn tcp_mss_and_window_scale_are_only_sent_on_syn() {
        for option in [
            TcpOption::MaximumSegmentSize(1400),
            TcpOption::WindowScale(7),
        ] {
            let mut options = list(&[option]);
            while !options.len().is_multiple_of(4) {
                options.push(1);
            }
            for flags in [0, flags::ACK, flags::SYN, flags::SYN | flags::ACK] {
                let (head, source) = header(&options, 1, flags);
                assert_eq!(head.emitter(&source).is_ok(), flags & flags::SYN != 0);
            }
        }
    }

    #[test]
    fn tcp_timestamp_echo_is_only_sent_with_ack() {
        for echo in [0, 1, u32::MAX] {
            let options = list(&[
                TcpOption::Timestamp { value: 7, echo },
                TcpOption::Nop,
                TcpOption::Nop,
            ]);
            for flags in [0, flags::SYN, flags::ACK, flags::SYN | flags::ACK] {
                let (head, source) = header(&options, 1, flags);
                assert_eq!(
                    head.emitter(&source).is_ok(),
                    flags & flags::ACK != 0 || echo == 0
                );
            }
        }
    }

    #[test]
    fn tcp_agrees_with_etherparse_on_header_fields_and_ordered_options() {
        use etherparse::TcpOptionElement as Other;
        for (value, source) in header_samples() {
            let bytes = emit_in(value.emitter(&source).expect("header"), 7);
            let theirs =
                etherparse::TcpHeaderSlice::from_slice(&bytes).expect("independent header");
            let fields = theirs.to_header();
            assert_eq!(fields.source_port, value.source);
            assert_eq!(fields.destination_port, value.destination);
            assert_eq!(fields.sequence_number, value.sequence);
            assert_eq!(fields.acknowledgment_number, value.acknowledgment);
            assert_eq!(fields.window_size, value.window);
            assert_eq!(fields.checksum, value.checksum);
            assert_eq!(fields.urgent_pointer, value.urgent_pointer);
            assert_eq!(
                [
                    fields.fin, fields.syn, fields.rst, fields.psh, fields.ack, fields.urg,
                    fields.ece, fields.cwr
                ],
                core::array::from_fn(|bit| value.flags & (1 << bit) != 0)
            );
            assert_eq!(
                theirs.options(),
                value.options.of(&source).expect("original options")
            );
            let ours: Vec<_> = events(theirs.options())
                .expect("ordered options")
                .into_iter()
                .filter_map(|option| match option {
                    TcpOption::Nop => Some(Other::Noop),
                    TcpOption::MaximumSegmentSize(v) => Some(Other::MaximumSegmentSize(v)),
                    TcpOption::WindowScale(v) => Some(Other::WindowScale(v)),
                    TcpOption::Timestamp { value, echo } => Some(Other::Timestamp(value, echo)),
                    TcpOption::End => None,
                    TcpOption::Other { .. } => panic!("known option samples"),
                })
                .collect();
            assert_eq!(
                theirs
                    .options_iterator()
                    .collect::<Result<Vec<_>, _>>()
                    .expect("independent options"),
                ours
            );
        }
    }

    #[test]
    fn tcp_checksum_covers_pseudo_header_header_options_and_odd_payload() {
        let source_ip = [192, 0, 2, 1];
        let destination_ip = [198, 51, 100, 2];
        for payload in [&[][..], &[7][..], &[1, 2, 3, 4, 5][..]] {
            let options = list(&[
                TcpOption::Nop,
                TcpOption::Timestamp { value: 7, echo: 8 },
                TcpOption::End,
            ]);
            let (mut value, source) = header(&options, 19, flags::ACK);
            value.checksum = 0;
            let bytes = emit_in(value.emitter(&source).expect("zero checksum header"), 7);
            let mut pseudo = Vec::new();
            pseudo.extend_from_slice(&source_ip);
            pseudo.extend_from_slice(&destination_ip);
            pseudo.extend_from_slice(&[0, 6]);
            pseudo.extend_from_slice(&((bytes.len() + payload.len()) as u16).to_be_bytes());
            let mut sum = Internet::new();
            sum.feed(&pseudo);
            sum.feed(&bytes);
            sum.feed(payload);
            value.checksum = sum.value();
            let theirs =
                etherparse::TcpHeaderSlice::from_slice(&bytes).expect("independent header");
            assert_eq!(
                value.checksum,
                theirs
                    .calc_checksum_ipv4_raw(source_ip, destination_ip, payload)
                    .expect("checksum range")
            );
            let mut segment = emit_in(value.emitter(&source).expect("checksum header"), 7);
            segment.extend_from_slice(payload);
            let mut covered = pseudo;
            covered.extend(segment);
            for cut in 0..=covered.len() {
                let mut sum = Internet::new();
                sum.feed(&covered[..cut]);
                sum.feed(&covered[cut..]);
                assert_eq!(sum.value(), 0);
            }
            for index in 0..covered.len() {
                covered[index] ^= 1;
                let mut sum = Internet::new();
                sum.feed(&covered);
                assert_ne!(sum.value(), 0);
                covered[index] ^= 1;
            }
        }
    }
}
