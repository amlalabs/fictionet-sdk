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
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Seq, Span};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::Time;

use crate::segment;

/// The fixed header length.
pub const HEADER_LEN: usize = 20;
/// The most option bytes in a header.
pub const MAX_OPTIONS: usize = 40;

/// The `size` bytes starting at `at`, for showing a field.
const fn span_at(at: usize, size: usize) -> Span {
    Span {
        start: at,
        end: at.saturating_add(size),
    }
}

/// The byte at `at`, if there is one, owned.
fn byte_at(input: &[u8], at: usize) -> Option<u8> {
    match input.get(at) {
        Some(byte) => Some(*byte),
        None => None,
    }
}

/// A numeric field of the header view.
fn number<V: View>(view: &mut V, name: &'static str, at: Span, value: u128) {
    view.field(Name::Is(name), at, Value::Number(value));
}

/// TCP control bits in the order specified by the header.
pub mod flags {
    /// Sender has finished sending data.
    pub const FIN: u8 = 0x01;
    /// Synchronizes sequence numbers when opening a connection.
    pub const SYN: u8 = 0x02;
    /// Resets the connection.
    pub const RST: u8 = 0x04;
    /// Requests prompt delivery of the data to the receiver.
    pub const PSH: u8 = 0x08;
    /// The acknowledgment number is valid.
    pub const ACK: u8 = 0x10;
    /// The urgent pointer is valid.
    pub const URG: u8 = 0x20;
    /// Echoes congestion notification or negotiates ECN.
    pub const ECE: u8 = 0x40;
    /// Signals a reduced congestion window or negotiates ECN.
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
    /// Source port.
    pub source: u16,
    /// Destination port.
    pub destination: u16,
    /// First sequence number carried by the segment.
    pub sequence: u32,
    /// Next sequence number the sender expects to receive.
    pub acknowledgment: u32,
    /// Control flags carried in the TCP header.
    pub flags: u8,
    /// Advertised receive window before applying any negotiated scale.
    pub window: u16,
    /// TCP checksum as carried on the wire.
    pub checksum: u16,
    /// Offset from the segment sequence number to the end of urgent data.
    pub urgent_pointer: u16,
    /// Span of the header's options and padding.
    pub options: Span,
}

impl Header {
    /// A parser at the start of a header.
    #[must_use]
    pub const fn parser() -> HeaderParser {
        HeaderParser {
            value: Self {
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
            out: None,
        }
    }

    /// Writes the header and its options with the caller's checksum.
    ///
    /// # Errors
    ///
    /// Returns an error if the option span is outside `bytes`, the option
    /// list is malformed or misaligned, or an option conflicts with the flags.
    pub fn emitter<'a>(&self, bytes: &'a [u8]) -> Result<Seq<PutArray<20>, PutBytes<'a>>, Error> {
        let options = self.options.of(bytes).ok_or(Error::Span)?;
        if options.len() > MAX_OPTIONS || !options.len().is_multiple_of(4) {
            return Err(Error::Length);
        }
        self.check_options(options)?;
        let length = HEADER_LEN.checked_add(options.len()).ok_or(Error::Length)?;
        // Not `TryFrom`, which translates to an axiom.
        if length / 4 > 15 {
            return Err(Error::Length);
        }
        let offset = (length / 4) as u8;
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

impl Header {
    /// The option list as `emitter` sends it: well formed, and with no
    /// option the flags rule out. An empty list has nothing to check.
    fn check_options(&self, options: &[u8]) -> Result<(), Error> {
        if options.is_empty() {
            return Ok(());
        }
        let mut parser = Options::new();
        let mut at = 0;
        while at < options.len() {
            let Some(rest) = options.get(at..) else {
                return Err(Error::Length);
            };
            let taken = parser.run(rest);
            if taken == 0 {
                parser.byte(rest[0]);
                at += 1;
            } else {
                at += taken;
            }
            if let Some(fed) = parser.next() {
                self.check_event(fed)?;
            }
        }
        parser.end()
    }

    /// An event of the option list as `emitter` sends it: no error, and no
    /// option the flags rule out.
    fn check_event(&self, fed: Result<Fed<OptionEvent>, Error>) -> Result<(), Error> {
        let event = fed?;
        let Fed::More(OptionEvent::Option(option)) = event else {
            return Ok(());
        };
        match option {
            TcpOption::MaximumSegmentSize(_) => self.needs_syn(),
            TcpOption::WindowScale(shift) => {
                self.needs_syn()?;
                if shift > 14 {
                    return Err(Error::Value);
                }
                Ok(())
            }
            TcpOption::Timestamp { echo, .. } => {
                if self.flags & flags::ACK != 0 {
                    return Ok(());
                }
                if echo != 0 {
                    return Err(Error::Value);
                }
                Ok(())
            }
            // SACK-Permitted and SACK have a length rule (RFC 2018).
            TcpOption::Other { kind, data } => {
                if segment::wrong_length(kind, data.len().saturating_add(2)) {
                    return Err(Error::Length);
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// MSS and Window Scale are sent only on a SYN.
    const fn needs_syn(&self) -> Result<(), Error> {
        if self.flags & flags::SYN == 0 {
            return Err(Error::Value);
        }
        Ok(())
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
    out: Option<Result<Fed<Header>, Error>>,
}

impl HeaderParser {
    fn fixed(&mut self, byte: u8) -> Result<(), Error> {
        match self.at {
            0 | 1 => self.value.source = (self.value.source << 8) | u16::from(byte),
            2 | 3 => self.value.destination = (self.value.destination << 8) | u16::from(byte),
            4..=7 => self.value.sequence = (self.value.sequence << 8) | u32::from(byte),
            8..=11 => {
                self.value.acknowledgment = (self.value.acknowledgment << 8) | u32::from(byte);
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
            14 | 15 => self.value.window = (self.value.window << 8) | u16::from(byte),
            16 | 17 => self.value.checksum = (self.value.checksum << 8) | u16::from(byte),
            18 | 19 => {
                self.value.urgent_pointer = (self.value.urgent_pointer << 8) | u16::from(byte);
            }
            _ => return Err(Error::Length),
        }
        Ok(())
    }
}

impl HeaderParser {
    #[inline]
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.at < HEADER_LEN {
            self.fixed(byte)?;
        } else {
            self.options.advance_byte(byte)?;
            if let Some(output) = self.options.next() {
                output?;
            }
        }
        self.finish_byte()
    }

    fn finish_byte(&mut self) -> Result<(), Error> {
        self.at = self.at.checked_add(1).ok_or(Error::Length)?;
        if self.at == self.length {
            self.options.end()?;
            self.done = true;
            self.out = Some(Ok(Fed::Last(self.value)));
        }
        Ok(())
    }
}
impl HeaderParser {
    /// The fixed header's first nineteen bytes, taken from the start of
    /// `bytes` at once, leaving the state that taking them one at a time
    /// leaves. Gives 19, or 0 to leave the bytes to `byte`: when the parser
    /// is full or not at its start, its header length is below twenty (it
    /// would end inside the fixed header), `bytes` are fewer than nineteen,
    /// or `byte` would refuse the Data Offset.
    ///
    /// Each field is computed by the expression `fixed` builds it with,
    /// byte after byte (the compiler folds the shifts into one load), so
    /// the two paths agree field for field.
    fn fixed_run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        if self.at != 0 {
            return 0;
        }
        if self.length < HEADER_LEN {
            return 0;
        }
        let Some(head) = bytes.get(..FIXED_RUN) else {
            return 0;
        };
        let words = head[12] >> 4;
        if words < 5 {
            return 0;
        }
        let Some(length) = usize::from(words).checked_mul(4) else {
            return 0;
        };
        self.value.source =
            (((self.value.source << 8) | u16::from(head[0])) << 8) | u16::from(head[1]);
        self.value.destination =
            (((self.value.destination << 8) | u16::from(head[2])) << 8) | u16::from(head[3]);
        let mut sequence = self.value.sequence;
        sequence = (sequence << 8) | u32::from(head[4]);
        sequence = (sequence << 8) | u32::from(head[5]);
        sequence = (sequence << 8) | u32::from(head[6]);
        self.value.sequence = (sequence << 8) | u32::from(head[7]);
        let mut acknowledgment = self.value.acknowledgment;
        acknowledgment = (acknowledgment << 8) | u32::from(head[8]);
        acknowledgment = (acknowledgment << 8) | u32::from(head[9]);
        acknowledgment = (acknowledgment << 8) | u32::from(head[10]);
        self.value.acknowledgment = (acknowledgment << 8) | u32::from(head[11]);
        self.value.options.end = length;
        self.value.flags = head[13];
        self.value.window =
            (((self.value.window << 8) | u16::from(head[14])) << 8) | u16::from(head[15]);
        self.value.checksum =
            (((self.value.checksum << 8) | u16::from(head[16])) << 8) | u16::from(head[17]);
        // As byte 18 leaves it: byte 19 shifts it up a byte.
        self.value.urgent_pointer = (self.value.urgent_pointer << 8) | u16::from(head[18]);
        self.length = length;
        self.at = FIXED_RUN;
        FIXED_RUN
    }
}

/// The bytes `fixed_run` takes: all of the fixed header but its last,
/// which ends the header when there are no options.
const FIXED_RUN: usize = 19;

impl Bytewise for HeaderParser {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    #[inline]
    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.done = true;
            self.out = Some(Err(error));
        }
    }

    /// The fixed header's first nineteen bytes at once when they are all
    /// there (`fixed_run`). The bytes after them go to `byte`.
    fn run(&mut self, bytes: &[u8]) -> usize {
        self.fixed_run(bytes)
    }
}
impl SM<u8> for HeaderParser {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Header>, Error>> for HeaderParser {
    fn next(&mut self) -> Option<Result<Fed<Header>, Error>> {
        self.out.take()
    }
}
impl Parse for HeaderParser {
    type Out = Header;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.at == 0 {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Header::parser();
    }
    fn show<V: View>(&self, found: &Header, place: Place<'_>, view: &mut V) {
        let start = place.at.start;
        view.open(Name::Is("header"), place.at);
        number(view, "source", span_at(start, 2), u128::from(found.source));
        number(
            view,
            "destination",
            span_at(start.saturating_add(2), 2),
            u128::from(found.destination),
        );
        number(
            view,
            "sequence",
            span_at(start.saturating_add(4), 4),
            u128::from(found.sequence),
        );
        number(
            view,
            "acknowledgment",
            span_at(start.saturating_add(8), 4),
            u128::from(found.acknowledgment),
        );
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
        let reserved = match byte_at(place.input, offset.start) {
            Some(byte) => Value::Bits {
                value: u64::from(byte & 15),
                below: 0,
                width: 4,
            },
            None => Value::Missing,
        };
        view.field(Name::Is("reserved"), offset, reserved);
        view.field(
            Name::Is("flags"),
            span_at(start.saturating_add(13), 1),
            Value::Number(u128::from(found.flags)),
        );
        view.field(
            Name::Is("window"),
            span_at(start.saturating_add(14), 2),
            Value::Number(u128::from(found.window)),
        );
        view.field(
            Name::Is("checksum"),
            span_at(start.saturating_add(16), 2),
            Value::Number(u128::from(found.checksum)),
        );
        view.field(
            Name::Is("urgent_pointer"),
            span_at(start.saturating_add(18), 2),
            Value::Number(u128::from(found.urgent_pointer)),
        );
        let options = Span {
            start: start.saturating_add(HEADER_LEN),
            end: place.at.end,
        };
        view.field(Name::Is("options"), options, place.bytes(options));
        view.close();
    }
}

/// An option. Unknown data is a codec span; duplicates are kept by the
/// list parser, rather than being collapsed into one field per kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TcpOption {
    /// Marks the end of options before any zero padding.
    End,
    /// One-byte padding option that can align later options.
    Nop,
    /// Maximum TCP payload the sender can receive, in bytes.
    MaximumSegmentSize(u16),
    /// Receive-window scaling shift as carried on the wire.
    WindowScale(u8),
    /// Timestamp value and echo carried by the segment.
    Timestamp {
        /// Timestamp supplied by the sender.
        value: u32,
        /// Echo of a received timestamp.
        echo: u32,
    },
    /// Option with an unrecognized kind.
    Other {
        /// Kind number from the wire.
        kind: u8,
        /// Span of the option's data after its kind and length.
        data: Span,
    },
}

impl TcpOption {
    /// A parser for one standalone option, including its kind and length.
    #[must_use]
    pub const fn parser() -> OptionParser {
        OptionParser {
            at: 0,
            length: 0,
            value: Self::End,
            done: false,
            out: None,
        }
    }

    /// Writes one option using any opaque data from `bytes`.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid kind or scale, an out-of-bounds data
    /// span, or an option longer than the header's option area.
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
                let [value0, value1, value2, value3] = value.to_be_bytes();
                let [echo0, echo1, echo2, echo3] = echo.to_be_bytes();
                OptionEncoder::Timestamp(PutArray::new([
                    8, 10, value0, value1, value2, value3, echo0, echo1, echo2, echo3,
                ]))
            }
            Self::Other { kind, data } => {
                if kind <= 3 {
                    return Err(Error::Value);
                }
                if kind == 8 {
                    return Err(Error::Value);
                }
                let data = data.of(bytes).ok_or(Error::Span)?;
                let length = data.len().checked_add(2).ok_or(Error::Length)?;
                if length > MAX_OPTIONS {
                    return Err(Error::Length);
                }
                // SACK-Permitted and SACK have a length rule (RFC 2018).
                if segment::wrong_length(kind, length) {
                    return Err(Error::Length);
                }
                // At most forty, so it fits a byte.
                let length = length as u8;
                OptionEncoder::Other(Seq::new(PutArray::new([kind, length]), PutBytes::new(data)))
            }
        })
    }
}

/// The emitter's alternatives have only fixed fields and borrowed data.
pub enum OptionEncoder<'a> {
    /// End of Option List or No Operation.
    Single(PutArray<1>),
    /// Maximum Segment Size option.
    MaximumSegmentSize(PutArray<4>),
    /// Window Scale option.
    WindowScale(PutArray<3>),
    /// Timestamps option.
    Timestamp(PutArray<10>),
    /// Kind and length followed by opaque option data.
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
    out: Option<Result<Fed<TcpOption>, Error>>,
}

impl OptionParser {
    #[inline]
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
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
                // Not `RangeInclusive::contains`, which translates to an axiom.
                if (byte < 2) | (byte > 40) {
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
        self.finish_byte()
    }

    fn finish_byte(&mut self) -> Result<(), Error> {
        self.at = self.at.checked_add(1).ok_or(Error::Length)?;
        if self.at == self.length {
            self.done = true;
            self.out = Some(Ok(Fed::Last(self.value)));
        }
        Ok(())
    }
}
impl Bytewise for OptionParser {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.done = true;
            self.out = Some(Err(error));
        }
    }
}
impl SM<u8> for OptionParser {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<TcpOption>, Error>> for OptionParser {
    fn next(&mut self) -> Option<Result<Fed<TcpOption>, Error>> {
        self.out.take()
    }
}
impl Parse for OptionParser {
    type Out = TcpOption;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.at == 0 {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = TcpOption::parser();
    }
    fn show<V: View>(&self, found: &TcpOption, place: Place<'_>, view: &mut V) {
        found.show(place, view);
    }
}
/// What an ordered option list gives its inspector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptionEvent {
    /// One option in the order it appeared.
    Option(TcpOption),
    /// Signals that the list ended successfully.
    End,
}

/// Reads options to the end of the supplied header's option area.
/// `end` validates the last option and makes the final event available. After an
/// End of Option List, all remaining bytes must be zero padding.
#[derive(Clone, Copy, Debug)]
pub struct Options {
    option: OptionParser,
    at: usize,
    start: usize,
    padding: bool,
    done: bool,
    ended: bool,
    out: Option<Result<Fed<OptionEvent>, Error>>,
}

impl Options {
    /// Starts inspection of an option list.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            option: TcpOption::parser(),
            at: 0,
            start: 0,
            padding: false,
            done: false,
            ended: false,
            out: None,
        }
    }
}

impl Default for Options {
    fn default() -> Self {
        Self::new()
    }
}

impl Options {
    #[inline]
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        // Not `Option::filter`, which translates to an axiom.
        let Some(at) = self.at.checked_add(1) else {
            return Err(Error::Length);
        };
        if at > MAX_OPTIONS {
            return Err(Error::Length);
        }
        self.at = at;
        if self.padding {
            return if byte == 0 {
                Ok(())
            } else {
                Err(Error::Padding)
            };
        }
        self.option.advance_byte(byte)?;
        if let Some(found) = self.option.next() {
            let mut option = found?.found();
            if let TcpOption::Other { data, .. } = &mut option {
                *data = data.shifted(self.start).ok_or(Error::Length)?;
            }
            self.finish_option(option);
        }
        Ok(())
    }

    fn finish_option(&mut self, option: TcpOption) {
        self.start = self.at;
        self.padding = matches!(option, TcpOption::End);
        self.option.reset();
        self.out = Some(Ok(Fed::More(OptionEvent::Option(option))));
    }

    /// One whole option at the start of `bytes`, of at most `room` bytes,
    /// taken at once, or in the padding after End of Option List one zero
    /// byte, leaving the state that taking its bytes one at a time leaves.
    /// Gives its size, or 0 to leave the bytes to `byte`: when the option
    /// parser is not at an option's start or holds an output, when `bytes`
    /// cut the option, when it is longer than `room` or would pass the
    /// forty option bytes, or when `byte` would refuse it.
    #[inline(never)]
    fn whole_option(&mut self, bytes: &[u8], room: usize) -> usize {
        if self.padding {
            return self.padding_run(bytes, room);
        }
        if self.option.at != 0 {
            return 0;
        }
        if self.option.length != 0 {
            return 0;
        }
        if self.option.out.is_some() {
            return 0;
        }
        let (size, option) = whole(bytes);
        if size == 0 {
            return 0;
        }
        if room < size {
            return 0;
        }
        let Some(at) = self.at.checked_add(size) else {
            return 0;
        };
        if at > MAX_OPTIONS {
            return 0;
        }
        match option {
            TcpOption::Other { kind, data } => match data.shifted(self.start) {
                Some(data) => self.took(at, TcpOption::Other { kind, data }, size),
                None => 0,
            },
            found => self.took(at, found, size),
        }
    }

    /// A whole option taken: the list ends at `at`, holding the option.
    fn took(&mut self, at: usize, option: TcpOption, size: usize) -> usize {
        self.at = at;
        self.finish_option(option);
        size
    }

    /// One zero byte of padding, when there is room for it.
    #[allow(clippy::get_first, reason = "`first` translates to an axiom")]
    fn padding_run(&mut self, bytes: &[u8], room: usize) -> usize {
        let Some(&byte) = bytes.get(0) else {
            return 0;
        };
        if byte != 0 {
            return 0;
        }
        if room == 0 {
            return 0;
        }
        if self.at >= MAX_OPTIONS {
            return 0;
        }
        self.at += 1;
        1
    }
}

/// The whole option at the start of `bytes` as `OptionParser` reads it byte
/// by byte, each value built by the same expressions, and its size; a size
/// of 0 when `bytes` cut it or its length is refused. An unknown option's
/// data counts from its kind byte.
#[allow(clippy::get_first, reason = "`first` translates to an axiom")]
fn whole(bytes: &[u8]) -> (usize, TcpOption) {
    let Some(&kind) = bytes.get(0) else {
        return (0, TcpOption::End);
    };
    if kind == 0 {
        return (1, TcpOption::End);
    }
    if kind == 1 {
        return (1, TcpOption::Nop);
    }
    let Some(&length) = bytes.get(1) else {
        return (0, TcpOption::End);
    };
    let size = usize::from(length);
    if size < 2 {
        return (0, TcpOption::End);
    }
    if size > MAX_OPTIONS {
        return (0, TcpOption::End);
    }
    if bytes.len() < size {
        return (0, TcpOption::End);
    }
    match kind {
        2 => whole_mss(bytes, size),
        3 => whole_window_scale(bytes, size),
        8 => whole_timestamps(bytes, size),
        _ => (
            size,
            TcpOption::Other {
                kind,
                data: Span {
                    start: 2,
                    end: size,
                },
            },
        ),
    }
}

/// A whole Maximum Segment Size option, as `whole` reads it.
fn whole_mss(bytes: &[u8], size: usize) -> (usize, TcpOption) {
    if size != 4 {
        return (0, TcpOption::End);
    }
    let mut value: u16 = 0;
    value = (value << 8) | u16::from(bytes[2]);
    value = (value << 8) | u16::from(bytes[3]);
    (4, TcpOption::MaximumSegmentSize(value))
}

/// A whole Window Scale option, as `whole` reads it.
const fn whole_window_scale(bytes: &[u8], size: usize) -> (usize, TcpOption) {
    if size != 3 {
        return (0, TcpOption::End);
    }
    (3, TcpOption::WindowScale(bytes[2]))
}

/// A whole Timestamps option, as `whole` reads it.
fn whole_timestamps(bytes: &[u8], size: usize) -> (usize, TcpOption) {
    if size != 10 {
        return (0, TcpOption::End);
    }
    let mut value: u32 = 0;
    value = (value << 8) | u32::from(bytes[2]);
    value = (value << 8) | u32::from(bytes[3]);
    value = (value << 8) | u32::from(bytes[4]);
    value = (value << 8) | u32::from(bytes[5]);
    let mut echo: u32 = 0;
    echo = (echo << 8) | u32::from(bytes[6]);
    echo = (echo << 8) | u32::from(bytes[7]);
    echo = (echo << 8) | u32::from(bytes[8]);
    echo = (echo << 8) | u32::from(bytes[9]);
    (10, TcpOption::Timestamp { value, echo })
}
impl Bytewise for Options {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.done = true;
            self.out = Some(Err(error));
        }
    }

    /// One whole option, or one byte of padding, at once
    /// (`whole_option`); after an option the list holds its event.
    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        self.whole_option(bytes, MAX_OPTIONS)
    }
}
impl SM<u8> for Options {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<OptionEvent>, Error>> for Options {
    fn next(&mut self) -> Option<Result<Fed<OptionEvent>, Error>> {
        if let Some(out) = self.out.take() {
            return Some(out);
        }
        if self.ended {
            self.ended = false;
            Some(Ok(Fed::Last(OptionEvent::End)))
        } else {
            None
        }
    }
}
impl Parse for Options {
    type Out = OptionEvent;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done {
            return Ok(());
        }
        self.option.end()?;
        self.done = true;
        self.ended = true;
        Ok(())
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, found: &OptionEvent, place: Place<'_>, view: &mut V) {
        match found {
            OptionEvent::Option(option) => option.show(place, view),
            OptionEvent::End => view.field(Name::Is("padding"), place.at, place.bytes(place.at)),
        }
    }
}
impl TcpOption {
    fn show<V: View>(&self, place: Place<'_>, view: &mut V) {
        let start = place.at.start;
        let kind = match *self {
            Self::End => 0,
            Self::Nop => 1,
            Self::MaximumSegmentSize(_) => 2,
            Self::WindowScale(_) => 3,
            Self::Timestamp { .. } => 8,
            Self::Other { kind, .. } => kind,
        };
        view.open(Name::Is("option"), place.at);
        view.field(
            Name::Is("kind"),
            span_at(start, 1),
            Value::Number(u128::from(kind)),
        );
        if !matches!(self, Self::End | Self::Nop) {
            view.field(
                Name::Is("length"),
                span_at(start.saturating_add(1), 1),
                Value::Number(place.at.len() as u128),
            );
        }
        match *self {
            Self::MaximumSegmentSize(value) => view.field(
                Name::Is("maximum_segment_size"),
                span_at(start.saturating_add(2), 2),
                Value::Number(u128::from(value)),
            ),
            Self::WindowScale(value) => view.field(
                Name::Is("window_scale"),
                span_at(start.saturating_add(2), 1),
                Value::Number(u128::from(value)),
            ),
            Self::Timestamp { value, echo } => {
                view.field(
                    Name::Is("timestamp"),
                    span_at(start.saturating_add(2), 4),
                    Value::Number(u128::from(value)),
                );
                view.field(
                    Name::Is("echo"),
                    span_at(start.saturating_add(6), 4),
                    Value::Number(u128::from(echo)),
                );
            }
            Self::Other { .. } => {
                let data = Span {
                    start: start.saturating_add(2),
                    end: place.at.end,
                };
                match data.of(place.input) {
                    Some(bytes) => view.field(Name::Is("data"), data, Value::Bytes(bytes)),
                    None => view.field(Name::Is("data"), data, Value::Missing),
                }
            }
            Self::End | Self::Nop => {}
        }
        view.close();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{emit_in, same_however_cut};
    use fictionet_core::Piece;
    #[test]
    fn option_values_and_unknown_spans_are_independent_of_cuts() -> Result<(), Error> {
        for option in [
            TcpOption::End,
            TcpOption::Nop,
            TcpOption::MaximumSegmentSize(1460),
            TcpOption::WindowScale(14),
            TcpOption::Timestamp {
                value: u32::MAX,
                echo: 123,
            },
            TcpOption::Other {
                kind: 254,
                data: Span { start: 2, end: 6 },
            },
        ] {
            let bytes = emit_in(option.emitter(&[0; 8])?, 1);
            let mut tree = crate::drive::Tree::default();
            assert_eq!(
                fictionet_codec::view::read(&mut TcpOption::parser(), &bytes, 0, &mut tree)?,
                bytes.len()
            );
            tree.closed();
            assert!(
                same_however_cut(TcpOption::parser, &bytes)?
                    .into_iter()
                    .all(|fed| fed.found() == option)
            );
            for cut in 1..bytes.len() {
                let mut parser = TcpOption::parser();
                parser.step(
                    Time(0),
                    &mut Piece::new(bytes.get(..cut).ok_or(Error::Length)?),
                );
                assert!(parser.end().is_err());
            }
        }
        Ok(())
    }

    #[test]
    fn headers_preserve_fields_and_stop_before_payload() -> Result<(), Error> {
        let options = [1, 2, 4, 5, 180, 3, 3, 14, 0, 0, 0, 0];
        let value = Header {
            source: 123,
            destination: 80,
            sequence: u32::MAX,
            acknowledgment: 1234,
            flags: flags::SYN | flags::ACK,
            window: 65535,
            checksum: 777,
            urgent_pointer: 99,
            options: Span { start: 20, end: 32 },
        };
        let mut backing = [0; 32];
        backing
            .get_mut(20..)
            .ok_or(Error::Length)?
            .copy_from_slice(&options);
        let bytes = emit_in(value.emitter(&backing)?, 1);
        let mut tree = crate::drive::Tree::default();
        assert_eq!(
            fictionet_codec::view::read(&mut Header::parser(), &bytes, 0, &mut tree)?,
            bytes.len()
        );
        tree.closed();
        let theirs = etherparse::TcpHeaderSlice::from_slice(&bytes).map_err(|_| Error::Length)?;
        assert!(theirs.sequence_number() == value.sequence && theirs.window_size() == value.window);
        assert!(
            same_however_cut(Header::parser, &bytes)?
                .into_iter()
                .all(|fed| fed.found() == value)
        );
        for cut in 1..bytes.len() {
            let mut parser = Header::parser();
            parser.step(
                Time(0),
                &mut Piece::new(bytes.get(..cut).ok_or(Error::Length)?),
            );
            assert!(parser.end().is_err());
        }
        let mut repeated = bytes.clone();
        repeated.extend(&bytes);
        let mut piece = Piece::new(repeated);
        let mut parser = Header::parser();
        parser.step(Time(0), &mut piece);
        assert_eq!(piece.len(), bytes.len());
        assert!(parser.next().is_some());
        assert!(parser.step(Time(0), &mut piece).is_none());
        Ok(())
    }

    #[test]
    fn lists_preserve_duplicates_and_pending_outputs_and_validate_padding() -> Result<(), Error> {
        let bytes = [1, 1, 254, 4, 42, 43, 0, 0];
        let events = same_however_cut(Options::new, &bytes)?;
        let nops = events
            .iter()
            .filter(|event| matches!(event, Fed::More(OptionEvent::Option(TcpOption::Nop))))
            .count();
        assert_eq!(nops, 2);
        for event in &events {
            if let Fed::More(OptionEvent::Option(TcpOption::Other { data, .. })) = event {
                assert_eq!(data.of(&bytes), bytes.get(4..6));
            }
        }
        let mut parser = Options::new();
        let mut piece = Piece::new(bytes);
        parser.step(Time(0), &mut piece);
        let stopped = piece.start();
        assert!(parser.step(Time(0), &mut piece).is_none() && piece.start() == stopped);
        assert!(parser.next().is_some());
        assert!(same_however_cut(Options::new, &[0, 0, 1]).is_err());
        assert!(same_however_cut(Options::new, &[2, 4, 0]).is_err());
        Ok(())
    }

    #[test]
    fn reserved_bits_are_ignored_without_changing_the_header() -> Result<(), Error> {
        let header = Header {
            source: 1,
            destination: 2,
            sequence: 3,
            acknowledgment: 4,
            flags: flags::ACK,
            window: 5,
            checksum: 6,
            urgent_pointer: 7,
            options: Span::EMPTY,
        };
        let mut bytes = emit_in(header.emitter(&[])?, 1);
        *bytes.get_mut(12).ok_or(Error::Length)? |= 15;
        let mut expected = header;
        expected.options = Span {
            start: HEADER_LEN,
            end: HEADER_LEN,
        };
        assert!(
            same_however_cut(Header::parser, &bytes)?
                .into_iter()
                .all(|fed| fed.found() == expected)
        );
        Ok(())
    }

    #[test]
    fn kind_lengths_data_offset_and_send_constraints_are_enforced() -> Result<(), Error> {
        for (kind, length) in [(2, 4), (3, 3), (8, 10)] {
            for invalid in 0..=41 {
                if invalid == length {
                    continue;
                }
                assert!(same_however_cut(TcpOption::parser, &[kind, invalid]).is_err());
            }
        }
        let mut wire = [0; 20];
        for offset in 0..5 {
            *wire.get_mut(12).ok_or(Error::Length)? = offset << 4;
            assert!(same_however_cut(Header::parser, &wire).is_err());
        }
        assert!(TcpOption::WindowScale(15).emitter(&[]).is_err());
        assert!(same_however_cut(TcpOption::parser, &[3, 3, 255]).is_ok());
        let header = Header {
            source: 1,
            destination: 2,
            sequence: 0,
            acknowledgment: 0,
            flags: 0,
            window: 0,
            checksum: 0,
            urgent_pointer: 0,
            options: Span { start: 0, end: 4 },
        };
        assert!(header.emitter(&[2, 4, 5, 180]).is_err());
        assert!(header.emitter(&[3, 3, 14, 0]).is_err());
        Ok(())
    }

    #[test]
    fn sack_permitted_and_sack_are_sent_only_with_their_lengths() {
        // RFC 2018: SACK-Permitted is two octets, SACK eight per block and two.
        let permitted = |end| TcpOption::Other {
            kind: 4,
            data: Span { start: 0, end },
        };
        let sack = |end| TcpOption::Other {
            kind: 5,
            data: Span { start: 0, end },
        };
        let data = [7; 32];
        assert!(permitted(0).emitter(&data).is_ok());
        assert!(permitted(1).emitter(&data).is_err());
        for blocks in 1..=4 {
            assert!(sack(8 * blocks).emitter(&data).is_ok());
        }
        for end in [0, 1, 7, 9, 15, 17] {
            assert!(sack(end).emitter(&data).is_err());
        }
        let header = Header {
            source: 1,
            destination: 2,
            sequence: 0,
            acknowledgment: 0,
            flags: flags::SYN,
            window: 0,
            checksum: 0,
            urgent_pointer: 0,
            options: Span { start: 0, end: 4 },
        };
        assert!(header.emitter(&[4, 2, 1, 1]).is_ok());
        assert!(header.emitter(&[4, 3, 0, 0]).is_err());
        assert!(header.emitter(&[5, 4, 0, 0]).is_err());
    }
}
