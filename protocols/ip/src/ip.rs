//! Messages: IPv4 headers and options (RFC 791), IPv6 headers, Hop-by-Hop,
//! Destination Options, Routing and Fragment headers (RFC 8200), and
//! Authentication headers (RFC 4302). Internet checksums follow RFC 1071.
//! These codecs end at the header boundary. Payload framing, extension
//! ordering, forwarding and reassembly belong to the caller.

use crate::icmp::Family;
use fictionet_codec::checksum::internet;
use fictionet_codec::parse::{Borrowed, Bytewise};
use fictionet_codec::view::{Name, Place, Value as ViewValue, View};

use fictionet_codec::emit::{PutBytes, room};
use fictionet_codec::parse::Span;
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_pz::network_endian::{U16, U32};
use fictionet_pz::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

/// IP protocol numbers and IPv6 extension header types.
pub mod protocol {
    pub const HOP_BY_HOP: u8 = 0;
    pub const ICMP: u8 = 1;
    pub const TCP: u8 = 6;
    pub const UDP: u8 = 17;
    pub const ROUTING: u8 = 43;
    pub const FRAGMENT: u8 = 44;
    pub const AUTH: u8 = 51;
    pub const ICMPV6: u8 = 58;
    pub const NONE: u8 = 59;
    pub const DEST_OPTIONS: u8 = 60;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Cut,
    Version,
    Length,
    Reserved,
    Checksum,
    Option,
    Kind,
    Span,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "IP header: {self:?}")
    }
}

impl core::error::Error for Error {}

/// An IPv4 header. Option spans count from its first byte. The IHL, total
/// length and checksum are derived when emitting. Fragment offsets use
/// eight-octet units, as on the wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ipv4 {
    pub traffic_class: u8,
    pub payload_length: u16,
    pub identification: u16,
    pub dont_fragment: bool,
    pub more_fragments: bool,
    pub fragment_offset: u16,
    pub ttl: u8,
    pub protocol: u8,
    pub source: [u8; 4],
    pub destination: [u8; 4],
    pub options: Span,
}

/// The IPv4 header parser. It keeps the header's bytes as they come and
/// checks the fields that can refuse them (the version, the header length,
/// the reserved flag, the options) byte by byte. The header it gives is
/// read from the kept bytes when it is taken (`next`), so it is written
/// once, where the caller takes it.
pub struct ReadIpv4 {
    at: usize,
    length: usize,
    payload_length: u16,
    header: [u8; 60],
    option_left: usize,
    option_length: bool,
    padding: bool,
    done: bool,
    out: Option<Result<(), Error>>,
}
impl ReadIpv4 {
    pub const fn new() -> Self {
        Self {
            at: 0,
            length: 20,
            payload_length: 0,
            header: [0; 60],
            option_left: 0,
            option_length: false,
            padding: false,
            done: false,
            out: None,
        }
    }
    #[inline]
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        let Some(slot) = self.header.get_mut(self.at) else {
            return Err(Error::Length);
        };
        *slot = byte;
        self.header_byte(byte)?;
        self.finish_byte()
    }
    fn header_byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.at {
            0 => {
                if byte >> 4 != 4 {
                    return Err(Error::Version);
                }
                self.length = usize::from(byte & 15).checked_mul(4).ok_or(Error::Length)?;
                if self.length < 20 {
                    return Err(Error::Length);
                }
            }
            6 => {
                if byte & 0x80 != 0 {
                    return Err(Error::Reserved);
                }
            }
            1..=19 => {}
            _ => {
                if self.padding {
                    if byte != 0 {
                        return Err(Error::Option);
                    }
                } else if self.option_length {
                    self.option_left = usize::from(byte).checked_sub(2).ok_or(Error::Option)?;
                    let left = self.length.checked_sub(self.at).ok_or(Error::Option)?;
                    let left = left.checked_sub(1).ok_or(Error::Option)?;
                    if self.option_left > left {
                        return Err(Error::Option);
                    }
                    self.option_length = false;
                } else if self.option_left > 0 {
                    self.option_left = self.option_left.checked_sub(1).ok_or(Error::Option)?;
                } else {
                    match byte {
                        0 => self.padding = true,
                        1 => {}
                        _ => self.option_length = true,
                    }
                }
            }
        }
        Ok(())
    }
    fn finish_byte(&mut self) -> Result<(), Error> {
        self.at = self.at.checked_add(1).ok_or(Error::Length)?;
        if self.at != self.length {
            return Ok(());
        }
        if self.option_length || self.option_left != 0 {
            return Err(Error::Option);
        }
        check_v4_option_contents(&self.header, self.length, Direction::Receive)?;
        let total = (u16::from(self.header[2]) << 8) | u16::from(self.header[3]);
        self.payload_length = usize::from(total)
            .checked_sub(self.length)
            .ok_or(Error::Length)? as u16;
        if internet(self.header.get(..self.length).ok_or(Error::Length)?) != 0 {
            return Err(Error::Checksum);
        }
        self.done = true;
        self.out = Some(Ok(()));
        Ok(())
    }
    /// The header the kept bytes hold.
    #[inline]
    fn header(&self) -> Ipv4 {
        let h = &self.header;
        Ipv4 {
            traffic_class: h[1],
            payload_length: self.payload_length,
            identification: (u16::from(h[4]) << 8) | u16::from(h[5]),
            dont_fragment: h[6] & 0x40 != 0,
            more_fragments: h[6] & 0x20 != 0,
            fragment_offset: (u16::from(h[6] & 31) << 8) | u16::from(h[7]),
            ttl: h[8],
            protocol: h[9],
            source: [h[12], h[13], h[14], h[15]],
            destination: [h[16], h[17], h[18], h[19]],
            options: Span {
                start: 20,
                end: self.length,
            },
        }
    }
}
impl ReadIpv4 {
    /// The fixed header's first nineteen bytes, taken from the start of
    /// `bytes` at once, leaving the state that taking them one at a time
    /// leaves. Gives 19, or 0 to leave the bytes to `byte`: when the parser
    /// is full or not at its start, `bytes` are fewer than nineteen, or
    /// `byte` would refuse one of them (the version, the header length,
    /// the reserved flag).
    fn fixed_run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        if self.at != 0 {
            return 0;
        }
        let Some(head) = bytes.get(..FIXED_RUN) else {
            return 0;
        };
        let first = head[0];
        if first >> 4 != 4 {
            return 0;
        }
        let Some(length) = usize::from(first & 15).checked_mul(4) else {
            return 0;
        };
        if length < 20 {
            return 0;
        }
        if head[6] & 0x80 != 0 {
            return 0;
        }
        let Some(fixed) = self.header.get_mut(..FIXED_RUN) else {
            return 0;
        };
        fixed.copy_from_slice(head);
        self.length = length;
        self.at = FIXED_RUN;
        FIXED_RUN
    }
}

/// The bytes `fixed_run` takes: all of the fixed header but its last,
/// which ends the header when there are no options.
const FIXED_RUN: usize = 19;

impl ReadIpv4 {
    /// A whole header without options, taken from the start of `bytes` at
    /// once, leaving the state that taking its twenty bytes one at a time
    /// leaves: the parser finished, the header given. Gives 20, or 0 to
    /// leave the bytes to `fixed_run`: when the parser is full or not at
    /// its start, `bytes` are fewer than twenty, or `byte` would not finish
    /// with the header they start (a version other than 4, options, the
    /// reserved flag, a Total Length below the header, a checksum that
    /// fails, or an option still open).
    ///
    /// The checksum is taken over `bytes`, not over the copy in `header`,
    /// so nothing just written is read back.
    fn whole_run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        if self.at != 0 {
            return 0;
        }
        if self.option_length {
            return 0;
        }
        if self.option_left != 0 {
            return 0;
        }
        let Some(head) = bytes.get(..WHOLE_RUN) else {
            return 0;
        };
        if head[0] != 0x45 {
            return 0;
        }
        if head[6] & 0x80 != 0 {
            return 0;
        }
        let total = (u16::from(head[2]) << 8) | u16::from(head[3]);
        let Some(payload_length) = usize::from(total).checked_sub(WHOLE_RUN) else {
            return 0;
        };
        if internet(head) != 0 {
            return 0;
        }
        // Two sixteen-octet copies, the second over octets 4 to 19, so that
        // each field `header` reads lies inside one of them and its load
        // forwards from that store.
        let Some(front) = self.header.get_mut(..16) else {
            return 0;
        };
        front.copy_from_slice(&head[..16]);
        let Some(back) = self.header.get_mut(4..WHOLE_RUN) else {
            return 0;
        };
        back.copy_from_slice(&head[4..]);
        self.length = WHOLE_RUN;
        self.payload_length = payload_length as u16;
        self.at = WHOLE_RUN;
        self.done = true;
        self.out = Some(Ok(()));
        WHOLE_RUN
    }
}

/// The bytes `whole_run` takes: a header without options.
const WHOLE_RUN: usize = 20;
impl Default for ReadIpv4 {
    fn default() -> Self {
        Self::new()
    }
}
impl Bytewise for ReadIpv4 {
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

    /// A whole header without options at once when it is all there
    /// (`whole_run`), else the fixed header's first nineteen bytes at once
    /// (`fixed_run`). The bytes after them go to `byte`.
    fn run(&mut self, bytes: &[u8]) -> usize {
        let whole = self.whole_run(bytes);
        if whole != 0 {
            return whole;
        }
        self.fixed_run(bytes)
    }
}
impl SM<u8> for ReadIpv4 {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Ipv4>, Error>> for ReadIpv4 {
    fn next(&mut self) -> Option<Result<Fed<Ipv4>, Error>> {
        match self.out.take() {
            Some(Ok(())) => Some(Ok(Fed::Last(self.header()))),
            Some(Err(error)) => Some(Err(error)),
            None => None,
        }
    }
}
impl Parse for ReadIpv4 {
    type Out = Ipv4;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.at == 0 {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, found: &Ipv4, place: Place<'_>, view: &mut V) {
        let traffic_class = u128::from(found.traffic_class);
        let payload_length = u128::from(found.payload_length);
        let identification = u128::from(found.identification);
        let fragment_offset = u128::from(found.fragment_offset);
        let dont_fragment = found.dont_fragment;
        let more_fragments = found.more_fragments;
        let ttl = u128::from(found.ttl);
        let protocol = u128::from(found.protocol);
        let source = &found.source;
        let destination = &found.destination;
        let options = found.options;
        view.open(Name::Is("ipv4"), place.at);
        view.field(
            Name::Is("traffic_class"),
            place.span(Span { start: 1, end: 2 }),
            ViewValue::Number(traffic_class),
        );
        view.field(
            Name::Is("payload_length"),
            place.span(Span { start: 2, end: 4 }),
            ViewValue::Number(payload_length),
        );
        view.field(
            Name::Is("identification"),
            place.span(Span { start: 4, end: 6 }),
            ViewValue::Number(identification),
        );
        view.field(
            Name::Is("fragment_offset"),
            place.span(Span { start: 6, end: 8 }),
            ViewValue::Number(fragment_offset),
        );
        view.field(
            Name::Is("dont_fragment"),
            place.span(Span { start: 6, end: 8 }),
            ViewValue::Flag(dont_fragment),
        );
        view.field(
            Name::Is("more_fragments"),
            place.span(Span { start: 6, end: 8 }),
            ViewValue::Flag(more_fragments),
        );
        view.field(
            Name::Is("ttl"),
            place.span(Span { start: 8, end: 9 }),
            ViewValue::Number(ttl),
        );
        view.field(
            Name::Is("protocol"),
            place.span(Span { start: 9, end: 10 }),
            ViewValue::Number(protocol),
        );
        view.field(
            Name::Is("source"),
            place.span(Span { start: 12, end: 16 }),
            ViewValue::Bytes(source),
        );
        view.field(
            Name::Is("destination"),
            place.span(Span { start: 16, end: 20 }),
            ViewValue::Bytes(destination),
        );
        let span = place.span(options);
        view.field(Name::Is("options"), span, place.bytes(span));
        view.close();
    }
}
/// One IPv4 datagram as the link delivered it (RFC 791 3.1): `bytes` start
/// with the header, and octets past Total Length are link padding, not
/// part of the datagram. Gives the header, or the error the header gives
/// (`ReadIpv4`), or `Cut` when the octets end before the header or before
/// Total Length: "Total Length is the length of the datagram", so a
/// datagram shorter than it is not whole. The data is
/// `bytes[header.options.end..header.options.end + header.payload_length]`.
pub fn read_ipv4(bytes: &[u8]) -> Result<Ipv4, Error> {
    let reader = feed_ipv4(ReadIpv4::new(), bytes, 0);
    match reader.out {
        Some(Ok(())) => whole_ipv4(reader.header(), bytes.len()),
        Some(Err(error)) => Err(error),
        None => Err(Error::Cut),
    }
}

/// `reader` after it is given `bytes` from `at` on, one at a time, until
/// it is full (the header is read or refused) or the bytes end.
fn feed_ipv4(mut reader: ReadIpv4, bytes: &[u8], at: usize) -> ReadIpv4 {
    let mut at = at;
    while at < bytes.len() {
        if reader.full() {
            return reader;
        }
        reader.byte(bytes[at]);
        at += 1;
    }
    reader
}

/// `header` when the `length` octets delivered hold all of its Total
/// Length (the header's octets and its data); `Cut` when they do not.
fn whole_ipv4(header: Ipv4, length: usize) -> Result<Ipv4, Error> {
    let total = usize::from(header.payload_length) + header.options.end;
    if total > length {
        return Err(Error::Cut);
    }
    Ok(header)
}

fn check_v4_options(bytes: &[u8]) -> Result<(), Error> {
    let mut at = 0usize;
    let mut left = 0usize;
    let mut state = 0u8;
    while at < bytes.len() {
        if let Some(&byte) = bytes.get(at) {
            match state {
                0 => {
                    if left != 0 {
                        left = left.saturating_sub(1);
                    } else {
                        match byte {
                            0 => state = 2,
                            1 => {}
                            _ => state = 1,
                        }
                    }
                }
                1 => {
                    if byte >= 2 {
                        left = usize::from(byte).saturating_sub(2);
                        state = 0;
                    } else {
                        state = 3;
                    }
                }
                2 if byte != 0 => {
                    state = 3;
                }
                _ => {}
            }
        }
        at = at.saturating_add(1);
    }
    if state == 1 || state == 3 || left != 0 {
        Err(Error::Option)
    } else {
        Ok(())
    }
}

/// Which end of a datagram reads its options: the receiver of one that
/// arrived, or the sender about to send it.
#[derive(Clone, Copy)]
enum Direction {
    Receive,
    Send,
}

/// RFC 791 3.1, the contents of the options of a header of `length` octets
/// whose options are framed: `Option` for an option that breaks a rule of
/// its definition (`option_breaks`) and, before sending, for an option that
/// appears twice or a second source route (`check_once`). Options after End
/// of Option List are padding.
fn check_v4_option_contents(
    header: &[u8; 60],
    length: usize,
    direction: Direction,
) -> Result<(), Error> {
    let mut at = 20usize;
    let mut seen = 0u8;
    while at < length {
        let bit = once_bit(octet(header, at), octet(header, at + 1));
        seen = check_once(direction, seen, bit)?;
        at = next_v4_option(header, at, length, direction)?;
    }
    Ok(())
}

/// The position after the option at `at`: `length` at End of Option List,
/// whose remainder is padding.
fn next_v4_option(
    header: &[u8; 60],
    at: usize,
    length: usize,
    direction: Direction,
) -> Result<usize, Error> {
    let kind = octet(header, at);
    if kind == 0 {
        return Ok(length);
    }
    if kind == 1 {
        return Ok(at + 1);
    }
    let size = octet(header, at + 1);
    let pointer = octet(header, at + 2);
    let flags = octet(header, at + 3);
    if size < 2 {
        return Err(Error::Option);
    }
    if option_breaks(kind, size, pointer, flags, direction) {
        return Err(Error::Option);
    }
    Ok(at + usize::from(size))
}

/// The bit of an option of type `kind` and length `size` that "appears at
/// most once in a datagram" (RFC 791 3.1): Security (length 11), Loose and
/// Strict Source Route, Record Route, Stream ID (length 4) and Internet
/// Timestamp. Zero for any other option.
const fn once_bit(kind: u8, size: u8) -> u8 {
    match kind {
        130 => {
            if size == 11 {
                1
            } else {
                0
            }
        }
        131 => 2,
        137 => 4,
        7 => 8,
        136 => {
            if size == 4 {
                16
            } else {
                0
            }
        }
        68 => 32,
        _ => 0,
    }
}

/// The once bits seen after one more option whose bit is `bit`. Before
/// sending, `Option` when that option appeared before (RFC 791 3.1) or
/// both source routes are there (RFC 1122 3.2.1.8 (c): "MUST NOT be
/// sent"). A receiver may accept either (RFC 791 3.2), so it keeps none.
const fn check_once(direction: Direction, seen: u8, bit: u8) -> Result<u8, Error> {
    if matches!(direction, Direction::Receive) {
        return Ok(seen);
    }
    if seen & bit != 0 {
        return Err(Error::Option);
    }
    let all = seen | bit;
    if all & 6 == 6 {
        return Err(Error::Option);
    }
    Ok(all)
}

/// The octet at `at` of the header, zero past its sixty.
const fn octet(header: &[u8; 60], at: usize) -> u8 {
    if at < 60 { header[at] } else { 0 }
}

/// Whether an option of type `kind` and length `size`, whose third and
/// fourth octets are `pointer` and `flags`, breaks a rule of its definition
/// (RFC 791 3.1): Internet Timestamp, the route options, and Router Alert
/// (RFC 2113 2.1, length four). Every such rule is one a receiver must
/// reject for. Before sending, Security must also have length 11 and one of
/// the sixteen levels (`security_level`). Other types have no rule on their
/// contents (RFC 1122 3.2.1.8).
const fn option_breaks(kind: u8, size: u8, pointer: u8, flags: u8, direction: Direction) -> bool {
    match kind {
        68 => timestamp_breaks(size, pointer, flags, direction),
        7 | 131 | 137 => route_breaks(size, pointer),
        148 => size != 4,
        130 => security_breaks(size, pointer, flags, direction),
        _ => false,
    }
}

/// Security (RFC 791 3.1), before sending: length 11 (the RFC 1108 form of
/// other lengths is not sent) and a Security field, the third and fourth
/// octets, that is one of the sixteen levels. A receiver reads any.
const fn security_breaks(size: u8, high: u8, low: u8, direction: Direction) -> bool {
    if matches!(direction, Direction::Receive) {
        return false;
    }
    if size != 11 {
        return true;
    }
    !security_level(((high as u16) << 8) | low as u16)
}

/// The sixteen Security field values of RFC 791 3.1 ("Specifies one of 16
/// levels of security").
const fn security_level(level: u16) -> bool {
    matches!(
        level,
        0x0000
            | 0xf135
            | 0x789a
            | 0xbc4d
            | 0x5e26
            | 0xaf13
            | 0xd788
            | 0x6bc5
            | 0x35e2
            | 0x9af1
            | 0x4d78
            | 0x24bd
            | 0x135e
            | 0x89af
            | 0xc4d6
            | 0xe26b
    )
}

/// Record Route, Loose and Strict Source Route (RFC 791 3.1): length three
/// plus a whole number of addresses, a pointer of at least four on an
/// address boundary, and room for a whole address where the pointer is
/// inside the option.
const fn route_breaks(size: u8, pointer: u8) -> bool {
    if size < 3 {
        return true;
    }
    if !(size - 3).is_multiple_of(4) {
        return true;
    }
    if pointer < 4 {
        return true;
    }
    if pointer > size {
        return false;
    }
    if !pointer.is_multiple_of(4) {
        return true;
    }
    pointer > size - 3
}

/// Internet Timestamp (RFC 791 3.1): length at least four, a pointer of at
/// least five, flag 0, 1 or 3; inside the option, a pointer on an entry
/// boundary with room for a whole entry (four octets for flag 0, eight for
/// 1 and 3); past it, an overflow count below fifteen. Room for the next
/// entry and the overflow count are rules on the node that stamps next: a
/// sender may send the option with its last entry stamped or its count at
/// fifteen.
const fn timestamp_breaks(size: u8, pointer: u8, flags: u8, direction: Direction) -> bool {
    if size < 4 {
        return true;
    }
    if pointer < 5 {
        return true;
    }
    let entry = timestamp_entry(flags);
    if entry == 0 {
        return true;
    }
    if pointer > size {
        if matches!(direction, Direction::Send) {
            return false;
        }
        return flags >> 4 == 15;
    }
    if !(pointer as u16 - 5).is_multiple_of(entry) {
        return true;
    }
    if matches!(direction, Direction::Send) {
        return false;
    }
    pointer as u16 + entry - 1 > size as u16
}

/// The octets of one Internet Timestamp entry for the flag in the low four
/// bits of `flags` (RFC 791 3.1): four for flag 0 (timestamps only), eight
/// for 1 and 3 (each with an address), and zero for a flag the RFC does not
/// define.
const fn timestamp_entry(flags: u8) -> u16 {
    match flags & 15 {
        0 => 4,
        1 | 3 => 8,
        _ => 0,
    }
}

/// An emitter holding only the at-most sixty header octets.
pub struct PutIpv4 {
    bytes: [u8; 60],
    length: usize,
    at: usize,
}

impl PutIpv4 {
    /// Inlined across crates: the emitter it gives is then built where the
    /// caller keeps it, not returned through memory whose small stores the
    /// caller's whole-value copy would wait on.
    #[inline]
    pub fn new(header: Ipv4, backing: &[u8]) -> Result<Self, Error> {
        let options = header.options.of(backing).ok_or(Error::Span)?;
        if options.len() > 40 || !options.len().is_multiple_of(4) || header.fragment_offset > 0x1fff
        {
            return Err(Error::Length);
        }
        // RFC 791 3.2: with More Fragments, "its data portion must be broken
        // on 8 octet boundaries".
        if header.more_fragments & !header.payload_length.is_multiple_of(8) {
            return Err(Error::Length);
        }
        check_v4_options(options)?;
        let length = 20usize.checked_add(options.len()).ok_or(Error::Length)?;
        let total = length
            .checked_add(usize::from(header.payload_length))
            .ok_or(Error::Length)?;
        if total > usize::from(u16::MAX) {
            return Err(Error::Length);
        }
        let total = total as u16;
        let mut b = [0; 60];
        b[0] = 0x40 | (length / 4) as u8;
        b[1] = header.traffic_class;
        b[2..4].copy_from_slice(&total.to_be_bytes());
        b[4..6].copy_from_slice(&header.identification.to_be_bytes());
        let flags = (u16::from(header.dont_fragment) << 14)
            | (u16::from(header.more_fragments) << 13)
            | header.fragment_offset;
        b[6..8].copy_from_slice(&flags.to_be_bytes());
        b[8] = header.ttl;
        b[9] = header.protocol;
        b[12..16].copy_from_slice(&header.source);
        b[16..20].copy_from_slice(&header.destination);
        let Some(target) = b.get_mut(20..length) else {
            return Err(Error::Length);
        };
        target.copy_from_slice(options);
        check_v4_option_contents(&b, length, Direction::Send)?;
        let sum = internet(b.get(..length).ok_or(Error::Length)?);
        b[10..12].copy_from_slice(&sum.to_be_bytes());
        Ok(Self {
            bytes: b,
            length,
            at: 0,
        })
    }
}

impl Emit for PutIpv4 {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let count = self.length.saturating_sub(self.at).min(out.len());
        let end = self.at.saturating_add(count);
        if let (Some(from), Some(to)) = (self.bytes.get(self.at..end), out.get_mut(..count)) {
            to.copy_from_slice(from);
        }
        self.at = end;
        (count, end == self.length)
    }
}

/// The fixed forty-octet IPv6 header (RFC 8200 3). Payload length includes
/// extension headers. Zero is preserved so a caller can interpret jumbo
/// options.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
#[pz(error = Error, short = Error::Cut)]
pub struct Ipv6 {
    /// Version (4 bits), Traffic Class (8) and Flow Label (20). The version
    /// is 6: the word lies in `0x6000_0000..0x7000_0000`.
    #[pz(bits(version: 4, traffic_class: 8, flow_label: 20))]
    #[pz(check(>= 0x6000_0000, else Error::Version))]
    #[pz(check(< 0x7000_0000, else Error::Version))]
    pub prefix: U32,
    /// Octets after this header, extension headers included.
    pub payload_length: U16,
    /// The header that follows.
    pub next_header: u8,
    /// Hop Limit.
    pub hop_limit: u8,
    /// Source address.
    pub source: [u8; 16],
    /// Destination address.
    pub destination: [u8; 16],
}

impl Ipv6 {
    /// The version-6 header of these fields.
    ///
    /// # Errors
    ///
    /// `Length` when the flow label does not fit its 20 bits.
    #[inline(always)]
    pub const fn new(
        traffic_class: u8,
        flow_label: u32,
        payload_length: u16,
        next_header: u8,
        hop_limit: u8,
        source: [u8; 16],
        destination: [u8; 16],
    ) -> Result<Self, Error> {
        if flow_label > 0xf_ffff {
            return Err(Error::Length);
        }
        Ok(Self {
            prefix: U32::new(0x6000_0000 | ((traffic_class as u32) << 20) | flow_label),
            payload_length: U16::new(payload_length),
            next_header,
            hop_limit,
            source,
            destination,
        })
    }
}

/// The shape of an extension, selected by the preceding next-header field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExtensionKind {
    HopByHop,
    DestinationOptions,
    Routing,
    Fragment,
    Authentication,
}

/// One extension header. Spans count from its beginning; reserved fields
/// are ignored when reading and written as zero. Authentication data is
/// opaque: this codec does not authenticate a packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Extension {
    HopByHop {
        next_header: u8,
        options: Span,
    },
    DestinationOptions {
        next_header: u8,
        options: Span,
    },
    Routing {
        next_header: u8,
        routing_type: u8,
        segments_left: u8,
        data: Span,
    },
    Fragment {
        next_header: u8,
        offset: u16,
        more: bool,
        identification: u32,
    },
    Authentication {
        next_header: u8,
        spi: u32,
        sequence: u32,
        icv: Span,
    },
}

pub struct ReadExtension {
    kind: ExtensionKind,
    family: Family,
    value: Extension,
    at: usize,
    length: usize,
    option_left: usize,
    option_length: bool,
    done: bool,
    out: Option<Result<Fed<Extension>, Error>>,
}
impl ReadExtension {
    pub const fn new(kind: ExtensionKind, family: Family) -> Self {
        let value = match kind {
            ExtensionKind::HopByHop => Extension::HopByHop {
                next_header: 0,
                options: Span { start: 2, end: 8 },
            },
            ExtensionKind::DestinationOptions => Extension::DestinationOptions {
                next_header: 0,
                options: Span { start: 2, end: 8 },
            },
            ExtensionKind::Routing => Extension::Routing {
                next_header: 0,
                routing_type: 0,
                segments_left: 0,
                data: Span { start: 4, end: 8 },
            },
            ExtensionKind::Fragment => Extension::Fragment {
                next_header: 0,
                offset: 0,
                more: false,
                identification: 0,
            },
            ExtensionKind::Authentication => Extension::Authentication {
                next_header: 0,
                spi: 0,
                sequence: 0,
                icv: Span { start: 12, end: 12 },
            },
        };
        Self {
            kind,
            family,
            value,
            at: 0,
            length: 8,
            option_left: 0,
            option_length: false,
            done: false,
            out: None,
        }
    }
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        self.header_byte(byte)?;
        self.finish_byte()
    }
    fn header_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.at == 0 {
            let next_header = match &mut self.value {
                Extension::HopByHop { next_header, .. }
                | Extension::DestinationOptions { next_header, .. }
                | Extension::Routing { next_header, .. }
                | Extension::Fragment { next_header, .. }
                | Extension::Authentication { next_header, .. } => next_header,
            };
            *next_header = byte;
        } else if self.at == 1 {
            self.length = match self.kind {
                ExtensionKind::Fragment => 8,
                ExtensionKind::Authentication => {
                    if byte == 0 || (matches!(self.family, Family::V6) && byte & 1 != 0) {
                        return Err(Error::Length);
                    }
                    (usize::from(byte) + 2) * 4
                }
                _ => (usize::from(byte) + 1) * 8,
            };
        } else {
            match &mut self.value {
                Extension::HopByHop { .. } | Extension::DestinationOptions { .. } => {
                    if self.option_length {
                        self.option_left = usize::from(byte);
                        self.option_length = false;
                        let left = self.length.checked_sub(self.at).ok_or(Error::Option)?;
                        let left = left.checked_sub(1).ok_or(Error::Option)?;
                        if self.option_left > left {
                            return Err(Error::Option);
                        }
                    } else if self.option_left > 0 {
                        self.option_left = self.option_left.checked_sub(1).ok_or(Error::Option)?;
                    } else if byte != 0 {
                        self.option_length = true;
                    }
                }
                Extension::Routing {
                    routing_type,
                    segments_left,
                    ..
                } => match self.at {
                    2 => *routing_type = byte,
                    3 => *segments_left = byte,
                    _ => {}
                },
                Extension::Fragment {
                    offset,
                    more,
                    identification,
                    ..
                } => match self.at {
                    2 => *offset = u16::from(byte),
                    3 => {
                        *offset = ((*offset << 8) | u16::from(byte)) >> 3;
                        *more = byte & 1 != 0;
                    }
                    4..=7 => *identification = (*identification << 8) | u32::from(byte),
                    _ => return Err(Error::Length),
                },
                Extension::Authentication { spi, sequence, .. } => match self.at {
                    4..=7 => *spi = (*spi << 8) | u32::from(byte),
                    8..=11 => *sequence = (*sequence << 8) | u32::from(byte),
                    _ => {}
                },
            }
        }
        Ok(())
    }
    fn finish_byte(&mut self) -> Result<(), Error> {
        self.at = self.at.checked_add(1).ok_or(Error::Length)?;
        if self.at != self.length {
            return Ok(());
        }
        if self.option_left != 0 || self.option_length {
            return Err(Error::Option);
        }
        match &mut self.value {
            Extension::HopByHop { options, .. } | Extension::DestinationOptions { options, .. } => {
                options.end = self.length
            }
            Extension::Routing { data, .. } => data.end = self.length,
            Extension::Authentication { icv, .. } => icv.end = self.length,
            Extension::Fragment { .. } => {}
        }
        self.done = true;
        self.out = Some(Ok(Fed::Last(self.value)));
        Ok(())
    }
}
impl Bytewise for ReadExtension {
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

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        let plain = match self.kind {
            ExtensionKind::Routing => self.at >= 4,
            ExtensionKind::Authentication => self.at >= 12,
            ExtensionKind::HopByHop | ExtensionKind::DestinationOptions => {
                self.at >= 2 && !self.option_length && self.option_left != 0
            }
            ExtensionKind::Fragment => false,
        };
        if !plain {
            return 0;
        }
        let options = matches!(
            self.kind,
            ExtensionKind::HopByHop | ExtensionKind::DestinationOptions
        );
        let count = bytes
            .len()
            .min(self.length.saturating_sub(self.at))
            .min(if options {
                self.option_left
            } else {
                bytes.len()
            });
        let Some(skipped) = count.checked_sub(1) else {
            return 0;
        };
        let Some(&last) = bytes.get(skipped) else {
            return 0;
        };
        self.at = self.at.saturating_add(skipped);
        if options {
            self.option_left = self.option_left.saturating_sub(skipped);
        }
        self.byte(last);
        count
    }
}
impl SM<u8> for ReadExtension {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Extension>, Error>> for ReadExtension {
    fn next(&mut self) -> Option<Result<Fed<Extension>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadExtension {
    type Out = Extension;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.at == 0 {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::new(self.kind, self.family);
    }
    fn show<V: View>(&self, found: &Extension, place: Place<'_>, view: &mut V) {
        let found = *found;
        let (name, next_header) = match found {
            Extension::HopByHop { next_header, .. }
            | Extension::DestinationOptions { next_header, .. } => ("options", next_header),
            Extension::Routing { next_header, .. } => ("routing", next_header),
            Extension::Fragment { next_header, .. } => ("fragment", next_header),
            Extension::Authentication { next_header, .. } => ("authentication", next_header),
        };
        view.open(Name::Is(name), place.at);
        view.field(
            Name::Is("next_header"),
            place.span(Span { start: 0, end: 1 }),
            ViewValue::Number(u128::from(next_header)),
        );
        match found {
            Extension::HopByHop { options, .. } | Extension::DestinationOptions { options, .. } => {
                let span = place.span(options);
                view.field(Name::Is("options"), span, place.bytes(span));
                view.close();
            }
            Extension::Routing {
                routing_type,
                segments_left,
                data,
                ..
            } => {
                view.field(
                    Name::Is("routing_type"),
                    place.span(Span { start: 2, end: 3 }),
                    ViewValue::Number(u128::from(routing_type)),
                );
                view.field(
                    Name::Is("segments_left"),
                    place.span(Span { start: 3, end: 4 }),
                    ViewValue::Number(u128::from(segments_left)),
                );
                let span = place.span(data);
                view.field(Name::Is("data"), span, place.bytes(span));
                view.close();
            }
            Extension::Fragment {
                offset,
                more,
                identification,
                ..
            } => {
                view.field(
                    Name::Is("offset"),
                    place.span(Span { start: 2, end: 4 }),
                    ViewValue::Number(u128::from(offset)),
                );
                view.field(
                    Name::Is("more"),
                    place.span(Span { start: 2, end: 4 }),
                    ViewValue::Flag(more),
                );
                view.field(
                    Name::Is("identification"),
                    place.span(Span { start: 4, end: 8 }),
                    ViewValue::Number(u128::from(identification)),
                );
                view.close();
            }
            Extension::Authentication {
                spi, sequence, icv, ..
            } => {
                view.field(
                    Name::Is("spi"),
                    place.span(Span { start: 4, end: 8 }),
                    ViewValue::Number(u128::from(spi)),
                );
                view.field(
                    Name::Is("sequence"),
                    place.span(Span { start: 8, end: 12 }),
                    ViewValue::Number(u128::from(sequence)),
                );
                let span = place.span(icv);
                view.field(Name::Is("icv"), span, place.bytes(span));
                view.close();
            }
        }
    }
}
pub struct PutExtension<'a> {
    fixed: [u8; 12],
    length: usize,
    at: usize,
    data: PutBytes<'a>,
}

fn extension_length_field(units: usize, base: usize) -> Result<u8, Error> {
    let value = units.checked_sub(base).ok_or(Error::Length)?;
    if value > usize::from(u8::MAX) {
        return Err(Error::Length);
    }
    Ok(value as u8)
}

fn check_padding(data: &[u8]) -> Result<(), Error> {
    let mut tag = 0;
    let mut left = 0usize;
    let mut need_length = false;
    let mut reserved = false;
    let mut at = 0usize;
    while at < data.len() {
        if let Some(&byte) = data.get(at) {
            if need_length {
                left = usize::from(byte);
                need_length = false;
            } else if left != 0 {
                if tag == 1 && byte != 0 {
                    reserved = true;
                }
                left = left.saturating_sub(1);
            } else if byte != 0 {
                tag = byte;
                need_length = true;
            }
        }
        at = at.saturating_add(1);
    }
    if reserved {
        Err(Error::Reserved)
    } else {
        Ok(())
    }
}

impl<'a> PutExtension<'a> {
    pub fn new(header: Extension, backing: &'a [u8], family: Family) -> Result<Self, Error> {
        let mut fixed = [0; 12];
        let (kind, length, data): (ExtensionKind, usize, &[u8]) = match header {
            Extension::HopByHop {
                next_header,
                options,
            }
            | Extension::DestinationOptions {
                next_header,
                options,
            } => {
                fixed[0] = next_header;
                (
                    if matches!(header, Extension::HopByHop { .. }) {
                        ExtensionKind::HopByHop
                    } else {
                        ExtensionKind::DestinationOptions
                    },
                    2,
                    options.of(backing).ok_or(Error::Span)?,
                )
            }
            Extension::Routing {
                next_header,
                routing_type,
                segments_left,
                data,
            } => {
                fixed[0] = next_header;
                fixed[2] = routing_type;
                fixed[3] = segments_left;
                (
                    ExtensionKind::Routing,
                    4,
                    data.of(backing).ok_or(Error::Span)?,
                )
            }
            Extension::Fragment {
                next_header,
                offset,
                more,
                identification,
            } => {
                if offset > 0x1fff {
                    return Err(Error::Length);
                }
                fixed[0] = next_header;
                fixed[2..4].copy_from_slice(&((offset << 3) | u16::from(more)).to_be_bytes());
                fixed[4..8].copy_from_slice(&identification.to_be_bytes());
                (ExtensionKind::Fragment, 8, &[][..])
            }
            Extension::Authentication {
                next_header,
                spi,
                sequence,
                icv,
            } => {
                fixed[0] = next_header;
                fixed[4..8].copy_from_slice(&spi.to_be_bytes());
                fixed[8..12].copy_from_slice(&sequence.to_be_bytes());
                (
                    ExtensionKind::Authentication,
                    12,
                    icv.of(backing).ok_or(Error::Span)?,
                )
            }
        };
        Self::finish_header(fixed, kind, length, data, family)
    }

    fn finish_header(
        mut fixed: [u8; 12],
        kind: ExtensionKind,
        length: usize,
        data: &'a [u8],
        family: Family,
    ) -> Result<Self, Error> {
        let total = length.checked_add(data.len()).ok_or(Error::Length)?;
        match kind {
            ExtensionKind::Fragment => {}
            ExtensionKind::Authentication => {
                if !total.is_multiple_of(4)
                    || (matches!(family, Family::V6) && !total.is_multiple_of(8))
                {
                    return Err(Error::Length);
                }
                fixed[1] = extension_length_field(total / 4, 2)?;
            }
            _ => {
                if !total.is_multiple_of(8) {
                    return Err(Error::Length);
                }
                fixed[1] = extension_length_field(total / 8, 1)?;
            }
        }
        Self::checked(fixed, kind, length, data, family)
    }

    fn checked(
        fixed: [u8; 12],
        kind: ExtensionKind,
        length: usize,
        data: &'a [u8],
        family: Family,
    ) -> Result<Self, Error> {
        let mut parser = ReadExtension::new(kind, family);
        parser.step(
            Time(0),
            &mut Piece::new(Borrowed(fixed.get(..length).ok_or(Error::Length)?)),
        );
        if let Some(output) = parser.next() {
            output?;
        }
        parser.step(Time(0), &mut Piece::new(Borrowed(data)));
        if let Some(output) = parser.next() {
            output?;
        }
        parser.end()?;
        Self::check_data(kind, data)?;
        Ok(Self {
            fixed,
            length,
            at: 0,
            data: PutBytes::new(data),
        })
    }

    fn check_data(kind: ExtensionKind, data: &[u8]) -> Result<(), Error> {
        match kind {
            ExtensionKind::HopByHop | ExtensionKind::DestinationOptions => check_padding(data),
            _ => Ok(()),
        }
    }
}

impl Emit for PutExtension<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let count = self.length.saturating_sub(self.at).min(out.len());
        let end = self.at.saturating_add(count);
        if let (Some(from), Some(to)) = (self.fixed.get(self.at..end), out.get_mut(..count)) {
            to.copy_from_slice(from);
        }
        self.at = end;
        if end != self.length {
            return (count, false);
        }
        let (more, done) = self.data.emit(room(out, count));
        (count.saturating_add(more), done)
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn checksums_are_independent_of_cuts_and_agree_with_an_independent_sum()
    -> Result<(), super::Error> {
        use fictionet_codec::checksum::{Internet, internet};
        use fictionet_core::{Piece, SM, Time};

        for length in [1, 2, 7, 4095, 4096, 65535] {
            let bytes: std::vec::Vec<u8> = (0..length)
                .map(|n: usize| n.wrapping_mul(37) as u8)
                .collect();
            let whole = internet(&bytes);
            assert!(whole == pnet_packet::util::checksum(&bytes, usize::MAX));
            for cut in [0, 1, length / 2, length] {
                let (first, last) = bytes.split_at_checked(cut).ok_or(super::Error::Length)?;
                let mut sum = Internet::new();
                sum.step(Time(0), &mut Piece::new(first));
                sum.step(Time(0), &mut Piece::new(&[]));
                sum.step(Time(0), &mut Piece::new(last));
                assert!(sum.value() == whole);
            }
        }
        Ok(())
    }

    use super::*;
    use crate::drive::{emit_in, same_however_cut};
    fn extensions() -> [(ExtensionKind, Extension); 6] {
        let next_header = protocol::UDP;
        [
            (
                ExtensionKind::HopByHop,
                Extension::HopByHop {
                    next_header,
                    options: Span { start: 2, end: 8 },
                },
            ),
            (
                ExtensionKind::DestinationOptions,
                Extension::DestinationOptions {
                    next_header,
                    options: Span { start: 2, end: 16 },
                },
            ),
            (
                ExtensionKind::Routing,
                Extension::Routing {
                    next_header,
                    routing_type: 253,
                    segments_left: 0,
                    data: Span { start: 4, end: 16 },
                },
            ),
            (
                ExtensionKind::Fragment,
                Extension::Fragment {
                    next_header,
                    offset: 0,
                    more: false,
                    identification: 0,
                },
            ),
            (
                ExtensionKind::Fragment,
                Extension::Fragment {
                    next_header,
                    offset: 8191,
                    more: true,
                    identification: u32::MAX,
                },
            ),
            (
                ExtensionKind::Authentication,
                Extension::Authentication {
                    next_header,
                    spi: 123,
                    sequence: 456,
                    icv: Span { start: 12, end: 28 },
                },
            ),
        ]
    }

    /// `options` padded with End of Option List to a whole word.
    fn padded(options: &[u8]) -> std::vec::Vec<u8> {
        let mut backing = std::vec::Vec::from(options);
        while !backing.len().is_multiple_of(4) {
            backing.push(0);
        }
        backing
    }

    /// A header with no data carrying `options` (a whole number of words),
    /// written here rather than by `PutIpv4`, which refuses some of them.
    fn raw_ipv4(options: &[u8]) -> std::vec::Vec<u8> {
        let length = 20 + options.len();
        let mut bytes = std::vec![
            0x40 | (length / 4) as u8,
            0,
            0,
            length as u8,
            0,
            1,
            0,
            0,
            64,
            protocol::UDP,
            0,
            0,
            192,
            0,
            2,
            1,
            192,
            0,
            2,
            2,
        ];
        bytes.extend_from_slice(options);
        let sum = internet(&bytes).to_be_bytes();
        bytes[10] = sum[0];
        bytes[11] = sum[1];
        bytes
    }

    /// A header for `PutIpv4` with `options` taken from the start of the
    /// backing.
    const fn sent_header(options: usize, more_fragments: bool, payload_length: u16) -> Ipv4 {
        Ipv4 {
            traffic_class: 0,
            payload_length,
            identification: 1,
            dont_fragment: false,
            more_fragments,
            fragment_offset: 0,
            ttl: 64,
            protocol: protocol::UDP,
            source: [192, 0, 2, 1],
            destination: [192, 0, 2, 2],
            options: Span {
                start: 0,
                end: options,
            },
        }
    }

    /// Reads a header carrying `options`, padded with End of Option List to
    /// a whole word.
    fn read_with_options(options: &[u8]) -> Result<bool, Error> {
        let bytes = raw_ipv4(&padded(options));
        match same_however_cut(ReadIpv4::new, &bytes) {
            Ok(_) => Ok(true),
            Err(Error::Option) => Ok(false),
            Err(error) => Err(error),
        }
    }

    /// A header with no options, `data` after it and Total Length `total`.
    fn datagram(total: u16, data: &[u8]) -> std::vec::Vec<u8> {
        let mut bytes = raw_ipv4(&[]);
        bytes[2..4].copy_from_slice(&total.to_be_bytes());
        bytes[10] = 0;
        bytes[11] = 0;
        let sum = internet(&bytes).to_be_bytes();
        bytes[10] = sum[0];
        bytes[11] = sum[1];
        bytes.extend_from_slice(data);
        bytes
    }

    #[test]
    fn whole_ipv4_datagrams_hold_their_total_length() -> Result<(), Error> {
        // Total Length 24: the header and four octets of data, then two
        // octets of link padding, which are not the datagram's.
        let whole = datagram(24, &[1, 2, 3, 4, 0, 0]);
        let header = read_ipv4(&whole)?;
        assert_eq!(header.payload_length, 4);
        assert_eq!(header.options, Span { start: 20, end: 20 });
        assert_eq!(read_ipv4(&whole[..24]), Ok(header));
        // RFC 791 3.1: "Total Length is the length of the datagram". Two
        // octets of the four are missing: the datagram is not whole. The
        // header reader alone took it, so a caller that went by its
        // payload length read past the octets it was given.
        let short = &whole[..22];
        let mut reader = ReadIpv4::new();
        for &byte in short {
            reader.byte(byte);
        }
        assert_eq!(
            reader
                .next()
                .map(|fed| fed.map(|fed| fed.found().payload_length)),
            Some(Ok(4))
        );
        assert_eq!(read_ipv4(short), Err(Error::Cut));
        assert_eq!(read_ipv4(&whole[..19]), Err(Error::Cut));
        assert_eq!(read_ipv4(&[]), Err(Error::Cut));
        // A refused header gives its own error, whatever follows it.
        let mut bad = whole;
        bad[0] = 0x65;
        assert_eq!(read_ipv4(&bad), Err(Error::Version));
        Ok(())
    }

    #[test]
    fn ipv4_option_contents_are_checked() -> Result<(), Error> {
        let cases: [(&[u8], bool); 24] = [
            // Record Route (7): one address, pointer at it, past it, or off.
            (&[7, 7, 4, 0, 0, 0, 0], true),
            (&[7, 7, 8, 9, 9, 9, 9], true),
            (&[7, 7, 3, 0, 0, 0, 0], false),
            (&[7, 7, 5, 0, 0, 0, 0], false),
            (&[7, 6, 4, 0, 0, 0], false),
            (&[7, 2], false),
            (&[7, 3, 4], true),
            // Loose (131) and Strict (137) Source Route, two addresses.
            (&[131, 11, 8, 1, 2, 3, 4, 5, 6, 7, 8], true),
            (&[137, 11, 12, 1, 2, 3, 4, 5, 6, 7, 8], true),
            (&[137, 11, 10, 1, 2, 3, 4, 5, 6, 7, 8], false),
            // Internet Timestamp (68): flag 0 entries of four octets.
            (&[68, 12, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0], true),
            (&[68, 12, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0], true),
            (&[68, 12, 13, 0xf0, 0, 0, 0, 0, 0, 0, 0, 0], false),
            (&[68, 12, 13, 0xe0, 0, 0, 0, 0, 0, 0, 0, 0], true),
            (&[68, 12, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0], false),
            (&[68, 12, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0], false),
            (&[68, 12, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0], false),
            // Flags 1 and 3: entries of eight octets.
            (&[68, 12, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0], true),
            (&[68, 12, 5, 3, 0, 0, 0, 0, 0, 0, 0, 0], true),
            (&[68, 8, 5, 1, 0, 0, 0, 0], false),
            (&[68, 3, 5], false),
            // Router Alert (148, RFC 2113): length four.
            (&[148, 4, 0, 0], true),
            (&[148, 6, 0, 0, 0, 0], false),
            // Types with no rule on their contents.
            (&[200, 3, 9, 130, 5, 1, 2, 3, 1, 0, 0, 0], true),
        ];
        for (options, valid) in cases {
            assert!(read_with_options(options)? == valid, "{options:?}");
        }
        Ok(())
    }

    #[test]
    fn ipv4_emitter_refuses_what_may_not_be_sent() -> Result<(), Error> {
        let cases: [(&[u8], bool); 12] = [
            // Each of these "appears at most once in a datagram".
            (&[7, 7, 4, 0, 0, 0, 0, 7, 7, 4, 0, 0, 0, 0], false),
            (&[136, 4, 0, 1, 136, 4, 0, 2], false),
            (&[68, 8, 5, 0, 0, 0, 0, 0, 68, 8, 5, 0, 0, 0, 0, 0], false),
            // Stream ID of another length is no Stream ID.
            (&[136, 5, 0, 0, 0, 136, 5, 0, 0, 0], true),
            // Loose and Strict Source Route together (RFC 1122 3.2.1.8 (c)).
            (&[131, 7, 4, 0, 0, 0, 0, 137, 7, 4, 0, 0, 0, 0], false),
            // Security: length 11 and one of the sixteen levels.
            (&[130, 11, 0xf1, 0x35, 0, 0, 0, 0, 0, 0, 0], true),
            (&[130, 11, 0x12, 0x34, 0, 0, 0, 0, 0, 0, 0], false),
            (&[130, 4, 0, 0], false),
            // Timestamp: full with the overflow count at fifteen, or no room
            // for the next entry, is the next node's to refuse.
            (&[68, 8, 9, 0xf0, 0, 0, 0, 0], true),
            (&[68, 10, 9, 0, 0, 0, 0, 0, 0, 0], true),
            // What a receiver refuses, a sender refuses too.
            (&[7, 7, 5, 0, 0, 0, 0], false),
            (&[148, 6, 0, 0, 0, 0], false),
        ];
        for (options, sent) in cases {
            let backing = padded(options);
            let header = sent_header(backing.len(), false, 0);
            assert!(
                PutIpv4::new(header, &backing).is_ok() == sent,
                "{options:?}"
            );
        }
        for (payload_length, sent) in [(13, false), (16, true)] {
            let header = sent_header(0, true, payload_length);
            assert!(PutIpv4::new(header, &[]).is_ok() == sent);
        }
        Ok(())
    }

    #[test]
    fn ipv4_fields_options_and_payload_boundary_survive_every_cut() -> Result<(), Error> {
        for size in [0, 4, 40] {
            let mut backing = [0; 60];
            if size > 0 {
                *backing.get_mut(20).ok_or(Error::Length)? = 1;
            }
            let header = Ipv4 {
                traffic_class: 255,
                payload_length: 13,
                identification: u16::MAX,
                dont_fragment: true,
                more_fragments: false,
                fragment_offset: 8191,
                ttl: 64,
                protocol: protocol::UDP,
                source: [192, 0, 2, 1],
                destination: [192, 0, 2, 2],
                options: Span {
                    start: 20,
                    end: 20usize.saturating_add(size),
                },
            };
            let bytes = emit_in(PutIpv4::new(header, &backing)?, 1);
            let mut tree = crate::drive::Tree::default();
            assert!(
                fictionet_codec::view::read(&mut ReadIpv4::new(), &bytes, 0, &mut tree)?
                    == bytes.len()
            );
            tree.closed();
            let theirs =
                etherparse::Ipv4HeaderSlice::from_slice(&bytes).map_err(|_| Error::Length)?;
            assert!(
                theirs.source() == header.source
                    && theirs.payload_len().map_err(|_| Error::Length)? == header.payload_length
            );
            assert!(
                same_however_cut(ReadIpv4::new, &bytes)?
                    .into_iter()
                    .all(|fed| fed.found() == header)
            );
            for cut in 1..bytes.len() {
                let mut parser = ReadIpv4::new();
                parser.step(
                    Time(0),
                    &mut Piece::new(bytes.get(..cut).ok_or(Error::Length)?),
                );
                assert!(parser.end().is_err());
            }
            for at in 0..bytes.len() {
                let mut damaged = bytes.clone();
                *damaged.get_mut(at).ok_or(Error::Length)? ^= 1;
                assert!(same_however_cut(ReadIpv4::new, &damaged).is_err());
            }
            let mut joined = bytes.clone();
            joined.extend([7; 13]);
            let mut piece = Piece::new(joined);
            let mut parser = ReadIpv4::new();
            parser.step(Time(0), &mut piece);
            assert!(piece.len() == usize::from(header.payload_length));
        }
        Ok(())
    }

    #[test]
    fn ipv4_option_lengths_padding_version_and_reserved_flag_are_checked() -> Result<(), Error> {
        let header = Ipv4 {
            traffic_class: 0,
            payload_length: 0,
            identification: 0,
            dont_fragment: false,
            more_fragments: false,
            fragment_offset: 0,
            ttl: 1,
            protocol: protocol::UDP,
            source: [0; 4],
            destination: [0; 4],
            options: Span { start: 0, end: 4 },
        };
        for bad in [[2, 1, 0, 0], [2, 5, 0, 0], [1, 1, 1, 2], [0, 0, 0, 1]] {
            assert!(PutIpv4::new(header, &bad).is_err());
        }
        for good in [[2, 4, 0, 0], [1, 1, 0, 0], [0, 0, 0, 0]] {
            let bytes = emit_in(PutIpv4::new(header, &good)?, 1);
            assert!(same_however_cut(ReadIpv4::new, &bytes).is_ok());
        }
        Ok(())
    }

    #[test]
    fn ipv6_header_preserves_values_and_enforces_version_and_field_widths() -> Result<(), Error> {
        for (traffic_class, flow_label) in [(0, 0), (0x2e, 0x12345), (255, 0xfffff)] {
            let header = Ipv6::new(
                traffic_class,
                flow_label,
                65535,
                protocol::UDP,
                255,
                [1; 16],
                [2; 16],
            )?;
            assert_eq!(header.version(), 6);
            assert_eq!(header.traffic_class(), traffic_class);
            assert_eq!(header.flow_label(), flow_label);
            let bytes = header.as_bytes();
            let theirs = etherparse::Ipv6HeaderSlice::from_slice(&bytes)
                .map_err(|_| Error::Cut)?
                .to_header();
            assert_eq!(theirs.traffic_class, traffic_class);
            assert_eq!(theirs.flow_label.value(), flow_label);
            assert_eq!(theirs.payload_length, 65535);
            assert_eq!(theirs.next_header.0, protocol::UDP);
            assert_eq!(theirs.hop_limit, 255);
            assert_eq!(theirs.source, [1; 16]);
            assert_eq!(theirs.destination, [2; 16]);
            let mut joined = std::vec::Vec::from(bytes);
            joined.extend([42; 3]);
            let (found, rest) = Ipv6::parse(&joined)?;
            assert_eq!(found, header);
            assert_eq!(rest, &[42; 3]);
            for cut in 0..bytes.len() {
                assert_eq!(Ipv6::parse(&bytes[..cut]), Err(Error::Cut));
            }
            for version in (0u8..16).filter(|v| *v != 6) {
                let mut other = bytes;
                other[0] = (version << 4) | (other[0] & 15);
                assert_eq!(Ipv6::parse(&other), Err(Error::Version));
            }
        }
        assert_eq!(
            Ipv6::new(0, 0x10_0000, 0, protocol::UDP, 0, [0; 16], [0; 16]),
            Err(Error::Length)
        );
        Ok(())
    }

    #[test]
    fn authentication_alignment_depends_on_the_ip_family() -> Result<(), Error> {
        let backing = [0; 1032];
        for family in [Family::V4, Family::V6] {
            for words in 0u16..=255 {
                let length = usize::from(words)
                    .checked_add(2)
                    .and_then(|n| n.checked_mul(4))
                    .ok_or(Error::Length)?;
                let valid = length >= 12 && (family == Family::V4 || length.is_multiple_of(8));
                let header = Extension::Authentication {
                    next_header: protocol::UDP,
                    spi: u32::MAX,
                    sequence: u32::MAX,
                    icv: Span {
                        start: 12,
                        end: length,
                    },
                };
                let encoded = PutExtension::new(header, &backing, family);
                assert!(encoded.is_ok() == valid);
                let mut bytes = backing.get(..length).ok_or(Error::Length)?.to_vec();
                *bytes.get_mut(1).ok_or(Error::Length)? =
                    u8::try_from(words).map_err(|_| Error::Length)?;
                let parsed = same_however_cut(
                    || ReadExtension::new(ExtensionKind::Authentication, family),
                    &bytes,
                );
                assert!(parsed.is_ok() == valid);
                if let Ok(encoded) = encoded {
                    let bytes = emit_in(encoded, 1);
                    assert!(
                        same_however_cut(
                            || ReadExtension::new(ExtensionKind::Authentication, family),
                            &bytes
                        )?
                        .into_iter()
                        .all(|fed| fed.found() == header)
                    );
                }
                let mut parser = ReadExtension::new(ExtensionKind::Authentication, family);
                parser.step(Time(0), &mut Piece::new(bytes));
                parser.reset();
                let again = [
                    protocol::UDP,
                    u8::try_from(words).map_err(|_| Error::Length)?,
                ];
                parser.step(Time(0), &mut Piece::new(again));
                assert!(parser.next().is_none() == valid);
            }
        }
        Ok(())
    }

    #[test]
    fn extensions_preserve_values_and_spans_at_every_cut_and_leave_payload() -> Result<(), Error> {
        for (kind, header) in extensions() {
            let family = Family::V4;
            let bytes = emit_in(PutExtension::new(header, &[0; 64], family)?, 1);
            let mut tree = crate::drive::Tree::default();
            assert!(
                fictionet_codec::view::read(
                    &mut ReadExtension::new(kind, family),
                    &bytes,
                    0,
                    &mut tree
                )? == bytes.len()
            );
            tree.closed();
            assert!(
                same_however_cut(|| ReadExtension::new(kind, family), &bytes)?
                    .into_iter()
                    .all(|fed| fed.found() == header)
            );
            for cut in 1..bytes.len() {
                let mut parser = ReadExtension::new(kind, family);
                parser.step(
                    Time(0),
                    &mut Piece::new(bytes.get(..cut).ok_or(Error::Length)?),
                );
                assert!(parser.end().is_err());
            }
            let mut joined = bytes.clone();
            joined.extend([255; 11]);
            let mut piece = Piece::new(joined);
            let mut parser = ReadExtension::new(kind, family);
            parser.step(Time(0), &mut piece);
            assert!(piece.len() == 11);
        }
        for kind in [ExtensionKind::HopByHop, ExtensionKind::DestinationOptions] {
            let family = Family::V6;
            assert!(
                same_however_cut(
                    || ReadExtension::new(kind, family),
                    &[17, 0, 0, 0, 0, 0, 2, 1]
                )
                .is_err()
            );
            assert!(
                same_however_cut(
                    || ReadExtension::new(kind, family),
                    &[17, 0, 0, 0, 0, 0, 0, 2]
                )
                .is_err()
            );
        }
        assert!(
            same_however_cut(
                || ReadExtension::new(ExtensionKind::Authentication, Family::V4),
                &[17, 0]
            )
            .is_err()
        );
        Ok(())
    }
}
