//! Messages: IPv4 headers and options (RFC 791), IPv6 headers, Hop-by-Hop,
//! Destination Options, Routing and Fragment headers (RFC 8200), and
//! Authentication headers (RFC 4302). Internet checksums follow RFC 1071.
//! These codecs end at the header boundary. Payload framing, extension
//! ordering, forwarding and reassembly belong to the caller.

use fictionet_codec::view::{Name, Place, Value as ViewValue, View};

use fictionet_codec::emit::{PutBytes, room};
use fictionet_codec::parse::Span;
use fictionet_codec::{Emit, Fed, Parse, layout};

pub mod checksum;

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

/// A reader holding only the IPv4 header, never its payload.
pub struct ReadIpv4 {
    bytes: [u8; 60],
    have: usize,
    length: usize,
    done: bool,
}

impl ReadIpv4 {
    pub const fn new() -> Self {
        Self {
            bytes: [0; 60],
            have: 0,
            length: 20,
            done: false,
        }
    }
}

impl Default for ReadIpv4 {
    fn default() -> Self {
        Self::new()
    }
}

impl Parse for ReadIpv4 {
    type Out<'a> = Ipv4;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Ipv4>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        for &byte in input {
            *self.bytes.get_mut(self.have).ok_or(Error::Length)? = byte;
            self.have = self.have.checked_add(1).ok_or(Error::Length)?;
            used = used.checked_add(1).ok_or(Error::Length)?;
            if self.have == 1 {
                if byte >> 4 != 4 {
                    return Err(Error::Version);
                }
                self.length = usize::from(byte & 15) * 4;
                if self.length < 20 {
                    return Err(Error::Length);
                }
            }
            if self.have != self.length {
                continue;
            }
            let b = &self.bytes;
            let total = usize::from(u16::from_be_bytes([b[2], b[3]]));
            let payload_length = total
                .checked_sub(self.length)
                .and_then(|n| u16::try_from(n).ok())
                .ok_or(Error::Length)?;
            if b[6] & 0x80 != 0 {
                return Err(Error::Reserved);
            }
            let header = b.get(..self.length).ok_or(Error::Length)?;
            if checksum::checksum(header) != 0 {
                return Err(Error::Checksum);
            }
            check_v4_options(header.get(20..).ok_or(Error::Length)?)?;
            let found = Ipv4 {
                traffic_class: b[1],
                payload_length,
                identification: u16::from_be_bytes([b[4], b[5]]),
                dont_fragment: b[6] & 0x40 != 0,
                more_fragments: b[6] & 0x20 != 0,
                fragment_offset: u16::from_be_bytes([b[6] & 0x1f, b[7]]),
                ttl: b[8],
                protocol: b[9],
                source: [b[12], b[13], b[14], b[15]],
                destination: [b[16], b[17], b[18], b[19]],
                options: Span {
                    start: 20,
                    end: self.length,
                },
            };
            self.done = true;
            return Ok((used, Fed::Last(found)));
        }
        Ok((used, Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Ipv4>, Error> {
        if self.done || self.have == 0 {
            Ok(None)
        } else {
            Err(Error::Cut)
        }
    }

    fn reset(&mut self) {
        *self = Self::new();
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("ipv4"), place.at);
        view.field(
            Name::Is("traffic_class"),
            place.at,
            ViewValue::Number(u128::from(found.traffic_class)),
        );
        view.field(
            Name::Is("payload_length"),
            place.at,
            ViewValue::Number(u128::from(found.payload_length)),
        );
        view.field(
            Name::Is("identification"),
            place.at,
            ViewValue::Number(u128::from(found.identification)),
        );
        view.field(
            Name::Is("fragment_offset"),
            place.at,
            ViewValue::Number(u128::from(found.fragment_offset)),
        );
        view.field(
            Name::Is("ttl"),
            place.at,
            ViewValue::Number(u128::from(found.ttl)),
        );
        view.field(
            Name::Is("protocol"),
            place.at,
            ViewValue::Number(u128::from(found.protocol)),
        );
        view.field(
            Name::Is("dont_fragment"),
            place.at,
            ViewValue::Flag(found.dont_fragment),
        );
        view.field(
            Name::Is("more_fragments"),
            place.at,
            ViewValue::Flag(found.more_fragments),
        );
        view.field(
            Name::Is("source"),
            place.at,
            ViewValue::Bytes(&found.source),
        );
        view.field(
            Name::Is("destination"),
            place.at,
            ViewValue::Bytes(&found.destination),
        );
        let span = place.span(found.options);
        view.field(Name::Is("options"), span, place.bytes(span));
        view.close();
    }
}

fn check_v4_options(mut bytes: &[u8]) -> Result<(), Error> {
    while let Some((&kind, rest)) = bytes.split_first() {
        match kind {
            0 => {
                return if rest.iter().all(|b| *b == 0) {
                    Ok(())
                } else {
                    Err(Error::Option)
                };
            }
            1 => bytes = rest,
            _ => {
                let length = usize::from(*rest.first().ok_or(Error::Option)?);
                if length < 2 {
                    return Err(Error::Option);
                }
                bytes = bytes.get(length..).ok_or(Error::Option)?;
            }
        }
    }
    Ok(())
}

/// An emitter holding only the at-most sixty header octets.
pub struct PutIpv4 {
    bytes: [u8; 60],
    length: usize,
    at: usize,
}

impl PutIpv4 {
    pub fn new(header: Ipv4, backing: &[u8]) -> Result<Self, Error> {
        let options = header.options.of(backing).ok_or(Error::Span)?;
        if options.len() > 40 || !options.len().is_multiple_of(4) || header.fragment_offset > 0x1fff
        {
            return Err(Error::Length);
        }
        check_v4_options(options)?;
        let length = 20usize.checked_add(options.len()).ok_or(Error::Length)?;
        let total = length
            .checked_add(usize::from(header.payload_length))
            .and_then(|n| u16::try_from(n).ok())
            .ok_or(Error::Length)?;
        let mut b = [0; 60];
        b[0] = 0x40 | u8::try_from(length / 4).map_err(|_| Error::Length)?;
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
        b.get_mut(20..length)
            .ok_or(Error::Length)?
            .copy_from_slice(options);
        let sum = checksum::checksum(b.get(..length).ok_or(Error::Length)?);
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

layout! {
    /// The version, traffic class and flow label of an IPv6 header.
    pub struct Ipv6Prefix: u32 be {
        version: 4 where (6, else Flaw::Tag),
        traffic_class: 8,
        flow_label: 20,
    }
}

layout! {
    /// The fixed forty-octet IPv6 header. Payload length includes extension
    /// headers. Zero is preserved so a caller can interpret jumbo options.
    pub struct Ipv6 {
        prefix: Ipv6Prefix,
        payload_length: u16 be,
        next_header: u8,
        hop_limit: u8,
        source: [u8; 16],
        destination: [u8; 16],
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

/// A reader that retains only the fixed fields of one extension.
pub struct ReadExtension {
    kind: ExtensionKind,
    bytes: [u8; 12],
    have: usize,
    length: usize,
    option_left: usize,
    option_length: bool,
    done: bool,
}

impl ReadExtension {
    pub const fn new(kind: ExtensionKind) -> Self {
        Self {
            kind,
            bytes: [0; 12],
            have: 0,
            length: 8,
            option_left: 0,
            option_length: false,
            done: false,
        }
    }
}

impl Parse for ReadExtension {
    type Out<'a> = Extension;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Extension>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        for &byte in input {
            if let Some(slot) = self.bytes.get_mut(self.have) {
                *slot = byte;
            }
            self.have = self.have.checked_add(1).ok_or(Error::Length)?;
            used = used.checked_add(1).ok_or(Error::Length)?;
            if self.have == 2 {
                self.length = match self.kind {
                    ExtensionKind::Fragment => 8,
                    ExtensionKind::Authentication => {
                        if byte == 0 {
                            return Err(Error::Length);
                        }
                        (usize::from(byte) + 2) * 4
                    }
                    _ => (usize::from(byte) + 1) * 8,
                };
            }
            if self.have > 2
                && matches!(
                    self.kind,
                    ExtensionKind::HopByHop | ExtensionKind::DestinationOptions
                )
            {
                if self.option_length {
                    self.option_left = usize::from(byte);
                    self.option_length = false;
                    if self.option_left > self.length.saturating_sub(self.have) {
                        return Err(Error::Option);
                    }
                } else if self.option_left != 0 {
                    self.option_left = self.option_left.checked_sub(1).ok_or(Error::Option)?;
                } else if byte != 0 {
                    self.option_length = true;
                }
            }
            if self.have != self.length {
                continue;
            }
            if self.option_length || self.option_left != 0 {
                return Err(Error::Option);
            }
            let b = &self.bytes;
            let next_header = b[0];
            let span = |start| Span {
                start,
                end: self.length,
            };
            let found = match self.kind {
                ExtensionKind::HopByHop => Extension::HopByHop {
                    next_header,
                    options: span(2),
                },
                ExtensionKind::DestinationOptions => Extension::DestinationOptions {
                    next_header,
                    options: span(2),
                },
                ExtensionKind::Routing => Extension::Routing {
                    next_header,
                    routing_type: b[2],
                    segments_left: b[3],
                    data: span(4),
                },
                ExtensionKind::Fragment => Extension::Fragment {
                    next_header,
                    offset: u16::from_be_bytes([b[2], b[3]]) >> 3,
                    more: b[3] & 1 != 0,
                    identification: u32::from_be_bytes([b[4], b[5], b[6], b[7]]),
                },
                ExtensionKind::Authentication => Extension::Authentication {
                    next_header,
                    spi: u32::from_be_bytes([b[4], b[5], b[6], b[7]]),
                    sequence: u32::from_be_bytes([b[8], b[9], b[10], b[11]]),
                    icv: span(12),
                },
            };
            self.done = true;
            return Ok((used, Fed::Last(found)));
        }
        Ok((used, Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Extension>, Error> {
        if self.done || self.have == 0 {
            Ok(None)
        } else {
            Err(Error::Cut)
        }
    }

    fn reset(&mut self) {
        *self = Self::new(self.kind);
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        match found {
            Extension::HopByHop {
                next_header,
                options,
            }
            | Extension::DestinationOptions {
                next_header,
                options,
            } => {
                view.open(Name::Is("options"), place.at);
                view.field(
                    Name::Is("next_header"),
                    place.at,
                    ViewValue::Number(u128::from(*next_header)),
                );
                let span = place.span(*options);
                view.field(Name::Is("options"), span, place.bytes(span));
                view.close();
            }
            Extension::Routing {
                next_header,
                routing_type,
                segments_left,
                data,
            } => {
                view.open(Name::Is("routing"), place.at);
                view.field(
                    Name::Is("next_header"),
                    place.at,
                    ViewValue::Number(u128::from(*next_header)),
                );
                view.field(
                    Name::Is("routing_type"),
                    place.at,
                    ViewValue::Number(u128::from(*routing_type)),
                );
                view.field(
                    Name::Is("segments_left"),
                    place.at,
                    ViewValue::Number(u128::from(*segments_left)),
                );
                let span = place.span(*data);
                view.field(Name::Is("data"), span, place.bytes(span));
                view.close();
            }
            Extension::Fragment {
                next_header,
                offset,
                more,
                identification,
            } => {
                view.open(Name::Is("fragment"), place.at);
                view.field(
                    Name::Is("next_header"),
                    place.at,
                    ViewValue::Number(u128::from(*next_header)),
                );
                view.field(
                    Name::Is("offset"),
                    place.at,
                    ViewValue::Number(u128::from(*offset)),
                );
                view.field(
                    Name::Is("identification"),
                    place.at,
                    ViewValue::Number(u128::from(*identification)),
                );
                view.field(Name::Is("more"), place.at, ViewValue::Flag(*more));
                view.close();
            }
            Extension::Authentication {
                next_header,
                spi,
                sequence,
                icv,
            } => {
                view.open(Name::Is("authentication"), place.at);
                view.field(
                    Name::Is("next_header"),
                    place.at,
                    ViewValue::Number(u128::from(*next_header)),
                );
                view.field(
                    Name::Is("spi"),
                    place.at,
                    ViewValue::Number(u128::from(*spi)),
                );
                view.field(
                    Name::Is("sequence"),
                    place.at,
                    ViewValue::Number(u128::from(*sequence)),
                );
                let span = place.span(*icv);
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

impl<'a> PutExtension<'a> {
    pub fn new(header: Extension, backing: &'a [u8]) -> Result<Self, Error> {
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
        let total = length.checked_add(data.len()).ok_or(Error::Length)?;
        match kind {
            ExtensionKind::Fragment => {}
            ExtensionKind::Authentication => {
                if !total.is_multiple_of(4) {
                    return Err(Error::Length);
                }
                fixed[1] = total
                    .checked_div(4)
                    .and_then(|n| n.checked_sub(2))
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or(Error::Length)?;
            }
            _ => {
                if !total.is_multiple_of(8) {
                    return Err(Error::Length);
                }
                fixed[1] = total
                    .checked_div(8)
                    .and_then(|n| n.checked_sub(1))
                    .and_then(|n| u8::try_from(n).ok())
                    .ok_or(Error::Length)?;
            }
        }
        let mut parser = ReadExtension::new(kind);
        for part in [fixed.get(..length).ok_or(Error::Length)?, data] {
            parser.feed(part)?;
        }
        parser.end()?;
        if matches!(
            kind,
            ExtensionKind::HopByHop | ExtensionKind::DestinationOptions
        ) {
            let mut rest = data;
            while let Some((&tag, after)) = rest.split_first() {
                if tag == 0 {
                    rest = after;
                    continue;
                }
                let (&len, payload) = after.split_first().ok_or(Error::Option)?;
                let (value, after) = payload
                    .split_at_checked(usize::from(len))
                    .ok_or(Error::Option)?;
                if tag == 1 && value.iter().any(|b| *b != 0) {
                    return Err(Error::Reserved);
                }
                rest = after;
            }
        }
        Ok(Self {
            fixed,
            length,
            at: 0,
            data: PutBytes::new(data),
        })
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
    use super::*;
    use crate::drive::{Token, emit_in, same_however_cut};
    use fictionet_codec::layout::Layout;
    use std::vec::Vec;

    fn written<E: Emit>(make: impl Fn() -> E) -> Vec<u8> {
        let bytes = emit_in(make(), 4096);
        for size in [1, 2, 7] {
            assert_eq!(emit_in(make(), size), bytes);
        }
        bytes
    }

    fn v4(options: usize) -> Ipv4 {
        Ipv4 {
            traffic_class: 0xb9,
            payload_length: 513,
            identification: 1234,
            dont_fragment: false,
            more_fragments: true,
            fragment_offset: 17,
            ttl: 31,
            protocol: protocol::UDP,
            source: [192, 0, 2, 1],
            destination: [198, 51, 100, 3],
            options: Span {
                start: 20,
                end: 20 + options,
            },
        }
    }

    #[test]
    fn ip_v4_headers_round_trip_at_every_cut_in_every_room_and_agree_with_etherparse() {
        let mut backing = [1; 60];
        backing[56..].fill(0);
        for length in (0..=40).step_by(4) {
            for (offset, more, dont_fragment, payload_length) in [
                (0, false, true, 0),
                (17, true, false, 513),
                (0x1fff, false, false, 65000),
            ] {
                let header = Ipv4 {
                    fragment_offset: offset,
                    more_fragments: more,
                    dont_fragment,
                    payload_length,
                    ..v4(length)
                };
                let bytes = written(|| PutIpv4::new(header, &backing).expect("header"));
                let (used, parsed) = ReadIpv4::new().feed(&bytes).expect("header");
                assert_eq!(used, bytes.len());
                assert_eq!(parsed, Fed::Last(header));
                same_however_cut(ReadIpv4::new, &bytes, |_, _, out, _, tokens| {
                    tokens.push(Token::Mark(format!("{out:?}")));
                })
                .expect("all cuts");
                let (other, rest) =
                    etherparse::Ipv4Header::from_slice(&bytes).expect("independent header");
                assert!(rest.is_empty());
                assert_eq!(other.source, header.source);
                assert_eq!(other.destination, header.destination);
                assert_eq!(
                    other.dscp.value() << 2 | other.ecn.value(),
                    header.traffic_class
                );
                assert_eq!(other.identification, header.identification);
                assert_eq!(other.dont_fragment, header.dont_fragment);
                assert_eq!(other.more_fragments, header.more_fragments);
                assert_eq!(other.fragment_offset.value(), header.fragment_offset);
                assert_eq!(other.time_to_live, header.ttl);
                assert_eq!(other.protocol.0, header.protocol);
                assert_eq!(
                    &other.options[..],
                    header.options.of(&backing).expect("options")
                );
                assert_eq!(other.header_checksum, other.calc_header_checksum());
                assert_eq!(usize::from(other.ihl()) * 4, bytes.len());
                assert_eq!(
                    usize::from(other.total_len),
                    bytes.len() + usize::from(header.payload_length)
                );
                assert_eq!(other.payload_len().expect("length"), header.payload_length);
                assert_eq!(
                    ReadIpv4::new()
                        .feed(&other.to_bytes())
                        .expect("independent encoding")
                        .1,
                    Fed::Last(header)
                );
            }
        }
    }

    #[test]
    fn ip_v4_checksum_covers_header_options_and_excludes_payload() {
        let backing = [1; 60];
        for length in [0, 4, 40] {
            let header = v4(length);
            let bytes = written(|| PutIpv4::new(header, &backing).expect("header"));
            for at in 0..bytes.len() {
                let mut corrupt = bytes.clone();
                corrupt[at] ^= 1;
                let declared = usize::from(corrupt[0] & 15) * 4;
                corrupt.resize(corrupt.len().max(declared), 0);
                assert!(ReadIpv4::new().feed(&corrupt).is_err());
            }
            let mut packet = bytes.clone();
            packet.extend(vec![0xa5; usize::from(header.payload_length)]);
            let (used, fed) = ReadIpv4::new()
                .feed(&packet)
                .expect("header before payload");
            assert_eq!(used, bytes.len());
            assert_eq!(fed, Fed::Last(header));
        }
    }

    #[test]
    fn ip_v4_version_reserved_flag_lengths_and_option_boundaries_are_checked() {
        let backing = [1; 64];
        for end in [19, 21, 23, 61, usize::MAX] {
            assert!(
                PutIpv4::new(
                    Ipv4 {
                        options: Span { start: 20, end },
                        ..v4(0)
                    },
                    &backing
                )
                .is_err()
            );
        }
        assert!(
            PutIpv4::new(
                Ipv4 {
                    payload_length: u16::MAX,
                    ..v4(0)
                },
                &backing
            )
            .is_err()
        );
        assert!(
            PutIpv4::new(
                Ipv4 {
                    fragment_offset: 0x2000,
                    ..v4(0)
                },
                &backing
            )
            .is_err()
        );
        let header = v4(4);
        let bytes = written(|| PutIpv4::new(header, &backing).expect("header"));
        assert_eq!(bytes[6] & 0x80, 0);
        for first in 0..=u8::MAX {
            if first >> 4 != 4 || first & 15 < 5 {
                assert!(ReadIpv4::new().feed(&[first]).is_err());
            }
        }
        for total in 0..bytes.len() {
            let mut bad = bytes.clone();
            bad[2..4].copy_from_slice(&(total as u16).to_be_bytes());
            assert_eq!(ReadIpv4::new().feed(&bad).err(), Some(Error::Length));
        }
        let mut bad = bytes.clone();
        bad[6] |= 0x80;
        assert_eq!(ReadIpv4::new().feed(&bad).err(), Some(Error::Reserved));
        for option in [[99, 0, 0, 0], [99, 1, 0, 0], [99, 5, 0, 0], [0, 1, 0, 0]] {
            let mut backing = backing;
            backing[20..24].copy_from_slice(&option);
            assert!(PutIpv4::new(header, &backing).is_err());
            let mut bad = bytes.clone();
            bad[20..24].copy_from_slice(&option);
            bad[10..12].fill(0);
            let sum = pnet_packet::util::checksum(&bad, 5);
            bad[10..12].copy_from_slice(&sum.to_be_bytes());
            assert_eq!(ReadIpv4::new().feed(&bad).err(), Some(Error::Option));
        }
        for cut in 1..bytes.len() {
            let mut parser = ReadIpv4::new();
            parser.feed(&bytes[..cut]).expect("prefix");
            assert_eq!(parser.end(), Err(Error::Cut));
        }
    }

    #[test]
    fn ip_v6_headers_round_trip_at_every_cut_in_every_room_and_agree_with_etherparse() {
        for (traffic_class, flow_label, payload_length) in
            [(0, 0, 0), (0xa7, 12345, 513), (255, 0xfffff, u16::MAX)]
        {
            let header = Ipv6 {
                prefix: Ipv6Prefix {
                    version: 6,
                    traffic_class,
                    flow_label,
                },
                payload_length,
                next_header: protocol::UDP,
                hop_limit: 64,
                source: [1; 16],
                destination: [2; 16],
            };
            let bytes = written(|| Ipv6::emitter(&header, &[]).expect("header"));
            assert_eq!(
                Ipv6::parser().feed(&bytes).expect("header").1,
                Fed::Last(header)
            );
            same_however_cut(Ipv6::parser, &bytes, |_, _, out, _, tokens| {
                tokens.push(Token::Mark(format!("{out:?}")));
            })
            .expect("all cuts");
            let (other, rest) =
                etherparse::Ipv6Header::from_slice(&bytes).expect("independent header");
            assert!(rest.is_empty());
            assert_eq!(other.traffic_class, traffic_class as u8);
            assert_eq!(other.flow_label.value(), flow_label);
            assert_eq!(other.payload_length, payload_length);
            assert_eq!(other.next_header.0, header.next_header);
            assert_eq!(other.hop_limit, header.hop_limit);
            assert_eq!(other.source, header.source);
            assert_eq!(other.destination, header.destination);
            assert_eq!(
                Ipv6::parser()
                    .feed(&other.to_bytes())
                    .expect("independent encoding")
                    .1,
                Fed::Last(header)
            );
            for cut in 1..bytes.len() {
                let mut parser = Ipv6::parser();
                parser.feed(&bytes[..cut]).expect("prefix");
                assert!(parser.end().is_err());
            }
        }
        for version in 0..16 {
            if version != 6 {
                assert!(
                    Ipv6Prefix::emitter(
                        &Ipv6Prefix {
                            version,
                            traffic_class: 0,
                            flow_label: 0
                        },
                        &[]
                    )
                    .is_err()
                );
                assert!(
                    Ipv6::parser()
                        .feed(&[(version as u8) << 4, 0, 0, 0])
                        .is_err()
                );
            }
        }
        assert!(
            Ipv6Prefix::emitter(
                &Ipv6Prefix {
                    version: 6,
                    traffic_class: 0,
                    flow_label: 0x100000
                },
                &[]
            )
            .is_err()
        );
    }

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

    #[test]
    fn ip_extensions_round_trip_at_every_cut_in_every_room_and_agree_with_etherparse() {
        let backing = [0; 28];
        for (kind, header) in extensions() {
            let bytes = written(|| PutExtension::new(header, &backing).expect("extension"));
            assert_eq!(
                ReadExtension::new(kind).feed(&bytes).expect("extension"),
                (bytes.len(), Fed::Last(header))
            );
            same_however_cut(
                || ReadExtension::new(kind),
                &bytes,
                |_, _, out, _, tokens| {
                    tokens.push(Token::Mark(format!("{out:?}")));
                },
            )
            .expect("all cuts");
            let independent = match header {
                Extension::Fragment {
                    next_header,
                    offset,
                    more,
                    identification,
                } => {
                    let (other, rest) =
                        etherparse::Ipv6FragmentHeader::from_slice(&bytes).expect("fragment");
                    assert!(rest.is_empty());
                    assert_eq!(other.next_header.0, next_header);
                    assert_eq!(other.fragment_offset.value(), offset);
                    assert_eq!(other.more_fragments, more);
                    assert_eq!(other.identification, identification);
                    other.to_bytes().to_vec()
                }
                Extension::Authentication {
                    next_header,
                    spi,
                    sequence,
                    icv,
                } => {
                    let (other, rest) =
                        etherparse::IpAuthHeader::from_slice(&bytes).expect("authentication");
                    assert!(rest.is_empty());
                    assert_eq!(other.next_header.0, next_header);
                    assert_eq!(other.spi, spi);
                    assert_eq!(other.sequence_number, sequence);
                    assert_eq!(other.raw_icv(), icv.of(&backing).expect("ICV"));
                    assert_eq!((usize::from(bytes[1]) + 2) * 4, bytes.len());
                    other.to_bytes().to_vec()
                }
                _ => {
                    let (other, rest) =
                        etherparse::Ipv6RawExtHeader::from_slice(&bytes).expect("extension");
                    assert!(rest.is_empty());
                    assert_eq!(other.next_header.0, protocol::UDP);
                    assert_eq!((usize::from(bytes[1]) + 1) * 8, bytes.len());
                    assert_eq!(other.payload(), &bytes[2..]);
                    other.to_bytes().to_vec()
                }
            };
            assert_eq!(
                ReadExtension::new(kind)
                    .feed(&independent)
                    .expect("independent encoding")
                    .1,
                Fed::Last(header)
            );
            for cut in 1..bytes.len() {
                let mut parser = ReadExtension::new(kind);
                parser.feed(&bytes[..cut]).expect("prefix");
                assert_eq!(parser.end(), Err(Error::Cut));
            }
        }
    }

    #[test]
    fn ip_extension_lengths_bound_options_and_reserved_fields_are_zero_on_send_ignored_on_read() {
        let mut backing = [0; 28];
        for (kind, header) in extensions() {
            let mut bytes = written(|| PutExtension::new(header, &backing).expect("extension"));
            match kind {
                ExtensionKind::Fragment => {
                    assert_eq!(bytes[1], 0);
                    assert_eq!(bytes[3] & 6, 0);
                    bytes[1] = 255;
                    bytes[3] |= 6;
                    assert_eq!(
                        ReadExtension::new(kind).feed(&bytes).expect("reserved").1,
                        Fed::Last(header)
                    );
                }
                ExtensionKind::Authentication => {
                    assert_eq!(&bytes[2..4], &[0; 2]);
                    bytes[2..4].fill(255);
                    assert_eq!(
                        ReadExtension::new(kind).feed(&bytes).expect("reserved").1,
                        Fed::Last(header)
                    );
                    bytes[1] = 0;
                    assert_eq!(
                        ReadExtension::new(kind).feed(&bytes).err(),
                        Some(Error::Length)
                    );
                }
                ExtensionKind::HopByHop | ExtensionKind::DestinationOptions => {
                    let last = bytes.len() - 1;
                    bytes[last] = 99;
                    assert_eq!(
                        ReadExtension::new(kind).feed(&bytes).err(),
                        Some(Error::Option)
                    );
                    bytes[last] = 0;
                    bytes[2] = 99;
                    bytes[3] = 255;
                    assert_eq!(
                        ReadExtension::new(kind).feed(&bytes).err(),
                        Some(Error::Option)
                    );
                    bytes[2] = 1;
                    bytes[3] = (bytes.len() - 4) as u8;
                    bytes[4] = 1;
                    assert!(ReadExtension::new(kind).feed(&bytes).is_ok());
                    backing[..bytes.len()].copy_from_slice(&bytes);
                    assert!(PutExtension::new(header, &backing).is_err());
                    backing.fill(0);
                }
                ExtensionKind::Routing => {}
            }
        }
        for end in [0, 7, 9, 2049, usize::MAX] {
            assert!(
                PutExtension::new(
                    Extension::HopByHop {
                        next_header: 17,
                        options: Span { start: 2, end }
                    },
                    &backing
                )
                .is_err()
            );
        }
        assert!(
            PutExtension::new(
                Extension::Fragment {
                    next_header: 17,
                    offset: 8192,
                    more: false,
                    identification: 0
                },
                &[]
            )
            .is_err()
        );
    }
}
