//! PrivateKeyInfo and OneAsymmetricKey (RFC 5208 section 5 and RFC 5958
//! section 2), ECPrivateKey (RFC 5915 section 3), RSAPrivateKey and
//! OtherPrimeInfo (RFC 8017 appendix A.1.2), and the Ed25519 CurvePrivateKey
//! octet string (RFC 8410 section 7 and RFC 8032 section 5.1.5).
//!
//! Fields are spans of complete DER elements. Ed25519's seed span excludes
//! its octet string header. Optional absent fields are empty spans. Private
//! key octets in PKCS#8 are opaque: feed their contents to the appropriate
//! inner key parser. Algorithm identifiers and attributes retain their order.
//! EC parameters may come from the enclosing PKCS#8 algorithm identifier;
//! when present in ECPrivateKey, only named P-256 and P-384 are supported.
//! This is syntax validation; key arithmetic belongs to the crypto engine.

use crate::asn1::{self, Header, Length, Rules, Tag};
use crate::x509::oid;
use fictionet_codec::emit::{PutBytes, room};
use fictionet_codec::parse::{Span, rest};
use fictionet_codec::view::{Name, Place, Show, Value, View};
use fictionet_codec::{Emit, Fed, Parse};

/// The fixed prefix of the Ed25519 PKCS#8 form without a public key.
pub const ED25519_PKCS8_V1: [u8; 16] = [
    0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Der(asn1::Error),
    Shape,
    Version,
    Algorithm,
    Length,
    Integer,
    Bits,
}

impl From<asn1::Error> for Error {
    fn from(error: asn1::Error) -> Self {
        Self::Der(error)
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, out: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(out, "malformed private key: {self:?}")
    }
}
impl core::error::Error for Error {}

/// Schema nodes, also used to identify packet view events.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    PrivateKeyInfo,
    EcPrivateKey,
    RsaPrivateKey,
    OtherPrimeInfo,
    Ed25519PrivateKey,
    AlgorithmIdentifier,
    Attributes,
    Attribute,
    AttributeValues,
    OtherPrimeInfos,
    Parameters,
    PublicKey,
    Version,
    Integer,
    Octets,
    Oid,
    Null,
    Bits,
    ImplicitBits,
    Raw,
}

/// Header and close spans count from the message start. Content spans
/// count from the input of the feed that returned them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    Open {
        kind: Kind,
        name: &'static str,
        header: Header,
        span: Span,
    },
    Contents {
        kind: Kind,
        span: Span,
    },
    Close {
        kind: Kind,
        span: Span,
        fields: [Span; 10],
    },
}

macro_rules! message {
    ($name:ident, $tag:expr, $($field:ident : $slot:literal),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $name { $(pub $field: Span),+ }

        impl $name {
            pub fn parser() -> Get { Get::new(Kind::$name) }

            pub fn found(event: Event) -> Option<Self> {
                match event {
                    Event::Close { kind: Kind::$name, fields, .. } =>
                        Some(Self { $($field: *fields.get($slot)?),+ }),
                    _ => None,
                }
            }

            pub fn emitter<'a>(&self, source: &'a [u8]) -> Result<Put<'a>, Error> {
                let mut parts = [&[][..]; 10];
                let mut count = 0usize;
                $(
                    *parts.get_mut(count).ok_or(Error::Length)? =
                        self.$field.of(source).ok_or(Error::Shape)?;
                    count = count.checked_add(1).ok_or(Error::Length)?;
                )+
                Put::new(Kind::$name, $tag, parts, count)
            }
        }
    };
}

message!(PrivateKeyInfo, Tag::SEQUENCE,
    version:0, algorithm:1, private_key:2, attributes:3, public_key:4);
message!(EcPrivateKey, Tag::SEQUENCE,
    version:0, private_key:1, parameters:2, public_key:3);
message!(RsaPrivateKey, Tag::SEQUENCE,
    version:0, modulus:1, public_exponent:2, private_exponent:3,
    prime_one:4, prime_two:5, exponent_one:6, exponent_two:7,
    coefficient:8, other_prime_infos:9);
message!(OtherPrimeInfo, Tag::SEQUENCE, prime:0, exponent:1, coefficient:2);
message!(Ed25519PrivateKey, Tag::OCTET_STRING, seed:0);

impl Kind {
    fn tag(self) -> Option<Tag> {
        use Kind::*;
        Some(match self {
            PrivateKeyInfo | EcPrivateKey | RsaPrivateKey | OtherPrimeInfo
            | AlgorithmIdentifier | Attribute | OtherPrimeInfos => Tag::SEQUENCE,
            Attributes | Parameters => Tag::context(0).as_constructed(),
            PublicKey => Tag::context(1).as_constructed(),
            AttributeValues => Tag::SET,
            Version | Integer => Tag::INTEGER,
            Ed25519PrivateKey | Octets => Tag::OCTET_STRING,
            Oid => Tag::OID,
            Null => Tag::NULL,
            Bits => Tag::BIT_STRING,
            ImplicitBits => Tag::context(1),
            Raw => return None,
        })
    }

    fn name(self) -> &'static str {
        use Kind::*;
        match self {
            PrivateKeyInfo => "private key info",
            EcPrivateKey => "EC private key",
            RsaPrivateKey => "RSA private key",
            OtherPrimeInfo => "other prime info",
            Ed25519PrivateKey => "Ed25519 seed",
            AlgorithmIdentifier => "algorithm identifier",
            Attributes => "attributes",
            Attribute => "attribute",
            AttributeValues => "attribute values",
            OtherPrimeInfos => "other prime infos",
            Parameters => "parameters",
            PublicKey => "public key",
            Version => "version",
            Integer => "integer",
            Octets => "octets",
            Oid => "object identifier",
            Null => "null",
            Bits | ImplicitBits => "public key bits",
            Raw => "value",
        }
    }

    fn field(self, slot: usize) -> &'static str {
        use Kind::*;
        let names: &[&str] = match self {
            PrivateKeyInfo => &[
                "version",
                "algorithm",
                "private key",
                "attributes",
                "public key",
            ],
            EcPrivateKey => &["version", "private key", "parameters", "public key"],
            RsaPrivateKey => &[
                "version",
                "modulus",
                "public exponent",
                "private exponent",
                "prime one",
                "prime two",
                "exponent one",
                "exponent two",
                "coefficient",
                "other prime infos",
            ],
            OtherPrimeInfo => &["prime", "exponent", "coefficient"],
            AlgorithmIdentifier => &["algorithm", "parameters"],
            Attribute => &["type", "values"],
            _ => &[],
        };
        match names.get(slot) {
            Some(name) => name,
            None => "value",
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Frame {
    kind: Kind,
    fields: [Span; 10],
    next: usize,
    slot: usize,
    version: u8,
    first: u8,
    nonzero: bool,
    length: usize,
    prefix: [u8; 16],
    algorithm: u8,
    curve_len: usize,
}

impl Frame {
    const fn new(kind: Kind, slot: usize) -> Self {
        Self {
            kind,
            fields: [Span::EMPTY; 10],
            next: 0,
            slot,
            version: 0,
            first: 0,
            nonzero: false,
            length: 0,
            prefix: [0; 16],
            algorithm: 0,
            curve_len: 0,
        }
    }

    fn child(&mut self, tag: Tag) -> Result<(Kind, usize), Error> {
        use Kind::*;
        let (kind, slot) = match (self.kind, self.next) {
            (PrivateKeyInfo | EcPrivateKey | RsaPrivateKey, 0) => (Version, 0),
            (PrivateKeyInfo, 1) => (AlgorithmIdentifier, 1),
            (PrivateKeyInfo, 2) => (Octets, 2),
            (PrivateKeyInfo, 3) if tag == Tag::context(0).as_constructed() => (Attributes, 3),
            (PrivateKeyInfo, 3 | 4) => (ImplicitBits, 4),
            (EcPrivateKey, 1) => (Octets, 1),
            (EcPrivateKey, 2) if tag == Tag::context(0).as_constructed() => (Parameters, 2),
            (EcPrivateKey, 2 | 3) => (PublicKey, 3),
            (RsaPrivateKey, slot @ 1..=8) => (Integer, slot),
            (RsaPrivateKey, 9) => (OtherPrimeInfos, 9),
            (OtherPrimeInfo, slot @ 0..=2) => (Integer, slot),
            (AlgorithmIdentifier, 0) => (Oid, 0),
            (AlgorithmIdentifier, 1) => (if self.algorithm == 1 { Null } else { Oid }, 1),
            (Parameters, 0) => (Oid, 0),
            (PublicKey, 0) => (Bits, 0),
            (Attributes, _) => (Attribute, 0),
            (Attribute, 0) => (Oid, 0),
            (Attribute, 1) => (AttributeValues, 1),
            (AttributeValues | Raw, _) => (Raw, 0),
            (OtherPrimeInfos, _) => (OtherPrimeInfo, 0),
            _ => return Err(Error::Shape),
        };
        if kind.tag().is_some_and(|wanted| tag != wanted) {
            return Err(Error::Shape);
        }
        self.next = slot.checked_add(1).ok_or(Error::Length)?;
        Ok((kind, slot))
    }

    fn bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        if matches!(
            self.kind,
            Kind::Integer | Kind::Version | Kind::Bits | Kind::ImplicitBits
        ) && self.length == 0
            && let Some(&first) = bytes.first()
        {
            self.first = first;
        }
        if matches!(self.kind, Kind::Oid | Kind::Bits)
            && let Some(tail) = self.prefix.get_mut(self.length..)
        {
            let count = tail.len().min(bytes.len());
            tail.get_mut(..count)
                .ok_or(Error::Length)?
                .copy_from_slice(bytes.get(..count).ok_or(Error::Length)?);
        }
        if self.kind == Kind::Integer {
            self.nonzero |= bytes.iter().any(|&byte| byte != 0);
        }
        self.length = self.length.checked_add(bytes.len()).ok_or(Error::Length)?;
        Ok(())
    }

    fn finish(&mut self) -> Result<(), Error> {
        use Kind::*;
        let has = |slot: usize| self.fields.get(slot).is_some_and(|span| !span.is_empty());
        match self.kind {
            PrivateKeyInfo => {
                if !has(2) {
                    return Err(Error::Shape);
                }
                if (self.version == 1) != has(4) {
                    return Err(Error::Version);
                }
            }
            EcPrivateKey => {
                if !has(1) {
                    return Err(Error::Shape);
                }
                let size = self.fields.get(1).ok_or(Error::Shape)?.len();
                if !matches!(size, 34 | 50)
                    || (self.curve_len != 0 && size != self.curve_len.saturating_add(2))
                {
                    return Err(Error::Length);
                }
            }
            RsaPrivateKey => {
                if !has(8) {
                    return Err(Error::Shape);
                }
                if (self.version == 1) != has(9) {
                    return Err(Error::Version);
                }
            }
            OtherPrimeInfo if self.next != 3 => return Err(Error::Shape),
            AlgorithmIdentifier => {
                if self.algorithm == 0 || self.next != if self.algorithm == 3 { 1 } else { 2 } {
                    return Err(Error::Algorithm);
                }
            }
            Parameters | PublicKey if self.next != 1 => return Err(Error::Shape),
            Attribute if self.next != 2 => return Err(Error::Shape),
            AttributeValues | OtherPrimeInfos if self.next == 0 => return Err(Error::Shape),
            Ed25519PrivateKey if self.length != 32 => return Err(Error::Length),
            Version => {
                if self.length != 1 || self.first > 1 {
                    return Err(Error::Version);
                }
            }
            Integer if self.first & 128 != 0 || !self.nonzero => return Err(Error::Integer),
            Bits | ImplicitBits => {
                if self.length < 2 || self.first != 0 {
                    return Err(Error::Bits);
                }
            }
            _ => {}
        }
        Ok(())
    }
}

/// A streaming DER schema parser. Payload is never retained.
#[derive(Clone, Debug)]
pub struct Get {
    root: Kind,
    der: asn1::Value,
    frames: [Frame; asn1::MAX_DEPTH],
    depth: usize,
    position: usize,
    done: bool,
}

impl Get {
    fn new(root: Kind) -> Self {
        Self {
            root,
            der: asn1::Value::new(Rules::Der),
            frames: [Frame::new(Kind::Raw, 0); asn1::MAX_DEPTH],
            depth: 0,
            position: 0,
            done: false,
        }
    }

    fn close(&mut self, span: Span, depth: usize) -> Result<Frame, Error> {
        self.depth = self.depth.checked_sub(1).ok_or(Error::Shape)?;
        if self.depth != depth {
            return Err(Error::Shape);
        }
        let mut frame = *self.frames.get(depth).ok_or(Error::Shape)?;
        frame.finish()?;
        if depth == 0 && frame.kind == Kind::Ed25519PrivateKey {
            *frame.fields.get_mut(0).ok_or(Error::Shape)? = Span {
                start: span.end.checked_sub(frame.length).ok_or(Error::Length)?,
                end: span.end,
            };
        }
        if let Some(parent) = depth.checked_sub(1).and_then(|at| self.frames.get_mut(at)) {
            *parent.fields.get_mut(frame.slot).ok_or(Error::Shape)? = span;
            match frame.kind {
                Kind::Version => {
                    parent.version = frame.first;
                    if parent.kind == Kind::EcPrivateKey && frame.first != 1 {
                        return Err(Error::Version);
                    }
                }
                Kind::Oid => {
                    if parent.kind == Kind::AlgorithmIdentifier && frame.slot == 0 {
                        let bytes = frame.prefix.get(..frame.length).ok_or(Error::Algorithm)?;
                        parent.algorithm = if bytes == oid::RSA_ENCRYPTION {
                            1
                        } else if bytes == oid::EC_PUBLIC_KEY {
                            2
                        } else if bytes == oid::ED25519 {
                            3
                        } else {
                            return Err(Error::Algorithm);
                        };
                    } else if parent.kind == Kind::Parameters
                        || parent.kind == Kind::AlgorithmIdentifier && frame.slot == 1
                    {
                        let bytes = frame.prefix.get(..frame.length).ok_or(Error::Algorithm)?;
                        parent.curve_len = if bytes == oid::PRIME256V1 {
                            32
                        } else if bytes == oid::SECP384R1 {
                            48
                        } else {
                            return Err(Error::Algorithm);
                        };
                    }
                }
                Kind::Parameters => parent.curve_len = frame.curve_len,
                Kind::Bits if parent.kind == Kind::PublicKey => {
                    parent.length = frame.length;
                    parent.first = *frame.prefix.get(1).ok_or(Error::Bits)?;
                }
                Kind::PublicKey if parent.kind == Kind::EcPrivateKey => {
                    let width = parent
                        .fields
                        .get(1)
                        .ok_or(Error::Shape)?
                        .len()
                        .checked_sub(2)
                        .ok_or(Error::Length)?;
                    let wanted = match frame.first {
                        2 | 3 => width.checked_add(2),
                        4 => width.checked_mul(2).and_then(|n| n.checked_add(2)),
                        _ => return Err(Error::Bits),
                    }
                    .ok_or(Error::Length)?;
                    if frame.length != wanted {
                        return Err(Error::Length);
                    }
                }
                _ => {}
            }
        }
        Ok(frame)
    }
}

impl Parse for Get {
    type Out<'a> = Event;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Event>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let (used, event) = self.der.feed(input)?;
        self.position = self.position.checked_add(used).ok_or(Error::Length)?;
        let last = event.is_last();
        let event = match event.found() {
            Some(asn1::Event::Header {
                header,
                span,
                depth,
            }) => {
                if depth != self.depth {
                    return Err(Error::Shape);
                }
                let (kind, slot, name) = if let Some(parent) = depth.checked_sub(1) {
                    let parent = self.frames.get_mut(parent).ok_or(Error::Shape)?;
                    let (kind, slot) = parent.child(header.tag)?;
                    (
                        kind,
                        slot,
                        if matches!(parent.kind, Kind::Attributes | Kind::OtherPrimeInfos) {
                            kind.name()
                        } else {
                            parent.kind.field(slot)
                        },
                    )
                } else {
                    if self.root.tag().is_some_and(|tag| header.tag != tag) {
                        return Err(Error::Shape);
                    }
                    (self.root, 0, self.root.name())
                };
                *self.frames.get_mut(depth).ok_or(Error::Shape)? = Frame::new(kind, slot);
                self.depth = self.depth.checked_add(1).ok_or(Error::Length)?;
                Event::Open {
                    kind,
                    name,
                    header,
                    span,
                }
            }
            Some(asn1::Event::Contents(span)) => {
                let top = self.depth.checked_sub(1).ok_or(Error::Shape)?;
                let frame = self.frames.get_mut(top).ok_or(Error::Shape)?;
                frame.bytes(span.of(input).ok_or(Error::Shape)?)?;
                Event::Contents {
                    kind: frame.kind,
                    span,
                }
            }
            Some(asn1::Event::End { span, depth, .. }) => {
                let frame = self.close(span, depth)?;
                Event::Close {
                    kind: frame.kind,
                    span,
                    fields: frame.fields,
                }
            }
            None => return Ok((used, Fed::Nothing)),
        };
        self.done = last;
        Ok((
            used,
            if last {
                Fed::Last(event)
            } else {
                Fed::More(event)
            },
        ))
    }

    fn end(&mut self) -> Result<Option<Event>, Error> {
        self.der.end()?;
        if self.position != 0 && !self.done {
            return Err(Error::Der(asn1::Error::Truncated));
        }
        Ok(None)
    }

    fn reset(&mut self) {
        self.der.reset();
        self.depth = 0;
        self.position = 0;
        self.done = false;
    }
}

impl Show for Get {
    fn show<V: View>(&self, event: &Event, place: Place<'_>, view: &mut V) {
        let base = place.at.end.saturating_sub(self.position);
        let shift = |span: Span| Span {
            start: base.saturating_add(span.start),
            end: base.saturating_add(span.end),
        };
        match *event {
            Event::Open {
                name, header, span, ..
            } => {
                let Length::Definite(length) = header.length else {
                    return;
                };
                let at = shift(span);
                view.open(
                    Name::Is(name),
                    Span {
                        start: at.start,
                        end: at.end.saturating_add(length),
                    },
                );
                let width = if length < 128 {
                    1
                } else {
                    1usize.saturating_add(
                        (usize::BITS.saturating_sub(length.leading_zeros()) as usize).div_ceil(8),
                    )
                };
                let cut = at.end.saturating_sub(width).max(at.start);
                let tag = Span {
                    start: at.start,
                    end: cut,
                };
                view.field(Name::Is("tag"), tag, place.bytes(tag));
                view.field(
                    Name::Is("length"),
                    Span {
                        start: cut,
                        end: at.end,
                    },
                    Value::Number(length as u128),
                );
            }
            Event::Contents { span, .. } => {
                let at = place.span(span);
                view.field(Name::Is("contents"), at, place.bytes(at));
            }
            Event::Close { .. } => view.close(),
        }
    }
}

/// An emitter borrowing encoded fields, with the outer length derived.
#[derive(Clone, Debug)]
pub struct Put<'a> {
    header: asn1::PutHeader,
    parts: [&'a [u8]; 10],
    count: usize,
    next: usize,
    offset: usize,
}

impl<'a> Put<'a> {
    fn new(kind: Kind, tag: Tag, parts: [&'a [u8]; 10], count: usize) -> Result<Self, Error> {
        let length = parts
            .get(..count)
            .ok_or(Error::Length)?
            .iter()
            .try_fold(0usize, |n, part| {
                n.checked_add(part.len()).ok_or(Error::Length)
            })?;
        let mut header = Header {
            tag,
            length: Length::Definite(length),
        }
        .emitter(Rules::Der)?;
        let mut encoded = [0; asn1::HEADER_ROOM];
        let (used, done) = header.emit(&mut encoded);
        if !done {
            return Err(Error::Length);
        }
        let mut parser = Get::new(kind);
        let mut last = false;
        for mut part in core::iter::once(encoded.get(..used).ok_or(Error::Length)?)
            .chain(parts.get(..count).ok_or(Error::Length)?.iter().copied())
        {
            while !part.is_empty() {
                if last {
                    return Err(Error::Shape);
                }
                let (used, fed) = parser.feed(part)?;
                last = fed.is_last();
                if used == 0 && fed == Fed::Nothing {
                    return Err(Error::Shape);
                }
                part = part.get(used..).ok_or(Error::Shape)?;
            }
        }
        while !last {
            let (_, fed) = parser.feed(&[])?;
            if fed == Fed::Nothing {
                return Err(Error::Shape);
            }
            last = fed.is_last();
        }
        Ok(Self {
            header: Header {
                tag,
                length: Length::Definite(length),
            }
            .emitter(Rules::Der)?,
            parts,
            count,
            next: 0,
            offset: 0,
        })
    }
}

impl Emit for Put<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let (mut used, done) = self.header.emit(out);
        if !done {
            return (used, false);
        }
        while self.next < self.count {
            let Some(part) = self.parts.get(self.next) else {
                return (used, true);
            };
            let mut bytes = PutBytes::new(rest(part, self.offset));
            let (written, done) = bytes.emit(room(out, used));
            used = used.saturating_add(written);
            self.offset = self.offset.saturating_add(written);
            if !done {
                return (used, false);
            }
            self.next = self.next.saturating_add(1);
            self.offset = 0;
        }
        (used, true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Kept, Token, Tree, emit_in, same_however_cut};
    use der::{Decode, Encode};

    fn tlv(tag: Tag, parts: &[&[u8]]) -> Vec<u8> {
        let length = parts.iter().map(|part| part.len()).sum();
        let mut bytes = emit_in(
            Header {
                tag,
                length: Length::Definite(length),
            }
            .emitter(Rules::Der)
            .unwrap(),
            7,
        );
        for part in parts {
            bytes.extend_from_slice(part);
        }
        bytes
    }

    fn integer(number: u8) -> Vec<u8> {
        tlv(Tag::INTEGER, &[&[number]])
    }
    fn octets(bytes: &[u8]) -> Vec<u8> {
        tlv(Tag::OCTET_STRING, &[bytes])
    }
    fn oid_bytes(bytes: &[u8]) -> Vec<u8> {
        tlv(Tag::OID, &[bytes])
    }
    fn sequence(parts: &[&[u8]]) -> Vec<u8> {
        tlv(Tag::SEQUENCE, parts)
    }

    fn algorithm(oid: &[u8], parameter: &[u8]) -> Vec<u8> {
        sequence(&[&oid_bytes(oid), parameter])
    }

    fn source(tag: Tag, parts: &[&[u8]]) -> (Vec<u8>, [Span; 10]) {
        let bytes = tlv(tag, parts);
        let mut at = bytes.len() - parts.iter().map(|part| part.len()).sum::<usize>();
        let mut fields = [Span::EMPTY; 10];
        for (slot, part) in parts.iter().enumerate() {
            if !part.is_empty() {
                fields[slot] = Span {
                    start: at,
                    end: at + part.len(),
                };
            }
            at += part.len();
        }
        (bytes, fields)
    }

    fn note(_: &Get, input: &[u8], event: Event, _: bool, out: &mut Vec<Token>) {
        match event {
            Event::Contents { span, .. } => out.push(Token::Data(span.of(input).unwrap().to_vec())),
            event => out.push(Token::Mark(format!("{event:?}"))),
        }
    }

    fn read(kind: Kind, bytes: &[u8]) -> Result<Event, Error> {
        let mut parser = Get::new(kind);
        let mut tail = bytes;
        loop {
            let (used, fed) = parser.feed(tail)?;
            tail = &tail[used..];
            if let Fed::Last(event) = fed {
                assert!(tail.is_empty());
                assert!(matches!(parser.feed(bytes), Ok((0, Fed::Nothing))));
                assert_eq!(parser.end(), Ok(None));
                return Ok(event);
            }
            if used == 0 && fed == Fed::Nothing {
                parser.end()?;
                return Err(Error::Shape);
            }
        }
    }

    fn count_nodes(kind: Kind, bytes: &[u8], wanted: Kind) -> usize {
        let mut parser = Get::new(kind);
        let mut tail = bytes;
        let mut count = 0;
        loop {
            let (used, fed) = parser.feed(tail).unwrap();
            tail = &tail[used..];
            if matches!(fed, Fed::More(Event::Open { kind, .. }) if kind == wanted) {
                count += 1;
            }
            if fed.is_last() {
                return count;
            }
            assert!(used != 0 || fed != Fed::Nothing);
        }
    }

    fn view(kind: Kind, bytes: &[u8]) {
        let mut tree = Tree::default();
        let used = fictionet_codec::view::read(&mut Get::new(kind), bytes, 0, &mut tree).unwrap();
        assert_eq!(used, bytes.len());
        tree.closed();
        tree.covers(Span {
            start: 0,
            end: bytes.len(),
        });
        for leaf in tree
            .leaves
            .iter()
            .filter(|leaf| leaf.path.last() == Some(&Name::Is("length")))
        {
            let parent = &leaf.path[..leaf.path.len() - 1];
            let end = tree
                .groups
                .iter()
                .find(|(path, span)| {
                    path == parent && span.start <= leaf.span.start && leaf.span.end <= span.end
                })
                .unwrap()
                .1
                .end;
            assert_eq!(leaf.value, Kept::Number((end - leaf.span.end) as u128));
        }
    }

    macro_rules! round {
        ($message:ident, $tag:expr; $($field:ident => $part:expr),+ $(,)?) => {{
            let parts: &[&[u8]] = &[$($part),+];
            let (source, fields) = source($tag, parts);
            let mut spans = fields.into_iter();
            let value = $message { $($field: { let _ = stringify!($field); spans.next().unwrap() }),+ };
            let whole = emit_in(value.emitter(&source).unwrap(), 4096);
            for size in [1, 2, 7] {
                assert_eq!(emit_in(value.emitter(&source).unwrap(), size), whole);
            }
            let parsed = $message::found(read(Kind::$message, &whole).unwrap()).unwrap();
            assert_eq!(parsed, value);
            $(assert_eq!(parsed.$field.of(&whole), value.$field.of(&source));)+
            same_however_cut($message::parser, &whole, note).unwrap();
            view(Kind::$message, &whole);
            whole
        }};
    }

    fn ec_parts(width: usize, parameters: bool, point: Option<u8>) -> [Vec<u8>; 4] {
        let scalar: Vec<_> = (0..width).map(|n| n as u8 + 1).collect();
        let curve = if width == 32 {
            oid::PRIME256V1
        } else {
            oid::SECP384R1
        };
        let public = match point {
            Some(form) => {
                let mut bytes = vec![0, form];
                bytes.extend(vec![7; if form == 4 { width * 2 } else { width }]);
                tlv(
                    Tag::context(1).as_constructed(),
                    &[&tlv(Tag::BIT_STRING, &[&bytes])],
                )
            }
            None => Vec::new(),
        };
        [
            integer(1),
            octets(&scalar),
            if parameters {
                tlv(Tag::context(0).as_constructed(), &[&oid_bytes(curve)])
            } else {
                Vec::new()
            },
            public,
        ]
    }

    fn rsa_parts(multi: bool, width: usize) -> [Vec<u8>; 10] {
        let modulus = vec![0x33; width];
        [
            integer(u8::from(multi)),
            tlv(Tag::INTEGER, &[&modulus]),
            integer(3),
            integer(7),
            integer(11),
            integer(13),
            integer(5),
            integer(7),
            integer(6),
            if multi {
                sequence(&[&sequence(&[&integer(17), &integer(3), &integer(5)])])
            } else {
                Vec::new()
            },
        ]
    }

    #[test]
    fn keys_ed25519_seed_roundtrips_without_retaining_input() {
        for seed in [[0; 32], [7; 32], [255; 32]] {
            let whole = round!(Ed25519PrivateKey, Tag::OCTET_STRING; seed => &seed);
            let theirs = der::asn1::OctetStringRef::from_der(&whole).unwrap();
            let ours =
                Ed25519PrivateKey::found(read(Kind::Ed25519PrivateKey, &whole).unwrap()).unwrap();
            assert_eq!(ours.seed.of(&whole).unwrap(), theirs.as_bytes());
        }
    }

    #[test]
    fn keys_ec_fields_roundtrip_with_both_curves_and_point_forms() {
        for width in [32, 48] {
            for parameters in [false, true] {
                for point in [None, Some(2), Some(3), Some(4)] {
                    let parts = ec_parts(width, parameters, point);
                    let whole = round!(EcPrivateKey, Tag::SEQUENCE;
                        version => &parts[0], private_key => &parts[1],
                        parameters => &parts[2], public_key => &parts[3]);
                    let theirs = sec1::EcPrivateKey::from_der(&whole).unwrap();
                    let ours =
                        EcPrivateKey::found(read(Kind::EcPrivateKey, &whole).unwrap()).unwrap();
                    assert_eq!(
                        der::asn1::OctetStringRef::from_der(ours.private_key.of(&whole).unwrap())
                            .unwrap()
                            .as_bytes(),
                        theirs.private_key
                    );
                    assert_eq!(ours.parameters.is_empty(), theirs.parameters.is_none());
                    assert_eq!(ours.public_key.is_empty(), theirs.public_key.is_none());
                    assert_eq!(
                        theirs
                            .parameters
                            .map(|p| p.named_curve().unwrap().as_bytes().to_vec()),
                        if parameters {
                            Some(
                                if width == 32 {
                                    oid::PRIME256V1
                                } else {
                                    oid::SECP384R1
                                }
                                .to_vec(),
                            )
                        } else {
                            None
                        }
                    );
                    if let Some(public) = theirs.public_key {
                        let outer =
                            der::asn1::AnyRef::from_der(ours.public_key.of(&whole).unwrap())
                                .unwrap();
                        let bits = der::asn1::BitStringRef::from_der(outer.value()).unwrap();
                        assert_eq!(bits.as_bytes(), Some(public));
                    }
                }
            }
        }
    }

    #[test]
    fn keys_rsa_fields_roundtrip_with_two_or_more_primes() {
        for multi in [false, true] {
            for width in [1, 128, 256] {
                let p = rsa_parts(multi, width);
                let whole = round!(RsaPrivateKey, Tag::SEQUENCE;
                    version => &p[0], modulus => &p[1], public_exponent => &p[2], private_exponent => &p[3],
                    prime_one => &p[4], prime_two => &p[5], exponent_one => &p[6], exponent_two => &p[7],
                    coefficient => &p[8], other_prime_infos => &p[9]);
                let theirs = pkcs1::RsaPrivateKey::from_der(&whole).unwrap();
                let ours =
                    RsaPrivateKey::found(read(Kind::RsaPrivateKey, &whole).unwrap()).unwrap();
                for (span, number) in [
                    (ours.modulus, theirs.modulus),
                    (ours.public_exponent, theirs.public_exponent),
                    (ours.private_exponent, theirs.private_exponent),
                    (ours.prime_one, theirs.prime1),
                    (ours.prime_two, theirs.prime2),
                    (ours.exponent_one, theirs.exponent1),
                    (ours.exponent_two, theirs.exponent2),
                    (ours.coefficient, theirs.coefficient),
                ] {
                    assert_eq!(
                        der::asn1::UintRef::from_der(span.of(&whole).unwrap()).unwrap(),
                        number
                    );
                }
                assert_eq!(
                    ours.other_prime_infos.is_empty(),
                    theirs.other_prime_infos.is_none()
                );
                if let Some(extra) = theirs.other_prime_infos {
                    let count = count_nodes(Kind::RsaPrivateKey, &whole, Kind::OtherPrimeInfo);
                    assert_eq!(count, extra.len());
                }
            }
        }
    }

    #[test]
    fn keys_other_prime_info_roundtrips_independently() {
        for n in [3, 7, 113] {
            let whole = round!(OtherPrimeInfo, Tag::SEQUENCE;
                prime => &integer(n), exponent => &integer(3), coefficient => &integer(5));
            let theirs = pkcs1::OtherPrimeInfo::from_der(&whole).unwrap();
            let ours = OtherPrimeInfo::found(read(Kind::OtherPrimeInfo, &whole).unwrap()).unwrap();
            for (span, value) in [
                (ours.prime, theirs.prime),
                (ours.exponent, theirs.exponent),
                (ours.coefficient, theirs.coefficient),
            ] {
                assert_eq!(
                    der::asn1::UintRef::from_der(span.of(&whole).unwrap()).unwrap(),
                    value
                );
            }
        }
    }

    fn attributes() -> Vec<u8> {
        tlv(
            Tag::context(0).as_constructed(),
            &[
                &sequence(&[
                    &oid_bytes(oid::COMMON_NAME),
                    &tlv(Tag::SET, &[&tlv(Tag::UTF8_STRING, &[b"key name"])]),
                ]),
                &sequence(&[
                    &oid_bytes(oid::ORGANIZATION),
                    &tlv(Tag::SET, &[&tlv(Tag::UTF8_STRING, &[b"organization"])]),
                ]),
            ],
        )
    }

    #[test]
    fn keys_pkcs8_roundtrips_all_algorithms_attributes_and_public_keys() {
        let ec256 = ec_parts(32, false, Some(4));
        let ec384 = ec_parts(48, false, Some(3));
        let rsa = rsa_parts(false, 256);
        for (alg, key, public_bytes) in [
            (algorithm(oid::ED25519, &[]), octets(&[7; 32]), vec![9; 32]),
            (
                algorithm(oid::EC_PUBLIC_KEY, &oid_bytes(oid::PRIME256V1)),
                sequence(&ec256.iter().map(Vec::as_slice).collect::<Vec<_>>()),
                [&[4][..], &[7; 64]].concat(),
            ),
            (
                algorithm(oid::EC_PUBLIC_KEY, &oid_bytes(oid::SECP384R1)),
                sequence(&ec384.iter().map(Vec::as_slice).collect::<Vec<_>>()),
                [&[3][..], &[7; 48]].concat(),
            ),
            (
                algorithm(oid::RSA_ENCRYPTION, &tlv(Tag::NULL, &[])),
                sequence(&rsa.iter().map(Vec::as_slice).collect::<Vec<_>>()),
                sequence(&[&rsa[1], &rsa[2]]),
            ),
        ] {
            for attrs in [Vec::new(), attributes()] {
                for public in [false, true] {
                    let key = octets(&key);
                    let pubkey = if public {
                        tlv(Tag::context(1), &[&[0], &public_bytes])
                    } else {
                        Vec::new()
                    };
                    let whole = round!(PrivateKeyInfo, Tag::SEQUENCE;
                        version => &integer(u8::from(public)), algorithm => &alg, private_key => &key,
                        attributes => &attrs, public_key => &pubkey);
                    let ours =
                        PrivateKeyInfo::found(read(Kind::PrivateKeyInfo, &whole).unwrap()).unwrap();
                    let theirs = pkcs8::PrivateKeyInfo::from_der(&whole).unwrap();
                    assert_eq!(
                        der::asn1::OctetStringRef::from_der(ours.private_key.of(&whole).unwrap())
                            .unwrap()
                            .as_bytes(),
                        theirs.private_key
                    );
                    let our_alg =
                        pkcs8::AlgorithmIdentifierRef::from_der(ours.algorithm.of(&whole).unwrap())
                            .unwrap();
                    assert_eq!(our_alg, theirs.algorithm);
                    assert_eq!(ours.public_key.is_empty(), theirs.public_key.is_none());
                    if let Some(public) = theirs.public_key {
                        let any = der::asn1::AnyRef::from_der(ours.public_key.of(&whole).unwrap())
                            .unwrap();
                        assert_eq!(any.value().get(1..).unwrap(), public);
                    }
                    if !attrs.is_empty() {
                        let count = count_nodes(Kind::PrivateKeyInfo, &whole, Kind::Attribute);
                        let attr = der::asn1::AnyRef::from_der(ours.attributes.of(&whole).unwrap())
                            .unwrap();
                        let encoded_attributes = tlv(Tag::SEQUENCE, &[attr.value()]);
                        let values = der::asn1::SequenceOf::<der::asn1::AnyRef, 8>::from_der(
                            &encoded_attributes,
                        )
                        .unwrap();
                        assert_eq!(count, values.len());
                    }
                    let independent = theirs.to_der().unwrap();
                    assert!(read(Kind::PrivateKeyInfo, &independent).is_ok());
                }
            }
        }
    }

    #[test]
    fn keys_versions_match_the_presence_of_optional_public_and_prime_fields() {
        let alg = algorithm(oid::ED25519, &[]);
        for (version, public) in [(0, true), (1, false), (2, false)] {
            let public = if public {
                tlv(Tag::context(1), &[&[0, 7]])
            } else {
                Vec::new()
            };
            let bytes = sequence(&[&integer(version), &alg, &octets(&octets(&[7; 32])), &public]);
            assert_eq!(
                read(Kind::PrivateKeyInfo, &bytes).err(),
                Some(Error::Version)
            );
        }
        for multi in [false, true] {
            let mut parts = rsa_parts(multi, 1);
            parts[0] = integer(u8::from(!multi));
            assert_eq!(
                read(
                    Kind::RsaPrivateKey,
                    &sequence(&parts.iter().map(Vec::as_slice).collect::<Vec<_>>())
                )
                .err(),
                Some(Error::Version)
            );
        }
        let mut parts = ec_parts(32, true, None);
        parts[0] = integer(0);
        assert_eq!(
            read(
                Kind::EcPrivateKey,
                &sequence(&parts.iter().map(Vec::as_slice).collect::<Vec<_>>())
            )
            .err(),
            Some(Error::Version)
        );
    }

    #[test]
    fn keys_algorithm_parameters_follow_their_algorithm() {
        for alg in [
            algorithm(oid::ED25519, &tlv(Tag::NULL, &[])),
            algorithm(oid::RSA_ENCRYPTION, &[]),
            algorithm(oid::EC_PUBLIC_KEY, &[]),
            algorithm(oid::EC_PUBLIC_KEY, &tlv(Tag::NULL, &[])),
            algorithm(oid::EC_PUBLIC_KEY, &oid_bytes(oid::COMMON_NAME)),
            algorithm(oid::COMMON_NAME, &[]),
        ] {
            assert!(
                read(
                    Kind::PrivateKeyInfo,
                    &sequence(&[&integer(0), &alg, &octets(&[7])])
                )
                .is_err()
            );
        }
    }

    #[test]
    fn keys_seed_and_scalar_lengths_follow_their_curve() {
        for length in [0, 1, 31, 33, 48, 64] {
            assert_eq!(
                read(Kind::Ed25519PrivateKey, &octets(&vec![7; length])).err(),
                Some(Error::Length)
            );
        }
        for width in [0, 1, 31, 33, 47, 49] {
            let bytes = sequence(&[&integer(1), &octets(&vec![7; width])]);
            assert_eq!(read(Kind::EcPrivateKey, &bytes).err(), Some(Error::Length));
        }
        let mut parts = ec_parts(32, true, None);
        parts[2] = tlv(
            Tag::context(0).as_constructed(),
            &[&oid_bytes(oid::SECP384R1)],
        );
        assert_eq!(
            read(
                Kind::EcPrivateKey,
                &sequence(&parts.iter().map(Vec::as_slice).collect::<Vec<_>>())
            )
            .err(),
            Some(Error::Length)
        );
    }

    #[test]
    fn keys_rsa_components_are_positive_minimal_integers() {
        for bad in [&[][..], &[0], &[128], &[0, 1], &[255, 255]] {
            let mut parts = rsa_parts(false, 1);
            parts[1] = tlv(Tag::INTEGER, &[bad]);
            assert!(
                read(
                    Kind::RsaPrivateKey,
                    &sequence(&parts.iter().map(Vec::as_slice).collect::<Vec<_>>())
                )
                .is_err()
            );
        }
        let mut parts = rsa_parts(false, 1);
        parts[1] = tlv(Tag::INTEGER, &[&[0, 128]]);
        assert!(
            read(
                Kind::RsaPrivateKey,
                &sequence(&parts.iter().map(Vec::as_slice).collect::<Vec<_>>())
            )
            .is_ok()
        );
    }

    #[test]
    fn keys_public_keys_are_octet_aligned_and_ec_points_have_the_curve_width() {
        for bytes in [&[][..], &[0], &[1, 2], &[8, 0], &[255, 0]] {
            let public = tlv(Tag::context(1), &[bytes]);
            let message = sequence(&[
                &integer(1),
                &algorithm(oid::ED25519, &[]),
                &octets(&[7]),
                &public,
            ]);
            assert_eq!(
                read(Kind::PrivateKeyInfo, &message).err(),
                Some(Error::Bits)
            );
        }
        for bytes in [&[0, 0][..], &[0, 6], &[0, 4, 1], &[1, 2, 0]] {
            let mut parts = ec_parts(32, true, None);
            parts[3] = tlv(
                Tag::context(1).as_constructed(),
                &[&tlv(Tag::BIT_STRING, &[bytes])],
            );
            assert!(
                read(
                    Kind::EcPrivateKey,
                    &sequence(&parts.iter().map(Vec::as_slice).collect::<Vec<_>>())
                )
                .is_err()
            );
        }
    }

    #[test]
    fn keys_fields_are_required_ordered_and_not_repeated() {
        let base = ec_parts(32, true, Some(4));
        for omit in [0, 1] {
            let mut parts = base.clone();
            parts[omit].clear();
            assert!(
                read(
                    Kind::EcPrivateKey,
                    &sequence(&parts.iter().map(Vec::as_slice).collect::<Vec<_>>())
                )
                .is_err()
            );
        }
        assert!(
            read(
                Kind::EcPrivateKey,
                &sequence(&[&base[0], &base[1], &base[3], &base[2]])
            )
            .is_err()
        );
        assert!(
            read(
                Kind::EcPrivateKey,
                &sequence(&[&base[0], &base[1], &base[2], &base[2]])
            )
            .is_err()
        );
        let mut rsa = rsa_parts(false, 1);
        rsa[8].clear();
        assert!(
            read(
                Kind::RsaPrivateKey,
                &sequence(&rsa.iter().map(Vec::as_slice).collect::<Vec<_>>())
            )
            .is_err()
        );
    }

    #[test]
    fn keys_prime_lists_and_attribute_values_are_nonempty_and_well_shaped() {
        let mut rsa = rsa_parts(true, 1);
        rsa[9] = sequence(&[]);
        assert!(
            read(
                Kind::RsaPrivateKey,
                &sequence(&rsa.iter().map(Vec::as_slice).collect::<Vec<_>>())
            )
            .is_err()
        );
        for extra in [
            integer(7),
            sequence(&[&integer(7)]),
            sequence(&[&integer(7), &integer(3), &integer(5), &integer(9)]),
        ] {
            assert!(read(Kind::OtherPrimeInfo, &extra).is_err());
        }
        for attrs in [
            tlv(
                Tag::context(0).as_constructed(),
                &[&sequence(&[
                    &oid_bytes(oid::COMMON_NAME),
                    &tlv(Tag::SET, &[]),
                ])],
            ),
            tlv(
                Tag::context(0).as_constructed(),
                &[&sequence(&[&oid_bytes(oid::COMMON_NAME), &integer(7)])],
            ),
        ] {
            assert!(
                read(
                    Kind::PrivateKeyInfo,
                    &sequence(&[
                        &integer(0),
                        &algorithm(oid::ED25519, &[]),
                        &octets(&[7]),
                        &attrs
                    ])
                )
                .is_err()
            );
        }
    }

    #[test]
    fn keys_emitters_reject_malformed_fields_and_spans() {
        let (source, spans) = source(Tag::SEQUENCE, &[&integer(0), &octets(&[7])]);
        let value = EcPrivateKey {
            version: spans[0],
            private_key: spans[1],
            parameters: Span::EMPTY,
            public_key: Span::EMPTY,
        };
        assert!(value.emitter(&source).is_err());
        let seed = Ed25519PrivateKey {
            seed: Span {
                start: usize::MAX,
                end: usize::MAX,
            },
        };
        assert!(seed.emitter(&source).is_err());
        let seed = Ed25519PrivateKey {
            seed: Span { start: 1, end: 0 },
        };
        assert!(seed.emitter(&source).is_err());
    }

    #[test]
    fn keys_truncation_and_empty_buffers_preserve_parser_and_emitter_state() {
        let parts = ec_parts(48, true, Some(4));
        let whole = sequence(&parts.iter().map(Vec::as_slice).collect::<Vec<_>>());
        for cut in 1..whole.len() {
            assert!(read(Kind::EcPrivateKey, &whole[..cut]).is_err());
        }
        let value = EcPrivateKey::found(read(Kind::EcPrivateKey, &whole).unwrap()).unwrap();
        let mut writer = value.emitter(&whole).unwrap();
        assert_eq!(writer.emit(&mut []), (0, false));
        let bytes = emit_in(writer, 2);
        assert_eq!(
            EcPrivateKey::found(read(Kind::EcPrivateKey, &bytes).unwrap()),
            Some(value)
        );
        let mut parser = EcPrivateKey::parser();
        assert_eq!(parser.feed(&[]), Ok((0, Fed::Nothing)));
        assert_eq!(parser.end(), Ok(None));
        same_however_cut(EcPrivateKey::parser, &bytes, note).unwrap();
    }
}
