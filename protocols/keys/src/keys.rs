//! DER private keys following RFC 5208, RFC 5958, RFC 5915, RFC 8017
//! and RFC 8410. Messages retain spans, including each field's DER header.

use core::fmt;

use fictionet_codec::emit::room;
use fictionet_codec::parse::{Span, rest};
use fictionet_codec::view::{Name, Place, View};
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_asn1::asn1::{self, Header, Length, Rules, Tag};
use fictionet_proto_x509::x509::oid;

pub const ED25519_PKCS8_V1: [u8; 16] = [
    0x30, 0x2e, 2, 1, 0, 0x30, 5, 6, 3, 0x2b, 0x65, 0x70, 4, 0x22, 4, 0x20,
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
#[derive(Clone, Copy, Eq)]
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
impl PartialEq for Event {
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (
                Self::Open {
                    kind: a_kind,
                    name: a_name,
                    header: a_header,
                    span: a_span,
                },
                Self::Open {
                    kind: b_kind,
                    name: b_name,
                    header: b_header,
                    span: b_span,
                },
            ) => {
                a_kind == b_kind
                    && <str as PartialEq>::eq(a_name, b_name)
                    && a_header == b_header
                    && a_span == b_span
            }
            (
                Self::Contents {
                    kind: a_kind,
                    span: a_span,
                },
                Self::Contents {
                    kind: b_kind,
                    span: b_span,
                },
            ) => a_kind == b_kind && a_span == b_span,
            (
                Self::Close {
                    kind: a_kind,
                    span: a_span,
                    fields: a_fields,
                },
                Self::Close {
                    kind: b_kind,
                    span: b_span,
                    fields: b_fields,
                },
            ) => a_kind == b_kind && a_span == b_span && a_fields == b_fields,
            _ => false,
        }
    }
}

impl fmt::Debug for Event {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fn debug_event(event: Event, out: &mut fmt::Formatter<'_>) -> fmt::Result {
            match event {
                Event::Open {
                    kind,
                    name,
                    header,
                    span,
                } => {
                    out.write_str("Open { kind: ")?;
                    fmt::Debug::fmt(&kind, out)?;
                    out.write_str(", name: ")?;
                    fmt::Debug::fmt(&name, out)?;
                    out.write_str(", header: ")?;
                    fmt::Debug::fmt(&header, out)?;
                    out.write_str(", span: ")?;
                    fmt::Debug::fmt(&span, out)?;
                    out.write_str(" }")
                }
                Event::Contents { kind, span } => {
                    out.write_str("Contents { kind: ")?;
                    fmt::Debug::fmt(&kind, out)?;
                    out.write_str(", span: ")?;
                    fmt::Debug::fmt(&span, out)?;
                    out.write_str(" }")
                }
                Event::Close { kind, span, fields } => {
                    out.write_str("Close { kind: ")?;
                    fmt::Debug::fmt(&kind, out)?;
                    out.write_str(", span: ")?;
                    fmt::Debug::fmt(&span, out)?;
                    out.write_str(", fields: ")?;
                    fmt::Debug::fmt(&fields, out)?;
                    out.write_str(" }")
                }
            }
        }

        debug_event(*self, out)
    }
}

macro_rules! message {
    ($name:ident, $tag:expr, $($field:ident : $slot:literal),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $name { $(pub $field: Span),+ }
        impl $name {
            pub fn parser() -> Get { Get::new(Kind::$name) }
            pub fn found(event: Event) -> Option<Self> {
                match event { Event::Close { kind: Kind::$name, fields, .. } => Some(Self { $($field: *fields.get($slot)?),+ }), _ => None }
            }
            pub fn emitter<'a>(&self, source: &'a [u8]) -> Result<Put<'a>, Error> {
                let mut parts = [Span::EMPTY; 10];
                let mut count = 0usize;
                $(
                    let Some(part) = parts.get_mut(count) else { return Err(Error::Length); };
                    *part = self.$field;
                    count = count.checked_add(1).ok_or(Error::Length)?;
                )+
                Put::new(Kind::$name, $tag, source, parts, count)
            }
        }
    };
}
message!(PrivateKeyInfo, Tag::SEQUENCE, version:0, algorithm:1, private_key:2, attributes:3, public_key:4);
message!(EcPrivateKey, Tag::SEQUENCE, version:0, private_key:1, parameters:2, public_key:3);
message!(RsaPrivateKey, Tag::SEQUENCE, version:0, modulus:1, public_exponent:2, private_exponent:3, prime_one:4, prime_two:5, exponent_one:6, exponent_two:7, coefficient:8, other_prime_infos:9);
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
        match (self, slot) {
            (PrivateKeyInfo, 0) => "version",
            (PrivateKeyInfo, 1) => "algorithm",
            (PrivateKeyInfo, 2) => "private key",
            (PrivateKeyInfo, 3) => "attributes",
            (PrivateKeyInfo, 4) => "public key",
            (EcPrivateKey, 0) => "version",
            (EcPrivateKey, 1) => "private key",
            (EcPrivateKey, 2) => "parameters",
            (EcPrivateKey, 3) => "public key",
            (RsaPrivateKey, 0) => "version",
            (RsaPrivateKey, 1) => "modulus",
            (RsaPrivateKey, 2) => "public exponent",
            (RsaPrivateKey, 3) => "private exponent",
            (RsaPrivateKey, 4) => "prime one",
            (RsaPrivateKey, 5) => "prime two",
            (RsaPrivateKey, 6) => "exponent one",
            (RsaPrivateKey, 7) => "exponent two",
            (RsaPrivateKey, 8) => "coefficient",
            (RsaPrivateKey, 9) => "other prime infos",
            (OtherPrimeInfo, 0) => "prime",
            (OtherPrimeInfo, 1) => "exponent",
            (OtherPrimeInfo, 2) => "coefficient",
            (AlgorithmIdentifier, 0) => "algorithm",
            (AlgorithmIdentifier, 1) => "parameters",
            (Attribute, 0) => "type",
            (Attribute, 1) => "values",
            _ => "value",
        }
    }
}

/// One more octet of an identifier's contents in its big-endian value;
/// `None` once the value no longer fits.
const fn oid_step(oid: Option<u128>, byte: u8) -> Option<u128> {
    let Some(value) = oid else {
        return None;
    };
    let Some(shifted) = value.checked_mul(256) else {
        return None;
    };
    shifted.checked_add(byte as u128)
}

/// The BIT STRING contents length of an EC point (the unused-bits octet,
/// the form octet and the coordinates) whose first octet is `first`, on a
/// curve whose coordinates take `width` octets.
const fn point_length(width: usize, first: u8) -> Result<usize, Error> {
    let coordinates = match first {
        2 | 3 => width,
        4 => {
            let Some(both) = width.checked_mul(2) else {
                return Err(Error::Length);
            };
            both
        }
        _ => return Err(Error::Bits),
    };
    let Some(length) = coordinates.checked_add(2) else {
        return Err(Error::Length);
    };
    Ok(length)
}

/// RFC 5958 Section 2 with RFC 5480 Section 2.2 and RFC 8410 Section 7:
/// the publicKey of a OneAsymmetricKey is in its algorithm's format. For
/// id-ecPublicKey (`algorithm` 2) the BIT STRING contents of `length`
/// octets, whose second octet is `second`, hold an ECPoint on the curve
/// whose coordinates take `curve_len` octets; for id-Ed25519 (3) they hold
/// the 32-octet public key.
const fn public_key_check(
    algorithm: u8,
    curve_len: usize,
    length: usize,
    second: u8,
) -> Result<(), Error> {
    match algorithm {
        2 => {
            let wanted = match point_length(curve_len, second) {
                Ok(wanted) => wanted,
                Err(error) => return Err(error),
            };
            if length != wanted {
                return Err(Error::Length);
            }
            Ok(())
        }
        3 => {
            if length != 33 {
                return Err(Error::Length);
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

#[derive(Clone, Copy, Debug)]
struct Frame {
    result: Result<(), Error>,
    out: Option<Result<(Kind, usize), Error>>,
    kind: Kind,
    fields: [Span; 10],
    next: usize,
    slot: usize,
    version: u8,
    first: u8,
    second: u8,
    nonzero: bool,
    length: usize,
    oid: Option<u128>,
    algorithm: u8,
    curve_len: usize,
}
impl Frame {
    fn advance_tag(&mut self, tag: Tag) -> Result<(Kind, usize), Error> {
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
        self.finish_tag(tag, kind, slot)
    }

    fn finish_tag(&mut self, tag: Tag, kind: Kind, slot: usize) -> Result<(Kind, usize), Error> {
        if kind.tag().is_some_and(|wanted| wanted != tag) {
            return Err(Error::Shape);
        }
        self.next = slot.checked_add(1).ok_or(Error::Length)?;
        Ok((kind, slot))
    }

    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.length == 0 {
            self.first = byte;
        }
        if self.length == 1 {
            self.second = byte;
        }
        if self.kind == Kind::Integer {
            self.nonzero |= byte != 0;
        }
        if self.kind == Kind::Oid {
            self.oid = oid_step(self.oid, byte);
        }
        self.length = self.length.checked_add(1).ok_or(Error::Length)?;
        Ok(())
    }

    const fn new(kind: Kind, slot: usize) -> Self {
        Self {
            out: None,
            result: Ok(()),
            kind,
            fields: [Span::EMPTY; 10],
            next: 0,
            slot,
            version: 0,
            first: 0,
            second: 0,
            nonzero: false,
            length: 0,
            oid: Some(0),
            algorithm: 0,
            curve_len: 0,
        }
    }

    /// Whether the contents read so far are `expected`: the same number of
    /// octets with the same big-endian value. An identifier too long for the
    /// value never matches.
    fn is_oid(&self, expected: &[u8]) -> bool {
        let mut oid = Some(0u128);
        let mut index = 0;
        while index < expected.len() {
            let Some(&byte) = expected.get(index) else {
                return false;
            };
            oid = oid_step(oid, byte);
            index += 1;
        }
        if self.length != expected.len() {
            return false;
        }
        match (self.oid, oid) {
            (Some(read), Some(wanted)) => read == wanted,
            _ => false,
        }
    }
    fn finish(&self) -> Result<(), Error> {
        use Kind::*;
        let has = |slot: usize| self.fields.get(slot).is_some_and(|s| !s.is_empty());
        match self.kind {
            PrivateKeyInfo => {
                if !has(2) {
                    return Err(Error::Shape);
                }
                // RFC 5958 Section 2: a publicKey needs version v2; a v2 key
                // may leave it out.
                let public = has(4);
                if (self.version == 0) & public {
                    return Err(Error::Version);
                }
            }
            EcPrivateKey => {
                // RFC 5915 Section 3: "MUST always include the parameters field".
                if !has(2) {
                    return Err(Error::Shape);
                }
                let size = self.fields.get(1).ok_or(Error::Shape)?.len();
                let allowed = (size == 34) | (size == 50);
                let constrained = self.curve_len != 0;
                let matching = size == self.curve_len.saturating_add(2);
                if !allowed | (constrained & !matching) {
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
            AlgorithmIdentifier
                if self.algorithm == 0 || self.next != if self.algorithm == 3 { 1 } else { 2 } =>
            {
                return Err(Error::Algorithm);
            }
            Parameters | PublicKey if self.next != 1 => return Err(Error::Shape),
            Attribute if self.next != 2 => return Err(Error::Shape),
            AttributeValues | OtherPrimeInfos if self.next == 0 => return Err(Error::Shape),
            Ed25519PrivateKey if self.length != 32 => return Err(Error::Length),
            Version if self.length != 1 || self.first > 1 => return Err(Error::Version),
            Integer if self.first & 128 != 0 || !self.nonzero => return Err(Error::Integer),
            Bits | ImplicitBits if self.length < 2 || self.first != 0 => return Err(Error::Bits),
            _ => {}
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub struct Get {
    root: Kind,
    der: asn1::Value,
    frames: [Frame; asn1::MAX_DEPTH + 1],
    depth: usize,
    done: bool,
    out: Option<Result<Fed<asn1::Event>, Error>>,
}
impl Get {
    fn new(root: Kind) -> Self {
        Self {
            root,
            der: asn1::Value::new(Rules::Der),
            frames: [Frame::new(Kind::Raw, 0); asn1::MAX_DEPTH + 1],
            depth: 0,
            done: false,
            out: None,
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
            let value = Span {
                start: span.end.checked_sub(frame.length).ok_or(Error::Length)?,
                end: span.end,
            };
            let Some(field) = frame.fields.first_mut() else {
                return Err(Error::Shape);
            };
            *field = value;
        }
        self.finish_close(span, depth, frame)
    }
    fn finish_close(&mut self, span: Span, depth: usize, frame: Frame) -> Result<Frame, Error> {
        let Some(index) = depth.checked_sub(1) else {
            return Ok(frame);
        };
        if let Some(parent) = self.frames.get_mut(index) {
            let Some(slot) = parent.fields.get_mut(frame.slot) else {
                return Err(Error::Shape);
            };
            *slot = span;
            match frame.kind {
                Kind::Version => {
                    parent.version = frame.first;
                    if parent.kind == Kind::EcPrivateKey && frame.first != 1 {
                        return Err(Error::Version);
                    }
                }
                Kind::Oid if parent.kind == Kind::AlgorithmIdentifier && frame.slot == 0 => {
                    parent.algorithm = if frame.is_oid(oid::RSA_ENCRYPTION) {
                        1
                    } else if frame.is_oid(oid::EC_PUBLIC_KEY) {
                        2
                    } else if frame.is_oid(oid::ED25519) {
                        3
                    } else {
                        return Err(Error::Algorithm);
                    };
                }
                Kind::Oid
                    if parent.kind == Kind::Parameters
                        || parent.kind == Kind::AlgorithmIdentifier && frame.slot == 1 =>
                {
                    parent.curve_len = if frame.is_oid(oid::PRIME256V1) {
                        32
                    } else if frame.is_oid(oid::SECP384R1) {
                        48
                    } else {
                        return Err(Error::Algorithm);
                    };
                }
                Kind::Parameters => parent.curve_len = frame.curve_len,
                Kind::AlgorithmIdentifier if parent.kind == Kind::PrivateKeyInfo => {
                    parent.algorithm = frame.algorithm;
                    parent.curve_len = frame.curve_len;
                }
                Kind::ImplicitBits if parent.kind == Kind::PrivateKeyInfo => {
                    public_key_check(
                        parent.algorithm,
                        parent.curve_len,
                        frame.length,
                        frame.second,
                    )?;
                }
                Kind::Bits if parent.kind == Kind::PublicKey => {
                    parent.length = frame.length;
                    parent.first = frame.second;
                }
                Kind::PublicKey if parent.kind == Kind::EcPrivateKey => {
                    let width = parent
                        .fields
                        .get(1)
                        .ok_or(Error::Shape)?
                        .len()
                        .checked_sub(2)
                        .ok_or(Error::Length)?;
                    let wanted = point_length(width, frame.first)?;
                    if frame.length != wanted {
                        return Err(Error::Length);
                    }
                }
                _ => {}
            }
        }
        Ok(frame)
    }
    fn event(
        &mut self,
        event: Fed<asn1::Event>,
        byte: Option<u8>,
    ) -> Result<Fed<asn1::Event>, Error> {
        let last = event.is_last();
        let event = event.found();
        match event {
            asn1::Event::Header { header, depth, .. } => {
                if depth != self.depth {
                    return Err(Error::Shape);
                }
                let (kind, slot) = if let Some(index) = depth.checked_sub(1) {
                    let Some(parent) = self.frames.get_mut(index) else {
                        return Err(Error::Shape);
                    };
                    parent.step(
                        Time(0),
                        &mut fictionet_core::FromIter(core::iter::once(header.tag)),
                    );
                    parent.next().ok_or(Error::Shape)??
                } else {
                    if self.root.tag().is_some_and(|t| t != header.tag) {
                        return Err(Error::Shape);
                    }
                    (self.root, 0)
                };
                let frame = Frame::new(kind, slot);
                let Some(output) = self.frames.get_mut(depth) else {
                    return Err(Error::Shape);
                };
                *output = frame;
                self.depth = self.depth.checked_add(1).ok_or(Error::Length)?;
            }
            asn1::Event::Contents(_) => {
                let index = self.depth.checked_sub(1).ok_or(Error::Shape)?;
                let Some(frame) = self.frames.get_mut(index) else {
                    return Err(Error::Shape);
                };
                frame.step(
                    Time(0),
                    &mut fictionet_core::Piece::new([byte.ok_or(Error::Shape)?]),
                );
                frame.result?;
            }
            asn1::Event::End { span, depth, .. } => {
                let frame = self.close(span, depth)?;
                let Some(slot) = self.frames.get_mut(depth) else {
                    return Err(Error::Shape);
                };
                *slot = frame;
            }
        }
        self.done = last;
        Ok(if last {
            Fed::Last(event)
        } else {
            Fed::More(event)
        })
    }
    fn take_event(&mut self) -> Option<Result<Fed<asn1::Event>, Error>> {
        if self.out.is_none()
            && !self.done
            && let Some(event) = self.der.next()
        {
            let out = match event {
                Ok(event) => self.event(event, None),
                Err(error) => Err(error.into()),
            };
            if out.is_err() {
                self.done = true;
            }
            self.out = Some(out);
        }
        self.out.take()
    }

    fn validate(&mut self, source: &[u8], span: Span) -> Result<(), Error> {
        let input = span.of(source).ok_or(Error::Shape)?;
        let mut piece = Piece::new(input);
        let mut stopped = false;
        let mut result = Ok(());
        while !stopped && result.is_ok() {
            if self.done {
                if !piece.is_empty() {
                    result = Err(Error::Shape);
                }
                stopped = true;
            } else {
                let progress = self.step(Time(0), &mut piece).is_some();
                match self.take_event() {
                    Some(out) => result = out.map(|_| ()),
                    None => stopped = !progress,
                }
            }
        }
        result
    }
}
impl fictionet_codec::parse::Bytewise for Get {
    fn full(&self) -> bool {
        self.done || self.out.is_some() || self.der.full()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        self.der.byte(byte);
        if let Some(event) = self.der.next() {
            let out = match event {
                Ok(event) => self.event(event, Some(byte)),
                Err(error) => Err(error.into()),
            };
            if out.is_err() {
                self.done = true;
            }
            self.out = Some(out);
        }
    }
}

impl SM<u8> for Get {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Event>, Error>> for Get {
    fn next(&mut self) -> Option<Result<Fed<Event>, Error>> {
        let out = match self.take_event()? {
            Ok(out) => out,
            Err(error) => return Some(Err(error)),
        };
        let last = out.is_last();
        let event = match out.found() {
            asn1::Event::Header {
                header,
                span,
                depth,
            } => {
                let Some(frame) = self.frames.get(depth) else {
                    return Some(Err(Error::Shape));
                };
                let kind = frame.kind;
                let slot = frame.slot;
                let name = if let Some(top) = depth.checked_sub(1) {
                    let Some(parent) = self.frames.get(top) else {
                        return Some(Err(Error::Shape));
                    };
                    if matches!(parent.kind, Kind::Attributes | Kind::OtherPrimeInfos) {
                        kind.name()
                    } else {
                        parent.kind.field(slot)
                    }
                } else {
                    self.root.name()
                };
                Event::Open {
                    kind,
                    name,
                    header,
                    span,
                }
            }
            asn1::Event::Contents(span) => {
                let Some(top) = self.depth.checked_sub(1) else {
                    return Some(Err(Error::Shape));
                };
                let Some(frame) = self.frames.get(top) else {
                    return Some(Err(Error::Shape));
                };
                Event::Contents {
                    kind: frame.kind,
                    span,
                }
            }
            asn1::Event::End { span, depth, .. } => {
                let Some(frame) = self.frames.get(depth) else {
                    return Some(Err(Error::Shape));
                };
                Event::Close {
                    kind: frame.kind,
                    span,
                    fields: frame.fields,
                }
            }
        };
        Some(Ok(if last {
            Fed::Last(event)
        } else {
            Fed::More(event)
        }))
    }
}

impl Parse for Get {
    type Out = Event;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        self.der.end().map_err(|failure| Error::from(failure))
    }
    fn reset(&mut self) {
        *self = Self::new(self.root);
    }
    fn show<V: View>(&self, event: &Event, place: Place<'_>, view: &mut V) {
        show_event(*event, place, view);
    }
}

fn show_event<V: View>(event: Event, place: Place<'_>, view: &mut V) {
    match event {
        Event::Open {
            name, header, span, ..
        } => {
            let at = place.span(span);
            let end = if let Length::Definite(n) = header.length {
                at.end.saturating_add(n)
            } else {
                place.at.end
            };
            let whole = Span {
                start: at.start,
                end,
            };
            let bytes = place.bytes(at);
            view.open(Name::Is(name), whole);
            view.field(Name::Is("header"), at, bytes);
        }
        Event::Contents { span, .. } => {
            let at = place.span(span);
            let bytes = place.bytes(at);
            view.field(Name::Is("contents"), at, bytes);
        }
        Event::Close { .. } => {
            view.close();
        }
    }
}

#[derive(Clone)]
pub struct Put<'a> {
    header: asn1::PutHeader,
    source: &'a [u8],
    parts: [Span; 10],
    count: usize,
    next: usize,
    offset: usize,
}
impl<'a> Put<'a> {
    fn new(
        kind: Kind,
        tag: Tag,
        source: &'a [u8],
        parts: [Span; 10],
        count: usize,
    ) -> Result<Self, Error> {
        if count > parts.len() {
            return Err(Error::Length);
        }
        let mut index = 0;
        let mut valid = true;
        let source_len = source.len();
        while index < count && valid {
            valid = parts
                .get(index)
                .is_some_and(|span| span.start <= span.end && span.end <= source_len);
            index += 1;
        }
        if !valid {
            return Err(Error::Shape);
        }
        let mut length = Some(0usize);
        let mut index = 0;
        while index < count {
            let part_length = parts.get(index).map(|span| span.len());
            length = match (length, part_length) {
                (Some(length), Some(part_length)) => length.checked_add(part_length),
                _ => None,
            };
            index += 1;
        }
        let length = length.ok_or(Error::Length)?;
        let header = Header {
            tag,
            length: Length::Definite(length),
        }
        .emitter(Rules::Der)?;
        let mut encoded = [0; asn1::HEADER_ROOM];
        let mut writing = header.clone();
        let (used, done) = writing.emit(&mut encoded);
        if !done {
            return Err(Error::Length);
        }
        let mut parser = Get::new(kind);
        parser.validate(
            &encoded,
            Span {
                start: 0,
                end: used,
            },
        )?;
        let mut index = 0;
        let mut result = Ok(());
        while index < count && result.is_ok() {
            let span = parts.get(index).map(|span| Span {
                start: span.start,
                end: span.end,
            });
            result = match span {
                Some(span) => parser.validate(source, span),
                None => Err(Error::Length),
            };
            index += 1;
        }
        result?;
        parser.end()?;
        if !parser.done {
            return Err(Error::Shape);
        }
        Ok(Self {
            header,
            source,
            parts,
            count,
            next: 0,
            offset: 0,
        })
    }
}
impl fmt::Debug for Put<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str("Put { header: ")?;
        fmt::Debug::fmt(&self.header, out)?;
        out.write_str(", parts: ")?;
        fmt::Debug::fmt(&self.parts, out)?;
        out.write_str(", count: ")?;
        fmt::Debug::fmt(&self.count, out)?;
        out.write_str(", next: ")?;
        fmt::Debug::fmt(&self.next, out)?;
        out.write_str(", offset: ")?;
        fmt::Debug::fmt(&self.offset, out)?;
        out.write_str(" }")
    }
}

#[inline]
fn copy_part(
    source: &[u8],
    parts: [Span; 10],
    next: usize,
    offset: usize,
    out: &mut [u8],
) -> Option<(usize, bool)> {
    let part = parts.get(next)?.of(source)?;
    let part = rest(part, offset);
    let count = part.len().min(out.len());
    let complete = count == part.len();
    let from = part.get(..count)?;
    let Some(to) = out.get_mut(..count) else {
        return None;
    };
    to.copy_from_slice(from);
    Some((count, complete))
}

impl Emit for Put<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let (mut used, done) = self.header.emit(out);
        if !done {
            return (used, false);
        }
        let mut stopped = false;
        let mut exhausted = false;
        while self.next < self.count && !stopped {
            match copy_part(
                self.source,
                self.parts,
                self.next,
                self.offset,
                room(out, used),
            ) {
                Some((written, done)) => {
                    used = used.saturating_add(written);
                    self.offset = self.offset.saturating_add(written);
                    if done {
                        self.next = self.next.saturating_add(1);
                        self.offset = 0;
                    } else {
                        stopped = true;
                    }
                }
                None => {
                    stopped = true;
                    exhausted = true;
                }
            }
        }
        (used, exhausted || self.next >= self.count)
    }
}

impl SM<u8> for Frame {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        while self.result.is_ok() {
            let Some(byte) = inputs.next() else {
                break;
            };
            self.result = self.advance_byte(byte);
            did = true;
        }
        if did { Some(now) } else { None }
    }
}

impl SM<Tag> for Frame {
    fn step<I: Source<Tag>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.out.is_some() {
            return None;
        }
        let tag = inputs.next()?;
        self.out = Some(self.advance_tag(tag));
        Some(now)
    }
}
impl Source<Result<(Kind, usize), Error>> for Frame {
    fn next(&mut self) -> Option<Result<(Kind, usize), Error>> {
        self.out.take()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Tree, emit_in, run, same_in_any_room};
    use fictionet_codec::view;
    use std::vec::Vec;
    fn tlv(tag: Tag, parts: &[&[u8]]) -> Result<Vec<u8>, Error> {
        let length = parts
            .iter()
            .try_fold(0usize, |n, p| n.checked_add(p.len()).ok_or(Error::Length))?;
        let mut bytes = emit_in(
            Header {
                tag,
                length: Length::Definite(length),
            }
            .emitter(Rules::Der)?,
            7,
        );
        for part in parts {
            bytes.extend_from_slice(part);
        }
        Ok(bytes)
    }
    fn integer(n: u8) -> Result<Vec<u8>, Error> {
        tlv(Tag::INTEGER, &[&[n]])
    }
    fn octets(bytes: &[u8]) -> Result<Vec<u8>, Error> {
        tlv(Tag::OCTET_STRING, &[bytes])
    }
    fn oid_bytes(bytes: &[u8]) -> Result<Vec<u8>, Error> {
        tlv(Tag::OID, &[bytes])
    }
    fn sequence(parts: &[&[u8]]) -> Result<Vec<u8>, Error> {
        tlv(Tag::SEQUENCE, parts)
    }
    fn algorithm(oid: &[u8], parameters: &[u8]) -> Result<Vec<u8>, Error> {
        sequence(&[&oid_bytes(oid)?, parameters])
    }
    fn read(kind: Kind, bytes: &[u8]) -> Result<Event, Error> {
        let events = run(Get::new(kind), &[bytes])?;
        let event = events.last().copied().ok_or(Error::Shape)?;
        if !event.is_last() {
            return Err(Error::Shape);
        }
        Ok(event.found())
    }
    fn cuts(kind: Kind, bytes: &[u8]) -> Result<(), Error> {
        let whole = run(Get::new(kind), &[bytes])?;
        for cut in 0..=bytes.len() {
            let (a, b) = bytes.split_at(cut);
            assert_eq!(run(Get::new(kind), &[a, b])?, whole);
        }
        let chunks: Vec<_> = bytes.chunks(1).collect();
        assert_eq!(run(Get::new(kind), &chunks)?, whole);
        let mut tree = Tree::default();
        assert_eq!(
            view::read(&mut Get::new(kind), bytes, 0, &mut tree)?,
            bytes.len()
        );
        tree.closed();
        tree.covers(Span {
            start: 0,
            end: bytes.len(),
        });
        Ok(())
    }
    fn ec(width: usize, point: Option<u8>, curve: &[u8]) -> Result<Vec<u8>, Error> {
        let public = if let Some(form) = point {
            let mut bits = vec![0, form];
            bits.extend(vec![
                7;
                if form == 4 {
                    width.checked_mul(2).ok_or(Error::Length)?
                } else {
                    width
                }
            ]);
            tlv(
                Tag::context(1).as_constructed(),
                &[&tlv(Tag::BIT_STRING, &[&bits])?],
            )?
        } else {
            Vec::new()
        };
        sequence(&[
            &integer(1)?,
            &octets(&vec![7; width])?,
            &tlv(Tag::context(0).as_constructed(), &[&oid_bytes(curve)?])?,
            &public,
        ])
    }
    fn rsa(multi: bool, modulus: &[u8]) -> Result<Vec<u8>, Error> {
        let other = if multi {
            sequence(&[&sequence(&[&integer(17)?, &integer(3)?, &integer(5)?])?])?
        } else {
            Vec::new()
        };
        sequence(&[
            &integer(u8::from(multi))?,
            &tlv(Tag::INTEGER, &[modulus])?,
            &integer(3)?,
            &integer(7)?,
            &integer(11)?,
            &integer(13)?,
            &integer(5)?,
            &integer(7)?,
            &integer(6)?,
            &other,
        ])
    }
    #[test]
    fn seed_and_ec_roundtrip_with_independent_decoders() -> Result<(), Error> {
        let seed = [7; 32];
        let wire = octets(&seed)?;
        cuts(Kind::Ed25519PrivateKey, &wire)?;
        let value =
            Ed25519PrivateKey::found(read(Kind::Ed25519PrivateKey, &wire)?).ok_or(Error::Shape)?;
        assert_eq!(value.seed.of(&wire), Some(seed.as_slice()));
        let emitter = value.emitter(&wire)?;
        assert_eq!(same_in_any_room(|| emitter.clone()), wire);
        for (width, curve) in [(32usize, oid::PRIME256V1), (48, oid::SECP384R1)] {
            for point in [None, Some(2), Some(3), Some(4)] {
                let wire = ec(width, point, curve)?;
                cuts(Kind::EcPrivateKey, &wire)?;
                let value =
                    EcPrivateKey::found(read(Kind::EcPrivateKey, &wire)?).ok_or(Error::Shape)?;
                let emitter = value.emitter(&wire)?;
                let encoded = same_in_any_room(|| emitter.clone());
                use der::Decode;
                let independent =
                    sec1::EcPrivateKey::from_der(&encoded).map_err(|_| Error::Shape)?;
                assert_eq!(independent.private_key.len(), width);
                assert_eq!(independent.public_key.is_some(), point.is_some());
            }
        }
        Ok(())
    }
    #[test]
    fn rsa_and_private_key_info_roundtrip_without_payload_storage() -> Result<(), Error> {
        use der::Decode;
        for multi in [false, true] {
            let wire = rsa(multi, &[51; 16])?;
            cuts(Kind::RsaPrivateKey, &wire)?;
            let value =
                RsaPrivateKey::found(read(Kind::RsaPrivateKey, &wire)?).ok_or(Error::Shape)?;
            let emitter = value.emitter(&wire)?;
            let encoded = same_in_any_room(|| emitter.clone());
            let independent = pkcs1::RsaPrivateKey::from_der(&encoded).map_err(|_| Error::Shape)?;
            assert_eq!(independent.other_prime_infos.is_some(), multi);
        }
        for (oid, params) in [
            (oid::ED25519, Vec::new()),
            (oid::RSA_ENCRYPTION, tlv(Tag::NULL, &[])?),
            (oid::EC_PUBLIC_KEY, oid_bytes(oid::PRIME256V1)?),
        ] {
            let key = octets(&octets(&[7; 32])?)?;
            let mut point = vec![0];
            if oid == oid::ED25519 {
                point.extend([7; 32]);
            } else if oid == oid::EC_PUBLIC_KEY {
                point.push(4);
                point.extend([7; 64]);
            } else {
                point.push(7);
            }
            for public in [false, true] {
                let bits = if public {
                    tlv(Tag::context(1), &[&point])?
                } else {
                    Vec::new()
                };
                let wire = sequence(&[
                    &integer(u8::from(public))?,
                    &algorithm(oid, &params)?,
                    &key,
                    &bits,
                ])?;
                cuts(Kind::PrivateKeyInfo, &wire)?;
                let value = PrivateKeyInfo::found(read(Kind::PrivateKeyInfo, &wire)?)
                    .ok_or(Error::Shape)?;
                let emitter = value.emitter(&wire)?;
                let encoded = same_in_any_room(|| emitter.clone());
                let independent =
                    pkcs8::PrivateKeyInfo::from_der(&encoded).map_err(|_| Error::Shape)?;
                assert_eq!(independent.public_key.is_some(), public);
            }
        }
        Ok(())
    }
    #[test]
    fn versions_match_optional_public_and_prime_fields() -> Result<(), Error> {
        let mut seed_public = vec![0];
        seed_public.extend([7; 32]);
        for (version, public) in [(0, true), (2, false)] {
            let bits = if public {
                tlv(Tag::context(1), &[&seed_public])?
            } else {
                Vec::new()
            };
            let wire = sequence(&[
                &integer(version)?,
                &algorithm(oid::ED25519, &[])?,
                &octets(&[7])?,
                &bits,
            ])?;
            assert!(matches!(
                read(Kind::PrivateKeyInfo, &wire),
                Err(Error::Version)
            ));
        }
        let wire = sequence(&[&integer(1)?, &algorithm(oid::ED25519, &[])?, &octets(&[7])?])?;
        cuts(Kind::PrivateKeyInfo, &wire)?;
        let wire = sequence(&[&integer(0)?, &octets(&[7; 32])?])?;
        assert!(matches!(
            read(Kind::EcPrivateKey, &wire),
            Err(Error::Version)
        ));
        let wire = sequence(&[&integer(1)?, &octets(&[7; 32])?])?;
        assert!(matches!(read(Kind::EcPrivateKey, &wire), Err(Error::Shape)));
        for multi in [false, true] {
            let wire = rsa(multi, &[7])?;
            let events = run(Get::new(Kind::RsaPrivateKey), &[&wire])?;
            let version = events
                .iter()
                .find_map(|event| match event {
                    Fed::More(Event::Contents {
                        kind: Kind::Version,
                        span,
                    }) => Some(*span),
                    _ => None,
                })
                .ok_or(Error::Shape)?;
            let mut wrong = wire;
            *wrong.get_mut(version.start).ok_or(Error::Shape)? = u8::from(!multi);
            assert!(matches!(
                read(Kind::RsaPrivateKey, &wrong),
                Err(Error::Version)
            ));
        }
        Ok(())
    }
    #[test]
    fn algorithm_parameters_follow_their_algorithm() -> Result<(), Error> {
        for alg in [
            algorithm(oid::ED25519, &tlv(Tag::NULL, &[])?)?,
            algorithm(oid::RSA_ENCRYPTION, &[])?,
            algorithm(oid::EC_PUBLIC_KEY, &[])?,
            algorithm(oid::EC_PUBLIC_KEY, &tlv(Tag::NULL, &[])?)?,
            algorithm(oid::EC_PUBLIC_KEY, &oid_bytes(oid::COMMON_NAME)?)?,
            algorithm(oid::COMMON_NAME, &[])?,
        ] {
            assert!(
                read(
                    Kind::PrivateKeyInfo,
                    &sequence(&[&integer(0)?, &alg, &octets(&[7])?])?
                )
                .is_err()
            );
        }
        Ok(())
    }
    #[test]
    fn seed_scalar_and_point_lengths_follow_their_curve() -> Result<(), Error> {
        for length in [0, 1, 31, 33, 48, 64] {
            assert!(matches!(
                read(Kind::Ed25519PrivateKey, &octets(&vec![7; length])?),
                Err(Error::Length)
            ));
        }
        for width in [0, 1, 31, 33, 47, 49] {
            assert!(
                read(
                    Kind::EcPrivateKey,
                    &sequence(&[&integer(1)?, &octets(&vec![7; width])?])?
                )
                .is_err()
            );
        }
        assert!(matches!(
            read(Kind::EcPrivateKey, &ec(32, None, oid::SECP384R1)?),
            Err(Error::Length)
        ));
        for bits in [&[][..], &[0], &[1, 2], &[8, 0], &[255, 0]] {
            let wire = sequence(&[
                &integer(1)?,
                &algorithm(oid::ED25519, &[])?,
                &octets(&[7])?,
                &tlv(Tag::context(1), &[bits])?,
            ])?;
            assert!(matches!(
                read(Kind::PrivateKeyInfo, &wire),
                Err(Error::Bits)
            ));
        }
        for bits in [&[0, 0][..], &[0, 6], &[0, 4, 1], &[1, 2, 0]] {
            let wire = sequence(&[
                &integer(1)?,
                &octets(&[7; 32])?,
                &tlv(
                    Tag::context(1).as_constructed(),
                    &[&tlv(Tag::BIT_STRING, &[bits])?],
                )?,
            ])?;
            assert!(read(Kind::EcPrivateKey, &wire).is_err());
        }
        Ok(())
    }
    #[test]
    fn public_keys_follow_their_algorithm() -> Result<(), Error> {
        let info = |oid: &[u8], params: &[u8], bits: &[u8]| -> Result<Vec<u8>, Error> {
            sequence(&[
                &integer(1)?,
                &algorithm(oid, params)?,
                &octets(&[7])?,
                &tlv(Tag::context(1), &[bits])?,
            ])
        };
        let p256 = oid_bytes(oid::PRIME256V1)?;
        let p384 = oid_bytes(oid::SECP384R1)?;
        for (length, good) in [(31, false), (32, true), (33, false)] {
            let mut bits = vec![0];
            bits.extend(vec![7; length]);
            let wire = info(oid::ED25519, &[], &bits)?;
            if good {
                cuts(Kind::PrivateKeyInfo, &wire)?;
            } else {
                assert!(matches!(
                    read(Kind::PrivateKeyInfo, &wire),
                    Err(Error::Length)
                ));
            }
        }
        for (params, width) in [(&p256, 32usize), (&p384, 48)] {
            for (form, coordinates, good) in [
                (4, 2 * width, true),
                (2, width, true),
                (3, width, true),
                (4, width, false),
                (2, 2 * width, false),
                (6, 2 * width, false),
                (0, width, false),
            ] {
                let mut bits = vec![0, form];
                bits.extend(vec![7; coordinates]);
                let wire = info(oid::EC_PUBLIC_KEY, params, &bits)?;
                if good {
                    cuts(Kind::PrivateKeyInfo, &wire)?;
                } else {
                    assert!(read(Kind::PrivateKeyInfo, &wire).is_err());
                }
            }
        }
        Ok(())
    }
    #[test]
    fn integer_fields_and_lists_are_minimal_positive_and_well_shaped() -> Result<(), Error> {
        for bad in [&[][..], &[0], &[128], &[0, 1], &[255, 255]] {
            assert!(read(Kind::RsaPrivateKey, &rsa(false, bad)?).is_err());
        }
        assert!(read(Kind::RsaPrivateKey, &rsa(false, &[0, 128])?).is_ok());
        for extra in [
            integer(7)?,
            sequence(&[&integer(7)?])?,
            sequence(&[&integer(7)?, &integer(3)?, &integer(5)?, &integer(9)?])?,
        ] {
            assert!(read(Kind::OtherPrimeInfo, &extra).is_err());
        }
        for attrs in [
            tlv(
                Tag::context(0).as_constructed(),
                &[&sequence(&[
                    &oid_bytes(oid::COMMON_NAME)?,
                    &tlv(Tag::SET, &[])?,
                ])?],
            )?,
            tlv(
                Tag::context(0).as_constructed(),
                &[&sequence(&[&oid_bytes(oid::COMMON_NAME)?, &integer(7)?])?],
            )?,
        ] {
            assert!(
                read(
                    Kind::PrivateKeyInfo,
                    &sequence(&[
                        &integer(0)?,
                        &algorithm(oid::ED25519, &[])?,
                        &octets(&[7])?,
                        &attrs
                    ])?
                )
                .is_err()
            );
        }
        Ok(())
    }
    #[test]
    fn field_order_repetition_and_truncation_are_rejected() -> Result<(), Error> {
        let version = integer(1)?;
        let key = octets(&[7; 32])?;
        let parameters = tlv(
            Tag::context(0).as_constructed(),
            &[&oid_bytes(oid::PRIME256V1)?],
        )?;
        let public = tlv(
            Tag::context(1).as_constructed(),
            &[&tlv(Tag::BIT_STRING, &[&[0, 4], &[7; 64]])?],
        )?;
        for parts in [
            vec![key.as_slice()],
            vec![version.as_slice()],
            vec![&version, &key, &public, &parameters],
            vec![&version, &key, &parameters, &parameters],
        ] {
            assert!(read(Kind::EcPrivateKey, &sequence(&parts)?).is_err());
        }
        let wire = ec(32, Some(4), oid::PRIME256V1)?;
        for cut in 1..wire.len() {
            assert!(read(Kind::EcPrivateKey, wire.get(..cut).ok_or(Error::Shape)?).is_err());
        }
        for span in [
            Span {
                start: usize::MAX,
                end: usize::MAX,
            },
            Span { start: 1, end: 0 },
        ] {
            assert!(Ed25519PrivateKey { seed: span }.emitter(&wire).is_err());
        }
        Ok(())
    }
}
