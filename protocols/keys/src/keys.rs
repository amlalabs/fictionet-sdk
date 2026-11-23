//! DER private keys following RFC 5208, RFC 5958, RFC 5915, RFC 8017
//! and RFC 8410. Messages retain spans, including each field's DER header.

use core::fmt;

use fictionet_codec::emit::room;
use fictionet_codec::parse::{Borrowed, Bytewise, Span, rest};
use fictionet_codec::view::{Name, Place, View};
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};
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
    X25519PrivateKey,
    X448PrivateKey,
    Ed448PrivateKey,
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
        name: Label,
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
            ) => a_kind == b_kind && a_name == b_name && a_header == b_header && a_span == b_span,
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
                    fmt::Debug::fmt(name.text(), out)?;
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
                match event { Event::Close { kind: Kind::$name, fields, .. } => Some(Self { $($field: fields[$slot]),+ }), _ => None }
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
message!(X25519PrivateKey, Tag::OCTET_STRING, key:0);
message!(X448PrivateKey, Tag::OCTET_STRING, key:0);
message!(Ed448PrivateKey, Tag::OCTET_STRING, seed:0);

impl Kind {
    /// RFC 8410 Section 7: the length of a CurvePrivateKey's contents for a
    /// curve key kind; 0 for any other kind.
    const fn curve_key_length(self) -> usize {
        match self {
            Self::Ed25519PrivateKey => curve_key_length(alg::ED25519),
            Self::X25519PrivateKey => curve_key_length(alg::X25519),
            Self::X448PrivateKey => curve_key_length(alg::X448),
            Self::Ed448PrivateKey => curve_key_length(alg::ED448),
            _ => 0,
        }
    }
    fn tag(self) -> Option<Tag> {
        use Kind::*;
        Some(match self {
            PrivateKeyInfo | EcPrivateKey | RsaPrivateKey | OtherPrimeInfo
            | AlgorithmIdentifier | Attribute | OtherPrimeInfos => Tag::SEQUENCE,
            Attributes | Parameters => Tag::context(0).as_constructed(),
            PublicKey => Tag::context(1).as_constructed(),
            AttributeValues => Tag::SET,
            Version | Integer => Tag::INTEGER,
            Ed25519PrivateKey | X25519PrivateKey | X448PrivateKey | Ed448PrivateKey | Octets => {
                Tag::OCTET_STRING
            }
            Oid => Tag::OID,
            Null => Tag::NULL,
            Bits => Tag::BIT_STRING,
            ImplicitBits => Tag::context(1),
            Raw => return None,
        })
    }
    const fn name(self) -> Label {
        use Kind::*;
        match self {
            PrivateKeyInfo => Label::PrivateKeyInfo,
            EcPrivateKey => Label::EcPrivateKey,
            RsaPrivateKey => Label::RsaPrivateKey,
            OtherPrimeInfo => Label::OtherPrimeInfo,
            Ed25519PrivateKey => Label::Ed25519Seed,
            X25519PrivateKey => Label::X25519PrivateKey,
            X448PrivateKey => Label::X448PrivateKey,
            Ed448PrivateKey => Label::Ed448Seed,
            AlgorithmIdentifier => Label::AlgorithmIdentifier,
            Attributes => Label::Attributes,
            Attribute => Label::Attribute,
            AttributeValues => Label::AttributeValues,
            OtherPrimeInfos => Label::OtherPrimeInfos,
            Parameters => Label::Parameters,
            PublicKey => Label::PublicKey,
            Version => Label::Version,
            Integer => Label::Integer,
            Octets => Label::Octets,
            Oid => Label::ObjectIdentifier,
            Null => Label::Null,
            Bits | ImplicitBits => Label::PublicKeyBits,
            Raw => Label::Value,
        }
    }
    const fn field(self, slot: usize) -> Label {
        use Kind::*;
        match (self, slot) {
            (PrivateKeyInfo, 0) => Label::Version,
            (PrivateKeyInfo, 1) => Label::Algorithm,
            (PrivateKeyInfo, 2) => Label::PrivateKey,
            (PrivateKeyInfo, 3) => Label::Attributes,
            (PrivateKeyInfo, 4) => Label::PublicKey,
            (EcPrivateKey, 0) => Label::Version,
            (EcPrivateKey, 1) => Label::PrivateKey,
            (EcPrivateKey, 2) => Label::Parameters,
            (EcPrivateKey, 3) => Label::PublicKey,
            (RsaPrivateKey, 0) => Label::Version,
            (RsaPrivateKey, 1) => Label::Modulus,
            (RsaPrivateKey, 2) => Label::PublicExponent,
            (RsaPrivateKey, 3) => Label::PrivateExponent,
            (RsaPrivateKey, 4) => Label::PrimeOne,
            (RsaPrivateKey, 5) => Label::PrimeTwo,
            (RsaPrivateKey, 6) => Label::ExponentOne,
            (RsaPrivateKey, 7) => Label::ExponentTwo,
            (RsaPrivateKey, 8) => Label::Coefficient,
            (RsaPrivateKey, 9) => Label::OtherPrimeInfos,
            (OtherPrimeInfo, 0) => Label::Prime,
            (OtherPrimeInfo, 1) => Label::Exponent,
            (OtherPrimeInfo, 2) => Label::Coefficient,
            (AlgorithmIdentifier, 0) => Label::Algorithm,
            (AlgorithmIdentifier, 1) => Label::Parameters,
            (Attribute, 0) => Label::Type,
            (Attribute, 1) => Label::Values,
            _ => Label::Value,
        }
    }
}

/// The name of an element in a key's structure: the field it fills in
/// its parent, or its own type where the parent names no field.
///
/// A plain enum, not a `&'static str`, so that comparing two names
/// compares variants: string `==` is an axiom in Aeneas's library.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Label {
    PrivateKeyInfo,
    EcPrivateKey,
    RsaPrivateKey,
    OtherPrimeInfo,
    Ed25519Seed,
    X25519PrivateKey,
    X448PrivateKey,
    Ed448Seed,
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
    ObjectIdentifier,
    Null,
    PublicKeyBits,
    Value,
    Algorithm,
    PrivateKey,
    Modulus,
    PublicExponent,
    PrivateExponent,
    PrimeOne,
    PrimeTwo,
    ExponentOne,
    ExponentTwo,
    Coefficient,
    Prime,
    Exponent,
    Type,
    Values,
}
impl Label {
    /// The name as words, as views show it.
    #[must_use]
    pub const fn text(self) -> &'static str {
        match self {
            Self::PrivateKeyInfo => "private key info",
            Self::EcPrivateKey => "EC private key",
            Self::RsaPrivateKey => "RSA private key",
            Self::OtherPrimeInfo => "other prime info",
            Self::Ed25519Seed => "Ed25519 seed",
            Self::X25519PrivateKey => "X25519 private key",
            Self::X448PrivateKey => "X448 private key",
            Self::Ed448Seed => "Ed448 seed",
            Self::AlgorithmIdentifier => "algorithm identifier",
            Self::Attributes => "attributes",
            Self::Attribute => "attribute",
            Self::AttributeValues => "attribute values",
            Self::OtherPrimeInfos => "other prime infos",
            Self::Parameters => "parameters",
            Self::PublicKey => "public key",
            Self::Version => "version",
            Self::Integer => "integer",
            Self::Octets => "octets",
            Self::ObjectIdentifier => "object identifier",
            Self::Null => "null",
            Self::PublicKeyBits => "public key bits",
            Self::Value => "value",
            Self::Algorithm => "algorithm",
            Self::PrivateKey => "private key",
            Self::Modulus => "modulus",
            Self::PublicExponent => "public exponent",
            Self::PrivateExponent => "private exponent",
            Self::PrimeOne => "prime one",
            Self::PrimeTwo => "prime two",
            Self::ExponentOne => "exponent one",
            Self::ExponentTwo => "exponent two",
            Self::Coefficient => "coefficient",
            Self::Prime => "prime",
            Self::Exponent => "exponent",
            Self::Type => "type",
            Self::Values => "values",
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

/// The identifiers this crate reads that `x509::oid` does not name.
mod ids {
    /// secp521r1 (RFC 5480 Section 2.1.1.1).
    pub const SECP521R1: &[u8] = &[0x2b, 0x81, 0x04, 0x00, 0x23];
    /// id-ecDH (RFC 5480 Section 2.1.2).
    pub const EC_DH: &[u8] = &[0x2b, 0x81, 0x04, 0x01, 0x0c];
    /// id-ecMQV (RFC 5480 Section 2.1.2).
    pub const EC_MQV: &[u8] = &[0x2b, 0x81, 0x04, 0x01, 0x0d];
    /// id-X25519 (RFC 8410 Section 3).
    pub const X25519: &[u8] = &[0x2b, 0x65, 0x6e];
    /// id-X448 (RFC 8410 Section 3).
    pub const X448: &[u8] = &[0x2b, 0x65, 0x6f];
    /// id-Ed448 (RFC 8410 Section 3).
    pub const ED448: &[u8] = &[0x2b, 0x65, 0x71];
}

/// The private-key algorithms, as a frame records them: 0 before the
/// algorithm is read, then one per family of rules.
mod alg {
    /// rsaEncryption (RFC 8017 A.1).
    pub const RSA: u8 = 1;
    /// id-ecPublicKey, id-ecDH and id-ecMQV (RFC 5480 Section 2.1).
    pub const EC: u8 = 2;
    /// id-Ed25519 (RFC 8410 Section 3).
    pub const ED25519: u8 = 3;
    /// id-X25519.
    pub const X25519: u8 = 4;
    /// id-X448.
    pub const X448: u8 = 5;
    /// id-Ed448.
    pub const ED448: u8 = 6;
}

/// RFC 8410 Section 3 and Section 7: the length of the public key, and of
/// the private key, of a curve algorithm; 0 for any other algorithm.
const fn curve_key_length(algorithm: u8) -> usize {
    match algorithm {
        alg::ED25519 | alg::X25519 => 32,
        alg::X448 => 56,
        alg::ED448 => 57,
        _ => 0,
    }
}

/// The components of an AlgorithmIdentifier for `algorithm`: RFC 8017 A.1
/// requires NULL parameters for rsaEncryption, RFC 5480 Section 2.1.1
/// ECParameters for the EC algorithms, and RFC 8410 Section 3 no
/// parameters for the curve algorithms.
const fn algorithm_components(algorithm: u8) -> usize {
    match algorithm {
        alg::RSA | alg::EC => 2,
        _ => 1,
    }
}

/// RFC 5958 Section 2 with RFC 5480 Section 2.2 and RFC 8410 Section 7:
/// the publicKey of a OneAsymmetricKey is in its algorithm's format. For
/// the EC algorithms the BIT STRING contents of `length` octets, whose
/// second octet is `second`, hold an ECPoint on the curve whose
/// coordinates take `curve_len` octets; for a curve algorithm they hold
/// its public key.
const fn public_key_check(
    algorithm: u8,
    curve_len: usize,
    length: usize,
    second: u8,
) -> Result<(), Error> {
    if algorithm == alg::EC {
        let wanted = match point_length(curve_len, second) {
            Ok(wanted) => wanted,
            Err(error) => return Err(error),
        };
        if length != wanted {
            return Err(Error::Length);
        }
        return Ok(());
    }
    let key = curve_key_length(algorithm);
    if key == 0 {
        return Ok(());
    }
    if length != key + 1 {
        return Err(Error::Length);
    }
    Ok(())
}

/// Where the check of an RSAPublicKey is (RFC 8017 A.1.1).
#[derive(Clone, Copy, Debug)]
enum RsaPhase {
    /// The SEQUENCE identifier.
    SequenceTag,
    /// The first octet of a length.
    LengthFirst,
    /// The remaining octets of a long-form length.
    LengthMore,
    /// An INTEGER identifier.
    IntegerTag,
    /// The contents of an INTEGER.
    IntegerContents,
    /// After the publicExponent: nothing may follow.
    Done,
    /// An octet was refused.
    Failed,
}

/// Whose length an RSAPublicKey check reads.
#[derive(Clone, Copy, Debug)]
enum RsaField {
    Sequence,
    Integer,
}

/// The check that the octets of an rsaEncryption publicKey are one DER
/// RSAPublicKey: RFC 8017 A.1.1, `RSAPublicKey ::= SEQUENCE { modulus
/// INTEGER, publicExponent INTEGER }`, with definite lengths in the fewest
/// octets (X.690 10.1) and INTEGER contents in the fewest octets (X.690
/// 8.3.2).
#[derive(Clone, Copy, Debug)]
struct RsaPublic {
    phase: RsaPhase,
    field: RsaField,
    /// Long-form length octets still to read, and how many there are.
    length_octets: usize,
    length_count: usize,
    /// The length being read.
    value: usize,
    /// SEQUENCE contents octets not yet read.
    sequence_left: usize,
    /// INTEGER contents octets not yet read, and read so far.
    integer_left: usize,
    integer_read: usize,
    /// The first contents octet of the INTEGER being read.
    first: u8,
    /// INTEGERs read.
    integers: u8,
}
impl RsaPublic {
    const fn new() -> Self {
        Self {
            phase: RsaPhase::SequenceTag,
            field: RsaField::Sequence,
            length_octets: 0,
            length_count: 0,
            value: 0,
            sequence_left: 0,
            integer_left: 0,
            integer_read: 0,
            first: 0,
            integers: 0,
        }
    }
    /// Whether one whole RSAPublicKey has been read.
    const fn read(&self) -> bool {
        let phase = self.phase;
        matches!(phase, RsaPhase::Done)
    }
    /// One octet; an error is final.
    fn byte(&mut self, byte: u8) -> Result<(), Error> {
        let phase = self.phase;
        let result = match phase {
            RsaPhase::SequenceTag => self.tag(byte, 0x30, RsaField::Sequence),
            RsaPhase::LengthFirst => self.length_first(byte),
            RsaPhase::LengthMore => self.length_more(byte),
            RsaPhase::IntegerTag => self.integer_tag(byte),
            RsaPhase::IntegerContents => self.integer_contents(byte),
            RsaPhase::Done | RsaPhase::Failed => Err(Error::Bits),
        };
        if let Err(error) = result {
            self.phase = RsaPhase::Failed;
            return Err(error);
        }
        Ok(())
    }
    /// Counts one octet inside the SEQUENCE.
    const fn count(&mut self) -> Result<(), Error> {
        if self.sequence_left == 0 {
            return Err(Error::Bits);
        }
        self.sequence_left -= 1;
        Ok(())
    }
    /// Counts an octet of an INTEGER's length inside the SEQUENCE.
    const fn count_field(&mut self) -> Result<(), Error> {
        let field = self.field;
        if matches!(field, RsaField::Integer) {
            return self.count();
        }
        Ok(())
    }
    const fn tag(&mut self, byte: u8, expected: u8, field: RsaField) -> Result<(), Error> {
        if byte != expected {
            return Err(Error::Bits);
        }
        self.field = field;
        self.phase = RsaPhase::LengthFirst;
        Ok(())
    }
    const fn integer_tag(&mut self, byte: u8) -> Result<(), Error> {
        if let Err(error) = self.count() {
            return Err(error);
        }
        self.tag(byte, 0x02, RsaField::Integer)
    }
    const fn length_first(&mut self, byte: u8) -> Result<(), Error> {
        if let Err(error) = self.count_field() {
            return Err(error);
        }
        if byte < 0x80 {
            return self.length_done(byte as usize);
        }
        let octets = (byte & 0x7f) as usize;
        if (octets == 0) | (octets > 4) {
            return Err(Error::Bits);
        }
        self.length_octets = octets;
        self.length_count = octets;
        self.value = 0;
        self.phase = RsaPhase::LengthMore;
        Ok(())
    }
    fn length_more(&mut self, byte: u8) -> Result<(), Error> {
        self.count_field()?;
        if (self.length_octets == self.length_count) & (byte == 0) {
            return Err(Error::Bits);
        }
        let Some(shifted) = self.value.checked_mul(256) else {
            return Err(Error::Bits);
        };
        let Some(value) = shifted.checked_add(usize::from(byte)) else {
            return Err(Error::Bits);
        };
        self.value = value;
        self.length_octets -= 1;
        if self.length_octets != 0 {
            return Ok(());
        }
        if (self.length_count == 1) & (self.value < 0x80) {
            return Err(Error::Bits);
        }
        self.length_done(self.value)
    }
    const fn length_done(&mut self, length: usize) -> Result<(), Error> {
        let field = self.field;
        if matches!(field, RsaField::Sequence) {
            self.sequence_left = length;
            self.phase = RsaPhase::IntegerTag;
            return Ok(());
        }
        if length == 0 {
            return Err(Error::Bits);
        }
        self.integer_left = length;
        self.integer_read = 0;
        self.phase = RsaPhase::IntegerContents;
        Ok(())
    }
    const fn integer_contents(&mut self, byte: u8) -> Result<(), Error> {
        if let Err(error) = self.count() {
            return Err(error);
        }
        if self.integer_read == 0 {
            self.first = byte;
        }
        if self.integer_read == 1 {
            let first = self.first;
            let positive = (first == 0) & (byte < 0x80);
            let negative = (first == 0xff) & (byte >= 0x80);
            if positive | negative {
                return Err(Error::Bits);
            }
        }
        self.integer_read += 1;
        self.integer_left -= 1;
        if self.integer_left != 0 {
            return Ok(());
        }
        self.integers += 1;
        if self.integers == 1 {
            self.phase = RsaPhase::IntegerTag;
            return Ok(());
        }
        if self.sequence_left != 0 {
            return Err(Error::Bits);
        }
        self.phase = RsaPhase::Done;
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
struct Frame {
    result: Result<(), Error>,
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
    /// The contents length of an ECPrivateKey's privateKey.
    key_len: usize,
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
            (AlgorithmIdentifier, 1) => (
                if self.algorithm == alg::RSA {
                    Null
                } else {
                    Oid
                },
                1,
            ),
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
            key_len: 0,
        }
    }

    /// RFC 8017 A.1, RFC 5480 Sections 2.1.1 and 2.1.2, RFC 8410 Section 3:
    /// the algorithm an AlgorithmIdentifier's identifier names.
    fn algorithm_code(&self) -> Result<u8, Error> {
        if self.is_oid(oid::RSA_ENCRYPTION) {
            return Ok(alg::RSA);
        }
        if self.is_oid(oid::EC_PUBLIC_KEY) {
            return Ok(alg::EC);
        }
        if self.is_oid(ids::EC_DH) {
            return Ok(alg::EC);
        }
        if self.is_oid(ids::EC_MQV) {
            return Ok(alg::EC);
        }
        if self.is_oid(oid::ED25519) {
            return Ok(alg::ED25519);
        }
        if self.is_oid(ids::X25519) {
            return Ok(alg::X25519);
        }
        if self.is_oid(ids::X448) {
            return Ok(alg::X448);
        }
        if self.is_oid(ids::ED448) {
            return Ok(alg::ED448);
        }
        Err(Error::Algorithm)
    }

    /// RFC 5480 Section 2.1.1.1: the coordinate width of the named curve
    /// an identifier names.
    fn curve_width(&self) -> Result<usize, Error> {
        if self.is_oid(oid::PRIME256V1) {
            return Ok(32);
        }
        if self.is_oid(oid::SECP384R1) {
            return Ok(48);
        }
        if self.is_oid(ids::SECP521R1) {
            return Ok(66);
        }
        Err(Error::Algorithm)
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
    /// Checks a value once it ends. A frame's `next` counts the components
    /// read, in schema order, so it says which optional components are there.
    fn finish(&self) -> Result<(), Error> {
        use Kind::*;
        match self.kind {
            PrivateKeyInfo => {
                if self.next < 3 {
                    return Err(Error::Shape);
                }
                // RFC 5958 Section 2: a publicKey (the fifth component) needs
                // version v2; a v2 key may leave it out.
                let public = self.next == 5;
                if (self.version == 0) & public {
                    return Err(Error::Version);
                }
            }
            EcPrivateKey => {
                // RFC 5915 Section 3: "MUST always include the parameters field";
                // reading them sets the curve. The privateKey takes
                // ceiling(log2(n)/8) octets, which for the named curves read here
                // is their coordinate width.
                if self.curve_len == 0 {
                    return Err(Error::Shape);
                }
                if self.key_len != self.curve_len {
                    return Err(Error::Length);
                }
            }
            RsaPrivateKey => {
                if self.next < 9 {
                    return Err(Error::Shape);
                }
                // RFC 8017 A.1.2: otherPrimeInfos, the tenth component, is there
                // exactly for version 1.
                if (self.version == 1) != (self.next == 10) {
                    return Err(Error::Version);
                }
            }
            OtherPrimeInfo if self.next != 3 => return Err(Error::Shape),
            AlgorithmIdentifier => {
                if self.algorithm == 0 {
                    return Err(Error::Algorithm);
                }
                if self.next != algorithm_components(self.algorithm) {
                    return Err(Error::Algorithm);
                }
            }
            Parameters | PublicKey if self.next != 1 => return Err(Error::Shape),
            Attribute if self.next != 2 => return Err(Error::Shape),
            AttributeValues | OtherPrimeInfos if self.next == 0 => return Err(Error::Shape),
            Ed25519PrivateKey | X25519PrivateKey | X448PrivateKey | Ed448PrivateKey => {
                if self.length != self.kind.curve_key_length() {
                    return Err(Error::Length);
                }
            }
            Version if self.length != 1 || self.first > 1 => return Err(Error::Version),
            Integer if self.first & 128 != 0 || !self.nonzero => return Err(Error::Integer),
            Bits | ImplicitBits if self.length < 2 || self.first != 0 => return Err(Error::Bits),
            _ => {}
        }
        Ok(())
    }
}

#[derive(Debug)]
pub struct Get {
    root: Kind,
    der: asn1::Value,
    frames: [Frame; asn1::MAX_DEPTH + 1],
    depth: usize,
    done: bool,
    out: Option<Result<Fed<asn1::Event>, Error>>,
    /// The check of the RSAPublicKey inside an rsaEncryption publicKey.
    rsa: RsaPublic,
}
// Written out rather than derived: the derive clones `out` through
// `Option::clone` and `Result::clone`, which Aeneas leaves as axioms. Every
// field but `der` is `Copy`, so each is copied.
impl Clone for Get {
    fn clone(&self) -> Self {
        Self {
            root: self.root,
            der: self.der.clone(),
            frames: self.frames,
            depth: self.depth,
            done: self.done,
            out: self.out,
            rsa: self.rsa,
        }
    }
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
            rsa: RsaPublic::new(),
        }
    }
    fn close(&mut self, span: Span, depth: usize) -> Result<Frame, Error> {
        self.depth = self.depth.checked_sub(1).ok_or(Error::Shape)?;
        if self.depth != depth {
            return Err(Error::Shape);
        }
        let mut frame = *self.frames.get(depth).ok_or(Error::Shape)?;
        frame.finish()?;
        if depth == 0 && frame.kind.curve_key_length() != 0 {
            let value = Span {
                start: span.end.saturating_sub(frame.length),
                end: span.end,
            };
            let Some(field) = frame.fields.get_mut(0) else {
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
        let rsa_read = self.rsa.read();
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
                    parent.algorithm = frame.algorithm_code()?;
                }
                Kind::Oid
                    if parent.kind == Kind::Parameters
                        || parent.kind == Kind::AlgorithmIdentifier && frame.slot == 1 =>
                {
                    parent.curve_len = frame.curve_width()?;
                }
                Kind::Octets if parent.kind == Kind::EcPrivateKey => parent.key_len = frame.length,
                Kind::Parameters => parent.curve_len = frame.curve_len,
                Kind::AlgorithmIdentifier if parent.kind == Kind::PrivateKeyInfo => {
                    parent.algorithm = frame.algorithm;
                    parent.curve_len = frame.curve_len;
                }
                Kind::ImplicitBits if parent.kind == Kind::PrivateKeyInfo => {
                    // RFC 8017 A.1 with RFC 5958 Section 2: an rsaEncryption
                    // publicKey holds one RSAPublicKey.
                    if (parent.algorithm == alg::RSA) & !rsa_read {
                        return Err(Error::Bits);
                    }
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
                    let wanted = point_length(parent.curve_len, frame.first)?;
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
                    parent.advance_tag(header.tag)?
                } else {
                    if self.root.tag().is_some_and(|t| t != header.tag) {
                        return Err(Error::Shape);
                    }
                    (self.root, 0)
                };
                let mut frame = Frame::new(kind, slot);
                if kind == Kind::ImplicitBits {
                    frame.algorithm = self.parent_algorithm(depth);
                }
                let Some(output) = self.frames.get_mut(depth) else {
                    return Err(Error::Shape);
                };
                *output = frame;
                self.depth = self.depth.checked_add(1).ok_or(Error::Length)?;
            }
            asn1::Event::Contents(_) => self.contents(byte.ok_or(Error::Shape)?)?,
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
    /// The algorithm of the frame enclosing the one at `depth`.
    fn parent_algorithm(&self, depth: usize) -> u8 {
        let Some(index) = depth.checked_sub(1) else {
            return 0;
        };
        match self.frames.get(index) {
            Some(parent) => parent.algorithm,
            None => 0,
        }
    }
    /// One contents octet of the innermost value.
    fn contents(&mut self, byte: u8) -> Result<(), Error> {
        let index = self.depth.checked_sub(1).ok_or(Error::Shape)?;
        let Some(frame) = self.frames.get_mut(index) else {
            return Err(Error::Shape);
        };
        frame.step(Time(0), &mut fictionet_core::Piece::new([byte]));
        frame.result?;
        let kind = frame.kind;
        let algorithm = frame.algorithm;
        let length = frame.length;
        if (kind == Kind::ImplicitBits) & (algorithm == alg::RSA) & (length > 1) {
            return self.public_key_byte(byte);
        }
        Ok(())
    }
    /// One octet of the RSAPublicKey in an rsaEncryption publicKey, after the
    /// BIT STRING's unused-bits octet.
    fn public_key_byte(&mut self, byte: u8) -> Result<(), Error> {
        self.rsa.byte(byte)
    }
    /// Holds an event's outcome for the reader; an error ends the parse.
    fn give(&mut self, out: Result<Fed<asn1::Event>, Error>) {
        if let Err(error) = out {
            self.done = true;
            self.out = Some(Err(error));
            return;
        }
        self.out = Some(out);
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
            self.give(out);
        }
        self.out.take()
    }

    fn validate(&mut self, source: &[u8], span: Span) -> Result<(), Error> {
        let input = span.of(source).ok_or(Error::Shape)?;
        let mut piece = Piece::new(Borrowed(input));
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
impl Bytewise for Get {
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
            self.give(out);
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
        let out = match self.take_event() {
            Some(Ok(out)) => out,
            Some(Err(error)) => return Some(Err(error)),
            None => return None,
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
            view.open(Name::Is(name.text()), whole);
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
    let Some(&span) = parts.get(next) else {
        return None;
    };
    let Some(part) = span.of(source) else {
        return None;
    };
    let part = rest(part, offset);
    let count = part.len().min(out.len());
    let complete = count == part.len();
    let Some(from) = part.get(..count) else {
        return None;
    };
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
        for (width, curve) in [
            (32usize, oid::PRIME256V1),
            (48, oid::SECP384R1),
            (66, ids::SECP521R1),
        ] {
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
                point.extend(sequence(&[
                    &tlv(Tag::INTEGER, &[&[51; 16]])?,
                    &integer(3)?,
                ])?);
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
    #[test]
    fn every_curve_key_has_its_length() -> Result<(), Error> {
        for (kind, length) in [
            (Kind::Ed25519PrivateKey, 32usize),
            (Kind::X25519PrivateKey, 32),
            (Kind::X448PrivateKey, 56),
            (Kind::Ed448PrivateKey, 57),
        ] {
            for size in [0, 1, 31, 32, 33, 56, 57, 58] {
                let wire = octets(&vec![7; size])?;
                if size == length {
                    cuts(kind, &wire)?;
                    assert!(matches!(read(kind, &wire)?, Event::Close { .. }));
                } else {
                    assert!(matches!(read(kind, &wire), Err(Error::Length)));
                }
            }
        }
        let wire = octets(&[9; 56])?;
        let value =
            X448PrivateKey::found(read(Kind::X448PrivateKey, &wire)?).ok_or(Error::Shape)?;
        assert_eq!(value.key.of(&wire), Some([9; 56].as_slice()));
        let emitter = value.emitter(&wire)?;
        assert_eq!(same_in_any_room(|| emitter.clone()), wire);
        Ok(())
    }
    #[test]
    fn curve_and_ec_algorithms_are_read() -> Result<(), Error> {
        let info = |oid: &[u8], params: &[u8], bits: &[u8]| -> Result<Vec<u8>, Error> {
            sequence(&[
                &integer(1)?,
                &algorithm(oid, params)?,
                &octets(&[7])?,
                &tlv(Tag::context(1), &[bits])?,
            ])
        };
        for (id, length) in [
            (ids::X25519, 32usize),
            (ids::X448, 56),
            (ids::ED448, 57),
            (oid::ED25519, 32),
        ] {
            for size in [length - 1, length, length + 1] {
                let mut bits = vec![0];
                bits.extend(vec![7; size]);
                let wire = info(id, &[], &bits)?;
                if size == length {
                    cuts(Kind::PrivateKeyInfo, &wire)?;
                } else {
                    assert!(matches!(
                        read(Kind::PrivateKeyInfo, &wire),
                        Err(Error::Length)
                    ));
                }
            }
            let null = tlv(Tag::NULL, &[])?;
            let wire = sequence(&[&integer(0)?, &algorithm(id, &null)?, &octets(&[7])?])?;
            assert!(read(Kind::PrivateKeyInfo, &wire).is_err());
        }
        let p521 = oid_bytes(ids::SECP521R1)?;
        for id in [oid::EC_PUBLIC_KEY, ids::EC_DH, ids::EC_MQV] {
            let mut bits = vec![0, 4];
            bits.extend([7; 132]);
            let wire = info(id, &p521, &bits)?;
            cuts(Kind::PrivateKeyInfo, &wire)?;
            let short = info(id, &p521, &bits[..bits.len() - 1])?;
            assert!(matches!(
                read(Kind::PrivateKeyInfo, &short),
                Err(Error::Length)
            ));
            let wire = sequence(&[&integer(0)?, &algorithm(id, &[])?, &octets(&[7])?])?;
            assert!(matches!(
                read(Kind::PrivateKeyInfo, &wire),
                Err(Error::Algorithm)
            ));
        }
        assert!(matches!(
            read(Kind::EcPrivateKey, &ec(66, Some(4), oid::PRIME256V1)?),
            Err(Error::Length)
        ));
        Ok(())
    }
    #[test]
    fn rsa_public_keys_are_rsa_public_key_values() -> Result<(), Error> {
        let info = |bits: &[u8]| -> Result<Vec<u8>, Error> {
            sequence(&[
                &integer(1)?,
                &algorithm(oid::RSA_ENCRYPTION, &tlv(Tag::NULL, &[])?)?,
                &octets(&rsa(false, &[51; 16])?)?,
                &tlv(Tag::context(1), &[bits])?,
            ])
        };
        let good = sequence(&[&tlv(Tag::INTEGER, &[&[51; 16]])?, &integer(3)?])?;
        let mut bits = vec![0];
        bits.extend(&good);
        let wire = info(&bits)?;
        cuts(Kind::PrivateKeyInfo, &wire)?;
        let independent = {
            use der::Decode;
            pkcs1::RsaPublicKey::from_der(&good).map_err(|_| Error::Shape)?
        };
        assert_eq!(independent.public_exponent.as_bytes(), [3]);
        let negative = sequence(&[&tlv(Tag::INTEGER, &[&[0x80]])?, &integer(3)?])?;
        let mut negative_bits = vec![0];
        negative_bits.extend(&negative);
        cuts(Kind::PrivateKeyInfo, &info(&negative_bits)?)?;
        let mut trailing = bits.clone();
        trailing.push(0);
        let mut unused = bits.clone();
        *unused.first_mut().ok_or(Error::Shape)? = 1;
        for bad in [
            vec![0],
            vec![0, 7],
            bits.get(..bits.len() - 1).ok_or(Error::Shape)?.to_vec(),
            trailing,
            unused,
            [&[0][..], &sequence(&[&integer(3)?])?].concat(),
            [
                &[0][..],
                &sequence(&[&integer(3)?, &integer(3)?, &integer(3)?])?,
            ]
            .concat(),
            [&[0][..], &sequence(&[&integer(3)?, &octets(&[3])?])?].concat(),
            [&[0][..], &tlv(Tag::SET, &[&integer(3)?, &integer(3)?])?].concat(),
            [&[0][..], &tlv(Tag::INTEGER, &[&[0, 3]])?].concat(),
            // A modulus with a redundant leading octet (X.690 8.3.2).
            [
                &[0][..],
                &sequence(&[&tlv(Tag::INTEGER, &[&[0, 0x51]])?, &integer(3)?])?,
            ]
            .concat(),
            // A SEQUENCE length in more octets than it needs (X.690 10.1).
            [
                &[0u8, 0x30, 0x81, 0x06][..],
                &tlv(Tag::INTEGER, &[&[0x51]])?,
                &integer(3)?,
            ]
            .concat(),
            // An indefinite length, which DER does not use.
            [
                &[0u8, 0x30, 0x80][..],
                &tlv(Tag::INTEGER, &[&[0x51]])?,
                &integer(3)?,
                &[0, 0],
            ]
            .concat(),
        ] {
            assert!(read(Kind::PrivateKeyInfo, &info(&bad)?).is_err());
        }
        // A modulus long enough for a long-form length.
        let long = sequence(&[
            &tlv(Tag::INTEGER, &[&[0x51; 200]])?,
            &tlv(Tag::INTEGER, &[&[1, 0, 1]])?,
        ])?;
        let mut long_bits = vec![0];
        long_bits.extend(&long);
        cuts(Kind::PrivateKeyInfo, &info(&long_bits)?)?;
        let independent = {
            use der::Decode;
            pkcs1::RsaPublicKey::from_der(&long).map_err(|_| Error::Shape)?
        };
        assert_eq!(independent.modulus.as_bytes().len(), 200);
        Ok(())
    }
}
