//! Certificates and CRLs following RFC 5280, algorithm parameters following
//! RFC 5480, RFC 5758 and RFC 8410, and PEM following RFC 7468.
//! Parsers retain values and absolute spans. The byte holder calls `check`
//! after each event to validate comparisons between encoded fields.

use fictionet_codec::emit::{PutBytes, room};
use fictionet_codec::parse::{Span, rest};
use fictionet_codec::view::{Name as ViewName, Place, Value as ViewValue, View};
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_core::{Piece, SM, Source, Time as Now};
use fictionet_proto_asn1::asn1::{self, Class, Header, Length, Rules, Tag};

pub const MAX_CERT: usize = 64 * 1024;
pub const MAX_CRL: usize = asn1::MAX_INPUT;
pub const MAX_RDNS: usize = 64;
pub const MAX_RDN_ATTRIBUTES: usize = 16;
pub const MAX_EXTENSIONS: usize = 64;
pub const MAX_GENERAL_NAMES: usize = 1024;
pub const MAX_KEY_PURPOSES: usize = 64;
pub const MAX_DISTRIBUTION_POINTS: usize = 32;
pub const MAX_ACCESS_DESCRIPTIONS: usize = 32;
pub const MAX_REVOKED: usize = 65_536;
pub const MAX_PEM_DATA: usize = asn1::MAX_INPUT;
pub const MAX_PEM_LINE: usize = 64 * 1024;
pub const MAX_PEM_LABEL: usize = 64;
pub const PEM_CERTIFICATE: &str = "CERTIFICATE";
pub const PEM_CRL: &str = "X509 CRL";

const ED25519_BYTES: [u8; 3] = [0x2b, 0x65, 0x70];

const ECDSA_WITH_SHA256_BYTES: [u8; 8] = [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02];

const ECDSA_WITH_SHA384_BYTES: [u8; 8] = [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03];

const EC_PUBLIC_KEY_BYTES: [u8; 7] = [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];

const SUBJECT_ALT_NAME_BYTES: [u8; 3] = [0x55, 0x1d, 0x11];

/// Object identifiers, as content octets.
pub mod oid {
    pub const COMMON_NAME: &[u8] = &[0x55, 0x04, 0x03];
    pub const SURNAME: &[u8] = &[0x55, 0x04, 0x04];
    pub const SERIAL_NUMBER: &[u8] = &[0x55, 0x04, 0x05];
    pub const COUNTRY: &[u8] = &[0x55, 0x04, 0x06];
    pub const LOCALITY: &[u8] = &[0x55, 0x04, 0x07];
    pub const STATE: &[u8] = &[0x55, 0x04, 0x08];
    pub const STREET: &[u8] = &[0x55, 0x04, 0x09];
    pub const ORGANIZATION: &[u8] = &[0x55, 0x04, 0x0a];
    pub const ORGANIZATIONAL_UNIT: &[u8] = &[0x55, 0x04, 0x0b];
    pub const DOMAIN_COMPONENT: &[u8] =
        &[0x09, 0x92, 0x26, 0x89, 0x93, 0xf2, 0x2c, 0x64, 0x01, 0x19];
    pub const USER_ID: &[u8] = &[0x09, 0x92, 0x26, 0x89, 0x93, 0xf2, 0x2c, 0x64, 0x01, 0x01];
    pub const EMAIL_ADDRESS: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x01];
    pub const SUBJECT_KEY_IDENTIFIER: &[u8] = &[0x55, 0x1d, 0x0e];
    pub const KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x0f];
    pub const SUBJECT_ALT_NAME: &[u8] = &super::SUBJECT_ALT_NAME_BYTES;
    pub const ISSUER_ALT_NAME: &[u8] = &[0x55, 0x1d, 0x12];
    pub const BASIC_CONSTRAINTS: &[u8] = &[0x55, 0x1d, 0x13];
    pub const CRL_NUMBER: &[u8] = &[0x55, 0x1d, 0x14];
    pub const REASON_CODE: &[u8] = &[0x55, 0x1d, 0x15];
    pub const CRL_DISTRIBUTION_POINTS: &[u8] = &[0x55, 0x1d, 0x1f];
    pub const CERTIFICATE_POLICIES: &[u8] = &[0x55, 0x1d, 0x20];
    pub const AUTHORITY_KEY_IDENTIFIER: &[u8] = &[0x55, 0x1d, 0x23];
    pub const EXTENDED_KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x25];
    pub const AUTHORITY_INFO_ACCESS: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x01, 0x01];
    pub const SERVER_AUTH: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01];
    pub const CLIENT_AUTH: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x02];
    pub const CODE_SIGNING: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x03];
    pub const EMAIL_PROTECTION: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x04];
    pub const TIME_STAMPING: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x08];
    pub const OCSP_SIGNING: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x09];
    pub const OCSP: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x30, 0x01];
    pub const CA_ISSUERS: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x30, 0x02];
    pub const RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];
    pub const SHA256_WITH_RSA: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b];
    pub const EC_PUBLIC_KEY: &[u8] = &super::EC_PUBLIC_KEY_BYTES;
    pub const PRIME256V1: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];
    pub const SECP384R1: &[u8] = &[0x2b, 0x81, 0x04, 0x00, 0x22];
    pub const ECDSA_WITH_SHA256: &[u8] = &super::ECDSA_WITH_SHA256_BYTES;
    pub const ECDSA_WITH_SHA384: &[u8] = &super::ECDSA_WITH_SHA384_BYTES;
    pub const ED25519: &[u8] = &super::ED25519_BYTES;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Der(asn1::Error),
    Shape,
    Value,
    Version,
    Empty,
    Limit,
    DuplicateExtension,
    SignatureMismatch,
    Pem,
}

impl From<asn1::Error> for Error {
    fn from(error: asn1::Error) -> Self {
        Self::Der(error)
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, out: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(out, "{self:?}")
    }
}
impl core::error::Error for Error {}

/// Schema elements. Raw values retain their complete ASN.1 shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Certificate,
    TbsCertificate,
    Crl,
    TbsCertList,
    RevokedCertificate,
    AlgorithmIdentifier,
    PublicKeyInfo,
    Name,
    Rdn,
    Attribute,
    Value,
    Time,
    Validity,
    Extension,
    Extensions,
    BasicConstraints,
    KeyUsage,
    ReasonFlags,
    ExtendedKeyUsage,
    GeneralName,
    SubjectAltName,
    IssuerAltName,
    SubjectKeyIdentifier,
    AuthorityKeyIdentifier,
    DistributionPoint,
    DistributionPointName,
    CrlDistributionPoints,
    AccessDescription,
    AuthorityInfoAccess,
    CrlNumber,
    CrlReason,
    Oid,
    Integer,
    Bits,
    Boolean,
    Octets,
    Version,
    ExplicitVersion,
    CertificateExtensions,
    CrlExtensions,
    Revoked,
    GeneralNames,
    RelativeName,
    OtherValue,
    Raw,
}

/// Positions of schema nodes and fields, relative to the message start.
#[derive(Copy)]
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
        tag: Tag,
        span: Span,
        fields: [Span; 10],
    },
}
impl core::fmt::Debug for Event {
    fn fmt(&self, out: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fn debug_event(event: Event, out: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match event {
                Event::Open {
                    kind,
                    name,
                    header,
                    span,
                } => {
                    out.write_str("Open { kind: ")?;
                    core::fmt::Debug::fmt(&kind, out)?;
                    out.write_str(", name: ")?;
                    <str as core::fmt::Debug>::fmt(name, out)?;
                    out.write_str(", header: ")?;
                    core::fmt::Debug::fmt(&header, out)?;
                    out.write_str(", span: ")?;
                    core::fmt::Debug::fmt(&span, out)?;
                    out.write_str(" }")
                }
                Event::Contents { kind, span } => {
                    out.write_str("Contents { kind: ")?;
                    core::fmt::Debug::fmt(&kind, out)?;
                    out.write_str(", span: ")?;
                    core::fmt::Debug::fmt(&span, out)?;
                    out.write_str(" }")
                }
                Event::Close {
                    kind,
                    tag,
                    span,
                    fields,
                } => {
                    out.write_str("Close { kind: ")?;
                    core::fmt::Debug::fmt(&kind, out)?;
                    out.write_str(", tag: ")?;
                    core::fmt::Debug::fmt(&tag, out)?;
                    out.write_str(", span: ")?;
                    core::fmt::Debug::fmt(&span, out)?;
                    out.write_str(", fields: ")?;
                    core::fmt::Debug::fmt(&fields, out)?;
                    out.write_str(" }")
                }
            }
        }

        debug_event(*self, out)
    }
}
impl Clone for Event {
    fn clone(&self) -> Self {
        *self
    }
}
impl PartialEq for Event {
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (
                Self::Open {
                    kind,
                    name,
                    header,
                    span,
                },
                Self::Open {
                    kind: other_kind,
                    name: other_name,
                    header: other_header,
                    span: other_span,
                },
            ) => {
                kind == other_kind
                    && <str as PartialEq>::eq(name, other_name)
                    && header == other_header
                    && span == other_span
            }
            (
                Self::Contents { kind, span },
                Self::Contents {
                    kind: other_kind,
                    span: other_span,
                },
            ) => kind == other_kind && span == other_span,
            (
                Self::Close {
                    kind,
                    tag,
                    span,
                    fields,
                },
                Self::Close {
                    kind: other_kind,
                    tag: other_tag,
                    span: other_span,
                    fields: other_fields,
                },
            ) => {
                kind == other_kind
                    && tag == other_tag
                    && span == other_span
                    && fields == other_fields
            }
            _ => false,
        }
    }
}
impl Eq for Event {}

macro_rules! message {
    ($name:ident, $tag:expr, $($field:ident : $slot:literal),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $name { $(pub $field: Span),+ }
        impl $name {
            pub fn parser() -> Get { Get::new(Kind::$name) }
            pub fn found(event: Event) -> Option<Self> {
                match event { Event::Close { kind: Kind::$name, fields, .. } =>
                    Some(Self { $($field: *fields.get($slot)?),+ }), _ => None }
            }
            pub fn emitter<'a>(&self, source: &'a [u8]) -> Result<Put<'a>, Error> {
                let mut parts = [Span::EMPTY; 10]; let mut count = 0usize;
                $(
                    let Some(part) = parts.get_mut(count) else { return Err(Error::Limit); };
                    *part = self.$field;
                    count = count.checked_add(1).ok_or(Error::Limit)?;
                )+
                Put::new(Kind::$name, $tag, source, parts, count)
            }
        }
    };
}

message!(Certificate, Tag::SEQUENCE, tbs:0, signature_algorithm:1, signature:2);
message!(Crl, Tag::SEQUENCE, tbs:0, signature_algorithm:1, signature:2);
message!(TbsCertificate, Tag::SEQUENCE, version:0, serial:1, signature:2, issuer:3,
    validity:4, subject:5, public_key:6, issuer_unique_id:7, subject_unique_id:8, extensions:9);
message!(TbsCertList, Tag::SEQUENCE, version:0, signature:1, issuer:2,
    this_update:3, next_update:4, revoked:5, extensions:6);
message!(RevokedCertificate, Tag::SEQUENCE, serial:0, revocation_date:1, extensions:2);
message!(AlgorithmIdentifier, Tag::SEQUENCE, oid:0, parameters:1);
message!(PublicKeyInfo, Tag::SEQUENCE, algorithm:0, key:1);
message!(Name, Tag::SEQUENCE, rdns:0);
message!(Rdn, Tag::SET, attributes:0);
message!(Attribute, Tag::SEQUENCE, oid:0, value:1);
message!(Validity, Tag::SEQUENCE, not_before:0, not_after:1);
message!(Extension, Tag::SEQUENCE, oid:0, critical:1, value:2);
message!(Extensions, Tag::SEQUENCE, extensions:0);
message!(BasicConstraints, Tag::SEQUENCE, ca:0, path_len:1);
message!(KeyUsage, Tag::BIT_STRING, bits:0);
message!(ReasonFlags, Tag::BIT_STRING, bits:0);
message!(ExtendedKeyUsage, Tag::SEQUENCE, purposes:0);
message!(SubjectAltName, Tag::SEQUENCE, names:0);
message!(IssuerAltName, Tag::SEQUENCE, names:0);
message!(SubjectKeyIdentifier, Tag::OCTET_STRING, key:0);
message!(AuthorityKeyIdentifier, Tag::SEQUENCE, key:0, issuer:1, serial:2);
message!(DistributionPoint, Tag::SEQUENCE, name:0, reasons:1, issuer:2);
message!(CrlDistributionPoints, Tag::SEQUENCE, points:0);
message!(AccessDescription, Tag::SEQUENCE, method:0, location:1);
message!(AuthorityInfoAccess, Tag::SEQUENCE, descriptions:0);
message!(CrlNumber, Tag::INTEGER, number:0);
message!(CrlReason, Tag::ENUMERATED, reason:0);

impl KeyUsage {
    pub const DIGITAL_SIGNATURE: u16 = 1 << 0;
    pub const CONTENT_COMMITMENT: u16 = 1 << 1;
    pub const KEY_ENCIPHERMENT: u16 = 1 << 2;
    pub const DATA_ENCIPHERMENT: u16 = 1 << 3;
    pub const KEY_AGREEMENT: u16 = 1 << 4;
    pub const KEY_CERT_SIGN: u16 = 1 << 5;
    pub const CRL_SIGN: u16 = 1 << 6;
    pub const ENCIPHER_ONLY: u16 = 1 << 7;
    pub const DECIPHER_ONLY: u16 = 1 << 8;
}

impl ReasonFlags {
    pub const KEY_COMPROMISE: u16 = 1 << 1;
    pub const CA_COMPROMISE: u16 = 1 << 2;
    pub const AFFILIATION_CHANGED: u16 = 1 << 3;
    pub const SUPERSEDED: u16 = 1 << 4;
    pub const CESSATION_OF_OPERATION: u16 = 1 << 5;
    pub const CERTIFICATE_HOLD: u16 = 1 << 6;
    pub const PRIVILEGE_WITHDRAWN: u16 = 1 << 7;
    pub const AA_COMPROMISE: u16 = 1 << 8;
}

impl CrlReason {
    pub const UNSPECIFIED: u8 = 0;
    pub const KEY_COMPROMISE: u8 = 1;
    pub const CA_COMPROMISE: u8 = 2;
    pub const AFFILIATION_CHANGED: u8 = 3;
    pub const SUPERSEDED: u8 = 4;
    pub const CESSATION_OF_OPERATION: u8 = 5;
    pub const CERTIFICATE_HOLD: u8 = 6;
    pub const REMOVE_FROM_CRL: u8 = 8;
    pub const PRIVILEGE_WITHDRAWN: u8 = 9;
    pub const AA_COMPROMISE: u8 = 10;
}

/// A choice retains its tag and content positions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Value {
    pub tag: Tag,
    pub contents: Span,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Time {
    pub tag: Tag,
    pub contents: Span,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GeneralName {
    pub tag: Tag,
    pub contents: Span,
}
macro_rules! choice {
    ($name:ident) => {
        impl $name {
            pub fn parser() -> Get {
                Get::new(Kind::$name)
            }
            pub fn found(event: Event) -> Option<Self> {
                match event {
                    Event::Close {
                        kind: Kind::$name,
                        tag,
                        fields,
                        ..
                    } => Some(Self {
                        tag,
                        contents: *fields.first()?,
                    }),
                    _ => None,
                }
            }
            pub fn emitter<'a>(&self, source: &'a [u8]) -> Result<Put<'a>, Error> {
                let mut parts = [Span::EMPTY; 10];
                let Some(part) = parts.first_mut() else {
                    return Err(Error::Shape);
                };
                *part = self.contents;
                Put::new(Kind::$name, self.tag, source, parts, 1)
            }
        }
    };
}
choice!(Value);
choice!(Time);
choice!(GeneralName);

impl SM<Tag> for Frame {
    fn step<I: Source<Tag>>(&mut self, now: Now, inputs: &mut I) -> Option<Now> {
        if self.out.is_some() {
            return None;
        }
        let tag = inputs.next()?;
        let result = self.field(tag);
        self.out = Some(result);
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
    use crate::drive::{Tree, same_in_any_room};
    use fictionet_codec::view;
    use std::vec::Vec;
    fn tlv(tag: u8, contents: &[u8]) -> Vec<u8> {
        let mut bytes = vec![tag];
        if contents.len() < 128 {
            bytes.push(contents.len() as u8);
        } else {
            let length = contents.len().to_be_bytes();
            let digits: Vec<_> = length.into_iter().skip_while(|b| *b == 0).collect();
            bytes.push(128 | digits.len() as u8);
            bytes.extend(digits);
        }
        bytes.extend_from_slice(contents);
        bytes
    }
    fn sequence(parts: &[&[u8]]) -> Vec<u8> {
        tlv(48, &parts.concat())
    }
    fn id(oid: &[u8]) -> Vec<u8> {
        tlv(6, oid)
    }
    fn alg(oid: &[u8], parameters: &[u8]) -> Vec<u8> {
        sequence(&[&id(oid), parameters])
    }
    fn text(value: &[u8]) -> Vec<u8> {
        tlv(12, value)
    }
    fn attribute(oid: &[u8], value: &[u8]) -> Vec<u8> {
        sequence(&[&id(oid), &text(value)])
    }
    fn name(value: &[u8]) -> Vec<u8> {
        sequence(&[&tlv(49, &attribute(oid::COMMON_NAME, value))])
    }
    fn time() -> Vec<u8> {
        tlv(23, b"250101000000Z")
    }
    fn validity() -> Vec<u8> {
        sequence(&[&time(), &tlv(23, b"350101000000Z")])
    }
    fn spki() -> Vec<u8> {
        sequence(&[
            &alg(oid::ED25519, &[]),
            &tlv(3, &[&[0][..], &[9; 32]].concat()),
        ])
    }
    fn extension(oid: &[u8], critical: bool, value: &[u8]) -> Vec<u8> {
        sequence(&[
            &id(oid),
            if critical { &[1, 1, 255] } else { &[] },
            &tlv(4, value),
        ])
    }
    fn tbs(version: u8, subject: &[u8], extensions: &[u8]) -> Vec<u8> {
        let version = if version == 0 {
            Vec::new()
        } else {
            tlv(160, &tlv(2, &[version]))
        };
        sequence(&[
            &version,
            &tlv(2, &[1]),
            &alg(oid::ED25519, &[]),
            &name(b"issuer"),
            &validity(),
            subject,
            &spki(),
            extensions,
        ])
    }
    fn read(kind: Kind, bytes: &[u8], chunks: &[&[u8]]) -> Result<Vec<Fed<Event>>, Error> {
        let mut parser = Get::new(kind);
        let mut events = Vec::new();
        for chunk in chunks {
            let mut piece = Piece::new(*chunk);
            loop {
                if parser.done {
                    if !piece.is_empty() {
                        return Err(Error::Shape);
                    }
                    break;
                }
                let progress = parser.step(Now(0), &mut piece).is_some();
                let mut output = false;
                while let Some(out) = parser.next() {
                    output = true;

                    let out = out?;
                    parser.check(bytes)?;
                    events.push(out);
                }
                if !progress && !output {
                    break;
                }
            }
        }
        parser.end()?;
        Ok(events)
    }
    fn cuts(kind: Kind, bytes: &[u8]) -> Result<(), Error> {
        let whole = read(kind, bytes, &[bytes])?;
        for cut in 0..=bytes.len() {
            let (a, b) = bytes.split_at(cut);
            assert_eq!(read(kind, bytes, &[a, b])?, whole);
        }
        let chunks: Vec<_> = bytes.chunks(1).collect();
        assert_eq!(read(kind, bytes, &chunks)?, whole);
        Ok(())
    }
    fn refused(kind: Kind, bytes: &[u8]) {
        let whole = read(kind, bytes, &[bytes]);
        assert!(whole.is_err(), "{kind:?} accepted a malformed value");
        for cut in 0..=bytes.len() {
            let (a, b) = bytes.split_at(cut);
            assert_eq!(read(kind, bytes, &[a, b]), whole);
        }
    }
    #[test]
    fn signature_algorithms_must_match_including_parameters_and_lengths() -> Result<(), Error> {
        for (inner, outer) in [
            (alg(oid::ED25519, &[]), alg(oid::ECDSA_WITH_SHA256, &[])),
            (
                alg(&[42, 3], &tlv(4, &[1, 2, 3])),
                alg(&[42, 3], &tlv(4, &[1, 2, 4])),
            ),
            (
                alg(&[42, 3], &tlv(4, &[1, 2, 3])),
                alg(&[42, 3], &tlv(4, &[1, 2])),
            ),
            (alg(&[42, 3], &[]), alg(&[42, 3], &tlv(5, &[]))),
        ] {
            let tbs = sequence(&[
                &tlv(2, &[1]),
                &inner,
                &name(b"issuer"),
                &validity(),
                &name(b"subject"),
                &spki(),
            ]);
            let valid = sequence(&[&tbs, &inner, &tlv(3, &[0, 7])]);
            cuts(Kind::Certificate, &valid)?;
            let invalid = sequence(&[&tbs, &outer, &tlv(3, &[0, 7])]);
            refused(Kind::Certificate, &invalid);
            assert!(matches!(
                read(Kind::Certificate, &invalid, &[&invalid]),
                Err(Error::SignatureMismatch)
            ));
            let crl_tbs = sequence(&[&inner, &name(b"issuer"), &time()]);
            refused(Kind::Crl, &sequence(&[&crl_tbs, &outer, &tlv(3, &[0, 7])]));
            cuts(Kind::Crl, &sequence(&[&crl_tbs, &inner, &tlv(3, &[0, 7])]))?;
        }
        Ok(())
    }
    #[test]
    fn issuer_is_nonempty_and_empty_subject_needs_critical_alternative_names() -> Result<(), Error>
    {
        let a = alg(oid::ED25519, &[]);
        refused(
            Kind::TbsCertificate,
            &sequence(&[
                &tlv(2, &[1]),
                &a,
                &sequence(&[]),
                &validity(),
                &name(b"subject"),
                &spki(),
            ]),
        );
        refused(Kind::TbsCertificate, &tbs(0, &sequence(&[]), &[]));
        for critical in [false, true] {
            let extensions = tlv(
                163,
                &sequence(&[&extension(
                    oid::SUBJECT_ALT_NAME,
                    critical,
                    &sequence(&[&tlv(130, b"example.com")]),
                )]),
            );
            let bytes = tbs(2, &sequence(&[]), &extensions);
            if critical {
                cuts(Kind::TbsCertificate, &bytes)?;
            } else {
                refused(Kind::TbsCertificate, &bytes);
            }
        }
        Ok(())
    }
    #[test]
    fn certificates_and_crls_roundtrip_with_independent_decoders_and_views() -> Result<(), Error> {
        for version in 0..=2 {
            let wire = sequence(&[
                &tbs(version, &name(b"subject"), &[]),
                &alg(oid::ED25519, &[]),
                &tlv(3, &[0, 7]),
            ]);
            cuts(Kind::Certificate, &wire)?;
            let events = read(Kind::Certificate, &wire, &[&wire])?;
            let event = events.last().copied().ok_or(Error::Shape)?.found();
            let value = Certificate::found(event).ok_or(Error::Shape)?;
            let emitter = value.emitter(&wire)?;
            let emitted = same_in_any_room(|| emitter.clone());
            let (_, independent) =
                x509_parser::parse_x509_certificate(&emitted).map_err(|_| Error::Value)?;
            assert_eq!(
                independent.tbs_certificate.as_ref(),
                value.tbs.of(&wire).ok_or(Error::Shape)?
            );
            let mut tree = Tree::default();
            assert_eq!(
                view::read(&mut Certificate::parser(), &wire, 0, &mut tree)?,
                wire.len()
            );
            tree.closed();
            tree.covers(Span {
                start: 0,
                end: wire.len(),
            });
        }
        let wire = sequence(&[
            &sequence(&[&alg(oid::ED25519, &[]), &name(b"issuer"), &time()]),
            &alg(oid::ED25519, &[]),
            &tlv(3, &[0, 7]),
        ]);
        cuts(Kind::Crl, &wire)?;
        assert!(x509_parser::parse_x509_crl(&wire).is_ok());
        Ok(())
    }
    fn pem(bytes: &[u8], chunks: &[&[u8]]) -> Result<Vec<Fed<PemEvent>>, Error> {
        let mut parser = PemBlocks::new();
        let mut events = Vec::new();
        for chunk in chunks {
            let mut piece = Piece::new(*chunk);
            loop {
                let progress = parser.step(Now(0), &mut piece).is_some();
                let mut output = false;
                while let Some(out) = parser.next() {
                    output = true;

                    events.push(out?);
                    parser.check(bytes)?;
                }
                if !progress && !output {
                    break;
                }
            }
        }
        parser.end()?;
        Ok(events)
    }
    #[test]
    fn pem_labels_padding_boundaries_and_truncation_are_checked() {
        for bad in [
            b"-----BEGIN CERTIFICATE-----\nYQ=\n-----END CERTIFICATE-----".as_slice(),
            b"-----BEGIN CERTIFICATE-----\nYQ==YQ==\n-----END CERTIFICATE-----",
            b"-----BEGIN CERTIFICATE-----\nYQ==\n-----END X509 CRL-----",
            b"-----BEGIN CERTIFICATE-----\nYQ==\n-----END CERTIFICATE----",
            b"-----BEGIN CERTIFICATE-----\n?AAA\n-----END CERTIFICATE-----",
        ] {
            for cut in 0..=bad.len() {
                let (a, b) = bad.split_at(cut);
                assert!(pem(bad, &[a, b]).is_err());
            }
        }
        for label in [
            b" leading".as_slice(),
            b"trailing ",
            b"A--B",
            b"A  B",
            &[b'a'; 65],
        ] {
            assert!(PemBlock { label, data: &[] }.emitter().is_err());
        }
    }
    #[test]
    fn pem_decoding_preserves_input_data_and_is_independent_of_cuts() -> Result<(), Error> {
        for label in [
            b"CERTIFICATE".as_slice(),
            b"X509 CRL",
            b"PRIVATE KEY",
            b"A-B C",
            b"A B-C",
            b"",
        ] {
            for length in [0, 1, 2, 3, 47, 48, 49, 128] {
                let data: Vec<_> = (0..length).map(|n| n as u8).collect();
                let emitter = PemBlock { label, data: &data }.emitter()?;
                let wire = same_in_any_room(|| emitter.clone());
                let whole = pem(&wire, &[&wire])?;
                for cut in 0..=wire.len() {
                    let (a, b) = wire.split_at(cut);
                    assert_eq!(pem(&wire, &[a, b])?, whole);
                }
                let chunks: Vec<_> = wire.chunks(1).collect();
                assert_eq!(pem(&wire, &chunks)?, whole);
                let mut decoded = Vec::new();
                for event in whole {
                    match event.found() {
                        PemEvent::Data { bytes, len } => {
                            decoded.extend_from_slice(bytes.get(..len).ok_or(Error::Pem)?)
                        }
                        PemEvent::Begin { label: span } | PemEvent::End { label: span } => {
                            assert_eq!(span.of(&wire), Some(label))
                        }
                    }
                }
                assert_eq!(decoded, data);
                if !label.is_empty() {
                    let (_, independent) =
                        x509_parser::pem::parse_x509_pem(&wire).map_err(|_| Error::Pem)?;
                    assert_eq!(independent.contents, data);
                }
            }
        }
        let plain = b"text\r\n-----BEGIN CERTIFICATE-----\rYQ==\r\n-----END CERTIFICATE-----";
        let whole = pem(plain, &[plain])?;
        for cut in 0..=plain.len() {
            let (a, b) = plain.split_at(cut);
            assert_eq!(pem(plain, &[a, b])?, whole);
        }
        Ok(())
    }
    #[test]
    fn length_bounds_truncation_and_arbitrary_inputs_are_checked() -> Result<(), Error> {
        let wire = name(b"test");
        for cut in 1..wire.len() {
            let prefix = wire.get(..cut).ok_or(Error::Shape)?;
            assert!(read(Kind::Name, prefix, &[prefix]).is_err());
        }
        refused(Kind::Name, &[48, 128, 0, 0]);
        refused(Kind::Name, &[48, 129, 0]);
        refused(
            Kind::Attribute,
            &sequence(&[&id(oid::COMMON_NAME), &text(b"test"), &text(b"extra")]),
        );
        assert!(
            Name {
                rdns: Span {
                    start: 1,
                    end: usize::MAX
                }
            }
            .emitter(&wire)
            .is_err()
        );
        let oversized = sequence(&[&vec![7; MAX_CERT]]);
        assert!(matches!(
            read(Kind::Certificate, &oversized, &[&oversized]),
            Err(Error::Limit)
        ));
        assert!(
            PemBlock {
                label: b"CERTIFICATE",
                data: &vec![7; MAX_PEM_DATA + 1]
            }
            .emitter()
            .is_err()
        );
        let long = vec![b'a'; MAX_PEM_LINE + 1];
        assert!(matches!(pem(&long, &[&long]), Err(Error::Limit)));
        let mut seed = 71u32;
        for length in 0..128 {
            let mut bytes = Vec::new();
            for _ in 0..length {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                bytes.push((seed >> 24) as u8);
            }
            for kind in [
                Kind::Certificate,
                Kind::Crl,
                Kind::Value,
                Kind::GeneralName,
                Kind::BasicConstraints,
            ] {
                let whole = read(kind, &bytes, &[&bytes]);
                for cut in 0..=bytes.len() {
                    let (a, b) = bytes.split_at(cut);
                    assert_eq!(read(kind, &bytes, &[a, b]), whole);
                }
            }
        }
        Ok(())
    }
    #[test]
    fn lists_accept_their_limit_and_reject_an_additional_item() -> Result<(), Error> {
        for (kind, tag, item, limit) in [
            (
                Kind::Name,
                48,
                tlv(49, &attribute(oid::COMMON_NAME, b"a")),
                MAX_RDNS,
            ),
            (
                Kind::Rdn,
                49,
                attribute(oid::COMMON_NAME, b"a"),
                MAX_RDN_ATTRIBUTES,
            ),
            (
                Kind::ExtendedKeyUsage,
                48,
                id(oid::SERVER_AUTH),
                MAX_KEY_PURPOSES,
            ),
            (Kind::SubjectAltName, 48, tlv(130, b"a"), MAX_GENERAL_NAMES),
            (Kind::IssuerAltName, 48, tlv(130, b"a"), MAX_GENERAL_NAMES),
            (
                Kind::CrlDistributionPoints,
                48,
                sequence(&[&tlv(160, &tlv(160, &tlv(130, b"a")))]),
                MAX_DISTRIBUTION_POINTS,
            ),
            (
                Kind::AuthorityInfoAccess,
                48,
                sequence(&[&id(oid::OCSP), &tlv(134, b"https://a")]),
                MAX_ACCESS_DESCRIPTIONS,
            ),
        ] {
            let mut contents = item.repeat(limit);
            let wire = tlv(tag, &contents);
            read(kind, &wire, &[&wire])?;
            contents.extend(item);
            let wire = tlv(tag, &contents);
            assert!(matches!(read(kind, &wire, &[&wire]), Err(Error::Limit)));
        }
        let mut contents = Vec::new();
        for i in 0..MAX_EXTENSIONS {
            contents.extend(extension(&[42, 3, i as u8], false, &tlv(5, &[])));
        }
        let wire = sequence(&[&contents]);
        read(Kind::Extensions, &wire, &[&wire])?;
        contents.extend(extension(
            &[42, 3, MAX_EXTENSIONS as u8],
            false,
            &tlv(5, &[]),
        ));
        let wire = sequence(&[&contents]);
        assert!(matches!(
            read(Kind::Extensions, &wire, &[&wire]),
            Err(Error::Limit)
        ));
        let frame = [
            b"-----BEGIN CERTIFICATE-----\n".as_slice(),
            &[vec![b' '; MAX_PEM_LINE], vec![b'\n']]
                .concat()
                .repeat(MAX_PEM_FRAME / MAX_PEM_LINE + 1),
        ]
        .concat();
        assert!(matches!(pem(&frame, &[&frame]), Err(Error::Limit)));
        Ok(())
    }
    #[test]
    fn names_preserve_set_order_and_primitive_choices_roundtrip() -> Result<(), Error> {
        use x509_parser::prelude::FromDer;
        let a = attribute(oid::COMMON_NAME, b"a");
        let b = attribute(oid::COUNTRY, b"US");
        for (first, second) in [(&a, &b), (&b, &a)] {
            let wire = sequence(&[&tlv(49, &[first.as_slice(), second.as_slice()].concat())]);
            cuts(Kind::Name, &wire)?;
            let (_, independent) =
                x509_parser::x509::X509Name::from_der(&wire).map_err(|_| Error::Value)?;
            let (_, first) = x509_parser::x509::AttributeTypeAndValue::from_der(first)
                .map_err(|_| Error::Value)?;
            assert!(
                independent
                    .iter_attributes()
                    .next()
                    .is_some_and(|a| a.attr_type() == first.attr_type())
            );
        }
        for (kind, wire) in [
            (Kind::BasicConstraints, sequence(&[])),
            (
                Kind::BasicConstraints,
                sequence(&[&tlv(1, &[255]), &tlv(2, &[3])]),
            ),
            (Kind::KeyUsage, tlv(3, &[7, 128])),
            (Kind::ReasonFlags, tlv(3, &[6, 64])),
            (Kind::SubjectKeyIdentifier, tlv(4, &[9, 8])),
            (Kind::CrlNumber, tlv(2, &[1])),
            (Kind::CrlReason, tlv(10, &[8])),
            (Kind::Time, tlv(24, b"20500101000000Z")),
            (Kind::GeneralName, tlv(129, b"a@b")),
            (Kind::GeneralName, tlv(130, b"example.com")),
            (Kind::GeneralName, tlv(134, b"https://example.com")),
            (Kind::GeneralName, tlv(135, &[1; 16])),
            (Kind::GeneralName, tlv(136, oid::COMMON_NAME)),
        ] {
            cuts(kind, &wire)?;
        }
        Ok(())
    }
    #[test]
    fn pending_outputs_and_completed_messages_leave_the_source_untouched() -> Result<(), Error> {
        let wire = sequence(&[
            &tbs(0, &name(b"subject"), &[]),
            &alg(oid::ED25519, &[]),
            &tlv(3, &[0, 7]),
        ]);
        let joined = [wire.as_slice(), wire.as_slice()].concat();
        let mut piece = Piece::new(joined.as_slice());
        let mut parser = Certificate::parser();
        for _ in 0..2 {
            loop {
                let before = piece.len();
                let progress = parser.step(Now(11), &mut piece).is_some();
                let left = piece.len();
                assert_eq!(progress, left < before);
                assert!(parser.step(Now(11), &mut piece).is_none());
                assert_eq!(piece.len(), left);
                let event = parser.next().ok_or(Error::Shape)??;
                if event.is_last() {
                    break;
                }
            }
            let left = piece.len();
            assert!(parser.step(Now(11), &mut piece).is_none());
            assert_eq!(piece.len(), left);
            parser.reset();
        }
        assert!(piece.is_empty());
        Ok(())
    }
    #[test]
    fn x509_algorithm_parameter_presence_follows_the_algorithm_rfc() {
        for id in [oid::ED25519, oid::ECDSA_WITH_SHA256, oid::ECDSA_WITH_SHA384] {
            refused(Kind::AlgorithmIdentifier, &alg(id, &tlv(5, &[])));
        }
        refused(Kind::AlgorithmIdentifier, &alg(oid::EC_PUBLIC_KEY, &[]));
        refused(
            Kind::AlgorithmIdentifier,
            &alg(oid::EC_PUBLIC_KEY, &tlv(5, &[])),
        );
        refused(
            Kind::AlgorithmIdentifier,
            &sequence(&[&id(oid::RSA_ENCRYPTION), &tlv(5, &[]), &tlv(5, &[])]),
        );
    }
    #[test]
    fn x509_versions_gate_optional_fields() {
        refused(
            Kind::TbsCertificate,
            &sequence(&[
                &tlv(0xa0, &tlv(2, &[0])),
                &tlv(2, &[1]),
                &alg(oid::ED25519, &[]),
                &name(b"issuer"),
                &validity(),
                &name(b"subject"),
                &spki(),
            ]),
        );
        for version in [3, 255] {
            refused(Kind::TbsCertificate, &tbs(version, &name(b"subject"), &[]));
        }
        let extensions = tlv(
            0xa3,
            &sequence(&[&extension(oid::BASIC_CONSTRAINTS, false, &tlv(0x30, &[]))]),
        );
        for version in 0..=1 {
            refused(
                Kind::TbsCertificate,
                &tbs(version, &name(b"subject"), &extensions),
            );
        }
        let a = alg(oid::ED25519, &[]);
        for version in [0, 2, 255] {
            refused(
                Kind::TbsCertList,
                &sequence(&[&tlv(2, &[version]), &a, &name(b"issuer"), &time()]),
            );
        }
        refused(
            Kind::TbsCertificate,
            &sequence(&[
                &tlv(2, &[1]),
                &a,
                &name(b"issuer"),
                &validity(),
                &name(b"subject"),
                &spki(),
                &tlv(0x81, &[0, 7]),
            ]),
        );
        refused(
            Kind::TbsCertList,
            &sequence(&[
                &a,
                &name(b"issuer"),
                &time(),
                &tlv(
                    0xa0,
                    &sequence(&[&extension(oid::CRL_NUMBER, false, &tlv(2, &[1]))]),
                ),
            ]),
        );
    }
    #[test]
    fn x509_extensions_are_unique_and_required_lists_are_nonempty() {
        let e = extension(oid::SUBJECT_KEY_IDENTIFIER, false, &tlv(4, &[1]));
        refused(Kind::Extensions, &sequence(&[&e, &e]));
        for kind in [
            Kind::Extensions,
            Kind::ExtendedKeyUsage,
            Kind::SubjectAltName,
            Kind::IssuerAltName,
            Kind::CrlDistributionPoints,
            Kind::AuthorityInfoAccess,
        ] {
            refused(kind, &sequence(&[]));
        }
        refused(Kind::Rdn, &tlv(0x31, &[]));
        refused(Kind::Name, &sequence(&[&tlv(0x31, &[])]));
    }
    #[test]
    fn x509_basic_constraints_and_named_bits_obey_their_value_rules() {
        refused(Kind::BasicConstraints, &sequence(&[&tlv(1, &[0])]));
        refused(
            Kind::Extension,
            &sequence(&[
                &id(oid::SUBJECT_KEY_IDENTIFIER),
                &tlv(1, &[0]),
                &tlv(4, &tlv(4, &[1])),
            ]),
        );
        refused(Kind::BasicConstraints, &sequence(&[&tlv(2, &[1])]));
        refused(
            Kind::BasicConstraints,
            &sequence(&[&tlv(1, &[0]), &tlv(2, &[1])]),
        );
        refused(
            Kind::BasicConstraints,
            &sequence(&[&tlv(1, &[255]), &tlv(2, &[255])]),
        );
        for body in [&[][..], &[0], &[7, 0], &[1, 1], &[8, 0], &[0, 128, 0, 1]] {
            refused(Kind::KeyUsage, &tlv(3, body));
        }
        for body in [&[0, 128][..], &[0, 128, 0], &[0, 0, 0, 1]] {
            refused(Kind::KeyUsage, &tlv(3, body));
            refused(Kind::ReasonFlags, &tlv(3, body));
        }
        refused(Kind::CrlNumber, &tlv(2, &[255]));
        for reason in [7, 11, 127, 128, 255] {
            refused(Kind::CrlReason, &tlv(10, &[reason]));
        }
    }
    #[test]
    fn x509_general_names_have_the_required_forms_and_contents() {
        for bytes in [
            tlv(0x81, b""),
            tlv(0x82, b""),
            tlv(0x82, b" "),
            tlv(0x82, &[128]),
            tlv(0x86, b"relative/path"),
            tlv(0x86, b"scheme:"),
            tlv(0x86, b"1bad:part"),
            tlv(0x87, &[1; 5]),
            tlv(0x88, &[128, 0]),
            tlv(0xa4, &sequence(&[])),
            tlv(0x84, &[]),
            tlv(0xa2, &text(b"name")),
            tlv(0x89, &[1]),
        ] {
            refused(Kind::GeneralName, &bytes);
        }
        refused(Kind::AuthorityKeyIdentifier, &sequence(&[&tlv(0x82, &[1])]));
        refused(
            Kind::AuthorityKeyIdentifier,
            &sequence(&[&tlv(0xa1, &tlv(0x82, b"issuer"))]),
        );
        refused(Kind::DistributionPoint, &sequence(&[&tlv(0x81, &[0, 128])]));
        let directory = tlv(0xa4, &name(b"issuer"));
        let relative = tlv(0xa0, &tlv(0xa1, &attribute(oid::COMMON_NAME, b"relative")));
        refused(
            Kind::DistributionPoint,
            &sequence(&[&tlv(0xa2, &tlv(0x82, b"issuer"))]),
        );
        refused(
            Kind::DistributionPoint,
            &sequence(&[
                &relative,
                &tlv(0xa2, &[directory.clone(), directory].concat()),
            ]),
        );
    }
    #[test]
    fn x509_profile_times_require_seconds_utc_and_the_years_matching_their_choice() {
        for wire in [
            tlv(23, b"2501010000Z"),
            tlv(23, b"250101000000+0000"),
            tlv(24, b"20500101000000.1Z"),
            tlv(24, b"20490101000000Z"),
            tlv(24, b"205001010000Z"),
        ] {
            refused(Kind::Time, &wire);
        }
    }
}

/// Canonical PEM output: 64 base64 characters per line, with LF endings.
#[derive(Clone, Debug)]
pub struct PutPem<'a> {
    label: &'a [u8],
    data: fictionet_codec::base64::Encode<'a>,
    state: u8,
    offset: usize,
    column: u8,
    empty: bool,
}

impl PutPem<'_> {
    fn part(&self) -> Option<u8> {
        match self.state {
            0 => PEM_BEGIN.get(self.offset).copied(),
            1 | 5 => self.label.get(self.offset).copied(),
            2 | 6 => b"-----\n".get(self.offset).copied(),
            4 => PEM_END.get(self.offset).copied(),
            _ => None,
        }
    }
}
impl Emit for PutPem<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut used = 0usize;
        let mut stopped = false;
        while used < out.len() && self.state != 7 && !stopped {
            if let Some(slot) = out.get_mut(used) {
                if self.state == 3 {
                    if self.column == 64 {
                        *slot = b'\n';
                        self.column = 0;
                        used = used.saturating_add(1);
                    } else {
                        let (n, done) = self.data.emit(core::slice::from_mut(slot));
                        if n != 0 {
                            self.column = self.column.saturating_add(1);
                            used = used.saturating_add(1);
                        }
                        if done {
                            self.state = if self.empty { 4 } else { 8 };
                        }
                        stopped = n == 0 && !done;
                    }
                } else if self.state == 8 {
                    *slot = b'\n';
                    self.column = 0;
                    self.state = 4;
                    used = used.saturating_add(1);
                } else {
                    match self.part() {
                        Some(byte) => {
                            *slot = byte;
                            self.offset = self.offset.saturating_add(1);
                            used = used.saturating_add(1);
                        }
                        None => {
                            self.state = self.state.saturating_add(1);
                            self.offset = 0;
                        }
                    }
                }
            }
        }
        if self.state == 6 && self.offset == b"-----\n".len() {
            self.state = 7;
        }
        (used, self.state == 7)
    }
}

/// Streaming schema validation. Call `check` with the held encoding after
/// each event; comparisons use the spans recorded so far.
#[derive(Clone, Debug)]
pub struct Get {
    root: Kind,
    der: asn1::Value,
    frames: [Frame; asn1::MAX_DEPTH + 1],
    depth: usize,
    done: bool,
    out: Option<Result<Fed<asn1::Event>, Error>>,
    byte: Option<u8>,
    algorithms: [Span; 2],
    ids: [Span; MAX_EXTENSIONS],
    id_count: usize,
    compare_ids: bool,
    compare_algorithms: bool,
    length: usize,
    first: u8,
    second: u8,
    last: u8,
    number: Option<u128>,
    oid_arc: u128,
    oid_continued: bool,
    nonzero: bool,
    bits_past_limit: bool,
    ascii: bool,
    uri: u8,
    year: u32,
}
impl Get {
    fn show_event<V: View>(&self, event: Event, place: Place<'_>, view: &mut V) {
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
                view.open(
                    ViewName::Is(name),
                    Span {
                        start: at.start,
                        end,
                    },
                );
                view.field(ViewName::Is("header"), at, place.bytes(at));
            }
            Event::Contents { kind, span } => {
                let at = place.span(span);
                let tag = match self.depth.checked_sub(1) {
                    Some(index) => self.frames.get(index).map(|frame| frame.tag),
                    None => None,
                };
                let text = kind == Kind::Time
                    || kind == Kind::GeneralName
                        && tag.is_some_and(|t| matches!(t.number, 1 | 2 | 6))
                    || tag.is_some_and(|t| {
                        matches!(
                            t,
                            Tag::UTF8_STRING
                                | Tag::PRINTABLE_STRING
                                | Tag::IA5_STRING
                                | Tag::NUMERIC_STRING
                        )
                    });
                if text {
                    match at.of(place.input) {
                        Some(bytes) => {
                            view.field(ViewName::Is("contents"), at, ViewValue::Text(bytes))
                        }
                        None => view.field(ViewName::Is("contents"), at, ViewValue::Missing),
                    }
                } else {
                    view.field(ViewName::Is("contents"), at, place.bytes(at));
                }
            }
            Event::Close { .. } => view.close(),
        }
    }

    fn check_part(
        &mut self,
        source: &[u8],
        span: Span,
        held: &impl Fn(usize) -> Option<u8>,
    ) -> Result<(), Error> {
        let Some(part) = span.of(source) else {
            return Err(Error::Shape);
        };
        let mut piece = Piece::new(part);
        let mut stopped = false;
        let mut result = Ok(());
        while !stopped && result.is_ok() {
            if self.done {
                if !piece.is_empty() {
                    result = Err(Error::Shape);
                }
                stopped = true;
            } else {
                let progress = self.step(Now(0), &mut piece).is_some();
                match self.next() {
                    Some(Ok(_)) => result = self.check_with(held),
                    Some(Err(error)) => result = Err(error),
                    None => stopped = !progress,
                }
            }
        }
        result
    }

    fn new(root: Kind) -> Self {
        Self {
            root,
            der: asn1::Value::new(Rules::Der),
            frames: [Frame::EMPTY; asn1::MAX_DEPTH + 1],
            depth: 0,
            done: false,
            out: None,
            byte: None,
            algorithms: [Span::EMPTY; 2],
            ids: [Span::EMPTY; MAX_EXTENSIONS],
            id_count: 0,
            compare_ids: false,
            compare_algorithms: false,
            length: 0,
            first: 0,
            second: 0,
            last: 0,
            number: Some(0),
            oid_arc: 0,
            oid_continued: false,
            nonzero: false,
            bits_past_limit: false,
            ascii: true,
            uri: 0,
            year: 0,
        }
    }
    /// Checks equality of the recorded signature algorithms and uniqueness
    /// of extension identifiers against bytes retained by the caller.
    pub fn check<B: AsRef<[u8]>>(&self, bytes: B) -> Result<(), Error> {
        let bytes = bytes.as_ref();
        self.check_with(&move |at| bytes.get(at).copied())
    }
    fn check_with(&self, held: &impl Fn(usize) -> Option<u8>) -> Result<(), Error> {
        let [inner, outer] = self.algorithms;
        if self.compare_algorithms && !equal(held, inner, outer)? {
            return Err(Error::SignatureMismatch);
        }
        if self.compare_ids {
            check_ids(held, &self.ids, self.id_count)?;
        }
        Ok(())
    }
    /// The kind and slot of a child with this tag, as its parent (or, at the
    /// top, the root) accepts it.
    fn child(&mut self, parent_index: Option<usize>, tag: Tag) -> Result<(Kind, usize), Error> {
        let Some(index) = parent_index else {
            if !accepts(self.root, tag, false) {
                return Err(Error::Shape);
            }
            return Ok((self.root, 0));
        };
        let Some(parent) = self.frames.get_mut(index) else {
            return Err(Error::Shape);
        };
        parent.step(Now(0), &mut fictionet_core::FromIter(core::iter::once(tag)));
        parent.next().ok_or(Error::Shape)?
    }
    fn kind_and_slot(&self, index: Option<usize>) -> Option<(Kind, usize)> {
        let frame = self.frames.get(index?)?;
        Some((frame.kind, frame.slot))
    }
    /// A distribution point's CRL issuer names may only be directory names.
    fn check_issuer_name(
        &self,
        kind: Kind,
        tag: Tag,
        parent: Option<(Kind, usize)>,
        depth: usize,
    ) -> Result<(), Error> {
        if kind != Kind::GeneralName {
            return Ok(());
        }
        let Some((Kind::GeneralNames, 2)) = parent else {
            return Ok(());
        };
        let Some(grandparent) = self.kind_and_slot(depth.checked_sub(2)) else {
            return Ok(());
        };
        if (grandparent.0 == Kind::DistributionPoint) & (tag != Tag::context(4).as_constructed()) {
            return Err(Error::Value);
        }
        Ok(())
    }
    /// A CRL's extensions need version 2: every TBSCertList above them must say so.
    fn open_extensions(&mut self, kind: Kind, depth: usize) -> Result<(), Error> {
        if kind != Kind::Extensions {
            return Ok(());
        }
        self.id_count = 0;
        let mut index = 0usize;
        let mut result = Ok(());
        while index < depth && result.is_ok() {
            let frame = self
                .frames
                .get(index)
                .map(|frame| (frame.kind, frame.flags));
            result = match frame {
                Some((Kind::TbsCertList, flags)) if flags & 3 != 1 => Err(Error::Version),
                Some(_) => Ok(()),
                None => Err(Error::Shape),
            };
            index = index.saturating_add(1);
        }
        result
    }
    fn open(
        &mut self,
        header: Header,
        span: Span,
        depth: usize,
    ) -> Result<(Kind, &'static str), Error> {
        if depth != self.depth {
            return Err(Error::Shape);
        }
        let Length::Definite(length) = header.length else {
            return Err(Error::Shape);
        };
        let parent_index = depth.checked_sub(1);
        let (kind, slot) = self.child(parent_index, header.tag)?;
        let parent = self.kind_and_slot(parent_index);
        self.check_issuer_name(kind, header.tag, parent, depth)?;
        let end = span.end.checked_add(length).ok_or(Error::Limit)?;
        if (depth == 0) & (end > max_length(kind)) {
            return Err(Error::Limit);
        }
        let next_frame = Frame {
            kind,
            tag: header.tag,
            span: Span {
                start: span.start,
                end,
            },
            body: Span {
                start: span.end,
                end,
            },
            slot,
            ..Frame::EMPTY
        };
        {
            let Some(frame) = self.frames.get_mut(depth) else {
                return Err(Error::Limit);
            };
            *frame = next_frame;
        }
        self.depth = depth.checked_add(1).ok_or(Error::Limit)?;
        self.open_extensions(kind, depth)?;
        if !header.tag.constructed {
            self.length = 0;
            self.first = 0;
            self.second = 0;
            self.last = 0;
            self.number = Some(0);
            self.oid_arc = 0;
            self.oid_continued = false;
            self.nonzero = false;
            self.bits_past_limit = false;
            self.ascii = true;
            self.uri = 0;
            self.year = 0;
        }
        let name = match parent {
            Some((parent_kind, _)) => Frame::field_name(parent_kind, slot, kind),
            None => kind.name(),
        };
        Ok((kind, name))
    }
    fn advance_byte(&mut self, byte: u8) -> Result<Kind, Error> {
        let frame = self
            .frames
            .get(self.depth.checked_sub(1).ok_or(Error::Shape)?)
            .ok_or(Error::Shape)?;
        let (kind, number) = (frame.kind, frame.tag.number);
        self.keep_byte(byte);
        match kind {
            Kind::Oid => {
                self.number = self
                    .number
                    .and_then(|n| n.checked_mul(256))
                    .and_then(|n| n.checked_add(u128::from(byte)));
            }
            Kind::GeneralName => self.general_name_byte(number, byte)?,
            Kind::KeyUsage | Kind::ReasonFlags => self.bits_byte(byte),
            Kind::Time => self.year_byte(byte)?,
            _ => {}
        }
        self.finish_byte(kind)
    }
    fn finish_byte(&mut self, kind: Kind) -> Result<Kind, Error> {
        self.length = self.length.checked_add(1).ok_or(Error::Limit)?;
        Ok(kind)
    }
    /// Keeps the first, second and last contents bytes.
    fn keep_byte(&mut self, byte: u8) {
        if self.length == 0 {
            self.first = byte;
        }
        if self.length == 1 {
            self.second = byte;
        }
        self.last = byte;
    }
    fn general_name_byte(&mut self, number: u32, byte: u8) -> Result<(), Error> {
        match number {
            8 => return self.registered_id_byte(byte),
            1 | 2 => self.ascii &= byte.is_ascii(),
            6 => {
                self.ascii &= byte.is_ascii();
                self.uri = uri_state(self.uri, byte);
            }
            _ => {}
        }
        Ok(())
    }
    /// One byte of a registeredID name's OID: base-128 arcs, minimally encoded.
    fn registered_id_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.length >= asn1::MAX_OID_LEN {
            return Err(Error::Value);
        }
        if !self.oid_continued & (byte == 128) {
            return Err(Error::Value);
        }
        self.oid_arc = self
            .oid_arc
            .checked_mul(128)
            .and_then(|n| n.checked_add(u128::from(byte & 127)))
            .ok_or(Error::Value)?;
        self.oid_continued = byte & 128 != 0;
        if !self.oid_continued {
            self.oid_arc = 0;
        }
        Ok(())
    }
    /// Notes nonzero bits in a KeyUsage or ReasonFlags BIT STRING.
    fn bits_byte(&mut self, byte: u8) {
        if self.length > 0 {
            self.nonzero |= byte != 0;
        }
        if self.length > 2 {
            self.bits_past_limit |= byte != 0;
        }
    }
    /// The first four bytes of a time are the year's digits.
    fn year_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.length >= 4 {
            return Ok(());
        }
        if !byte.is_ascii_digit() {
            return Err(Error::Value);
        }
        self.year = self
            .year
            .checked_mul(10)
            .and_then(|n| n.checked_add(u32::from(byte.saturating_sub(b'0'))))
            .ok_or(Error::Value)?;
        Ok(())
    }
    fn is_oid<const N: usize>(length: usize, value: Option<u128>, bytes: [u8; N]) -> bool {
        let mut number = Some(0u128);
        let mut index = 0usize;
        while let Some(byte) = bytes.get(index).copied() {
            number = match number {
                Some(number) => match number.checked_mul(256) {
                    Some(number) => number.checked_add(u128::from(byte)),
                    None => None,
                },
                None => None,
            };
            index = index.saturating_add(1);
        }
        length == bytes.len() && value == number
    }
    fn primitive_check(&mut self, frame: Frame) -> Result<(), Error> {
        use Kind::*;
        let parent_index = self.depth.checked_sub(2);
        let p = self.kind_and_slot(parent_index).map(|(kind, _)| kind);
        match frame.kind {
            Version => self.version_check(p),
            Oid => self.oid_check(frame, p, parent_index),
            Boolean => self.boolean_check(p, parent_index),
            Integer => self.integer_check(frame, p),
            CrlNumber => {
                if self.first & 128 != 0 {
                    return Err(Error::Value);
                }
                Ok(())
            }
            CrlReason => {
                if self.length != 1 {
                    return Err(Error::Value);
                }
                if !matches!(self.first, 0..=6 | 8..=10) {
                    return Err(Error::Value);
                }
                Ok(())
            }
            Time => self.time_check(frame),
            Bits | KeyUsage | ReasonFlags => self.bits_check(frame),
            GeneralName => self.general_name_check(frame),
            _ => Ok(()),
        }
    }
    fn version_check(&mut self, p: Option<Kind>) -> Result<(), Error> {
        use Kind::*;
        if self.length != 1 {
            return Err(Error::Version);
        }
        if self.first > 2 {
            return Err(Error::Version);
        }
        if (p == Some(ExplicitVersion)) & (self.first == 0) {
            return Err(Error::Version);
        }
        let mut index = 0usize;
        let mut result = Ok(());
        while index < self.depth.saturating_sub(1) && result.is_ok() {
            match self.frames.get_mut(index) {
                Some(ancestor) => {
                    if ancestor.kind == TbsCertificate {
                        ancestor.flags = (ancestor.flags & !3) | self.first;
                    }
                    if ancestor.kind == TbsCertList {
                        if self.first != 1 {
                            result = Err(Error::Version);
                        } else {
                            ancestor.flags |= 1;
                        }
                    }
                }
                None => result = Err(Error::Shape),
            }
            index = index.saturating_add(1);
        }
        result
    }
    fn oid_check(
        &mut self,
        frame: Frame,
        p: Option<Kind>,
        parent_index: Option<usize>,
    ) -> Result<(), Error> {
        if !matches!(p, Some(Kind::AlgorithmIdentifier | Kind::Extension)) {
            return Ok(());
        }
        let flags = self.signature_flags();
        let alternative_names = Self::is_oid(self.length, self.number, SUBJECT_ALT_NAME_BYTES);
        let index = parent_index.ok_or(Error::Shape)?;
        let Some(parent) = self.frames.get_mut(index) else {
            return Err(Error::Shape);
        };
        if p == Some(Kind::Extension) {
            if alternative_names {
                parent.flags |= 1;
            }
            return self.keep_extension_id(frame.body);
        }
        if frame.slot == 0 {
            parent.flags = flags;
        }
        Ok(())
    }
    /// 1 for a signature algorithm with no parameters, 2 for an EC public key.
    fn signature_flags(&self) -> u8 {
        if Self::is_oid(self.length, self.number, ED25519_BYTES) {
            return 1;
        }
        if Self::is_oid(self.length, self.number, ECDSA_WITH_SHA256_BYTES) {
            return 1;
        }
        if Self::is_oid(self.length, self.number, ECDSA_WITH_SHA384_BYTES) {
            return 1;
        }
        if Self::is_oid(self.length, self.number, EC_PUBLIC_KEY_BYTES) {
            return 2;
        }
        0
    }
    /// Keeps where an extension's identifier is, to check they are unique.
    fn keep_extension_id(&mut self, body: Span) -> Result<(), Error> {
        let Some(slot) = self.ids.get_mut(self.id_count) else {
            return Err(Error::Limit);
        };
        *slot = body;
        self.id_count = self.id_count.checked_add(1).ok_or(Error::Limit)?;
        self.compare_ids = true;
        Ok(())
    }
    fn boolean_check(&mut self, p: Option<Kind>, parent_index: Option<usize>) -> Result<(), Error> {
        let default_written = matches!(p, Some(Kind::Extension | Kind::BasicConstraints));
        if (self.first == 0) & default_written {
            return Err(Error::Value);
        }
        if self.first == 0 {
            return Ok(());
        }
        let index = parent_index.ok_or(Error::Shape)?;
        let Some(parent) = self.frames.get_mut(index) else {
            return Err(Error::Shape);
        };
        parent.flags |= if p == Some(Kind::Extension) { 2 } else { 1 };
        Ok(())
    }
    fn integer_check(&self, frame: Frame, p: Option<Kind>) -> Result<(), Error> {
        let out_of_range =
            (self.first & 128 != 0) | (self.length > 9) | ((self.length == 9) & (self.first != 0));
        if (p == Some(Kind::BasicConstraints)) & out_of_range {
            return Err(Error::Value);
        }
        if frame.tag.class != Class::ContextSpecific {
            return Ok(());
        }
        if self.length == 0 {
            return Err(Error::Value);
        }
        let positive_padding = (self.first == 0) & (self.second & 128 == 0);
        let negative_padding = (self.first == 255) & (self.second & 128 != 0);
        if (self.length > 1) & (positive_padding | negative_padding) {
            return Err(Error::Value);
        }
        Ok(())
    }
    fn time_check(&self, frame: Frame) -> Result<(), Error> {
        if self.last != b'Z' {
            return Err(Error::Value);
        }
        if (frame.tag == Tag::UTC_TIME) & (self.length != 13) {
            return Err(Error::Value);
        }
        if (frame.tag == Tag::GENERALIZED_TIME) & ((self.length != 15) | (self.year < 2050)) {
            return Err(Error::Value);
        }
        Ok(())
    }
    fn bits_check(&self, frame: Frame) -> Result<(), Error> {
        if self.length == 0 {
            return Err(Error::Value);
        }
        if self.first > 7 {
            return Err(Error::Value);
        }
        if (self.length == 1) & (self.first != 0) {
            return Err(Error::Value);
        }
        let mask = u8::MAX
            .checked_shr(8u32.saturating_sub(u32::from(self.first)))
            .unwrap_or(0);
        if (self.length > 1) & (self.last & mask != 0) {
            return Err(Error::Value);
        }
        if (frame.kind == Kind::KeyUsage) & !self.nonzero {
            return Err(Error::Value);
        }
        if frame.kind == Kind::Bits {
            return Ok(());
        }
        if self.bits_past_limit {
            return Err(Error::Value);
        }
        if self.length <= 1 {
            return Ok(());
        }
        if self.last == 0 {
            return Err(Error::Value);
        }
        if u32::from(self.first) != self.last.trailing_zeros() {
            return Err(Error::Value);
        }
        Ok(())
    }
    fn general_name_check(&self, frame: Frame) -> Result<(), Error> {
        match frame.tag.number {
            1 => self.ascii_name_check(),
            2 => {
                self.ascii_name_check()?;
                if (self.length == 1) & (self.first == b' ') {
                    return Err(Error::Value);
                }
                Ok(())
            }
            6 => {
                self.ascii_name_check()?;
                if self.uri != 3 {
                    return Err(Error::Value);
                }
                Ok(())
            }
            7 => {
                if !matches!(self.length, 4 | 16) {
                    return Err(Error::Value);
                }
                Ok(())
            }
            8 => {
                if (self.length == 0) | self.oid_continued {
                    return Err(Error::Value);
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
    fn ascii_name_check(&self) -> Result<(), Error> {
        if (self.length == 0) | !self.ascii {
            return Err(Error::Value);
        }
        Ok(())
    }
    fn close(&mut self, depth: usize) -> Result<Frame, Error> {
        if self.depth.checked_sub(1) != Some(depth) {
            return Err(Error::Shape);
        }
        let mut frame = *self.frames.get(depth).ok_or(Error::Shape)?;
        frame.finish()?;
        self.contents_check(frame)?;
        if (frame.kind == Kind::TbsCertificate) & (frame.flags & 4 != 0) & (frame.flags & 8 == 0) {
            return Err(Error::Value);
        }
        self.depth = depth;
        let Some(index) = depth.checked_sub(1) else {
            return Ok(frame);
        };
        let Some(parent) = self.frames.get_mut(index) else {
            return Err(Error::Shape);
        };
        parent.child(frame)?;
        let parent_kind = parent.kind;
        self.keep_algorithm(frame, parent_kind)?;
        self.note_critical_alt_names(frame, depth)?;
        Ok(frame)
    }
    fn contents_check(&mut self, frame: Frame) -> Result<(), Error> {
        if frame.tag.constructed {
            return Ok(());
        }
        self.primitive_check(frame)
    }
    /// Keeps where the TBS and outer signature algorithms are, to compare them.
    fn keep_algorithm(&mut self, frame: Frame, parent_kind: Kind) -> Result<(), Error> {
        let slot = match (frame.kind, self.root, parent_kind) {
            (
                Kind::AlgorithmIdentifier,
                Kind::Certificate | Kind::Crl,
                Kind::TbsCertificate | Kind::TbsCertList,
            ) => 0,
            (
                Kind::AlgorithmIdentifier,
                Kind::Certificate | Kind::Crl,
                Kind::Certificate | Kind::Crl,
            ) => 1,
            _ => return Ok(()),
        };
        let Some(algorithm) = self.algorithms.get_mut(slot) else {
            return Err(Error::Shape);
        };
        *algorithm = frame.span;
        self.compare_algorithms = slot == 1;
        Ok(())
    }
    /// A critical subjectAltName extension lets the certificate's subject be empty.
    fn note_critical_alt_names(&mut self, frame: Frame, depth: usize) -> Result<(), Error> {
        if frame.kind != Kind::Extension {
            return Ok(());
        }
        if frame.flags & 3 != 3 {
            return Ok(());
        }
        let mut index = 0usize;
        let mut result = Ok(());
        while index < depth && result.is_ok() {
            match self.frames.get_mut(index) {
                Some(ancestor) => {
                    if ancestor.kind == Kind::TbsCertificate {
                        ancestor.flags |= 8;
                    }
                }
                None => result = Err(Error::Shape),
            }
            index = index.saturating_add(1);
        }
        result
    }
    fn event(&mut self, event: Fed<asn1::Event>, byte: Option<u8>) -> Result<Fed<Event>, Error> {
        self.compare_ids = false;
        self.compare_algorithms = false;
        let last = event.is_last();
        let event = match event.found() {
            asn1::Event::Header {
                header,
                span,
                depth,
            } => {
                let (kind, name) = self.open(header, span, depth)?;
                Event::Open {
                    kind,
                    name,
                    header,
                    span,
                }
            }
            asn1::Event::Contents(span) => Event::Contents {
                kind: self.advance_byte(byte.ok_or(Error::Shape)?)?,
                span,
            },
            asn1::Event::End { span, depth, .. } => {
                let frame = self.close(depth)?;
                Event::Close {
                    kind: frame.kind,
                    tag: frame.tag,
                    span,
                    fields: frame.fields,
                }
            }
        };
        self.done = last;
        Ok(if last {
            Fed::Last(event)
        } else {
            Fed::More(event)
        })
    }
}
fn held_byte(
    head: &[u8],
    source: &[u8],
    parts: &[Span],
    count: usize,
    mut at: usize,
) -> Option<u8> {
    if let Some(&byte) = head.get(at) {
        return Some(byte);
    }
    at = at.checked_sub(head.len())?;
    let mut index = 0usize;
    let mut found = None;
    while index < count && found.is_none() {
        let span = parts.get(index).map(|span| (span.start, span.len()));
        match span {
            Some((start, length)) => {
                if at < length {
                    found = match start.checked_add(at) {
                        Some(at) => source.get(at).copied(),
                        None => None,
                    };
                    index = count;
                } else {
                    at = at.saturating_sub(length);
                }
            }
            None => index = count,
        }
        index = index.saturating_add(1);
    }
    found
}

fn check_ids(held: &impl Fn(usize) -> Option<u8>, ids: &[Span], count: usize) -> Result<(), Error> {
    let at = count.checked_sub(1).ok_or(Error::Shape)?;
    let left = ids
        .get(at)
        .map(|span| Span {
            start: span.start,
            end: span.end,
        })
        .ok_or(Error::Shape)?;
    let mut index = 0usize;
    let mut result = Ok(());
    while index < at && result.is_ok() {
        let right = ids
            .get(index)
            .map(|span| Span {
                start: span.start,
                end: span.end,
            })
            .ok_or(Error::Shape);
        result = match right {
            Ok(right) => equal(held, left, right).and_then(|same| {
                if same {
                    Err(Error::DuplicateExtension)
                } else {
                    Ok(())
                }
            }),
            Err(error) => Err(error),
        };
        index = index.saturating_add(1);
    }
    result?;
    Ok(())
}

fn equal(held: &impl Fn(usize) -> Option<u8>, left: Span, right: Span) -> Result<bool, Error> {
    if left.start > left.end || right.start > right.end {
        return Err(Error::Shape);
    }
    if left.len() != right.len() {
        return Ok(false);
    }
    let mut offset = 0usize;
    let mut result = Ok(true);
    while offset < left.len() && result == Ok(true) {
        result = match (
            left.start.checked_add(offset),
            right.start.checked_add(offset),
        ) {
            (Some(a), Some(b)) => match (held(a), held(b)) {
                (Some(a), Some(b)) => {
                    if a == b {
                        Ok(true)
                    } else {
                        Ok(false)
                    }
                }
                _ => Err(Error::Shape),
            },
            _ => Err(Error::Limit),
        };
        offset = offset.saturating_add(1);
    }
    result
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
            self.out = Some(event.map_err(Error::from));
            self.byte = Some(byte);
        }
    }
}

impl SM<u8> for Get {
    fn step<I: Source<u8>>(&mut self, now: Now, inputs: &mut I) -> Option<Now> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Event>, Error>> for Get {
    fn next(&mut self) -> Option<Result<Fed<Event>, Error>> {
        let (event, byte) = match self.out.take() {
            Some(event) => (event, self.byte.take()),
            None => {
                if self.done {
                    return None;
                }
                (self.der.next()?.map_err(Error::from), None)
            }
        };
        let out = match event {
            Ok(event) => self.event(event, byte),
            Err(error) => Err(error),
        };
        if out.is_err() {
            self.done = true;
        }
        Some(out)
    }
}
impl Parse for Get {
    type Out = Event;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        self.der.end().map_err(Error::from)
    }
    fn reset(&mut self) {
        *self = Self::new(self.root);
    }
    fn show<V: View>(&self, event: &Event, place: Place<'_>, view: &mut V) {
        self.show_event(*event, place, view);
    }
}

#[derive(Debug)]
pub struct Put<'a> {
    header: asn1::PutHeader,
    source: &'a [u8],
    parts: [Span; 10],
    count: usize,
    at: usize,
    offset: usize,
}
impl Clone for Put<'_> {
    fn clone(&self) -> Self {
        Self {
            header: self.header.clone(),
            source: self.source,
            parts: self.parts,
            count: self.count,
            at: self.at,
            offset: self.offset,
        }
    }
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
            return Err(Error::Shape);
        }
        let mut index = 0usize;
        let mut valid = true;
        let source_len = source.len();
        while index < count && valid {
            valid = parts
                .get(index)
                .is_some_and(|span| span.start <= span.end && span.end <= source_len);
            index = index.saturating_add(1);
        }
        if !valid {
            return Err(Error::Shape);
        }
        let mut length = Some(0usize);
        let mut index = 0usize;
        while index < count {
            let part_length = parts.get(index).map(|span| span.len());
            length = match (length, part_length) {
                (Some(length), Some(part_length)) => length.checked_add(part_length),
                _ => None,
            };
            index = index.saturating_add(1);
        }
        let length = length.ok_or(Error::Limit)?;
        let header = Header {
            tag,
            length: Length::Definite(length),
        }
        .emitter(Rules::Der)?;
        let mut encoded = [0; asn1::HEADER_ROOM];
        let mut h = header.clone();
        let (used, done) = h.emit(&mut encoded);
        if !done {
            return Err(Error::Shape);
        }
        let Some(head) = encoded.get(..used) else {
            return Err(Error::Shape);
        };
        let held = move |at| held_byte(head, source, &parts, count, at);
        let mut parser = Get::new(kind);
        parser.check_part(
            &encoded,
            Span {
                start: 0,
                end: used,
            },
            &held,
        )?;
        let mut index = 0usize;
        let mut result = Ok(());
        while index < count && result.is_ok() {
            let span = parts.get(index).map(|span| Span {
                start: span.start,
                end: span.end,
            });
            result = match span {
                Some(span) => parser.check_part(source, span, &held),
                None => Err(Error::Shape),
            };
            index = index.saturating_add(1);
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
            at: 0,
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
        let mut stopped = false;
        let source = self.source;
        while self.at < self.count && !stopped {
            let span = self.parts.get(self.at).map(|span| Span {
                start: span.start,
                end: span.end,
            });
            let progress = match span {
                Some(span) => match span.of(source) {
                    Some(part) => {
                        Some(PutBytes::new(rest(part, self.offset)).emit(room(out, used)))
                    }
                    None => None,
                },
                None => None,
            };
            match progress {
                Some((n, done)) => {
                    self.offset = self.offset.saturating_add(n);
                    used = used.saturating_add(n);
                    if done {
                        self.at = self.at.saturating_add(1);
                        self.offset = 0;
                    } else {
                        stopped = true;
                    }
                }
                None => stopped = true,
            }
        }
        (used, self.at >= self.count)
    }
}

const PEM_BEGIN: [u8; 11] = *b"-----BEGIN ";
const PEM_END: [u8; 9] = *b"-----END ";
const MAX_PEM_CHARS: usize = MAX_PEM_DATA.div_ceil(3) * 4;
pub const MAX_PEM_FRAME: usize = 2 * MAX_PEM_CHARS + 2 * MAX_PEM_LINE;
fn valid_label(label: &[u8]) -> bool {
    if label.len() > MAX_PEM_LABEL {
        return false;
    }
    let mut index = 0usize;
    let mut separator = true;
    while let Some(&byte) = label.get(index) {
        let character = (33..=126).contains(&byte) && byte != b'-';
        if !character && (!matches!(byte, b' ' | b'-') || separator) {
            return false;
        }
        separator = !character;
        index = index.saturating_add(1);
    }
    label.is_empty() || !separator
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PemBlock<'a> {
    pub label: &'a [u8],
    pub data: &'a [u8],
}
impl<'a> PemBlock<'a> {
    pub fn parser() -> PemBlocks {
        PemBlocks::new()
    }
    pub fn emitter(self) -> Result<PutPem<'a>, Error> {
        if !valid_label(self.label) {
            return Err(Error::Pem);
        }
        if self.data.len() > MAX_PEM_DATA {
            return Err(Error::Limit);
        }
        Ok(PutPem {
            label: self.label,
            data: fictionet_codec::base64::Encode::new(self.data),
            state: 0,
            offset: 0,
            column: 0,
            empty: self.data.is_empty(),
        })
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PemEvent {
    Begin { label: Span },
    Data { bytes: [u8; 3], len: usize },
    End { label: Span },
}
/// Boundary spans and numeric base64 state; no input text is retained.
#[derive(Clone, Debug)]
pub struct PemBlocks {
    state: u8,
    position: usize,
    line_len: usize,
    prefix: usize,
    discard: bool,
    label_start: usize,
    label_len: usize,
    dashes: usize,
    separator: bool,
    suffix: bool,
    labels: [Span; 2],
    bits: u32,
    have: u8,
    pads: u8,
    padded: bool,
    count: usize,
    frame_len: usize,
    out: Option<Result<Fed<PemEvent>, Error>>,
}
impl Default for PemBlocks {
    fn default() -> Self {
        Self::new()
    }
}
impl PemBlocks {
    pub const fn new() -> Self {
        Self {
            state: 0,
            position: 0,
            line_len: 0,
            prefix: 0,
            discard: false,
            label_start: 0,
            label_len: 0,
            dashes: 0,
            separator: false,
            suffix: false,
            labels: [Span::EMPTY; 2],
            bits: 0,
            have: 0,
            pads: 0,
            padded: false,
            count: 0,
            frame_len: 0,
            out: None,
        }
    }
    /// The owner compares the BEGIN and END label spans in its held text.
    pub fn check<B: AsRef<[u8]>>(&self, bytes: B) -> Result<(), Error> {
        let bytes = bytes.as_ref();
        if self.state == 3
            && !equal(
                &move |at| bytes.get(at).copied(),
                self.labels.first().copied().ok_or(Error::Pem)?,
                self.labels.get(1).copied().ok_or(Error::Pem)?,
            )?
        {
            return Err(Error::Pem);
        }
        Ok(())
    }
    /// The next byte of the boundary's "-----BEGIN " or "-----END " prefix, if
    /// any is left, and the prefix's length.
    fn prefix_byte(&self) -> (Option<u8>, usize) {
        if self.state == 2 {
            (PEM_END.get(self.prefix).copied(), PEM_END.len())
        } else {
            (PEM_BEGIN.get(self.prefix).copied(), PEM_BEGIN.len())
        }
    }
    fn boundary(&mut self, byte: u8, at: usize) -> Result<bool, Error> {
        let (expected, length) = self.prefix_byte();
        if let Some(expected) = expected {
            if expected != byte {
                if self.state == 2 {
                    return Err(Error::Pem);
                }
                self.discard = true;
                return Ok(false);
            }
            self.prefix = self.prefix.checked_add(1).ok_or(Error::Limit)?;
            if self.prefix == length {
                self.label_start = at.checked_add(1).ok_or(Error::Limit)?;
            }
            return Ok(false);
        }
        if self.suffix {
            if !matches!(byte, b' ' | b'\t' | 11 | 12) {
                return Err(Error::Pem);
            }
            return Ok(false);
        }
        if byte == b'-' {
            self.dashes = self.dashes.checked_add(1).ok_or(Error::Limit)?;
            if self.dashes == 5 {
                if self.separator {
                    return Err(Error::Pem);
                }
                self.suffix = true;
                return Ok(true);
            }
            return Ok(false);
        }
        if self.dashes > 1 {
            return Err(Error::Pem);
        }
        self.label_dash()?;
        let separated = byte == b' ';
        let misplaced_space = separated & ((self.label_len == 0) | self.separator);
        let unprintable = !separated & !(33..=126).contains(&byte);
        if misplaced_space | unprintable {
            return Err(Error::Pem);
        }
        self.label_len = self.label_len.checked_add(1).ok_or(Error::Limit)?;
        if self.label_len > MAX_PEM_LABEL {
            return Err(Error::Limit);
        }
        self.separator = separated;
        Ok(false)
    }
    /// A single dash before another label character separates words of the label.
    fn label_dash(&mut self) -> Result<(), Error> {
        if self.dashes != 1 {
            return Ok(());
        }
        if self.label_len == 0 {
            return Err(Error::Pem);
        }
        if self.separator {
            return Err(Error::Pem);
        }
        self.label_len = self.label_len.checked_add(1).ok_or(Error::Limit)?;
        self.separator = true;
        self.dashes = 0;
        Ok(())
    }
    fn clear_line(&mut self) {
        self.line_len = 0;
        self.prefix = 0;
        self.discard = false;
        self.label_len = 0;
        self.dashes = 0;
        self.separator = false;
        self.suffix = false;
    }
    fn advance_byte(&mut self, byte: u8) -> Result<Option<Fed<PemEvent>>, Error> {
        let at = self.position;
        self.position = self.position.checked_add(1).ok_or(Error::Limit)?;
        self.count_byte(byte)?;
        if matches!(byte, b'\r' | b'\n') {
            return self.end_line();
        }
        if self.state == 0 {
            if !self.discard {
                self.boundary(byte, at)?;
            }
            return Ok(None);
        }
        if (self.state == 1) & (self.line_len == 1) & (byte == b'-') {
            self.state = 2;
        }
        if self.state == 2 {
            return self.end_boundary(byte, at);
        }
        self.data_byte(byte)
    }
    /// Counts the byte against the line and frame limits.
    fn count_byte(&mut self, byte: u8) -> Result<(), Error> {
        self.line_len = self.line_len.checked_add(1).ok_or(Error::Limit)?;
        let line_end = matches!(byte, b'\r' | b'\n');
        if !line_end & (self.line_len > MAX_PEM_LINE) {
            return Err(Error::Limit);
        }
        if self.state == 0 {
            return Ok(());
        }
        self.frame_len = self.frame_len.checked_add(1).ok_or(Error::Limit)?;
        if self.frame_len > MAX_PEM_FRAME {
            return Err(Error::Limit);
        }
        Ok(())
    }
    /// The label the current boundary line has named.
    fn label(&self) -> Result<Span, Error> {
        Ok(Span {
            start: self.label_start,
            end: self
                .label_start
                .checked_add(self.label_len)
                .ok_or(Error::Limit)?,
        })
    }
    fn end_line(&mut self) -> Result<Option<Fed<PemEvent>>, Error> {
        if self.state == 2 {
            return Err(Error::Pem);
        }
        let begin = (self.state == 0) & self.suffix;
        let label = self.label()?;
        if !begin {
            self.clear_line();
            return Ok(None);
        }
        let Some(slot) = self.labels.first_mut() else {
            return Err(Error::Pem);
        };
        *slot = label;
        self.frame_len = self.line_len;
        self.state = 1;
        self.clear_line();
        Ok(Some(Fed::More(PemEvent::Begin { label })))
    }
    fn end_boundary(&mut self, byte: u8, at: usize) -> Result<Option<Fed<PemEvent>>, Error> {
        if !self.boundary(byte, at)? {
            return Ok(None);
        }
        if self.have != 0 {
            return Err(Error::Pem);
        }
        let label = self.label()?;
        let Some(slot) = self.labels.get_mut(1) else {
            return Err(Error::Pem);
        };
        *slot = label;
        self.state = 3;
        Ok(Some(Fed::Last(PemEvent::End { label })))
    }
    /// The value of a base64 character, or 0 for padding.
    fn base64_digit(&mut self, byte: u8) -> Result<u8, Error> {
        if byte != b'=' {
            if self.pads != 0 {
                return Err(Error::Pem);
            }
            return fictionet_codec::base64::digit(byte).ok_or(Error::Pem);
        }
        if self.have < 2 {
            return Err(Error::Pem);
        }
        self.pads = self.pads.checked_add(1).ok_or(Error::Pem)?;
        Ok(0)
    }
    fn data_byte(&mut self, byte: u8) -> Result<Option<Fed<PemEvent>>, Error> {
        if matches!(byte, b' ' | b'\t' | 11 | 12) {
            return Ok(None);
        }
        if self.padded {
            return Err(Error::Pem);
        }
        let digit = self.base64_digit(byte)?;
        self.bits = self
            .bits
            .checked_mul(64)
            .and_then(|n| n.checked_add(u32::from(digit)))
            .ok_or(Error::Pem)?;
        self.have = self.have.checked_add(1).ok_or(Error::Pem)?;
        if self.have != 4 {
            return Ok(None);
        }
        let len = 3usize
            .checked_sub(usize::from(self.pads))
            .ok_or(Error::Pem)?;
        let bytes = [
            (self.bits >> 16) as u8,
            (self.bits >> 8) as u8,
            self.bits as u8,
        ];
        self.count = self.count.checked_add(len).ok_or(Error::Limit)?;
        if self.count > MAX_PEM_DATA {
            return Err(Error::Limit);
        }
        self.padded = self.pads != 0;
        self.bits = 0;
        self.have = 0;
        self.pads = 0;
        Ok(Some(Fed::More(PemEvent::Data { bytes, len })))
    }
}
impl fictionet_codec::parse::Bytewise for PemBlocks {
    fn full(&self) -> bool {
        self.state == 3 || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        self.out = match self.advance_byte(byte) {
            Ok(None) => return,
            Ok(Some(event)) => Some(Ok(event)),
            Err(e) => {
                self.state = 3;
                Some(Err(e))
            }
        };
    }
}
impl SM<u8> for PemBlocks {
    fn step<I: Source<u8>>(&mut self, now: Now, inputs: &mut I) -> Option<Now> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<PemEvent>, Error>> for PemBlocks {
    fn next(&mut self) -> Option<Result<Fed<PemEvent>, Error>> {
        self.out.take()
    }
}
impl Parse for PemBlocks {
    type Out = PemEvent;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.state == 0 || self.state == 3 {
            Ok(())
        } else {
            Err(Error::Pem)
        }
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, event: &PemEvent, place: Place<'_>, view: &mut V) {
        match event {
            PemEvent::Begin { label } | PemEvent::End { label } => {
                let at = place.span(*label);
                match at.of(place.input) {
                    Some(bytes) => {
                        view.field(ViewName::Is("PEM label"), at, ViewValue::Text(bytes))
                    }
                    None => view.field(ViewName::Is("PEM label"), at, ViewValue::Missing),
                }
            }
            PemEvent::Data { bytes, len } => match bytes.get(..*len) {
                Some(bytes) => view.field(
                    ViewName::Is("decoded data"),
                    place.at,
                    ViewValue::Bytes(bytes),
                ),
                None => view.field(ViewName::Is("decoded data"), place.at, ViewValue::Missing),
            },
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Frame {
    out: Option<Result<(Kind, usize), Error>>,
    kind: Kind,
    tag: Tag,
    span: Span,
    body: Span,
    fields: [Span; 10],
    slot: usize,
    next: usize,
    count: usize,
    flags: u8,
}

impl Frame {
    fn child(&mut self, frame: Frame) -> Result<(), Error> {
        let Some(field) = self.fields.get_mut(frame.slot) else {
            return Err(Error::Shape);
        };
        *field = frame.span;
        match (frame.kind, self.kind, frame.slot) {
            (Kind::Name, Kind::TbsCertificate, 3)
            | (Kind::Name, Kind::TbsCertList, 2)
            | (Kind::Name, Kind::GeneralName, _)
                if frame.count == 0 =>
            {
                return Err(Error::Empty);
            }
            (Kind::Name, Kind::TbsCertificate, 5) if frame.count == 0 => self.flags |= 4,
            (Kind::RelativeName, _, _) => self.flags |= 4,
            (Kind::DistributionPointName, _, _) if frame.flags & 4 != 0 => self.flags |= 4,
            (Kind::GeneralNames, Kind::DistributionPoint, _)
                if self.flags & 4 != 0 && frame.count > 1 =>
            {
                return Err(Error::Value);
            }
            _ => {}
        }
        Ok(())
    }

    fn select(&self, tag: Tag) -> Result<(Kind, usize), Error> {
        use Kind::*;
        let seq = Tag::SEQUENCE;
        let context = |n| Tag::context(n).as_constructed();
        let field = |slot: usize, kind: Kind, required: Option<Tag>| {
            if required.is_some_and(|t| t != tag) || !accepts(kind, tag, required.is_some()) {
                return Err(Error::Shape);
            }
            Ok((kind, slot))
        };
        match self.kind {
            Certificate | Crl => match self.next {
                0 => field(
                    0,
                    if self.kind == Certificate {
                        TbsCertificate
                    } else {
                        TbsCertList
                    },
                    Some(seq),
                ),
                1 => field(1, AlgorithmIdentifier, Some(seq)),
                2 => field(2, Bits, Some(Tag::BIT_STRING)),
                _ => Err(Error::Shape),
            },
            TbsCertificate => match self.next {
                0 if tag == context(0) => field(0, ExplicitVersion, Some(context(0))),
                0 | 1 => field(1, Integer, Some(Tag::INTEGER)),
                2 => field(2, AlgorithmIdentifier, Some(seq)),
                3 => field(3, Name, Some(seq)),
                4 => field(4, Validity, Some(seq)),
                5 => field(5, Name, Some(seq)),
                6 => field(6, PublicKeyInfo, Some(seq)),
                7 if tag == Tag::context(1) && self.flags & 3 != 0 => field(7, Bits, Some(tag)),
                7 | 8 if tag == Tag::context(2) && self.flags & 3 != 0 => field(8, Bits, Some(tag)),
                7..=9 if tag == context(3) && self.flags & 3 == 2 => {
                    field(9, CertificateExtensions, Some(tag))
                }
                _ => Err(Error::Version),
            },
            TbsCertList => match self.next {
                0 if tag == Tag::INTEGER => field(0, Version, Some(tag)),
                0 | 1 => field(1, AlgorithmIdentifier, Some(seq)),
                2 => field(2, Name, Some(seq)),
                3 => field(3, Time, None),
                4 if is_time(tag) => field(4, Time, None),
                4 | 5 if tag == seq => field(5, Revoked, Some(seq)),
                4..=6 if tag == context(0) && self.flags & 3 == 1 => {
                    field(6, CrlExtensions, Some(tag))
                }
                _ => Err(Error::Version),
            },
            RevokedCertificate => match self.next {
                0 => field(0, Integer, Some(Tag::INTEGER)),
                1 => field(1, Time, None),
                2 => field(2, Extensions, Some(seq)),
                _ => Err(Error::Shape),
            },
            AlgorithmIdentifier => match self.next {
                0 => field(0, Oid, Some(Tag::OID)),
                1 if self.flags == 0 => field(1, Raw, None),
                1 if self.flags == 2 => field(1, Oid, Some(Tag::OID)),
                _ => Err(Error::Value),
            },
            PublicKeyInfo => match self.next {
                0 => field(0, AlgorithmIdentifier, Some(seq)),
                1 => field(1, Bits, Some(Tag::BIT_STRING)),
                _ => Err(Error::Shape),
            },
            Attribute | AccessDescription => match self.next {
                0 => field(0, Oid, Some(Tag::OID)),
                1 => field(
                    1,
                    if self.kind == Attribute {
                        Value
                    } else {
                        GeneralName
                    },
                    None,
                ),
                _ => Err(Error::Shape),
            },
            Validity if self.next < 2 => field(self.next, Time, None),
            Extension => match self.next {
                0 => field(0, Oid, Some(Tag::OID)),
                1 if tag == Tag::BOOLEAN => field(1, Boolean, Some(tag)),
                1 | 2 => field(2, Octets, Some(Tag::OCTET_STRING)),
                _ => Err(Error::Shape),
            },
            BasicConstraints => match self.next {
                0 if tag == Tag::BOOLEAN => field(0, Boolean, Some(tag)),
                0 | 1 if self.flags & 1 != 0 => field(1, Integer, Some(Tag::INTEGER)),
                _ => Err(Error::Value),
            },
            AuthorityKeyIdentifier => {
                let slot = match tag {
                    t if t == Tag::context(0) => 0,
                    t if t == context(1) => 1,
                    t if t == Tag::context(2) => 2,
                    _ => return Err(Error::Shape),
                };
                if slot < self.next {
                    return Err(Error::Shape);
                }
                field(
                    slot,
                    match slot {
                        0 => Octets,
                        1 => GeneralNames,
                        _ => Integer,
                    },
                    Some(tag),
                )
            }
            DistributionPoint => {
                let slot = match tag {
                    t if t == context(0) => 0,
                    t if t == Tag::context(1) => 1,
                    t if t == context(2) => 2,
                    _ => return Err(Error::Shape),
                };
                if slot < self.next {
                    return Err(Error::Shape);
                }
                field(
                    slot,
                    match slot {
                        0 => DistributionPointName,
                        1 => ReasonFlags,
                        _ => GeneralNames,
                    },
                    Some(tag),
                )
            }
            DistributionPointName if self.next == 0 => match tag {
                t if t == context(0) => field(0, GeneralNames, Some(t)),
                t if t == context(1) => field(0, RelativeName, Some(t)),
                _ => Err(Error::Shape),
            },
            GeneralName if self.tag == context(0) => match self.next {
                0 => field(0, Oid, Some(Tag::OID)),
                1 => field(1, OtherValue, Some(context(0))),
                _ => Err(Error::Shape),
            },
            GeneralName if self.tag == context(4) && self.next == 0 => field(0, Name, Some(seq)),
            CertificateExtensions | CrlExtensions if self.next == 0 => {
                field(0, Extensions, Some(seq))
            }
            ExplicitVersion if self.next == 0 => field(0, Version, Some(Tag::INTEGER)),
            OtherValue if self.next == 0 => field(0, Value, None),
            Name => self.item(tag, Rdn, Some(Tag::SET), MAX_RDNS),
            Rdn | RelativeName => self.item(tag, Attribute, Some(seq), MAX_RDN_ATTRIBUTES),
            Extensions => self.item(tag, Extension, Some(seq), MAX_EXTENSIONS),
            ExtendedKeyUsage => self.item(tag, Oid, Some(Tag::OID), MAX_KEY_PURPOSES),
            SubjectAltName | IssuerAltName | GeneralNames => {
                self.item(tag, GeneralName, None, MAX_GENERAL_NAMES)
            }
            CrlDistributionPoints => {
                self.item(tag, DistributionPoint, Some(seq), MAX_DISTRIBUTION_POINTS)
            }
            AuthorityInfoAccess => {
                self.item(tag, AccessDescription, Some(seq), MAX_ACCESS_DESCRIPTIONS)
            }
            Revoked => self.item(tag, RevokedCertificate, Some(seq), MAX_REVOKED),
            Raw | Value => self.item(tag, Raw, None, asn1::MAX_INPUT),
            GeneralName if matches!(self.tag.number, 3 | 5) => {
                self.item(tag, Raw, None, asn1::MAX_INPUT)
            }
            _ => Err(Error::Shape),
        }
    }

    fn field(&mut self, tag: Tag) -> Result<(Kind, usize), Error> {
        let (kind, slot) = self.select(tag)?;
        self.next = slot.checked_add(1).ok_or(Error::Limit)?;
        self.count = self.count.checked_add(1).ok_or(Error::Limit)?;
        Ok((kind, slot))
    }

    const EMPTY: Self = Self {
        out: None,
        kind: Kind::Raw,
        tag: Tag::NULL,
        span: Span::EMPTY,
        body: Span::EMPTY,
        fields: [Span::EMPTY; 10],
        slot: 0,
        next: 0,
        count: 0,
        flags: 0,
    };

    fn field_name(parent: Kind, slot: usize, kind: Kind) -> &'static str {
        use Kind::*;
        match (parent, slot) {
            (Certificate | Crl, 0) => "to be signed",
            (Certificate | Crl, 1) => "signature algorithm",
            (Certificate | Crl, 2) => "signature",
            (TbsCertificate, 0) => "version",
            (TbsCertificate, 1) => "serial number",
            (TbsCertificate, 2) => "signature algorithm",
            (TbsCertificate, 3) => "issuer",
            (TbsCertificate, 4) => "validity",
            (TbsCertificate, 5) => "subject",
            (TbsCertificate, 6) => "public key",
            (TbsCertificate, 7) => "issuer unique identifier",
            (TbsCertificate, 8) => "subject unique identifier",
            (TbsCertificate, 9) => "extensions",
            (TbsCertList, 0) => "version",
            (TbsCertList, 1) => "signature algorithm",
            (TbsCertList, 2) => "issuer",
            (TbsCertList, 3) => "this update",
            (TbsCertList, 4) => "next update",
            (TbsCertList, 5) => "revoked certificates",
            (TbsCertList, 6) => "extensions",
            (RevokedCertificate, 0) => "serial number",
            (RevokedCertificate, 1) => "revocation date",
            (RevokedCertificate, 2) => "extensions",
            (AlgorithmIdentifier, 0) => "algorithm",
            (AlgorithmIdentifier, 1) => "parameters",
            (PublicKeyInfo, 0) => "algorithm",
            (PublicKeyInfo, 1) => "public key",
            (Attribute, 0) => "type",
            (Attribute, 1) => "value",
            (Validity, 0) => "not before",
            (Validity, 1) => "not after",
            (Extension, 0) => "identifier",
            (Extension, 1) => "critical",
            (Extension, 2) => "value",
            (BasicConstraints, 0) => "certificate authority",
            (BasicConstraints, 1) => "path length",
            (AuthorityKeyIdentifier, 0) => "key identifier",
            (AuthorityKeyIdentifier, 1) => "issuer",
            (AuthorityKeyIdentifier, 2) => "serial number",
            (DistributionPoint, 0) => "distribution point",
            (DistributionPoint, 1) => "reasons",
            (DistributionPoint, 2) => "CRL issuer",
            (AccessDescription, 0) => "access method",
            (AccessDescription, 1) => "location",
            _ => kind.name(),
        }
    }

    fn item(
        &self,
        tag: Tag,
        kind: Kind,
        required: Option<Tag>,
        limit: usize,
    ) -> Result<(Kind, usize), Error> {
        if self.count >= limit {
            return Err(Error::Limit);
        }
        if required.is_some_and(|t| t != tag) || !accepts(kind, tag, required.is_some()) {
            return Err(Error::Shape);
        }
        Ok((kind, 0))
    }

    fn complete(&self) -> bool {
        use Kind::*;
        match self.kind {
            Certificate | Crl => self.next == 3,
            TbsCertificate => self.next >= 7,
            TbsCertList => self.next >= 4,
            RevokedCertificate => self.next >= 2,
            AlgorithmIdentifier => self.next >= 1 && (self.flags != 2 || self.next == 2),
            PublicKeyInfo | Attribute | Validity | AccessDescription => self.next == 2,
            Extension => self.next == 3,
            ExplicitVersion
            | CertificateExtensions
            | CrlExtensions
            | DistributionPointName
            | OtherValue => self.next == 1,
            GeneralName if self.tag.number == 0 => self.next == 2,
            GeneralName if self.tag.number == 4 => self.next == 1,
            Rdn
            | RelativeName
            | Extensions
            | ExtendedKeyUsage
            | SubjectAltName
            | IssuerAltName
            | GeneralNames
            | CrlDistributionPoints
            | AuthorityInfoAccess => self.count != 0,
            DistributionPoint => {
                self.fields
                    .first()
                    .is_some_and(|s| s.start != Span::EMPTY.start || s.end != Span::EMPTY.end)
                    || self
                        .fields
                        .get(2)
                        .is_some_and(|s| s.start != Span::EMPTY.start || s.end != Span::EMPTY.end)
            }
            AuthorityKeyIdentifier => {
                self.fields
                    .get(1)
                    .is_some_and(|s| s.start == Span::EMPTY.start && s.end == Span::EMPTY.end)
                    == self
                        .fields
                        .get(2)
                        .is_some_and(|s| s.start == Span::EMPTY.start && s.end == Span::EMPTY.end)
            }
            _ => true,
        }
    }

    fn finish(&mut self) -> Result<(), Error> {
        use Kind::*;
        if !self.complete() {
            return Err(Error::Shape);
        }
        if matches!(
            self.kind,
            Name | Rdn
                | RelativeName
                | Extensions
                | ExtendedKeyUsage
                | SubjectAltName
                | IssuerAltName
                | GeneralNames
                | CrlDistributionPoints
                | AuthorityInfoAccess
                | Revoked
                | KeyUsage
                | ReasonFlags
                | SubjectKeyIdentifier
                | CrlNumber
                | CrlReason
                | Time
                | GeneralName
                | Value
                | Raw
        ) {
            let Some(slot) = self.fields.first_mut() else {
                return Err(Error::Shape);
            };
            *slot = self.body;
        }
        Ok(())
    }
}

fn is_time(tag: Tag) -> bool {
    matches!(tag, Tag::UTC_TIME | Tag::GENERALIZED_TIME)
}

/// Where a URI name is after this byte: 0 at the start, 1 in the scheme, 2
/// at the colon, 3 past it, 4 when the scheme is malformed.
fn uri_state(uri: u8, byte: u8) -> u8 {
    match uri {
        0 if byte.is_ascii_alphabetic() => 1,
        1 => uri_scheme_state(byte),
        2 | 3 => 3,
        _ => 4,
    }
}
/// A scheme is letters, digits, '+', '-' and '.' up to the colon.
fn uri_scheme_state(byte: u8) -> u8 {
    if byte == b':' {
        return 2;
    }
    let scheme = byte.is_ascii_alphanumeric() | matches!(byte, b'+' | b'-' | b'.');
    if scheme { 1 } else { 4 }
}
/// The largest top-level item of this kind.
fn max_length(kind: Kind) -> usize {
    match kind {
        Kind::Certificate | Kind::TbsCertificate => MAX_CERT,
        _ => MAX_CRL,
    }
}
fn accepts(kind: Kind, tag: Tag, implicit: bool) -> bool {
    use Kind::*;
    if implicit {
        return true;
    }
    match kind {
        Value | Raw => true,
        Time => is_time(tag),
        GeneralName => {
            tag.class == Class::ContextSpecific
                && tag.number <= 8
                && tag.constructed == matches!(tag.number, 0 | 3 | 4 | 5)
        }
        Rdn => tag == Tag::SET,
        Oid => tag == Tag::OID,
        Integer | Version | CrlNumber => tag == Tag::INTEGER,
        Bits | KeyUsage | ReasonFlags => tag == Tag::BIT_STRING,
        Boolean => tag == Tag::BOOLEAN,
        Octets | SubjectKeyIdentifier => tag == Tag::OCTET_STRING,
        CrlReason => tag == Tag::ENUMERATED,
        _ => tag == Tag::SEQUENCE,
    }
}

impl Kind {
    fn name(self) -> &'static str {
        use Kind::*;
        match self {
            Certificate => "certificate",
            TbsCertificate => "to be signed certificate",
            Crl => "certificate revocation list",
            TbsCertList => "to be signed certificate list",
            RevokedCertificate => "revoked certificate",
            AlgorithmIdentifier => "algorithm identifier",
            PublicKeyInfo => "subject public key information",
            Name => "name",
            Rdn => "relative distinguished name",
            Attribute => "attribute",
            Value => "value",
            Time => "time",
            Validity => "validity",
            Extension => "extension",
            Extensions => "extensions",
            BasicConstraints => "basic constraints",
            KeyUsage => "key usage",
            ReasonFlags => "reason flags",
            ExtendedKeyUsage => "extended key usage",
            GeneralName => "general name",
            SubjectAltName => "subject alternative names",
            IssuerAltName => "issuer alternative names",
            SubjectKeyIdentifier => "subject key identifier",
            AuthorityKeyIdentifier => "authority key identifier",
            DistributionPoint => "distribution point",
            DistributionPointName => "distribution point name",
            CrlDistributionPoints => "distribution points",
            AccessDescription => "access description",
            AuthorityInfoAccess => "authority information access",
            CrlNumber => "CRL number",
            CrlReason => "CRL reason",
            Oid => "object identifier",
            Integer => "integer",
            Bits => "bit string",
            Boolean => "boolean",
            Octets => "octet string",
            Version => "version",
            ExplicitVersion => "explicit version",
            CertificateExtensions => "certificate extensions",
            CrlExtensions => "CRL extensions",
            Revoked => "revoked certificates",
            GeneralNames => "general names",
            RelativeName => "relative name",
            OtherValue => "other value",
            Raw => "raw value",
        }
    }
}
