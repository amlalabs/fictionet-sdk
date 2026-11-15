//! Certificates, certificate lists, names, algorithm identifiers, public key
//! information, validity, extensions and their values (RFC 5280), and PEM
//! blocks (RFC 7468). Algorithm parameters follow RFC 5480, 5758 and 8410.
//! Extension values include basic constraints, key usage, extended key usage,
//! subject and issuer alternative names, subject and authority key identifiers,
//! CRL distribution points and reason flags, authority information access,
//! CRL numbers and revocation reasons.
//!
//! RFC 5280 Appendix B: names follow the ASN.1 module and retain SET OF
//! order without checking its sorting, as webpki does. Certificates accepted
//! by browsers sometimes break that order.
//!
//! Fields are spans of the encoded input, including their DER headers.
//! List fields and primitive contents exclude their own header. Parsers
//! hold no input. Emitters borrow the source of the spans and derive lengths.
//! The scratch supplied to a parser retains the inner signature algorithm
//! until the outer algorithm has been compared, without hashing signed data.

use crate::asn1::{self, Class, Header, Length, Rules, Tag};
use fictionet_codec::emit::{PutBytes, room};
use fictionet_codec::parse::{Span, rest};
use fictionet_codec::view::{Name as ViewName, Place, Show, Value as ViewValue, View};
use fictionet_codec::{Emit, Fed, Parse};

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
pub const RAW_CHECK_DEPTH: usize = 8;
pub const MAX_PEM_DATA: usize = asn1::MAX_INPUT;
pub const MAX_PEM_LINE: usize = 64 * 1024;
pub const MAX_PEM_LABEL: usize = 64;
pub const MAX_PEM_BLOCKS: usize = 256;
pub const PEM_CERTIFICATE: &str = "CERTIFICATE";
pub const PEM_CRL: &str = "X509 CRL";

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
    pub const SUBJECT_ALT_NAME: &[u8] = &[0x55, 0x1d, 0x11];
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
    pub const EC_PUBLIC_KEY: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];
    pub const PRIME256V1: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];
    pub const SECP384R1: &[u8] = &[0x2b, 0x81, 0x04, 0x00, 0x22];
    pub const ECDSA_WITH_SHA256: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02];
    pub const ECDSA_WITH_SHA384: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03];
    pub const ED25519: &[u8] = &[0x2b, 0x65, 0x70];
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Der(asn1::Error),
    Shape,
    Value,
    Version,
    Empty,
    Limit,
    Scratch,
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

/// A schema event. Content spans belong to the current feed; all other
/// spans count from the start of the message. A close gives the message's
/// fields, so the caller can retain their handles without copying payload.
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
        tag: Tag,
        span: Span,
        fields: [Span; 10],
    },
}

macro_rules! message {
    ($name:ident, $tag:expr, $($field:ident : $slot:literal),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $name { $(pub $field: Span),+ }
        impl $name {
            pub fn parser(scratch: &mut [u8]) -> Get<'_> { Get::new(Kind::$name, scratch) }
            pub fn found(event: Event) -> Option<Self> {
                match event {
                    Event::Close { kind: Kind::$name, fields, .. } =>
                        Some(Self { $($field: *fields.get($slot)?),+ }),
                    _ => None,
                }
            }
            pub fn emitter<'a>(&self, source: &'a [u8], scratch: &mut [u8]) -> Result<Put<'a>, Error> {
                let mut parts = [&[][..]; 10];
                let mut next = 0usize;
                $(
                    *parts.get_mut(next).ok_or(Error::Limit)? = self.$field.of(source).ok_or(Error::Shape)?;
                    next = next.checked_add(1).ok_or(Error::Limit)?;
                )+
                Put::new(Kind::$name, $tag, parts, next, scratch)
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

/// A value whose choice is carried by its tag, such as an attribute value,
/// Time or GeneralName. The content is retained in its original encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Value {
    pub tag: Tag,
    pub contents: Span,
}

macro_rules! choice {
    ($name:ident) => {
        impl $name {
            pub fn parser(scratch: &mut [u8]) -> Get<'_> {
                Get::new(Kind::$name, scratch)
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
            pub fn emitter<'a>(
                &self,
                source: &'a [u8],
                scratch: &mut [u8],
            ) -> Result<Put<'a>, Error> {
                let mut parts = [&[][..]; 10];
                *parts.first_mut().ok_or(Error::Shape)? =
                    self.contents.of(source).ok_or(Error::Shape)?;
                Put::new(Kind::$name, self.tag, parts, 1, scratch)
            }
        }
    };
}

choice!(Value);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Time {
    pub tag: Tag,
    pub contents: Span,
}
choice!(Time);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GeneralName {
    pub tag: Tag,
    pub contents: Span,
}
choice!(GeneralName);

/// An emitter over the checked fields of one DER message.
#[derive(Clone, Debug)]
pub struct Put<'a> {
    header: asn1::PutHeader,
    parts: [&'a [u8]; 10],
    count: usize,
    at: usize,
    offset: usize,
}

impl<'a> Put<'a> {
    fn new(
        kind: Kind,
        tag: Tag,
        parts: [&'a [u8]; 10],
        count: usize,
        scratch: &mut [u8],
    ) -> Result<Self, Error> {
        let length = parts
            .get(..count)
            .ok_or(Error::Shape)?
            .iter()
            .try_fold(0usize, |n, p| n.checked_add(p.len()).ok_or(Error::Limit))?;
        let header = Header {
            tag,
            length: Length::Definite(length),
        }
        .emitter(Rules::Der)?;
        let result = Self {
            header,
            parts,
            count,
            at: 0,
            offset: 0,
        };
        let mut check = Get::new(kind, scratch);
        let mut copy = result.clone();
        let mut buffer = [0; 256];
        loop {
            let (used, done) = copy.emit(&mut buffer);
            check.validate(buffer.get(..used).ok_or(Error::Shape)?)?;
            if done {
                break;
            }
        }
        check.end()?;
        if !check.done {
            return Err(Error::Shape);
        }
        Ok(result)
    }
}

impl Emit for Put<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let (mut used, done) = self.header.emit(out);
        if !done {
            return (used, false);
        }
        while self.at < self.count {
            let Some(part) = self.parts.get(self.at) else {
                return (used, false);
            };
            let mut bytes = PutBytes::new(rest(part, self.offset));
            let (n, done) = bytes.emit(room(out, used));
            self.offset = self.offset.saturating_add(n);
            used = used.saturating_add(n);
            if !done {
                return (used, false);
            }
            self.at = self.at.saturating_add(1);
            self.offset = 0;
        }
        (used, true)
    }
}

#[derive(Clone, Copy, Debug)]
struct Frame {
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
    const EMPTY: Self = Self {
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

    fn field_name(&self, slot: usize, kind: Kind) -> &'static str {
        use Kind::*;
        let names: &[&str] = match self.kind {
            Certificate | Crl => &["to be signed", "signature algorithm", "signature"],
            TbsCertificate => &[
                "version",
                "serial number",
                "signature algorithm",
                "issuer",
                "validity",
                "subject",
                "public key",
                "issuer unique identifier",
                "subject unique identifier",
                "extensions",
            ],
            TbsCertList => &[
                "version",
                "signature algorithm",
                "issuer",
                "this update",
                "next update",
                "revoked certificates",
                "extensions",
            ],
            RevokedCertificate => &["serial number", "revocation date", "extensions"],
            AlgorithmIdentifier => &["algorithm", "parameters"],
            PublicKeyInfo => &["algorithm", "public key"],
            Attribute => &["type", "value"],
            Validity => &["not before", "not after"],
            Extension => &["identifier", "critical", "value"],
            BasicConstraints => &["certificate authority", "path length"],
            AuthorityKeyIdentifier => &["key identifier", "issuer", "serial number"],
            DistributionPoint => &["distribution point", "reasons", "CRL issuer"],
            AccessDescription => &["access method", "location"],
            _ => &[],
        };
        names.get(slot).copied().map_or(kind.name(), |name| name)
    }

    fn child(&mut self, tag: Tag) -> Result<(Kind, usize), Error> {
        use Kind::*;
        let seq = Tag::SEQUENCE;
        let context = |n| Tag::context(n).as_constructed();
        let field = |slot: usize, kind: Kind, required: Option<Tag>| {
            if required.is_some_and(|t| t != tag) || !accepts(kind, tag, required.is_some()) {
                return Err(Error::Shape);
            }
            Ok((kind, slot))
        };
        let (kind, slot) = match self.kind {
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
        }?;
        self.next = slot.checked_add(1).ok_or(Error::Limit)?;
        self.count = self.count.checked_add(1).ok_or(Error::Limit)?;
        Ok((kind, slot))
    }

    fn item(
        &mut self,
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

    fn finish(&mut self) -> Result<(), Error> {
        use Kind::*;
        let enough = match self.kind {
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
                self.fields.first().is_some_and(|s| *s != Span::EMPTY)
                    || self.fields.get(2).is_some_and(|s| *s != Span::EMPTY)
            }
            AuthorityKeyIdentifier => {
                (self.fields.get(1) == Some(&Span::EMPTY))
                    == (self.fields.get(2) == Some(&Span::EMPTY))
            }
            _ => true,
        };
        if !enough {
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
            *self.fields.first_mut().ok_or(Error::Shape)? = self.body;
        }
        Ok(())
    }
}

fn is_time(tag: Tag) -> bool {
    matches!(tag, Tag::UTC_TIME | Tag::GENERALIZED_TIME)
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

#[derive(Clone, Copy, Debug)]
struct Identifier {
    bytes: [u8; asn1::MAX_OID_LEN],
    len: usize,
}

impl Identifier {
    const EMPTY: Self = Self {
        bytes: [0; asn1::MAX_OID_LEN],
        len: 0,
    };
    fn bytes(&self) -> &[u8] {
        self.bytes.get(..self.len).map_or(&[], |v| v)
    }
}

/// A streaming schema parser. Scratch may be empty for unsigned messages.
/// Signed messages need room for their inner AlgorithmIdentifier's DER.
#[derive(Debug)]
pub struct Get<'a> {
    root: Kind,
    der: asn1::Value,
    frames: [Frame; asn1::MAX_DEPTH + 1],
    depth: usize,
    position: usize,
    done: bool,
    scratch: &'a mut [u8],
    capture: Option<usize>,
    algorithm_len: usize,
    compare: Option<usize>,
    primitive: Identifier,
    primitive_len: usize,
    first: u8,
    last: u8,
    nonzero: bool,
    bits_past_limit: bool,
    ascii: bool,
    uri: u8,
    ids: [Identifier; MAX_EXTENSIONS],
    id_count: usize,
}

impl<'a> Get<'a> {
    fn new(root: Kind, scratch: &'a mut [u8]) -> Self {
        Self {
            root,
            der: asn1::Value::new(Rules::Der),
            frames: [Frame::EMPTY; asn1::MAX_DEPTH + 1],
            depth: 0,
            position: 0,
            done: false,
            scratch,
            capture: None,
            algorithm_len: 0,
            compare: None,
            primitive: Identifier::EMPTY,
            primitive_len: 0,
            first: 0,
            last: 0,
            nonzero: false,
            bits_past_limit: false,
            ascii: true,
            uri: 0,
            ids: [Identifier::EMPTY; MAX_EXTENSIONS],
            id_count: 0,
        }
    }

    fn validate(&mut self, mut input: &[u8]) -> Result<(), Error> {
        loop {
            if self.done {
                return if input.is_empty() {
                    Ok(())
                } else {
                    Err(Error::Shape)
                };
            }
            let (used, event) = self.feed(input)?;
            input = rest(input, used);
            if input.is_empty() && matches!(event, Fed::Nothing) {
                return Ok(());
            }
        }
    }

    fn algorithm_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        if let Some(at) = &mut self.capture {
            let end = at.checked_add(bytes.len()).ok_or(Error::Limit)?;
            self.scratch
                .get_mut(*at..end)
                .ok_or(Error::Scratch)?
                .copy_from_slice(bytes);
            *at = end;
            self.algorithm_len = end;
        }
        if let Some(at) = &mut self.compare {
            let end = at.checked_add(bytes.len()).ok_or(Error::Limit)?;
            if end > self.algorithm_len || self.scratch.get(*at..end) != Some(bytes) {
                return Err(Error::SignatureMismatch);
            }
            *at = end;
        }
        Ok(())
    }

    fn open(
        &mut self,
        header: Header,
        span: Span,
        depth: usize,
    ) -> Result<(Kind, &'static str), Error> {
        let Length::Definite(length) = header.length else {
            return Err(Error::Shape);
        };
        let (kind, slot) = if depth == 0 {
            if !accepts(self.root, header.tag, false) {
                return Err(Error::Shape);
            }
            (self.root, 0)
        } else {
            self.frames
                .get_mut(depth.checked_sub(1).ok_or(Error::Shape)?)
                .ok_or(Error::Limit)?
                .child(header.tag)?
        };
        let parent = depth.checked_sub(1).and_then(|n| self.frames.get(n));
        let name = parent.map_or(kind.name(), |p| p.field_name(slot, kind));
        if kind == Kind::GeneralName
            && parent.is_some_and(|p| p.kind == Kind::GeneralNames && p.slot == 2)
            && depth
                .checked_sub(2)
                .and_then(|n| self.frames.get(n))
                .is_some_and(|p| p.kind == Kind::DistributionPoint)
            && header.tag != Tag::context(4).as_constructed()
        {
            return Err(Error::Value);
        }
        let end = span.end.checked_add(length).ok_or(Error::Limit)?;
        if depth == 0
            && end
                > if matches!(kind, Kind::Certificate | Kind::TbsCertificate) {
                    MAX_CERT
                } else {
                    MAX_CRL
                }
        {
            return Err(Error::Limit);
        }
        let frame = Frame {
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
        *self.frames.get_mut(depth).ok_or(Error::Limit)? = frame;
        self.depth = depth.checked_add(1).ok_or(Error::Limit)?;
        if kind == Kind::Extensions {
            self.id_count = 0;
            if self
                .frames
                .iter()
                .take(depth)
                .any(|p| p.kind == Kind::TbsCertList && p.flags & 3 != 1)
            {
                return Err(Error::Version);
            }
        }
        if kind == Kind::AlgorithmIdentifier {
            let parent = depth.checked_sub(1).and_then(|d| self.frames.get(d));
            if parent.is_some_and(|p| matches!(p.kind, Kind::TbsCertificate | Kind::TbsCertList))
                && matches!(self.root, Kind::Certificate | Kind::Crl)
            {
                self.capture = Some(0);
            }
            if parent.is_some_and(|p| matches!(p.kind, Kind::Certificate | Kind::Crl)) {
                self.compare = Some(0);
            }
            if self.capture.is_some() || self.compare.is_some() {
                let mut h = header.emitter(Rules::Der)?;
                let mut bytes = [0; asn1::HEADER_ROOM];
                let (used, _) = h.emit(&mut bytes);
                self.algorithm_bytes(bytes.get(..used).ok_or(Error::Shape)?)?;
            }
        }
        if !header.tag.constructed {
            self.primitive = Identifier::EMPTY;
            self.primitive_len = 0;
            self.first = 0;
            self.last = 0;
            self.nonzero = false;
            self.bits_past_limit = false;
            self.ascii = true;
            self.uri = 0;
        }
        Ok((kind, name))
    }

    fn bytes(&mut self, bytes: &[u8]) -> Result<Kind, Error> {
        let frame = self
            .frames
            .get(self.depth.checked_sub(1).ok_or(Error::Shape)?)
            .ok_or(Error::Shape)?;
        if matches!(
            frame.kind,
            Kind::Raw | Kind::Value | Kind::Octets | Kind::SubjectKeyIdentifier
        ) {
            return Ok(frame.kind);
        }
        let before = self.primitive_len;
        self.primitive_len = before.checked_add(bytes.len()).ok_or(Error::Limit)?;
        if before == 0
            && let Some(byte) = bytes.first()
        {
            self.first = *byte;
        }
        if let Some(byte) = bytes.last() {
            self.last = *byte;
        }
        if matches!(frame.kind, Kind::Oid | Kind::Integer | Kind::Time)
            || frame.kind == Kind::GeneralName && frame.tag.number == 8
        {
            let take = asn1::MAX_OID_LEN
                .saturating_sub(self.primitive.len)
                .min(bytes.len());
            let end = self.primitive.len.checked_add(take).ok_or(Error::Limit)?;
            self.primitive
                .bytes
                .get_mut(self.primitive.len..end)
                .ok_or(Error::Limit)?
                .copy_from_slice(bytes.get(..take).ok_or(Error::Limit)?);
            self.primitive.len = end;
        }
        if matches!(frame.kind, Kind::KeyUsage | Kind::ReasonFlags) {
            self.nonzero |= rest(bytes, 1usize.saturating_sub(before))
                .iter()
                .any(|b| *b != 0);
            self.bits_past_limit |= rest(bytes, 3usize.saturating_sub(before))
                .iter()
                .any(|b| *b != 0);
        }
        if frame.kind == Kind::GeneralName && matches!(frame.tag.number, 1 | 2 | 6) {
            self.ascii &= bytes.is_ascii();
        }
        if frame.kind == Kind::GeneralName && frame.tag.number == 6 {
            for &byte in bytes {
                self.uri = match (self.uri, byte) {
                    (0, b) if b.is_ascii_alphabetic() => 1,
                    (1, b':') => 2,
                    (1, b) if b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.') => 1,
                    (2 | 3, _) => 3,
                    _ => 4,
                };
            }
        }
        Ok(frame.kind)
    }

    fn close(&mut self, depth: usize) -> Result<Frame, Error> {
        let mut frame = *self.frames.get(depth).ok_or(Error::Shape)?;
        frame.finish()?;
        if !frame.tag.constructed {
            self.primitive_check(frame)?;
        }
        if frame.kind == Kind::AlgorithmIdentifier {
            if self.capture.is_some() {
                self.capture = None;
            }
            if let Some(at) = self.compare.take()
                && at != self.algorithm_len
            {
                return Err(Error::SignatureMismatch);
            }
        }
        if frame.kind == Kind::TbsCertificate && frame.flags & 4 != 0 && frame.flags & 8 == 0 {
            return Err(Error::Value);
        }
        self.depth = depth;
        if let Some(parent) = depth.checked_sub(1).and_then(|d| self.frames.get_mut(d)) {
            *parent.fields.get_mut(frame.slot).ok_or(Error::Shape)? = frame.span;
            if frame.kind == Kind::Name {
                if matches!(
                    (parent.kind, frame.slot),
                    (Kind::TbsCertificate, 3) | (Kind::TbsCertList, 2)
                ) && frame.count == 0
                {
                    return Err(Error::Empty);
                }
                if parent.kind == Kind::TbsCertificate && frame.slot == 5 && frame.count == 0 {
                    parent.flags |= 4;
                }
                if parent.kind == Kind::GeneralName && frame.count == 0 {
                    return Err(Error::Empty);
                }
            }
            if frame.kind == Kind::RelativeName
                || frame.kind == Kind::DistributionPointName && frame.flags & 4 != 0
            {
                parent.flags |= 4;
            }
            if frame.kind == Kind::GeneralNames
                && parent.kind == Kind::DistributionPoint
                && parent.flags & 4 != 0
                && frame.count > 1
            {
                return Err(Error::Value);
            }
            if frame.kind == Kind::Extension && frame.flags & 3 == 3 {
                for ancestor in self.frames.iter_mut().take(depth) {
                    if ancestor.kind == Kind::TbsCertificate {
                        ancestor.flags |= 8;
                    }
                }
            }
        }
        Ok(frame)
    }

    fn primitive_check(&mut self, frame: Frame) -> Result<(), Error> {
        use Kind::*;
        let parent_index = self.depth.checked_sub(2);
        let parent = parent_index.and_then(|d| self.frames.get(d));
        let p = parent.map(|p| p.kind);
        match frame.kind {
            Version => {
                if self.primitive_len != 1 || self.first > 2 {
                    return Err(Error::Version);
                }
                let version = self.first;
                if p == Some(ExplicitVersion) && version == 0 {
                    return Err(Error::Version);
                }
                for ancestor in self.frames.iter_mut().take(self.depth.saturating_sub(1)) {
                    if ancestor.kind == TbsCertificate {
                        ancestor.flags = (ancestor.flags & !3) | version;
                    }
                    if ancestor.kind == TbsCertList {
                        if version != 1 {
                            return Err(Error::Version);
                        }
                        ancestor.flags |= 1;
                    }
                }
            }
            Oid if matches!(p, Some(AlgorithmIdentifier | Extension)) => {
                if self.primitive_len > asn1::MAX_OID_LEN {
                    return Err(Error::Limit);
                }
                let id = self.primitive.bytes();
                let parent = parent_index
                    .and_then(|d| self.frames.get_mut(d))
                    .ok_or(Error::Shape)?;
                if p == Some(AlgorithmIdentifier) && frame.slot == 0 {
                    parent.flags = match id {
                        oid::ED25519 | oid::ECDSA_WITH_SHA256 | oid::ECDSA_WITH_SHA384 => 1,
                        oid::EC_PUBLIC_KEY => 2,
                        _ => 0,
                    };
                }
                if p == Some(Extension) {
                    if id == oid::SUBJECT_ALT_NAME {
                        parent.flags |= 1;
                    }
                    if self
                        .ids
                        .iter()
                        .take(self.id_count)
                        .any(|old| old.bytes() == id)
                    {
                        return Err(Error::DuplicateExtension);
                    }
                    *self.ids.get_mut(self.id_count).ok_or(Error::Limit)? = self.primitive;
                    self.id_count = self.id_count.checked_add(1).ok_or(Error::Limit)?;
                }
            }
            Boolean => {
                let parent = parent_index
                    .and_then(|d| self.frames.get_mut(d))
                    .ok_or(Error::Shape)?;
                if self.first == 0 && matches!(p, Some(Extension | BasicConstraints)) {
                    return Err(Error::Value);
                }
                if self.first != 0 {
                    parent.flags |= if p == Some(Extension) { 2 } else { 1 };
                }
            }
            Integer if p == Some(BasicConstraints) => {
                if self.first & 128 != 0
                    || self.primitive_len > 9
                    || self.primitive_len == 9 && self.first != 0
                {
                    return Err(Error::Value);
                }
            }
            CrlNumber if self.first & 128 != 0 => return Err(Error::Value),
            CrlReason if self.primitive_len != 1 || !matches!(self.first, 0..=6 | 8..=10) => {
                return Err(Error::Value);
            }
            Time => {
                if frame.tag == Tag::UTC_TIME && self.primitive_len != 13
                    || frame.tag == Tag::GENERALIZED_TIME
                        && (self.primitive_len != 15
                            || self
                                .primitive
                                .bytes()
                                .get(..4)
                                .is_none_or(|year| year < b"2050".as_slice()))
                {
                    return Err(Error::Value);
                }
            }
            Bits | KeyUsage | ReasonFlags => {
                if self.primitive_len == 0
                    || self.first > 7
                    || self.primitive_len == 1 && self.first != 0
                {
                    return Err(Error::Value);
                }
                let mask = match self.first {
                    0 => 0,
                    unused => u8::MAX >> 8u8.saturating_sub(unused),
                };
                if self.primitive_len > 1 && self.last & mask != 0 {
                    return Err(Error::Value);
                }
                if frame.kind == KeyUsage && !self.nonzero {
                    return Err(Error::Value);
                }
                if matches!(frame.kind, KeyUsage | ReasonFlags) && self.bits_past_limit {
                    return Err(Error::Value);
                }
                if matches!(frame.kind, KeyUsage | ReasonFlags)
                    && self.primitive_len > 1
                    && (self.last == 0 || u32::from(self.first) != self.last.trailing_zeros())
                {
                    return Err(Error::Value);
                }
            }
            GeneralName => match frame.tag.number {
                1 | 2 | 6 if self.primitive_len == 0 || !self.ascii => return Err(Error::Value),
                2 if self.primitive_len == 1 && self.first == b' ' => return Err(Error::Value),
                6 if self.uri != 3 => return Err(Error::Value),
                7 if !matches!(self.primitive_len, 4 | 16) => return Err(Error::Value),
                8 => self.check_implicit(Tag::OID)?,
                _ => {}
            },
            Integer if frame.tag.class == Class::ContextSpecific => {
                if self.primitive_len == 0 {
                    return Err(Error::Value);
                }
                if let Some(second) = self.primitive.bytes().get(1)
                    && (self.first == 0 && second & 128 == 0
                        || self.first == 255 && second & 128 != 0)
                {
                    return Err(Error::Value);
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn check_implicit(&self, tag: Tag) -> Result<(), Error> {
        if self.primitive_len > self.primitive.len {
            return Err(Error::Limit);
        }
        asn1::Element {
            tag,
            contents: self.primitive.bytes(),
            indefinite: false,
        }
        .emitter(Rules::Der)?;
        Ok(())
    }
}

impl Parse for Get<'_> {
    type Out<'a> = Event;
    type Error = Error;
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Event>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let (used, event) = self.der.feed(input)?;
        self.position = self.position.checked_add(used).ok_or(Error::Limit)?;
        self.algorithm_bytes(input.get(..used).ok_or(Error::Shape)?)?;
        let last = event.is_last();
        let event = match event.found() {
            Some(asn1::Event::Header {
                header,
                span,
                depth,
            }) => {
                let (kind, name) = self.open(header, span, depth)?;
                Event::Open {
                    kind,
                    name,
                    header,
                    span,
                }
            }
            Some(asn1::Event::Contents(span)) => {
                let kind = self.bytes(span.of(input).ok_or(Error::Shape)?)?;
                Event::Contents { kind, span }
            }
            Some(asn1::Event::End { span, depth, .. }) => {
                let frame = self.close(depth)?;
                Event::Close {
                    kind: frame.kind,
                    tag: frame.tag,
                    span,
                    fields: frame.fields,
                }
            }
            None => return Ok((used, Fed::Nothing)),
        };
        if last {
            self.done = true;
        }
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
        self.capture = None;
        self.compare = None;
        self.algorithm_len = 0;
        self.id_count = 0;
    }
}

impl Show for Get<'_> {
    fn show<V: View>(&self, event: &Event, place: Place<'_>, view: &mut V) {
        let base = place.at.end.saturating_sub(self.position);
        let shifted = |span: Span| Span {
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
                view.open(
                    ViewName::Is(name),
                    shifted(Span {
                        start: span.start,
                        end: span.end.saturating_add(length),
                    }),
                );
                let at = shifted(span);
                let length_width = if length < 128 {
                    1
                } else {
                    1usize.saturating_add(
                        (usize::BITS.saturating_sub(length.leading_zeros()) as usize).div_ceil(8),
                    )
                };
                let cut = at.end.saturating_sub(length_width).max(at.start);
                let tag = Span {
                    start: at.start,
                    end: cut,
                };
                view.field(ViewName::Is("tag"), tag, place.bytes(tag));
                view.field(
                    ViewName::Is("length"),
                    Span {
                        start: cut,
                        end: at.end,
                    },
                    ViewValue::Number(length as u128),
                );
            }
            Event::Contents { kind, span } => {
                let at = place.span(span);
                let tag = self
                    .depth
                    .checked_sub(1)
                    .and_then(|d| self.frames.get(d))
                    .map(|f| f.tag);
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
                let value = if text {
                    at.of(place.input)
                        .map_or(ViewValue::Missing, ViewValue::Text)
                } else {
                    place.bytes(at)
                };
                view.field(ViewName::Is("contents"), at, value);
            }
            Event::Close { .. } => view.close(),
        }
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

const PEM_BEGIN: &[u8] = b"-----BEGIN ";
const PEM_END: &[u8] = b"-----END ";
const PEM_DASHES: &[u8] = b"-----";
const MAX_PEM_CHARS: usize = MAX_PEM_DATA.div_ceil(3) * 4;
pub const MAX_PEM_FRAME: usize = 2 * MAX_PEM_CHARS + 2 * MAX_PEM_LINE;

fn valid_label(label: &[u8]) -> bool {
    let character = |b: u8| (0x21..=0x7e).contains(&b) && b != b'-';
    label.len() <= MAX_PEM_LABEL
        && (label.is_empty()
            || label.first().is_some_and(|b| character(*b))
                && label.last().is_some_and(|b| character(*b))
                && label
                    .iter()
                    .all(|b| character(*b) || matches!(*b, b' ' | b'-'))
                && label
                    .windows(2)
                    .all(|pair| pair.iter().any(|b| character(*b))))
}

/// Borrowed label and binary contents of a PEM block.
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

/// PEM boundaries and decoded groups. Only the first `len` bytes are data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PemEvent {
    Begin {
        label: [u8; MAX_PEM_LABEL],
        len: usize,
    },
    Data {
        bytes: [u8; 3],
        len: usize,
    },
    End,
}

/// A PEM reader retaining one short boundary and one base64 quartet.
/// Surrounding text and all three newline conventions are accepted.
#[derive(Clone, Debug)]
pub struct PemBlocks {
    state: u8,
    line: [u8; MAX_PEM_LABEL + 16],
    line_len: usize,
    label: [u8; MAX_PEM_LABEL],
    label_len: usize,
    group: [u8; 4],
    have: usize,
    padded: bool,
    count: usize,
    frame_len: usize,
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
            line: [0; MAX_PEM_LABEL + 16],
            line_len: 0,
            label: [0; MAX_PEM_LABEL],
            label_len: 0,
            group: [0; 4],
            have: 0,
            padded: false,
            count: 0,
            frame_len: 0,
        }
    }

    fn boundary_byte(&self, offset: usize) -> Option<u8> {
        if let Some(byte) = PEM_END.get(offset) {
            return Some(*byte);
        }
        let offset = offset.checked_sub(PEM_END.len())?;
        if offset < self.label_len {
            return self.label.get(offset).copied();
        }
        PEM_DASHES.get(offset.checked_sub(self.label_len)?).copied()
    }

    fn begin(&mut self) -> Result<Option<PemEvent>, Error> {
        let Some(line) = self.line.get(..self.line_len) else {
            return Ok(None);
        };
        let line = line.trim_ascii_end();
        let Some(label) = line
            .strip_prefix(PEM_BEGIN)
            .and_then(|v| v.strip_suffix(PEM_DASHES))
        else {
            return Ok(None);
        };
        if !valid_label(label) {
            return Err(Error::Pem);
        }
        self.label
            .get_mut(..label.len())
            .ok_or(Error::Limit)?
            .copy_from_slice(label);
        self.label_len = label.len();
        self.state = 1;
        self.frame_len = self.line_len.checked_add(1).ok_or(Error::Limit)?;
        Ok(Some(PemEvent::Begin {
            label: self.label,
            len: self.label_len,
        }))
    }
}

impl Parse for PemBlocks {
    type Out<'a> = PemEvent;
    type Error = Error;
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<PemEvent>), Error> {
        if self.state == 3 {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        for &byte in input {
            used = used.checked_add(1).ok_or(Error::Limit)?;
            if self.state != 0 {
                self.frame_len = self.frame_len.checked_add(1).ok_or(Error::Limit)?;
                if self.frame_len > MAX_PEM_FRAME {
                    return Err(Error::Limit);
                }
            }
            if self.state == 2 {
                if self.boundary_byte(self.line_len) != Some(byte) {
                    return Err(Error::Pem);
                }
                self.line_len = self.line_len.checked_add(1).ok_or(Error::Limit)?;
                if self.boundary_byte(self.line_len).is_none() {
                    if self.have != 0 {
                        return Err(Error::Pem);
                    }
                    self.state = 3;
                    return Ok((used, Fed::Last(PemEvent::End)));
                }
                continue;
            }
            if matches!(byte, b'\r' | b'\n') {
                let found = if self.state == 0 { self.begin()? } else { None };
                self.line_len = 0;
                if let Some(event) = found {
                    return Ok((used, Fed::More(event)));
                }
                continue;
            }
            if self.state == 0 {
                if let Some(slot) = self.line.get_mut(self.line_len) {
                    *slot = byte;
                }
                self.line_len = self.line_len.checked_add(1).ok_or(Error::Limit)?;
                if self.line_len > MAX_PEM_LINE {
                    return Err(Error::Limit);
                }
                continue;
            }
            if self.line_len == 0 && byte == b'-' {
                self.state = 2;
                self.line_len = 1;
                continue;
            }
            self.line_len = self.line_len.checked_add(1).ok_or(Error::Limit)?;
            if self.line_len > MAX_PEM_LINE {
                return Err(Error::Limit);
            }
            if matches!(byte, b' ' | b'\t' | 0x0b | 0x0c) {
                continue;
            }
            if self.padded {
                return Err(Error::Pem);
            }
            *self.group.get_mut(self.have).ok_or(Error::Pem)? = byte;
            self.have = self.have.checked_add(1).ok_or(Error::Limit)?;
            if self.have == 4 {
                let mut decoder = fictionet_codec::base64::Decode::new(
                    &self.group,
                    fictionet_codec::base64::Padding::Required,
                )
                .map_err(|_| Error::Pem)?;
                let mut bytes = [0; 3];
                let (len, done) = decoder.emit(&mut bytes);
                if !done {
                    return Err(Error::Pem);
                }
                self.count = self.count.checked_add(len).ok_or(Error::Limit)?;
                if self.count > MAX_PEM_DATA {
                    return Err(Error::Limit);
                }
                self.padded = self.group.contains(&b'=');
                self.have = 0;
                return Ok((used, Fed::More(PemEvent::Data { bytes, len })));
            }
        }
        Ok((used, Fed::Nothing))
    }
    fn end(&mut self) -> Result<Option<PemEvent>, Error> {
        if self.state == 0 || self.state == 3 {
            Ok(None)
        } else {
            Err(Error::Pem)
        }
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
}

impl Show for PemBlocks {
    fn show<V: View>(&self, event: &PemEvent, place: Place<'_>, view: &mut V) {
        use fictionet_codec::view::Value;
        match event {
            PemEvent::Begin { label, len } => view.field(
                ViewName::Is("PEM label"),
                place.at,
                label.get(..*len).map_or(Value::Missing, Value::Text),
            ),
            PemEvent::Data { bytes, len } => view.field(
                ViewName::Is("decoded data"),
                place.at,
                bytes.get(..*len).map_or(Value::Missing, Value::Bytes),
            ),
            PemEvent::End => view.field(ViewName::Is("PEM end"), place.at, Value::Word("end")),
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

impl Emit for PutPem<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut used = 0usize;
        while let Some(slot) = out.get_mut(used) {
            let part = match self.state {
                0 => PEM_BEGIN,
                1 | 5 => self.label,
                2 => b"-----\n",
                4 => PEM_END,
                6 => b"-----\n",
                7 => return (used, true),
                _ => &[],
            };
            if self.state == 3 {
                if self.column == 64 {
                    *slot = b'\n';
                    self.column = 0;
                } else {
                    let (n, done) = self.data.emit(core::slice::from_mut(slot));
                    if n != 0 {
                        self.column = self.column.saturating_add(1);
                        used = used.saturating_add(1);
                    }
                    if done {
                        self.state = if self.empty { 4 } else { 8 };
                    }
                    if n != 0 || done {
                        continue;
                    }
                    return (used, false);
                }
            } else if self.state == 8 {
                *slot = b'\n';
                self.column = 0;
                self.state = 4;
            } else if let Some(byte) = part.get(self.offset) {
                *slot = *byte;
                self.offset = self.offset.saturating_add(1);
            } else {
                self.state = self.state.saturating_add(1);
                self.offset = 0;
                continue;
            }
            used = used.saturating_add(1);
        }
        if self.state == 6 && self.offset == b"-----\n".len() {
            self.state = 7;
        }
        (used, self.state == 7)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Token, Tree, emit_in, run};
    use der::Decode;
    use std::vec::Vec;
    use x509_parser::prelude::FromDer;

    fn tlv(tag: u8, contents: &[u8]) -> Vec<u8> {
        let mut bytes = vec![tag];
        if contents.len() < 128 {
            bytes.push(contents.len() as u8);
        } else {
            let length = contents.len().to_be_bytes();
            let first = length.iter().position(|b| *b != 0).unwrap();
            bytes.push(128 | (length.len() - first) as u8);
            bytes.extend_from_slice(&length[first..]);
        }
        bytes.extend_from_slice(contents);
        bytes
    }

    fn sequence(parts: &[&[u8]]) -> Vec<u8> {
        tlv(0x30, &parts.concat())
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
        sequence(&[&tlv(0x31, &attribute(oid::COMMON_NAME, value))])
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

    fn note(_: &Get<'_>, input: &[u8], event: Event, _: bool, out: &mut Vec<Token>) {
        match event {
            Event::Contents { span, .. } => out.push(Token::Data(span.of(input).unwrap().to_vec())),
            event => out.push(Token::Mark(format!("{event:?}"))),
        }
    }

    fn events(kind: Kind, chunks: &[&[u8]], capacity: usize) -> Result<Vec<Token>, Error> {
        let mut scratch = vec![0; capacity];
        run(&mut Get::new(kind, &mut scratch), chunks, note)
    }

    fn cuts(kind: Kind, bytes: &[u8]) {
        let whole = events(kind, &[bytes], bytes.len()).unwrap();
        for at in 0..=bytes.len() {
            assert_eq!(
                events(kind, &[&bytes[..at], &bytes[at..]], bytes.len()).unwrap(),
                whole
            );
        }
        let chunks: Vec<_> = bytes.chunks(1).collect();
        assert_eq!(events(kind, &chunks, bytes.len()).unwrap(), whole);
    }

    fn last(kind: Kind, bytes: &[u8]) -> Event {
        let mut scratch = vec![0; bytes.len()];
        let mut parser = Get::new(kind, &mut scratch);
        let mut rest = bytes;
        loop {
            let (used, event) = parser.feed(rest).unwrap();
            rest = &rest[used..];
            if let Fed::Last(event) = event {
                assert!(rest.is_empty());
                assert!(parser.end().unwrap().is_none());
                return event;
            }
            assert!(used != 0 || event.found().is_some());
        }
    }

    fn source(tag: u8, parts: &[&[u8]], content: bool) -> (Vec<u8>, Vec<Span>) {
        let body = parts.concat();
        let bytes = tlv(tag, &body);
        let mut at = bytes.len() - body.len();
        let fields = parts
            .iter()
            .map(|p| {
                let span = if p.is_empty() && !content {
                    Span::EMPTY
                } else {
                    Span {
                        start: at,
                        end: at + p.len(),
                    }
                };
                at += p.len();
                span
            })
            .collect();
        (bytes, fields)
    }

    fn rooms(emitter: Put<'_>) -> Vec<u8> {
        let bytes = emit_in(emitter.clone(), 4096);
        for room in [1, 2, 7] {
            assert_eq!(emit_in(emitter.clone(), room), bytes);
        }
        bytes
    }

    macro_rules! round {
        ($name:ident, $tag:expr; $($field:ident => $part:expr),+ $(,)?) => {{
            let parts: &[&[u8]] = &[$($part),+];
            let (source, fields) = source($tag, parts, false);
            let mut fields = fields.into_iter();
            let value = $name { $($field: fields.next().unwrap()),+ };
            let mut scratch = vec![0; source.len()];
            let bytes = rooms(value.emitter(&source, &mut scratch).unwrap());
            assert_eq!($name::found(last(Kind::$name, &bytes)), Some(value));
            cuts(Kind::$name, &bytes);
            bytes
        }};
    }

    macro_rules! content {
        ($name:ident, $tag:expr, $field:ident, $contents:expr) => {{
            let (source, fields) = source($tag, &[$contents], true);
            let value = $name { $field: fields[0] };
            let mut scratch = vec![0; source.len()];
            let bytes = rooms(value.emitter(&source, &mut scratch).unwrap());
            assert_eq!($name::found(last(Kind::$name, &bytes)), Some(value));
            cuts(Kind::$name, &bytes);
            bytes
        }};
    }

    #[test]
    fn x509_names_attributes_algorithms_and_public_keys_roundtrip() {
        for value in [b"alpha".as_slice(), "héllo".as_bytes(), &[b'x'; 128]] {
            let attr = round!(Attribute, 0x30; oid => &id(oid::COMMON_NAME), value => &text(value));
            let (left, theirs) = x509_parser::x509::AttributeTypeAndValue::from_der(&attr).unwrap();
            assert!(left.is_empty());
            assert_eq!(theirs.attr_type().as_bytes(), oid::COMMON_NAME);
            assert_eq!(theirs.attr_value().data, value);
            let rdn = content!(Rdn, 0x31, attributes, &attr);
            let (left, theirs) =
                x509_parser::x509::RelativeDistinguishedName::from_der(&rdn).unwrap();
            assert!(left.is_empty());
            assert_eq!(theirs.iter().count(), 1);
            content!(Name, 0x30, rdns, &rdn);
        }
        content!(Name, 0x30, rdns, &[]);
        for (oid, parameter) in [
            (oid::ED25519, vec![]),
            (oid::EC_PUBLIC_KEY, id(oid::PRIME256V1)),
            (oid::RSA_ENCRYPTION, tlv(5, &[])),
            (&[42, 3, 4][..], tlv(4, &[7; 128])),
        ] {
            let algorithm =
                round!(AlgorithmIdentifier, 0x30; oid => &id(oid), parameters => &parameter);
            let (left, theirs) =
                x509_parser::x509::AlgorithmIdentifier::from_der(&algorithm).unwrap();
            assert!(left.is_empty());
            assert_eq!(theirs.algorithm.as_bytes(), oid);
            assert_eq!(theirs.parameters.is_some(), !parameter.is_empty());
            for key in [&[0, 9][..], &[0, 8, 7, 6, 5]] {
                let bytes =
                    round!(PublicKeyInfo, 0x30; algorithm => &algorithm, key => &tlv(3,key));
                let (left, theirs) =
                    x509_parser::x509::SubjectPublicKeyInfo::from_der(&bytes).unwrap();
                assert!(left.is_empty());
                assert_eq!(theirs.subject_public_key.data.as_ref(), &key[1..]);
                assert_eq!(theirs.algorithm.algorithm.as_bytes(), oid);
            }
        }
    }

    #[test]
    fn x509_time_and_attribute_value_choices_roundtrip() {
        for (kind, tag, body) in [
            (Kind::Time, Tag::UTC_TIME, &b"250101000000Z"[..]),
            (Kind::Time, Tag::GENERALIZED_TIME, &b"20500101000000Z"[..]),
            (Kind::Value, Tag::UTF8_STRING, "hello €".as_bytes()),
            (Kind::Value, Tag::OCTET_STRING, &[1, 2, 3]),
            (Kind::Value, Tag::SEQUENCE, &[2, 1, 1]),
        ] {
            let (wire, fields) = source(
                if tag.constructed {
                    0x30
                } else {
                    tag.number as u8
                },
                &[body],
                true,
            );
            let mut scratch = [0; 0];
            let value = Value {
                tag,
                contents: fields[0],
            };
            let bytes = if kind == Kind::Time {
                let time = Time {
                    tag,
                    contents: fields[0],
                };
                let bytes = rooms(time.emitter(&wire, &mut scratch).unwrap());
                assert_eq!(Time::found(last(kind, &bytes)), Some(time));
                bytes
            } else {
                let bytes = rooms(value.emitter(&wire, &mut scratch).unwrap());
                assert_eq!(Value::found(last(kind, &bytes)), Some(value));
                bytes
            };
            cuts(kind, &bytes);
            if kind == Kind::Time {
                assert!(
                    x509_parser::time::ASN1Time::from_der(&bytes)
                        .unwrap()
                        .0
                        .is_empty()
                );
            } else {
                let theirs = der::asn1::AnyRef::from_der(&bytes).unwrap();
                assert_eq!(theirs.value(), value.contents.of(&bytes).unwrap());
            }
        }
        for end in [tlv(23, b"350101000000Z"), tlv(24, b"20500101000000Z")] {
            let bytes = round!(Validity,0x30; not_before => &time(), not_after => &end);
            let (left, theirs) = x509_parser::certificate::Validity::from_der(&bytes).unwrap();
            assert!(left.is_empty());
            assert_eq!(
                theirs.not_before,
                x509_parser::time::ASN1Time::from_der(&time()).unwrap().1
            );
            assert_eq!(
                theirs.not_after,
                x509_parser::time::ASN1Time::from_der(&end).unwrap().1
            );
        }
    }

    #[test]
    fn x509_extension_values_and_lists_roundtrip() {
        for (ca, path) in [
            (vec![], vec![]),
            (tlv(1, &[255]), vec![]),
            (tlv(1, &[255]), tlv(2, &[7])),
        ] {
            let bytes = round!(BasicConstraints,0x30; ca => &ca, path_len => &path);
            let (left, theirs) =
                x509_parser::extensions::BasicConstraints::from_der(&bytes).unwrap();
            assert!(left.is_empty());
            assert_eq!(theirs.ca, !ca.is_empty());
            assert_eq!(theirs.path_len_constraint.is_some(), !path.is_empty());
        }
        for body in [&[7, 128][..], &[0, 255], &[7, 128, 128]] {
            let bytes = content!(KeyUsage, 3, bits, body);
            let (left, theirs) = x509_parser::extensions::KeyUsage::from_der(&bytes).unwrap();
            assert!(left.is_empty());
            let flags = body[1..].iter().rev().fold(0u16, |bits, byte| {
                (bits << 8) | u16::from(byte.reverse_bits())
            });
            assert_eq!(theirs.flags, flags);
        }
        for body in [&[0][..], &[6, 64], &[7, 0, 128]] {
            content!(ReasonFlags, 3, bits, body);
        }
        for purposes in [
            id(oid::SERVER_AUTH),
            [id(oid::SERVER_AUTH), id(oid::CLIENT_AUTH)].concat(),
        ] {
            let bytes = content!(ExtendedKeyUsage, 0x30, purposes, &purposes);
            let (left, theirs) =
                x509_parser::extensions::ExtendedKeyUsage::from_der(&bytes).unwrap();
            assert!(left.is_empty());
            assert!(theirs.server_auth);
            assert_eq!(
                theirs.client_auth,
                purposes.len() > id(oid::SERVER_AUTH).len()
            );
        }
        for key in [&[][..], &[9; 20], &[7; 128]] {
            let bytes = content!(SubjectKeyIdentifier, 4, key, key);
            let (left, theirs) = x509_parser::extensions::KeyIdentifier::from_der(&bytes).unwrap();
            assert!(left.is_empty());
            assert_eq!(theirs.0, key);
        }
        for num in [&[0][..], &[1], &[0, 128]] {
            let bytes = content!(CrlNumber, 2, number, num);
            let theirs = der::asn1::UintRef::from_der(&bytes).unwrap();
            assert_eq!(
                theirs.as_bytes(),
                if num.len() > 1 && num[0] == 0 {
                    &num[1..]
                } else {
                    num
                }
            );
        }
        for reason in [0, 1, 2, 3, 4, 5, 6, 8, 9, 10] {
            let bytes = content!(CrlReason, 10, reason, &[reason]);
            let theirs = der::asn1::AnyRef::from_der(&bytes).unwrap();
            assert_eq!(theirs.value(), &[reason]);
        }
        for critical in [false, true] {
            let e = round!(Extension,0x30; oid => &id(oid::BASIC_CONSTRAINTS),
                critical => if critical { &[1,1,255] } else { &[] }, value => &tlv(4,&tlv(0x30,&[])));
            let (left, theirs) = x509_parser::extensions::X509Extension::from_der(&e).unwrap();
            assert!(left.is_empty());
            assert_eq!(theirs.critical, critical);
            assert_eq!(theirs.oid.as_bytes(), oid::BASIC_CONSTRAINTS);
            assert_eq!(theirs.value, tlv(0x30, &[]));
            content!(Extensions, 0x30, extensions, &e);
            content!(
                Extensions,
                0x30,
                extensions,
                &[
                    e,
                    extension(oid::SUBJECT_KEY_IDENTIFIER, false, &tlv(4, &[1]))
                ]
                .concat()
            );
        }
    }

    #[test]
    fn x509_general_names_and_issuer_information_roundtrip() {
        let names = [
            tlv(0xa0, &[id(&[42, 3]), tlv(0xa0, &text(b"other"))].concat()),
            tlv(0x81, b"a@example.com"),
            tlv(0x82, b"example.com"),
            tlv(0xa3, &[]),
            tlv(0xa4, &name(b"directory")),
            tlv(0xa5, &[]),
            tlv(0x86, b"https://example.com/crl"),
            tlv(0x87, &[127, 0, 0, 1]),
            tlv(0x87, &[7; 16]),
            tlv(0x88, &[42, 3]),
        ];
        for wire in &names {
            let (used, header) = asn1::Header::parser(Rules::Der).feed(wire).unwrap();
            let Fed::Last(header) = header else {
                panic!("header");
            };
            let value = GeneralName {
                tag: header.tag,
                contents: Span {
                    start: used,
                    end: wire.len(),
                },
            };
            let bytes = rooms(value.emitter(wire, &mut []).unwrap());
            assert_eq!(
                GeneralName::found(last(Kind::GeneralName, &bytes)),
                Some(value)
            );
            cuts(Kind::GeneralName, &bytes);
            let (left, theirs) = x509_parser::extensions::GeneralName::from_der(&bytes).unwrap();
            assert!(left.is_empty());
            use x509_parser::extensions::GeneralName as TheirName;
            let data = value.contents.of(&bytes).unwrap();
            match theirs {
                TheirName::RFC822Name(s) | TheirName::DNSName(s) | TheirName::URI(s) => {
                    assert_eq!(s.as_bytes(), data)
                }
                TheirName::IPAddress(p) => assert_eq!(p, data),
                TheirName::RegisteredID(id) => assert_eq!(id.as_bytes(), data),
                TheirName::DirectoryName(n) => assert_eq!(n.as_raw(), data),
                TheirName::OtherName(_, _)
                | TheirName::X400Address(_)
                | TheirName::EDIPartyName(_) => {}
                TheirName::Invalid(_, _) => panic!("valid name became invalid"),
            }
        }
        for list in [names[1].clone(), names.concat()] {
            let bytes = content!(SubjectAltName, 0x30, names, &list);
            let (left, theirs) =
                x509_parser::extensions::SubjectAlternativeName::from_der(&bytes).unwrap();
            assert!(left.is_empty());
            let issuer = content!(IssuerAltName, 0x30, names, &list);
            let (left, their_issuer) =
                x509_parser::extensions::IssuerAlternativeName::from_der(&issuer).unwrap();
            assert!(left.is_empty());
            assert_eq!(theirs.general_names, their_issuer.general_names);
        }
        for key in [vec![], tlv(0x80, &[9; 20])] {
            let bytes =
                round!(AuthorityKeyIdentifier,0x30; key => &key, issuer => &[], serial => &[]);
            let (left, theirs) =
                x509_parser::extensions::AuthorityKeyIdentifier::from_der(&bytes).unwrap();
            assert!(left.is_empty());
            assert_eq!(theirs.key_identifier.is_some(), !key.is_empty());
            assert!(theirs.authority_cert_serial.is_none());
            let bytes = round!(AuthorityKeyIdentifier,0x30; key => &key, issuer => &tlv(0xa1,&names[4]), serial => &tlv(0x82,&[1]));
            let (left, theirs) =
                x509_parser::extensions::AuthorityKeyIdentifier::from_der(&bytes).unwrap();
            assert!(left.is_empty());
            assert_eq!(theirs.authority_cert_serial, Some([1].as_slice()));
            assert_eq!(theirs.authority_cert_issuer.unwrap().len(), 1);
        }
        for location in [&names[1], &names[6]] {
            let access =
                round!(AccessDescription,0x30; method => &id(oid::OCSP), location => location);
            for descriptions in [access.clone(), [access.clone(), access].concat()] {
                let bytes = content!(AuthorityInfoAccess, 0x30, descriptions, &descriptions);
                let (left, theirs) =
                    x509_parser::extensions::AuthorityInfoAccess::from_der(&bytes).unwrap();
                assert!(left.is_empty());
                assert!(
                    theirs
                        .iter()
                        .all(|d| d.access_method.as_bytes() == oid::OCSP)
                );
                assert_eq!(
                    theirs.accessdescs.len(),
                    if descriptions.len() == sequence(&[&id(oid::OCSP), location]).len() {
                        1
                    } else {
                        2
                    }
                );
            }
        }
        for point in [
            tlv(0xa0, &tlv(0xa0, &names[6])),
            tlv(0xa0, &tlv(0xa1, &attribute(oid::COMMON_NAME, b"relative"))),
        ] {
            let point = round!(DistributionPoint,0x30; name => &point, reasons => &tlv(0x81,&[6,64]), issuer => &tlv(0xa2,&names[4]));
            for points in [point.clone(), [point.clone(), point.clone()].concat()] {
                content!(CrlDistributionPoints, 0x30, points, &points);
            }
        }
    }

    #[test]
    fn x509_full_distribution_points_agree_with_independent_decoder() {
        let full = tlv(0xa0, &tlv(0xa0, &tlv(0x86, b"https://example.com/crl")));
        let directory = tlv(0xa4, &name(b"issuer"));
        let point = round!(DistributionPoint,0x30; name => &full, reasons => &tlv(0x81,&[6,64]), issuer => &tlv(0xa2,&directory));
        for points in [point.clone(), [point.clone(), point.clone()].concat()] {
            let bytes = content!(CrlDistributionPoints, 0x30, points, &points);
            let (left, theirs) =
                x509_parser::extensions::CRLDistributionPoints::from_der(&bytes).unwrap();
            assert!(left.is_empty());
            assert_eq!(theirs.points.len(), points.len() / point.len());
            assert!(
                theirs
                    .points
                    .iter()
                    .all(|p| p.reasons.as_ref().unwrap().flags == ReasonFlags::KEY_COMPROMISE)
            );
            assert!(
                theirs
                    .points
                    .iter()
                    .all(|p| p.crl_issuer.as_ref().unwrap().len() == 1)
            );
        }
    }

    fn tbs(version: u8, subject: &[u8], extensions: &[u8]) -> Vec<u8> {
        let version = if version != 0 {
            tlv(0xa0, &tlv(2, &[version]))
        } else {
            vec![]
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

    #[test]
    fn x509_certificates_and_crls_roundtrip_and_agree_with_independent_decoder() {
        for version in 0..=2 {
            let a = alg(oid::ED25519, &[]);
            let version_der = if version == 0 {
                vec![]
            } else {
                tlv(0xa0, &tlv(2, &[version]))
            };
            let extensions = if version == 2 {
                tlv(
                    0xa3,
                    &sequence(&[&extension(oid::BASIC_CONSTRAINTS, true, &tlv(0x30, &[]))]),
                )
            } else {
                vec![]
            };
            let tbs = round!(TbsCertificate,0x30; version => &version_der, serial => &tlv(2,&[version+1]),
                signature => &a, issuer => &name(b"issuer"), validity => &validity(), subject => &name(b"subject"),
                public_key => &spki(), issuer_unique_id => &[], subject_unique_id => &[], extensions => &extensions);
            for signature in [&[0, 9][..], &[0, 8, 7, 6]] {
                let cert = round!(Certificate,0x30; tbs => &tbs, signature_algorithm => &a, signature => &tlv(3,signature));
                let (left, theirs) = x509_parser::parse_x509_certificate(&cert).unwrap();
                assert!(left.is_empty());
                assert_eq!(theirs.version().0, u32::from(version));
                assert_eq!(theirs.signature_value.data.as_ref(), &signature[1..]);
                assert_eq!(
                    theirs.tbs_certificate.as_ref(),
                    Certificate::found(last(Kind::Certificate, &cert))
                        .unwrap()
                        .tbs
                        .of(&cert)
                        .unwrap()
                );
                assert_eq!(
                    theirs.subject_pki.subject_public_key.data.as_ref(),
                    &[9; 32]
                );
            }
        }
        for version in 0..=1 {
            let a = alg(oid::ED25519, &[]);
            let entry_extensions = if version == 1 {
                sequence(&[&extension(oid::REASON_CODE, false, &tlv(10, &[1]))])
            } else {
                vec![]
            };
            let revoked = round!(RevokedCertificate,0x30; serial => &tlv(2,&[7]), revocation_date => &time(), extensions => &entry_extensions);
            for next in [vec![], tlv(24, b"20500101000000Z")] {
                let tbs = round!(TbsCertList,0x30; version => if version==1 {&[2,1,1]} else {&[]}, signature => &a,
                    issuer => &name(b"issuer"), this_update => &time(), next_update => &next, revoked => &sequence(&[&revoked]),
                    extensions => if version==1 {&tlv(0xa0,&sequence(&[&extension(oid::CRL_NUMBER,false,&tlv(2,&[1]))]))} else {&[]});
                let crl = round!(Crl,0x30; tbs => &tbs, signature_algorithm => &a, signature => &tlv(3,&[0,7]));
                let (left, theirs) = x509_parser::parse_x509_crl(&crl).unwrap();
                assert!(left.is_empty());
                assert_eq!(theirs.iter_revoked_certificates().count(), 1);
                assert_eq!(theirs.signature_value.data.as_ref(), &[7]);
                assert_eq!(
                    theirs.tbs_cert_list.as_ref(),
                    Crl::found(last(Kind::Crl, &crl))
                        .unwrap()
                        .tbs
                        .of(&crl)
                        .unwrap()
                );
            }
        }
    }

    #[test]
    fn x509_lengths_cover_their_contents_and_views_cover_the_message() {
        let a = alg(oid::ED25519, &[]);
        for n in [1, 127, 128, 255, 256, 4096] {
            let value = vec![7; n];
            let wire = sequence(&[
                &tbs(0, &name(b"subject"), &[]),
                &a,
                &tlv(3, &[&[0][..], &value].concat()),
            ]);
            let mut scratch = [0; 64];
            let mut parser = Certificate::parser(&mut scratch);
            let mut input = wire.as_slice();
            let mut announced = Vec::new();
            loop {
                let (used, event) = parser.feed(input).unwrap();
                input = &input[used..];
                match event {
                    Fed::More(Event::Open { header, span, .. }) => {
                        let Length::Definite(length) = header.length else {
                            panic!("DER");
                        };
                        announced.push((span.start, span.end + length));
                    }
                    Fed::More(Event::Close { span, .. }) | Fed::Last(Event::Close { span, .. }) => {
                        let (start, end) = announced.pop().unwrap();
                        assert_eq!(span, Span { start, end });
                    }
                    _ => {}
                }
                if event.is_last() {
                    break;
                }
            }
            assert!(announced.is_empty());
            let mut tree = Tree::default();
            assert_eq!(
                fictionet_codec::view::read(
                    &mut Certificate::parser(&mut scratch),
                    &wire,
                    0,
                    &mut tree
                )
                .unwrap(),
                wire.len()
            );
            tree.closed();
            tree.covers(Span {
                start: 0,
                end: wire.len(),
            });
            assert!(!tree.groups.is_empty());
        }
    }

    fn refused(kind: Kind, bytes: &[u8]) {
        let whole = events(kind, &[bytes], bytes.len());
        assert!(whole.is_err(), "{kind:?} accepted {bytes:?}");
        for at in 0..=bytes.len() {
            assert_eq!(
                events(kind, &[&bytes[..at], &bytes[at..]], bytes.len()),
                whole
            );
        }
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
    fn x509_signature_algorithms_must_match_including_parameters_and_lengths() {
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
            let certificate = sequence(&[
                &sequence(&[
                    &tlv(2, &[1]),
                    &inner,
                    &name(b"issuer"),
                    &validity(),
                    &name(b"subject"),
                    &spki(),
                ]),
                &outer,
                &tlv(3, &[0, 7]),
            ]);
            refused(Kind::Certificate, &certificate);
        }
        let cert = sequence(&[
            &tbs(0, &name(b"subject"), &[]),
            &alg(oid::ED25519, &[]),
            &tlv(3, &[0, 1]),
        ]);
        assert!(matches!(
            events(Kind::Certificate, &[&cert], 0),
            Err(Error::Scratch)
        ));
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
    fn x509_issuer_is_nonempty_and_empty_subject_needs_critical_alternative_names() {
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
                0xa3,
                &sequence(&[&extension(
                    oid::SUBJECT_ALT_NAME,
                    critical,
                    &sequence(&[&tlv(0x82, b"example.com")]),
                )]),
            );
            let wire = tbs(2, &sequence(&[]), &extensions);
            if critical {
                cuts(Kind::TbsCertificate, &wire);
            } else {
                refused(Kind::TbsCertificate, &wire);
            }
        }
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

    #[test]
    fn x509_der_rejects_truncation_nonminimal_lengths_and_trailing_fields() {
        let wire = name(b"test");
        for at in 1..wire.len() {
            assert!(events(Kind::Name, &[&wire[..at]], 0).is_err());
        }
        refused(Kind::Name, &[0x30, 0x80, 0, 0]);
        refused(Kind::Name, &[0x30, 0x81, 0]);
        refused(
            Kind::Attribute,
            &sequence(&[&id(oid::COMMON_NAME), &text(b"test"), &text(b"extra")]),
        );
        let mut scratch = [0; 0];
        let bad = Name {
            rdns: Span {
                start: 1,
                end: usize::MAX,
            },
        };
        assert!(bad.emitter(&wire, &mut scratch).is_err());
    }

    #[test]
    fn x509_list_limits_accept_the_boundary_and_refuse_the_next_item() {
        for (kind, tag, item, limit) in [
            (
                Kind::Name,
                0x30,
                tlv(0x31, &attribute(oid::COMMON_NAME, b"a")),
                MAX_RDNS,
            ),
            (
                Kind::Rdn,
                0x31,
                attribute(oid::COMMON_NAME, b"a"),
                MAX_RDN_ATTRIBUTES,
            ),
            (
                Kind::ExtendedKeyUsage,
                0x30,
                id(oid::SERVER_AUTH),
                MAX_KEY_PURPOSES,
            ),
            (
                Kind::SubjectAltName,
                0x30,
                tlv(0x82, b"a"),
                MAX_GENERAL_NAMES,
            ),
            (
                Kind::IssuerAltName,
                0x30,
                tlv(0x82, b"a"),
                MAX_GENERAL_NAMES,
            ),
            (
                Kind::CrlDistributionPoints,
                0x30,
                sequence(&[&tlv(0xa0, &tlv(0xa0, &tlv(0x82, b"a")))]),
                MAX_DISTRIBUTION_POINTS,
            ),
            (
                Kind::AuthorityInfoAccess,
                0x30,
                sequence(&[&id(oid::OCSP), &tlv(0x86, b"https://a")]),
                MAX_ACCESS_DESCRIPTIONS,
            ),
        ] {
            let mut contents = item.repeat(limit);
            let fitting = tlv(tag, &contents);
            events(kind, &[&fitting], 0).unwrap();
            contents.extend_from_slice(&item);
            let over = tlv(tag, &contents);
            assert!(matches!(events(kind, &[&over], 0), Err(Error::Limit)));
        }
        let mut contents = Vec::new();
        for i in 0..MAX_EXTENSIONS {
            contents.extend(extension(&[42, 3, i as u8], false, &tlv(5, &[])));
        }
        events(Kind::Extensions, &[&sequence(&[&contents])], 0).unwrap();
        contents.extend(extension(
            &[42, 3, MAX_EXTENSIONS as u8],
            false,
            &tlv(5, &[]),
        ));
        assert!(matches!(
            events(Kind::Extensions, &[&sequence(&[&contents])], 0),
            Err(Error::Limit)
        ));
    }

    #[test]
    fn x509_size_bounds_include_headers_and_pem_bounds_include_whitespace() {
        let too_large = vec![7; MAX_CERT];
        let wire = sequence(&[&too_large]);
        assert!(matches!(
            events(Kind::Certificate, &[&wire], 0),
            Err(Error::Limit)
        ));
        let source = vec![7; MAX_PEM_DATA + 1];
        assert!(matches!(
            PemBlock {
                label: b"CERTIFICATE",
                data: &source
            }
            .emitter(),
            Err(Error::Limit)
        ));
        let long_line = vec![b'a'; MAX_PEM_LINE + 1];
        assert!(matches!(
            run(&mut PemBlocks::new(), &[&long_line], pem_note),
            Err(Error::Limit)
        ));
        let long_frame = [
            b"-----BEGIN CERTIFICATE-----\n".as_slice(),
            &[&[b' '; MAX_PEM_LINE][..], b"\n"]
                .concat()
                .repeat(MAX_PEM_FRAME / MAX_PEM_LINE + 1),
        ]
        .concat();
        assert!(matches!(
            run(&mut PemBlocks::new(), &[&long_frame], pem_note),
            Err(Error::Limit)
        ));
    }

    #[test]
    fn x509_varied_inputs_and_mutated_messages_are_independent_of_the_cut() {
        let mut varied = crate::drive::Varied(71);
        let cert = sequence(&[
            &tbs(0, &name(b"subject"), &[]),
            &alg(oid::ED25519, &[]),
            &tlv(3, &[0, 7]),
        ]);
        let name = name(b"test");
        let ext = sequence(&[&extension(
            oid::SUBJECT_KEY_IDENTIFIER,
            false,
            &tlv(4, &[1]),
        )]);
        for (kind, source) in [
            (Kind::Certificate, cert),
            (Kind::Name, name),
            (Kind::Extensions, ext),
        ] {
            for _ in 0..512 {
                let mut bytes = source.clone();
                let at = (varied.next() as usize) % bytes.len();
                bytes[at] = varied.next() as u8;
                let cut = (varied.next() as usize) % (bytes.len() + 1);
                assert_eq!(
                    events(kind, &[&bytes], bytes.len()),
                    events(kind, &[&bytes[..cut], &bytes[cut..]], bytes.len())
                );
            }
        }
        for _ in 0..512 {
            let len = (varied.next() % 128) as usize;
            let bytes = varied.bytes(len);
            let cut = (varied.next() as usize) % (bytes.len() + 1);
            for kind in [
                Kind::Certificate,
                Kind::Crl,
                Kind::Value,
                Kind::GeneralName,
                Kind::BasicConstraints,
            ] {
                assert_eq!(
                    events(kind, &[&bytes], bytes.len()),
                    events(kind, &[&bytes[..cut], &bytes[cut..]], bytes.len())
                );
            }
            assert_eq!(
                run(&mut PemBlocks::new(), &[&bytes], pem_note),
                run(
                    &mut PemBlocks::new(),
                    &[&bytes[..cut], &bytes[cut..]],
                    pem_note
                )
            );
        }
    }

    #[test]
    fn x509_name_set_order_is_preserved_and_not_checked() {
        let a = attribute(oid::COMMON_NAME, b"a");
        let b = attribute(oid::COUNTRY, b"US");
        for (a, b) in [(&a, &b), (&b, &a)] {
            let set = tlv(0x31, &[a.as_slice(), b.as_slice()].concat());
            let wire = content!(Name, 0x30, rdns, &set);
            let (left, theirs) = x509_parser::x509::X509Name::from_der(&wire).unwrap();
            assert!(left.is_empty());
            let ids: Vec<_> = theirs
                .iter_attributes()
                .map(|a| a.attr_type().as_bytes())
                .collect();
            let (_, first) = x509_parser::x509::AttributeTypeAndValue::from_der(a).unwrap();
            assert_eq!(ids.first().copied(), Some(first.attr_type().as_bytes()));
        }
    }

    fn pem_note(_: &PemBlocks, _: &[u8], event: PemEvent, _: bool, out: &mut Vec<Token>) {
        match event {
            PemEvent::Data { bytes, len } => out.push(Token::Data(bytes[..len].to_vec())),
            event => out.push(Token::Mark(format!("{event:?}"))),
        }
    }

    #[test]
    fn x509_pem_roundtrip_splits_rooms_and_independent_decoder_agree() {
        for label in [b"CERTIFICATE".as_slice(), b"X509 CRL", b"PRIVATE KEY"] {
            for length in [0, 1, 2, 3, 47, 48, 49, 128] {
                let data: Vec<_> = (0..length).map(|n| n as u8).collect();
                let value = PemBlock { label, data: &data };
                let bytes = emit_in(value.emitter().unwrap(), 4096);
                for room in [1, 2, 7] {
                    assert_eq!(emit_in(value.emitter().unwrap(), room), bytes);
                }
                let whole = run(&mut PemBlocks::new(), &[&bytes], pem_note).unwrap();
                let mut parser = PemBlocks::new();
                let (_, begin) = parser.feed(&bytes).unwrap();
                let Fed::More(PemEvent::Begin { label: found, len }) = begin else {
                    panic!("label");
                };
                assert_eq!(&found[..len], label);
                for at in 0..=bytes.len() {
                    assert_eq!(
                        run(
                            &mut PemBlocks::new(),
                            &[&bytes[..at], &bytes[at..]],
                            pem_note
                        )
                        .unwrap(),
                        whole
                    );
                }
                let decoded: Vec<_> = whole
                    .into_iter()
                    .filter_map(|t| match t {
                        Token::Data(v) => Some(v),
                        _ => None,
                    })
                    .flatten()
                    .collect();
                assert_eq!(decoded, data);
                let (_, theirs) = x509_parser::pem::parse_x509_pem(&bytes).unwrap();
                assert_eq!(theirs.label.as_bytes(), label);
                assert_eq!(theirs.contents, data);
                let lines: Vec<_> = bytes.split(|b| *b == b'\n').collect();
                for line in lines
                    .iter()
                    .skip(1)
                    .take(lines.len().saturating_sub(3))
                    .rev()
                    .skip(1)
                {
                    assert_eq!(line.len(), 64);
                }
            }
        }
    }

    #[test]
    fn x509_pem_preserves_labels_containing_allowed_spaces_and_hyphens() {
        for label in [b"A-B C".as_slice(), b"A B-C", b""] {
            let data = [9, 8, 7, 6];
            let value = PemBlock { label, data: &data };
            let bytes = emit_in(value.emitter().unwrap(), 7);
            let whole = run(&mut PemBlocks::new(), &[&bytes], pem_note).unwrap();
            for at in 0..=bytes.len() {
                assert_eq!(
                    run(
                        &mut PemBlocks::new(),
                        &[&bytes[..at], &bytes[at..]],
                        pem_note
                    )
                    .unwrap(),
                    whole
                );
            }
            let mut parser = PemBlocks::new();
            let (_, event) = parser.feed(&bytes).unwrap();
            let Fed::More(PemEvent::Begin { label: found, len }) = event else {
                panic!("label");
            };
            assert_eq!(&found[..len], label);
            let decoded: Vec<_> = whole
                .into_iter()
                .filter_map(|t| match t {
                    Token::Data(v) => Some(v),
                    _ => None,
                })
                .flatten()
                .collect();
            assert_eq!(decoded, data);
            for size in [1, 2, 4096] {
                assert_eq!(emit_in(value.emitter().unwrap(), size), bytes);
            }
        }
    }

    #[test]
    fn x509_pem_boundaries_padding_labels_and_truncation_are_checked() {
        for bad in [
            b"-----BEGIN CERTIFICATE-----\nYQ=\n-----END CERTIFICATE-----".as_slice(),
            b"-----BEGIN CERTIFICATE-----\nYQ==YQ==\n-----END CERTIFICATE-----",
            b"-----BEGIN CERTIFICATE-----\nYQ==\n-----END X509 CRL-----",
            b"-----BEGIN CERTIFICATE-----\nYQ==\n-----END CERTIFICATE----",
            b"-----BEGIN CERTIFICATE-----\n?AAA\n-----END CERTIFICATE-----",
        ] {
            assert!(run(&mut PemBlocks::new(), &[bad], pem_note).is_err());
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
        let plain = b"text\r\n-----BEGIN CERTIFICATE-----\rYQ==\r\n-----END CERTIFICATE-----";
        let whole = run(&mut PemBlocks::new(), &[plain], pem_note).unwrap();
        for at in 0..=plain.len() {
            assert_eq!(
                run(
                    &mut PemBlocks::new(),
                    &[&plain[..at], &plain[at..]],
                    pem_note
                )
                .unwrap(),
                whole
            );
        }
    }
}
