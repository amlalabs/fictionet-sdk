//! Streaming X.509 certificate, CRL, and PEM codecs.
//!
//! The schema follows RFC 5280, algorithm parameters follow RFC 5480, RFC 5758
//! and RFC 8410, and PEM follows RFC 7468.
//! Parsers retain values and absolute spans. The byte holder calls `check`
//! after each event to validate comparisons between encoded fields.

use fictionet_codec::emit::{PutBytes, room};
use fictionet_codec::parse::Feed;
use fictionet_codec::parse::{Borrowed, Bytewise, Span, rest};
use fictionet_codec::view::{Name as ViewName, Place, Value as ViewValue, View};
use fictionet_codec::{
    ber::Extent as Length,
    emit::Emit,
    parse::{Fed, Parse},
};
use fictionet_core::Piece;
use fictionet_proto_asn1::asn1::{self, Class, Header, Rules, Tag};

/// Maximum encoded certificate or certificate body length in bytes.
pub const MAX_CERT: usize = 64 * 1024;
/// Maximum encoded certificate revocation list length in bytes.
pub const MAX_CRL: usize = asn1::MAX_INPUT;
/// Maximum number of relative distinguished names in a name.
pub const MAX_RDNS: usize = 64;
/// Maximum number of attributes in one relative distinguished name.
pub const MAX_RDN_ATTRIBUTES: usize = 16;
/// Maximum number of extensions in one extension list.
pub const MAX_EXTENSIONS: usize = 64;
/// Maximum number of entries in a general names sequence.
pub const MAX_GENERAL_NAMES: usize = 1024;
/// Maximum number of extended key usage identifiers.
pub const MAX_KEY_PURPOSES: usize = 64;
/// Maximum number of CRL distribution points.
pub const MAX_DISTRIBUTION_POINTS: usize = 32;
/// Maximum number of authority information access descriptions.
pub const MAX_ACCESS_DESCRIPTIONS: usize = 32;
/// Maximum number of revoked certificate entries in one CRL.
pub const MAX_REVOKED: usize = 65_536;
/// Maximum decoded payload length of a PEM block in bytes.
pub const MAX_PEM_DATA: usize = asn1::MAX_INPUT;
/// Maximum PEM input line length in bytes.
pub const MAX_PEM_LINE: usize = 64 * 1024;
/// PEM label for a certificate.
pub const PEM_CERTIFICATE: &str = "CERTIFICATE";
/// PEM label for a certificate revocation list.
pub const PEM_CRL: &str = "X509 CRL";

const X25519_BYTES: [u8; 3] = [0x2b, 0x65, 0x6e];

const X448_BYTES: [u8; 3] = [0x2b, 0x65, 0x6f];

const ED25519_BYTES: [u8; 3] = [0x2b, 0x65, 0x70];

const ED448_BYTES: [u8; 3] = [0x2b, 0x65, 0x71];

const ECDSA_WITH_SHA224_BYTES: [u8; 8] = [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x01];

const ECDSA_WITH_SHA256_BYTES: [u8; 8] = [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02];

const ECDSA_WITH_SHA384_BYTES: [u8; 8] = [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03];

const ECDSA_WITH_SHA512_BYTES: [u8; 8] = [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x04];

const EC_PUBLIC_KEY_BYTES: [u8; 7] = [0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];

const SUBJECT_ALT_NAME_BYTES: [u8; 3] = [0x55, 0x1d, 0x11];

/// Object identifiers, as content octets.
pub mod oid {
    /// Object identifier for the common name attribute.
    pub const COMMON_NAME: &[u8] = &[0x55, 0x04, 0x03];
    /// Object identifier for the surname attribute.
    pub const SURNAME: &[u8] = &[0x55, 0x04, 0x04];
    /// Object identifier for the serial number attribute.
    pub const SERIAL_NUMBER: &[u8] = &[0x55, 0x04, 0x05];
    /// Object identifier for the country name attribute.
    pub const COUNTRY: &[u8] = &[0x55, 0x04, 0x06];
    /// Object identifier for the locality name attribute.
    pub const LOCALITY: &[u8] = &[0x55, 0x04, 0x07];
    /// Object identifier for the state or province name attribute.
    pub const STATE: &[u8] = &[0x55, 0x04, 0x08];
    /// Object identifier for the street address attribute.
    pub const STREET: &[u8] = &[0x55, 0x04, 0x09];
    /// Object identifier for the organization name attribute.
    pub const ORGANIZATION: &[u8] = &[0x55, 0x04, 0x0a];
    /// Object identifier for the organizational unit name attribute.
    pub const ORGANIZATIONAL_UNIT: &[u8] = &[0x55, 0x04, 0x0b];
    /// Object identifier for the domain component attribute.
    pub const DOMAIN_COMPONENT: &[u8] =
        &[0x09, 0x92, 0x26, 0x89, 0x93, 0xf2, 0x2c, 0x64, 0x01, 0x19];
    /// Object identifier for the user identifier attribute.
    pub const USER_ID: &[u8] = &[0x09, 0x92, 0x26, 0x89, 0x93, 0xf2, 0x2c, 0x64, 0x01, 0x01];
    /// Object identifier for the email address attribute.
    pub const EMAIL_ADDRESS: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x01];
    /// Object identifier for the subject key identifier extension.
    pub const SUBJECT_KEY_IDENTIFIER: &[u8] = &[0x55, 0x1d, 0x0e];
    /// Object identifier for the key usage extension.
    pub const KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x0f];
    /// Object identifier for the subject alternative name extension.
    pub const SUBJECT_ALT_NAME: &[u8] = &super::SUBJECT_ALT_NAME_BYTES;
    /// Object identifier for the issuer alternative name extension.
    pub const ISSUER_ALT_NAME: &[u8] = &[0x55, 0x1d, 0x12];
    /// Object identifier for the basic constraints extension.
    pub const BASIC_CONSTRAINTS: &[u8] = &[0x55, 0x1d, 0x13];
    /// Object identifier for the CRL number extension.
    pub const CRL_NUMBER: &[u8] = &[0x55, 0x1d, 0x14];
    /// Object identifier for the CRL reason code extension.
    pub const REASON_CODE: &[u8] = &[0x55, 0x1d, 0x15];
    /// Object identifier for the CRL distribution points extension.
    pub const CRL_DISTRIBUTION_POINTS: &[u8] = &[0x55, 0x1d, 0x1f];
    /// Object identifier for the certificate policies extension.
    pub const CERTIFICATE_POLICIES: &[u8] = &[0x55, 0x1d, 0x20];
    /// Object identifier for the authority key identifier extension.
    pub const AUTHORITY_KEY_IDENTIFIER: &[u8] = &[0x55, 0x1d, 0x23];
    /// Object identifier for the extended key usage extension.
    pub const EXTENDED_KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x25];
    /// Object identifier for the authority information access extension.
    pub const AUTHORITY_INFO_ACCESS: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x01, 0x01];
    /// Object identifier for TLS server authentication.
    pub const SERVER_AUTH: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01];
    /// Object identifier for TLS client authentication.
    pub const CLIENT_AUTH: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x02];
    /// Object identifier for code signing.
    pub const CODE_SIGNING: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x03];
    /// Object identifier for email protection.
    pub const EMAIL_PROTECTION: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x04];
    /// Object identifier for time stamping.
    pub const TIME_STAMPING: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x08];
    /// Object identifier for OCSP response signing.
    pub const OCSP_SIGNING: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x09];
    /// Object identifier for the OCSP access method.
    pub const OCSP: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x30, 0x01];
    /// Object identifier for the CA issuers access method.
    pub const CA_ISSUERS: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x30, 0x02];
    /// Object identifier for the RSA encryption algorithm.
    pub const RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];
    /// Object identifier for RSA signatures with SHA-256.
    pub const SHA256_WITH_RSA: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b];
    /// Object identifier for an elliptic curve public key.
    pub const EC_PUBLIC_KEY: &[u8] = &super::EC_PUBLIC_KEY_BYTES;
    /// Object identifier for the P-256 named curve.
    pub const PRIME256V1: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];
    /// Object identifier for the P-384 named curve.
    pub const SECP384R1: &[u8] = &[0x2b, 0x81, 0x04, 0x00, 0x22];
    /// Object identifier for ECDSA signatures with SHA-256.
    pub const ECDSA_WITH_SHA256: &[u8] = &super::ECDSA_WITH_SHA256_BYTES;
    /// Object identifier for ECDSA signatures with SHA-384.
    pub const ECDSA_WITH_SHA384: &[u8] = &super::ECDSA_WITH_SHA384_BYTES;
    /// Object identifier for the Ed25519 algorithm.
    pub const ED25519: &[u8] = &super::ED25519_BYTES;
}

/// Failure to decode, validate, or emit an X.509 or PEM value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The underlying ASN.1 DER decoder or emitter rejected the encoding.
    Der(asn1::Error),
    /// The identifier, field order, or length does not fit the schema.
    Shape,
    /// A field has an invalid value or representation.
    Value,
    /// The version is unsupported or forbids an encountered field.
    Version,
    /// A required name or list is empty.
    Empty,
    /// A size, count, or position exceeded its supported range.
    Limit,
    /// An extension identifier appears more than once.
    DuplicateExtension,
    /// The inner and outer encoded signature algorithm identifiers differ.
    SignatureMismatch,
    /// The PEM boundaries, label, or base64 content are invalid.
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
    /// Complete certificate with its signature.
    Certificate,
    /// Certificate body covered by the signature.
    TbsCertificate,
    /// Complete certificate revocation list with its signature.
    Crl,
    /// Certificate revocation list body covered by the signature.
    TbsCertList,
    /// One certificate entry in a revocation list.
    RevokedCertificate,
    /// Object identifier and parameters for an algorithm.
    AlgorithmIdentifier,
    /// Subject public key and its algorithm.
    PublicKeyInfo,
    /// Distinguished name, made of relative distinguished names.
    Name,
    /// Set of attributes forming one relative distinguished name.
    Rdn,
    /// Distinguished name attribute with its type and value.
    Attribute,
    /// ASN.1 attribute value retaining its original tag.
    Value,
    /// UTC time or generalized time under the X.509 profile.
    Time,
    /// Start and end of a certificate's validity interval.
    Validity,
    /// An extension identifier, critical flag, and encoded value.
    Extension,
    /// Sequence of extensions attached to a schema node.
    Extensions,
    /// CA status and optional certification path length.
    BasicConstraints,
    /// Named bits restricting use of a subject public key.
    KeyUsage,
    /// Named bits selecting revocation reasons.
    ReasonFlags,
    /// Object identifiers restricting use of a public key.
    ExtendedKeyUsage,
    /// A tagged general name in one of the supported forms.
    GeneralName,
    /// Alternative names for the certificate subject.
    SubjectAltName,
    /// Alternative names for the certificate issuer.
    IssuerAltName,
    /// Identifier of the subject public key.
    SubjectKeyIdentifier,
    /// Identifier of the authority public key or certificate.
    AuthorityKeyIdentifier,
    /// A location and scope for certificate revocation information.
    DistributionPoint,
    /// Full or relative name of a CRL distribution point.
    DistributionPointName,
    /// List of CRL distribution points.
    CrlDistributionPoints,
    /// Method and location for accessing authority information.
    AccessDescription,
    /// List of authority information access descriptions.
    AuthorityInfoAccess,
    /// Serial number assigned to a CRL.
    CrlNumber,
    /// Enumerated reason for revocation.
    CrlReason,
    /// ASN.1 object identifier.
    Oid,
    /// ASN.1 integer.
    Integer,
    /// ASN.1 bit string.
    Bits,
    /// ASN.1 boolean.
    Boolean,
    /// ASN.1 octet string.
    Octets,
    /// Encoded version number for a certificate or revocation list.
    Version,
    /// Context tag wrapping a certificate version.
    ExplicitVersion,
    /// Context tag wrapping certificate extensions.
    CertificateExtensions,
    /// Context tag wrapping revocation list extensions.
    CrlExtensions,
    /// List of revoked certificate entries.
    Revoked,
    /// Sequence of tagged general names.
    GeneralNames,
    /// Relative distinguished name in a distribution point.
    RelativeName,
    /// Explicit wrapper around the value of an otherName form.
    OtherValue,
    /// An ASN.1 value whose schema interpretation is left to the caller.
    Raw,
}

/// Positions of schema nodes and fields, relative to the message start.
#[derive(Clone, Copy)]
pub enum Event {
    /// The header of a node has been read.
    Open {
        /// Schema element this event describes.
        kind: Kind,
        /// Field name shown to callers inspecting the node.
        name: Label,
        /// Decoded ASN.1 header.
        header: Header,
        /// Byte positions relative to the message start.
        span: Span,
    },
    /// Primitive contents of a node have been read.
    Contents {
        /// Schema element this event describes.
        kind: Kind,
        /// Byte positions relative to the message start.
        span: Span,
    },
    /// A node and all its children have been read.
    Close {
        /// Schema element this event describes.
        kind: Kind,
        /// Identifier of the completed node.
        tag: Tag,
        /// Byte positions relative to the message start.
        span: Span,
        /// Spans at schema field positions. A missing field has an empty span.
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
                    core::fmt::Debug::fmt(&name, out)?;
                    out.write_str(", header: ")?;
                    core::fmt::Debug::fmt(&header, out)?;
                    out.write_str(", span: ")?;
                    core::fmt::Debug::fmt(&span, out)?;
                }
                Event::Contents { kind, span } => {
                    out.write_str("Contents { kind: ")?;
                    core::fmt::Debug::fmt(&kind, out)?;
                    out.write_str(", span: ")?;
                    core::fmt::Debug::fmt(&span, out)?;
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
                }
            }
            out.write_str(" }")
        }

        debug_event(*self, out)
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
                    && name == other_name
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

/// What a node is called where it sits.
///
/// That is the field of its parent it fills or, where the parent names no
/// field (at the top, in a list), its kind. A field whose name is also a
/// kind's name is given as that kind, so two labels are equal exactly when
/// their texts are.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Label {
    /// A field of the parent schema element.
    Field(Field),
    /// A schema element, named by its kind.
    Kind(Kind),
}

impl Label {
    /// The name shown to callers inspecting the node.
    #[must_use]
    pub const fn text(self) -> &'static str {
        match self {
            Self::Field(field) => field.text(),
            Self::Kind(kind) => kind.name(),
        }
    }
}

impl core::fmt::Debug for Label {
    fn fmt(&self, out: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        <str as core::fmt::Debug>::fmt(self.text(), out)
    }
}

/// Named fields of the schema elements whose names are no kind's name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field {
    /// The signed body of a certificate or CRL.
    ToBeSigned,
    /// A signature algorithm identifier.
    SignatureAlgorithm,
    /// The signature of a certificate or CRL.
    Signature,
    /// A certificate serial number.
    SerialNumber,
    /// An issuer's name.
    Issuer,
    /// A certificate's subject name.
    Subject,
    /// A certificate's subject public key information, or the key in it.
    PublicKey,
    /// A certificate's issuer unique identifier.
    IssuerUniqueIdentifier,
    /// A certificate's subject unique identifier.
    SubjectUniqueIdentifier,
    /// A CRL's issue time.
    ThisUpdate,
    /// A CRL's next update time.
    NextUpdate,
    /// The time a certificate was revoked.
    RevocationDate,
    /// The algorithm of an algorithm identifier or a public key.
    Algorithm,
    /// An algorithm's parameters.
    Parameters,
    /// An attribute's type.
    Type,
    /// The start of validity.
    NotBefore,
    /// The end of validity.
    NotAfter,
    /// An extension's identifier.
    Identifier,
    /// An extension's critical flag.
    Critical,
    /// The certificate authority flag of basic constraints.
    CertificateAuthority,
    /// The path length limit of basic constraints.
    PathLength,
    /// An authority key identifier's key identifier.
    KeyIdentifier,
    /// A distribution point's revocation reasons.
    Reasons,
    /// A distribution point's CRL issuer.
    CrlIssuer,
    /// An access description's method.
    AccessMethod,
    /// An access description's location.
    Location,
}

impl Field {
    /// The name shown to callers inspecting the node.
    #[must_use]
    pub const fn text(self) -> &'static str {
        match self {
            Self::ToBeSigned => "to be signed",
            Self::SignatureAlgorithm => "signature algorithm",
            Self::Signature => "signature",
            Self::SerialNumber => "serial number",
            Self::Issuer => "issuer",
            Self::Subject => "subject",
            Self::PublicKey => "public key",
            Self::IssuerUniqueIdentifier => "issuer unique identifier",
            Self::SubjectUniqueIdentifier => "subject unique identifier",
            Self::ThisUpdate => "this update",
            Self::NextUpdate => "next update",
            Self::RevocationDate => "revocation date",
            Self::Algorithm => "algorithm",
            Self::Parameters => "parameters",
            Self::Type => "type",
            Self::NotBefore => "not before",
            Self::NotAfter => "not after",
            Self::Identifier => "identifier",
            Self::Critical => "critical",
            Self::CertificateAuthority => "certificate authority",
            Self::PathLength => "path length",
            Self::KeyIdentifier => "key identifier",
            Self::Reasons => "reasons",
            Self::CrlIssuer => "CRL issuer",
            Self::AccessMethod => "access method",
            Self::Location => "location",
        }
    }
}

macro_rules! message {
    (#[$message:meta] $name:ident, $tag:expr, $(#[$description:meta] $field:ident : $slot:literal),+ $(,)?) => {
        #[$message]
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub struct $name { $(#[$description] pub $field: Span),+ }
        impl $name {
            /// Creates a streaming DER parser for this schema element.
            #[must_use]
            pub const fn parser() -> Get { Get::new(Kind::$name) }
            /// Returns the encoded field spans if this event closes the expected node.
            #[must_use]
            pub const fn found(event: Event) -> Option<Self> {
                match event { Event::Close { kind: Kind::$name, fields, .. } =>
                    Some(Self { $($field: fields[$slot]),+ }), _ => None }
            }
            /// Validates and emits a DER value from the field spans in `source`.
            ///
            /// # Errors
            ///
            /// Returns an error for out-of-bounds spans, oversized data,
            /// or data that violates the DER encoding or element schema.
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

message!(
    #[doc = "Wire fields of a complete certificate with its signature."]
    Certificate, Tag::SEQUENCE,
    #[doc = "Span of the signed body."]
    tbs: 0,
    #[doc = "Span of the signature algorithm identifier."]
    signature_algorithm: 1,
    #[doc = "Span of the signature field."]
    signature: 2,
);
message!(
    #[doc = "Wire fields of a complete certificate revocation list with its signature."]
    Crl, Tag::SEQUENCE,
    #[doc = "Span of the signed body."]
    tbs: 0,
    #[doc = "Span of the signature algorithm identifier."]
    signature_algorithm: 1,
    #[doc = "Span of the signature field."]
    signature: 2,
);
message!(
    #[doc = "Wire fields of a certificate body covered by the signature."]
    TbsCertificate, Tag::SEQUENCE,
    #[doc = "Span of the encoded version, when present."]
    version: 0,
    #[doc = "Span of the certificate serial number."]
    serial: 1,
    #[doc = "Span of the signature algorithm identifier."]
    signature: 2,
    #[doc = "Span of the issuer's distinguished name."]
    issuer: 3,
    #[doc = "Span of the validity interval."]
    validity: 4,
    #[doc = "Span of the subject name."]
    subject: 5,
    #[doc = "Span of the subject public key information."]
    public_key: 6,
    #[doc = "Span of the optional issuer unique identifier."]
    issuer_unique_id: 7,
    #[doc = "Span of the optional subject unique identifier."]
    subject_unique_id: 8,
    #[doc = "Span of the extension list."]
    extensions: 9,
);
message!(
    #[doc = "Wire fields of a certificate revocation list body covered by the signature."]
    TbsCertList, Tag::SEQUENCE,
    #[doc = "Span of the encoded version, when present."]
    version: 0,
    #[doc = "Span of the signature algorithm identifier."]
    signature: 1,
    #[doc = "Span of the CRL issuer's distinguished name."]
    issuer: 2,
    #[doc = "Span of the current CRL issue time."]
    this_update: 3,
    #[doc = "Span of the optional next CRL update time."]
    next_update: 4,
    #[doc = "Span of the revoked certificate list."]
    revoked: 5,
    #[doc = "Span of the extension list."]
    extensions: 6,
);
message!(
    #[doc = "One certificate entry in a revocation list."]
    RevokedCertificate, Tag::SEQUENCE,
    #[doc = "Span of the certificate serial number."]
    serial: 0,
    #[doc = "Span of the certificate revocation time."]
    revocation_date: 1,
    #[doc = "Span of the extension list."]
    extensions: 2,
);
message!(
    #[doc = "Object identifier and parameters for an algorithm."]
    AlgorithmIdentifier, Tag::SEQUENCE,
    #[doc = "Span of the object identifier."]
    oid: 0,
    #[doc = "Span of the optional algorithm parameters."]
    parameters: 1,
);
message!(
    #[doc = "Wire fields of a subject public key and its algorithm."]
    PublicKeyInfo, Tag::SEQUENCE,
    #[doc = "Span of the public key algorithm identifier."]
    algorithm: 0,
    #[doc = "Span of the subject public key bit string."]
    key: 1,
);
message!(
    #[doc = "Distinguished name, made of relative distinguished names."]
    Name, Tag::SEQUENCE,
    #[doc = "Span of the relative distinguished names."]
    rdns: 0,
);
message!(
    #[doc = "Set of attributes forming one relative distinguished name."]
    Rdn, Tag::SET,
    #[doc = "Span of the attributes in the set."]
    attributes: 0,
);
message!(
    #[doc = "Wire fields of a distinguished name attribute with its type and value."]
    Attribute, Tag::SEQUENCE,
    #[doc = "Span of the object identifier."]
    oid: 0,
    #[doc = "Span of the encoded value."]
    value: 1,
);
message!(
    #[doc = "Start and end of a certificate's validity interval."]
    Validity, Tag::SEQUENCE,
    #[doc = "Span of the start of validity."]
    not_before: 0,
    #[doc = "Span of the end of validity."]
    not_after: 1,
);
message!(
    #[doc = "An extension identifier, critical flag, and encoded value."]
    Extension, Tag::SEQUENCE,
    #[doc = "Span of the object identifier."]
    oid: 0,
    #[doc = "Span of the optional critical flag."]
    critical: 1,
    #[doc = "Span of the encoded value."]
    value: 2,
);
message!(
    #[doc = "Sequence of extensions attached to a schema node."]
    Extensions, Tag::SEQUENCE,
    #[doc = "Span of the extension list."]
    extensions: 0,
);
message!(
    #[doc = "CA status and optional certification path length."]
    BasicConstraints, Tag::SEQUENCE,
    #[doc = "Span of the optional certificate authority flag."]
    ca: 0,
    #[doc = "Span of the optional certification path length limit."]
    path_len: 1,
);
message!(
    #[doc = "Named bits restricting use of a subject public key."]
    KeyUsage, Tag::BIT_STRING,
    #[doc = "Span of the named bit string contents."]
    bits: 0,
);
message!(
    #[doc = "Named bits selecting revocation reasons."]
    ReasonFlags, Tag::BIT_STRING,
    #[doc = "Span of the named bit string contents."]
    bits: 0,
);
message!(
    #[doc = "Object identifiers restricting use of a public key."]
    ExtendedKeyUsage, Tag::SEQUENCE,
    #[doc = "Span of the permitted key purpose identifiers."]
    purposes: 0,
);
message!(
    #[doc = "Alternative names for the certificate subject."]
    SubjectAltName, Tag::SEQUENCE,
    #[doc = "Span of the general names."]
    names: 0,
);
message!(
    #[doc = "Alternative names for the certificate issuer."]
    IssuerAltName, Tag::SEQUENCE,
    #[doc = "Span of the general names."]
    names: 0,
);
message!(
    #[doc = "Identifier of the subject public key."]
    SubjectKeyIdentifier, Tag::OCTET_STRING,
    #[doc = "Span of the subject key identifier contents."]
    key: 0,
);
message!(
    #[doc = "Identifier of the authority public key or certificate."]
    AuthorityKeyIdentifier, Tag::SEQUENCE,
    #[doc = "Span of the optional authority key identifier."]
    key: 0,
    #[doc = "Span of the optional issuing certificate issuer names."]
    issuer: 1,
    #[doc = "Span of the certificate serial number."]
    serial: 2,
);
message!(
    #[doc = "A location and scope for certificate revocation information."]
    DistributionPoint, Tag::SEQUENCE,
    #[doc = "Span of the distribution point name."]
    name: 0,
    #[doc = "Span of the optional revocation reason flags."]
    reasons: 1,
    #[doc = "Span of the optional CRL issuer names."]
    issuer: 2,
);
message!(
    #[doc = "List of CRL distribution points."]
    CrlDistributionPoints, Tag::SEQUENCE,
    #[doc = "Span of the distribution point sequence."]
    points: 0,
);
message!(
    #[doc = "Method and location for accessing authority information."]
    AccessDescription, Tag::SEQUENCE,
    #[doc = "Span of the access method identifier."]
    method: 0,
    #[doc = "Span of the access location name."]
    location: 1,
);
message!(
    #[doc = "List of authority information access descriptions."]
    AuthorityInfoAccess, Tag::SEQUENCE,
    #[doc = "Span of the access descriptions."]
    descriptions: 0,
);
message!(
    #[doc = "Serial number assigned to a CRL."]
    CrlNumber, Tag::INTEGER,
    #[doc = "Span of the CRL number contents."]
    number: 0,
);
message!(
    #[doc = "Enumerated reason for revocation."]
    CrlReason, Tag::ENUMERATED,
    #[doc = "Span of the enumerated revocation reason contents."]
    reason: 0,
);

impl KeyUsage {
    /// Verify digital signatures on data.
    pub const DIGITAL_SIGNATURE: u16 = 1 << 0;
    /// Verify signatures made for content commitment.
    pub const CONTENT_COMMITMENT: u16 = 1 << 1;
    /// Encipher keys.
    pub const KEY_ENCIPHERMENT: u16 = 1 << 2;
    /// Encipher user data directly.
    pub const DATA_ENCIPHERMENT: u16 = 1 << 3;
    /// Perform key agreement.
    pub const KEY_AGREEMENT: u16 = 1 << 4;
    /// Verify signatures on certificates.
    pub const KEY_CERT_SIGN: u16 = 1 << 5;
    /// Verify signatures on certificate revocation lists.
    pub const CRL_SIGN: u16 = 1 << 6;
    /// Use key agreement only for enciphering.
    pub const ENCIPHER_ONLY: u16 = 1 << 7;
    /// Use key agreement only for deciphering.
    pub const DECIPHER_ONLY: u16 = 1 << 8;
}

impl ReasonFlags {
    /// The subject key was compromised.
    pub const KEY_COMPROMISE: u16 = 1 << 1;
    /// The certificate authority was compromised.
    pub const CA_COMPROMISE: u16 = 1 << 2;
    /// The certificate subject's affiliation changed.
    pub const AFFILIATION_CHANGED: u16 = 1 << 3;
    /// A newer certificate superseded this one.
    pub const SUPERSEDED: u16 = 1 << 4;
    /// The subject ceased the certified operation.
    pub const CESSATION_OF_OPERATION: u16 = 1 << 5;
    /// The certificate was placed on hold.
    pub const CERTIFICATE_HOLD: u16 = 1 << 6;
    /// The privilege conveyed by the certificate was withdrawn.
    pub const PRIVILEGE_WITHDRAWN: u16 = 1 << 7;
    /// The attribute authority was compromised.
    pub const AA_COMPROMISE: u16 = 1 << 8;
}

impl CrlReason {
    /// No specific revocation reason was supplied.
    pub const UNSPECIFIED: u8 = 0;
    /// The subject key was compromised.
    pub const KEY_COMPROMISE: u8 = 1;
    /// The certificate authority was compromised.
    pub const CA_COMPROMISE: u8 = 2;
    /// The certificate subject's affiliation changed.
    pub const AFFILIATION_CHANGED: u8 = 3;
    /// A newer certificate superseded this one.
    pub const SUPERSEDED: u8 = 4;
    /// The subject ceased the certified operation.
    pub const CESSATION_OF_OPERATION: u8 = 5;
    /// The certificate was placed on hold.
    pub const CERTIFICATE_HOLD: u8 = 6;
    /// Remove the certificate from the revocation list.
    pub const REMOVE_FROM_CRL: u8 = 8;
    /// The privilege conveyed by the certificate was withdrawn.
    pub const PRIVILEGE_WITHDRAWN: u8 = 9;
    /// The attribute authority was compromised.
    pub const AA_COMPROMISE: u8 = 10;
}

/// A choice retains its tag and content positions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Value {
    /// Identifier of the selected wire form.
    pub tag: Tag,
    /// Byte positions of the encoded contents.
    pub contents: Span,
}
/// UTC time or generalized time under the X.509 profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Time {
    /// Identifier of the selected wire form.
    pub tag: Tag,
    /// Byte positions of the encoded contents.
    pub contents: Span,
}
/// A tagged general name in one of the supported forms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GeneralName {
    /// Identifier of the selected wire form.
    pub tag: Tag,
    /// Byte positions of the encoded contents.
    pub contents: Span,
}
macro_rules! choice {
    ($name:ident) => {
        impl $name {
            /// Creates a streaming DER parser for this schema element.
            #[must_use]
            pub const fn parser() -> Get {
                Get::new(Kind::$name)
            }
            /// Returns the tag and contents span if this event closes the expected node.
            #[must_use]
            pub const fn found(event: Event) -> Option<Self> {
                match event {
                    Event::Close {
                        kind: Kind::$name,
                        tag,
                        fields,
                        ..
                    } => Some(Self {
                        tag,
                        contents: fields[0],
                    }),
                    _ => None,
                }
            }
            /// Validates and emits a DER value from the field spans in `source`.
            ///
            /// # Errors
            ///
            /// Returns an error for out-of-bounds spans, oversized data,
            /// or data that violates the DER encoding or element schema.
            pub fn emitter<'a>(&self, source: &'a [u8]) -> Result<Put<'a>, Error> {
                let mut parts = [Span::EMPTY; 10];
                parts[0] = self.contents;
                Put::new(Kind::$name, self.tag, source, parts, 1)
            }
        }
    };
}
choice!(Value);
choice!(Time);
choice!(GeneralName);

/// Canonical PEM output: 64 base64 characters per line, with LF endings.
/// The base64 text always ends with a line end (RFC 7468 `base64finl`), so
/// empty data leaves an empty line between the boundaries.
#[derive(Clone, Debug)]
pub struct PutPem<'a> {
    label: &'a [u8],
    data: fictionet_codec::base64::Encode<'a>,
    state: u8,
    offset: usize,
    column: u8,
}

impl PutPem<'_> {
    const fn part(&self) -> Option<u8> {
        match self.state {
            0 => byte_at(&PEM_BEGIN, self.offset),
            1 | 5 => byte_at(self.label, self.offset),
            2 | 6 => byte_at(b"-----\n", self.offset),
            4 => byte_at(&PEM_END, self.offset),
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
                        let mut character = [0u8; 1];
                        let (n, done) = self.data.emit(&mut character);
                        if n != 0 {
                            *slot = character[0];
                            self.column = self.column.saturating_add(1);
                            used = used.saturating_add(1);
                        }
                        if done {
                            self.state = 8;
                        }
                        stopped = n == 0 && !done;
                    }
                } else if self.state == 8 {
                    *slot = b'\n';
                    self.column = 0;
                    self.state = 4;
                    used = used.saturating_add(1);
                } else if let Some(byte) = self.part() {
                    *slot = byte;
                    self.offset = self.offset.saturating_add(1);
                    used = used.saturating_add(1);
                } else {
                    self.state = self.state.saturating_add(1);
                    self.offset = 0;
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
#[derive(Debug)]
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
    pending_checks: PendingChecks,
    length: usize,
    first: u8,
    second: u8,
    last: u8,
    number: Option<u128>,
    oid_continued: bool,
    bit_string: BitStringContents,
    ascii: bool,
    uri: u8,
    year: u32,
}
// Written out rather than derived: the derive clones `out`, `byte` and
// `number` through `Option::clone` and `Result::clone`, which Aeneas leaves
// as axioms. Every field but the DER parser is `Copy`, so each is copied.
impl Clone for Get {
    fn clone(&self) -> Self {
        Self {
            root: self.root,
            der: self.der.clone(),
            frames: self.frames,
            depth: self.depth,
            done: self.done,
            out: self.out,
            byte: self.byte,
            algorithms: self.algorithms,
            ids: self.ids,
            id_count: self.id_count,
            pending_checks: self.pending_checks,
            length: self.length,
            first: self.first,
            second: self.second,
            last: self.last,
            number: self.number,
            oid_continued: self.oid_continued,
            bit_string: self.bit_string,
            ascii: self.ascii,
            uri: self.uri,
            year: self.year,
        }
    }
}
#[derive(Clone, Copy, Debug)]
struct PendingChecks {
    ids: bool,
    algorithms: bool,
}

impl PendingChecks {
    const NONE: Self = Self {
        ids: false,
        algorithms: false,
    };
}

#[derive(Clone, Copy, Debug)]
struct BitStringContents {
    nonzero: bool,
    past_limit: bool,
}

impl BitStringContents {
    const EMPTY: Self = Self {
        nonzero: false,
        past_limit: false,
    };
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
                    ViewName::Is(name.text()),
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
                            view.field(ViewName::Is("contents"), at, ViewValue::Text(bytes));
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
        let mut piece = Piece::new(Borrowed(part));
        let mut stopped = false;
        let mut result = Ok(());
        while !stopped && result.is_ok() {
            if self.done {
                if !piece.is_empty() {
                    result = Err(Error::Shape);
                }
                stopped = true;
            } else {
                let progress = self.feed(&mut piece);
                match self.next() {
                    Some(Ok(_)) => result = self.check_with(held),
                    Some(Err(error)) => result = Err(error),
                    None => stopped = !progress,
                }
            }
        }
        result
    }

    const fn new(root: Kind) -> Self {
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
            pending_checks: PendingChecks::NONE,
            length: 0,
            first: 0,
            second: 0,
            last: 0,
            number: Some(0),
            oid_continued: false,
            bit_string: BitStringContents::EMPTY,
            ascii: true,
            uri: 0,
            year: 0,
        }
    }
    /// Checks equality of the recorded signature algorithms and uniqueness
    /// of extension identifiers against bytes retained by the caller.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid spans, repeated identifiers, or unequal
    /// signature algorithm fields.
    pub fn check(&self, bytes: &[u8]) -> Result<(), Error> {
        self.check_with(&move |at| byte_at(bytes, at))
    }
    fn check_with(&self, held: &impl Fn(usize) -> Option<u8>) -> Result<(), Error> {
        let [inner, outer] = self.algorithms;
        if self.pending_checks.algorithms && !equal(held, inner, outer)? {
            return Err(Error::SignatureMismatch);
        }
        if self.pending_checks.ids {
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
        parent.field(tag)
    }
    fn kind_and_slot(&self, index: Option<usize>) -> Option<(Kind, usize)> {
        let Some(index) = index else {
            return None;
        };
        let Some(frame) = self.frames.get(index) else {
            return None;
        };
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
    /// A CRL's extensions need version 2: every `TBSCertList` above them must say so.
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
    fn open(&mut self, header: Header, span: Span, depth: usize) -> Result<(Kind, Label), Error> {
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
            self.oid_continued = false;
            self.bit_string = BitStringContents::EMPTY;
            self.ascii = true;
            self.uri = 0;
            self.year = 0;
        }
        let name = match parent {
            Some((parent_kind, _)) => Frame::field_name(parent_kind, slot, kind),
            None => Label::Kind(kind),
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
            Kind::Oid => self.number = oid_number(self.number, byte),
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
    const fn keep_byte(&mut self, byte: u8) {
        if self.length == 0 {
            self.first = byte;
        }
        if self.length == 1 {
            self.second = byte;
        }
        self.last = byte;
    }
    const fn general_name_byte(&mut self, number: u32, byte: u8) -> Result<(), Error> {
        match number {
            8 => return self.registered_id_byte(byte),
            1 | 2 => self.ascii = ia5_byte(self.ascii, byte),
            6 => {
                self.ascii = ia5_byte(self.ascii, byte);
                self.uri = uri_state(self.uri, byte);
            }
            _ => {}
        }
        Ok(())
    }
    /// One byte of a registeredID name's OID: base-128 arcs, minimally
    /// encoded (X.690 8.19.2), of any number and size.
    const fn registered_id_byte(&mut self, byte: u8) -> Result<(), Error> {
        if matches!((self.oid_continued, byte), (false, 128)) {
            return Err(Error::Value);
        }
        self.oid_continued = byte & 128 != 0;
        Ok(())
    }
    /// Notes nonzero bits in a `KeyUsage` or `ReasonFlags` BIT STRING.
    const fn bits_byte(&mut self, byte: u8) {
        if self.length > 0 {
            self.bit_string.nonzero |= byte != 0;
        }
        if self.length > 2 {
            self.bit_string.past_limit |= byte != 0;
        }
    }
    /// The first four bytes of a time are the year's digits.
    fn year_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.length >= 4 {
            return Ok(());
        }
        if !is_digit(byte) {
            return Err(Error::Value);
        }
        let Some(tens) = self.year.checked_mul(10) else {
            return Err(Error::Value);
        };
        let Some(year) = tens.checked_add(u32::from(byte.saturating_sub(b'0'))) else {
            return Err(Error::Value);
        };
        self.year = year;
        Ok(())
    }
    fn is_oid<const N: usize>(length: usize, value: Option<u128>, bytes: [u8; N]) -> bool {
        let mut number = Some(0u128);
        let mut index = 0usize;
        while index < N {
            number = oid_number(number, bytes[index]);
            index = index.saturating_add(1);
        }
        if length != N {
            return false;
        }
        match (value, number) {
            (Some(value), Some(number)) => value == number,
            (None, None) => true,
            _ => false,
        }
    }
    fn primitive_check(&mut self, frame: Frame) -> Result<(), Error> {
        use Kind::{
            Bits, Boolean, CrlNumber, CrlReason, GeneralName, Integer, KeyUsage, Oid, ReasonFlags,
            Time, Version,
        };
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
        use Kind::{ExplicitVersion, TbsCertList, TbsCertificate};
        if self.length != 1 {
            return Err(Error::Version);
        }
        if self.first > 2 {
            return Err(Error::Version);
        }
        if matches!((p, self.first), (Some(ExplicitVersion), 0)) {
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
                        if self.first == 1 {
                            ancestor.flags |= 1;
                        } else {
                            result = Err(Error::Version);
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
        if matches!(p, Some(Kind::Extension)) {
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
    /// 1 for an algorithm with no parameters, 2 for an EC public key.
    fn signature_flags(&self) -> u8 {
        if Self::is_oid(self.length, self.number, X25519_BYTES)
            || Self::is_oid(self.length, self.number, X448_BYTES)
            || Self::is_oid(self.length, self.number, ED25519_BYTES)
            || Self::is_oid(self.length, self.number, ED448_BYTES)
            || Self::is_oid(self.length, self.number, ECDSA_WITH_SHA224_BYTES)
            || Self::is_oid(self.length, self.number, ECDSA_WITH_SHA256_BYTES)
            || Self::is_oid(self.length, self.number, ECDSA_WITH_SHA384_BYTES)
            || Self::is_oid(self.length, self.number, ECDSA_WITH_SHA512_BYTES)
        {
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
        self.pending_checks.ids = true;
        Ok(())
    }
    fn boolean_check(&mut self, p: Option<Kind>, parent_index: Option<usize>) -> Result<(), Error> {
        if matches!(
            (self.first, p),
            (0, Some(Kind::Extension | Kind::BasicConstraints))
        ) {
            return Err(Error::Value);
        }
        if self.first == 0 {
            return Ok(());
        }
        let index = parent_index.ok_or(Error::Shape)?;
        let Some(parent) = self.frames.get_mut(index) else {
            return Err(Error::Shape);
        };
        parent.flags |= if matches!(p, Some(Kind::Extension)) {
            2
        } else {
            1
        };
        Ok(())
    }
    fn integer_check(&self, frame: Frame, p: Option<Kind>) -> Result<(), Error> {
        let path_length_fits = matches!((self.length, self.first), (0..=8, 0..=127) | (9, 0));
        if matches!((p, path_length_fits), (Some(Kind::BasicConstraints), false)) {
            return Err(Error::Value);
        }
        if frame.tag.class != Class::ContextSpecific {
            return Ok(());
        }
        if self.length == 0 {
            return Err(Error::Value);
        }
        if matches!(
            (self.length, self.first, self.second),
            (2.., 0, 0..=127) | (2.., 255, 128..)
        ) {
            return Err(Error::Value);
        }
        Ok(())
    }
    const fn time_check(&self, frame: Frame) -> Result<(), Error> {
        if self.last != b'Z' {
            return Err(Error::Value);
        }
        if matches!(
            (frame.tag, self.length, self.year),
            (Tag::UTC_TIME, 0..=12 | 14.., _)
                | (Tag::GENERALIZED_TIME, 0..=14 | 16.., _)
                | (Tag::GENERALIZED_TIME, _, 0..=2049)
        ) {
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
        if matches!((self.length, self.first), (1, 1..)) {
            return Err(Error::Value);
        }
        // The unused bits, the low `first` bits of the last byte (`first` is at most 7).
        let mask = if self.first == 0 {
            0
        } else {
            u8::MAX >> (8 - self.first)
        };
        if matches!((self.length, self.last & mask), (2.., 1..)) {
            return Err(Error::Value);
        }
        if matches!(
            (frame.kind, self.bit_string.nonzero),
            (Kind::KeyUsage, false)
        ) {
            return Err(Error::Value);
        }
        if frame.kind == Kind::Bits {
            return Ok(());
        }
        if self.bit_string.past_limit {
            return Err(Error::Value);
        }
        if self.length <= 1 {
            return Ok(());
        }
        if self.last == 0 {
            return Err(Error::Value);
        }
        if u32::from(self.first) != trailing_zero_bits(self.last) {
            return Err(Error::Value);
        }
        Ok(())
    }
    fn general_name_check(&self, frame: Frame) -> Result<(), Error> {
        match frame.tag.number {
            1 => self.ascii_name_check(),
            2 => {
                self.ascii_name_check()?;
                if matches!((self.length, self.first), (1, b' ')) {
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
                if matches!((self.length, self.oid_continued), (0, _) | (_, true)) {
                    return Err(Error::Value);
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
    const fn ascii_name_check(&self) -> Result<(), Error> {
        if matches!((self.length, self.ascii), (0, _) | (_, false)) {
            return Err(Error::Value);
        }
        Ok(())
    }
    fn close(&mut self, depth: usize) -> Result<Frame, Error> {
        let Some(top) = self.depth.checked_sub(1) else {
            return Err(Error::Shape);
        };
        if top != depth {
            return Err(Error::Shape);
        }
        let mut frame = *self.frames.get(depth).ok_or(Error::Shape)?;
        frame.finish()?;
        self.contents_check(frame)?;
        if matches!(
            (frame.kind, frame.flags & 0b1100),
            (Kind::TbsCertificate, 4)
        ) {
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
        self.pending_checks.algorithms = slot == 1;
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
        self.pending_checks = PendingChecks::NONE;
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
    let Some(rest) = at.checked_sub(head.len()) else {
        return None;
    };
    at = rest;
    let mut index = 0usize;
    let mut found = None;
    while index < count && found.is_none() {
        let span = parts.get(index).map(|span| (span.start, span.len()));
        match span {
            Some((start, length)) => {
                if at < length {
                    found = match start.checked_add(at) {
                        Some(at) => byte_at(source, at),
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
            Ok(right) => match equal(held, left, right) {
                Ok(true) => Err(Error::DuplicateExtension),
                Ok(false) => Ok(()),
                Err(error) => Err(error),
            },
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
    while offset < left.len() && matches!(result, Ok(true)) {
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
            self.out = Some(event.map_err(Error::from));
            self.byte = Some(byte);
        }
    }
}

impl Parse for Get {
    type Out = Event;
    type Error = Error;
    fn next(&mut self) -> Option<Result<Fed<Event>, Error>> {
        let (event, byte) = if let Some(event) = self.out.take() {
            (event, self.byte.take())
        } else {
            if self.done {
                return None;
            }
            let Some(event) = self.der.next() else {
                return None;
            };
            (event.map_err(Error::from), None)
        };
        let out = match event {
            Ok(event) => self.event(event, byte),
            Err(error) => Err(error),
        };
        if let Err(error) = out {
            self.done = true;
            return Some(Err(error));
        }
        Some(out)
    }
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

/// Streams a validated schema element's DER header and encoded fields.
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
        let length = Self::parts_length(source.len(), &parts, count)?;
        let header = Header {
            tag,
            length: Length::Definite(length),
        }
        .emitter(Rules::Der)?;
        let mut encoded = [0; asn1::HEADER_ROOM];
        let mut header_check = header.clone();
        let (used, done) = header_check.emit(&mut encoded);
        if !done {
            return Err(Error::Shape);
        }
        let Some(encoded_header) = encoded.get(..used) else {
            return Err(Error::Shape);
        };
        let held = move |at| held_byte(encoded_header, source, &parts, count, at);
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
    fn parts_length(source_len: usize, parts: &[Span; 10], count: usize) -> Result<usize, Error> {
        if count > parts.len() {
            return Err(Error::Shape);
        }
        let mut index = 0usize;
        let mut valid = true;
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
            let part_length = parts.get(index).map(|part| part.len());
            length = match (length, part_length) {
                (Some(length), Some(part_length)) => length.checked_add(part_length),
                _ => None,
            };
            index = index.saturating_add(1);
        }
        length.ok_or(Error::Limit)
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
/// Maximum encoded length of a PEM frame, including its boundaries.
pub const MAX_PEM_FRAME: usize = 2 * MAX_PEM_CHARS + 2 * MAX_PEM_LINE;
fn valid_label(label: &[u8]) -> bool {
    let mut index = 0usize;
    let mut separator = true;
    while let Some(&byte) = label.get(index) {
        let character = (byte >= 33) & (byte <= 126) & (byte != b'-');
        let joins = (byte == b' ') | (byte == b'-');
        if !character && (!joins || separator) {
            return false;
        }
        separator = !character;
        index = index.saturating_add(1);
    }
    label.is_empty() || !separator
}
/// A PEM label and its decoded binary payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PemBlock<'a> {
    /// Text between the boundary prefix and closing dashes.
    pub label: &'a [u8],
    /// Binary contents to encode as base64.
    pub data: &'a [u8],
}
impl<'a> PemBlock<'a> {
    #[must_use]
    /// Creates an incremental parser for PEM blocks.
    pub const fn parser() -> PemBlocks {
        PemBlocks::new()
    }
    /// Validates the label and length and creates an emitter for the block.
    ///
    /// # Errors
    ///
    /// Returns `Error::Pem` for an invalid label or `Error::Limit` if the
    /// payload exceeds the supported size.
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
        })
    }
}
/// A boundary or decoded chunk of a streaming PEM block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PemEvent {
    /// The opening boundary was read.
    Begin {
        /// Span of the label in the original input.
        label: Span,
    },
    /// A base64 quantum was decoded.
    Data {
        /// Decoded bytes with a possible unused tail.
        bytes: [u8; 3],
        /// Number of valid bytes in the buffer.
        len: usize,
    },
    /// The closing boundary was read.
    End {
        /// Span of the label in the original input.
        label: Span,
    },
}
/// Boundary spans and numeric base64 state; no input text is retained.
#[derive(Debug)]
pub struct PemBlocks {
    state: u8,
    position: usize,
    line_len: usize,
    boundary: BoundaryLine,
    labels: [Span; 2],
    bits: u32,
    have: u8,
    pads: u8,
    padded: bool,
    count: usize,
    frame_len: usize,
    out: Option<Result<Fed<PemEvent>, Error>>,
}
// Written out rather than derived: the derive clones `out` through
// `Option::clone` and `Result::clone`, which Aeneas leaves as axioms. Every
// field is `Copy`, so each is copied.
impl Clone for PemBlocks {
    fn clone(&self) -> Self {
        Self {
            state: self.state,
            position: self.position,
            line_len: self.line_len,
            boundary: self.boundary,
            labels: self.labels,
            bits: self.bits,
            have: self.have,
            pads: self.pads,
            padded: self.padded,
            count: self.count,
            frame_len: self.frame_len,
            out: self.out,
        }
    }
}
#[derive(Clone, Copy, Debug)]
struct BoundaryLine {
    prefix: usize,
    discard: bool,
    label_start: usize,
    label_len: usize,
    dashes: usize,
    separator: bool,
    suffix: bool,
}

impl BoundaryLine {
    const EMPTY: Self = Self {
        prefix: 0,
        discard: false,
        label_start: 0,
        label_len: 0,
        dashes: 0,
        separator: false,
        suffix: false,
    };
}

impl Default for PemBlocks {
    fn default() -> Self {
        Self::new()
    }
}
impl PemBlocks {
    #[must_use]
    /// Creates a parser positioned before the first PEM boundary.
    pub const fn new() -> Self {
        Self {
            state: 0,
            position: 0,
            line_len: 0,
            boundary: BoundaryLine::EMPTY,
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
    /// Compares the opening and closing labels against bytes held by the caller.
    ///
    /// # Errors
    ///
    /// Returns `Error::Pem` if the labels differ or a held label byte is missing.
    pub fn check(&self, bytes: &[u8]) -> Result<(), Error> {
        if self.state != 3 {
            return Ok(());
        }
        let [begin, end] = self.labels;
        if !equal(&move |at| byte_at(bytes, at), begin, end)? {
            return Err(Error::Pem);
        }
        Ok(())
    }
    /// The next byte of the boundary's "-----BEGIN " or "-----END " prefix, if
    /// any is left, and the prefix's length.
    const fn prefix_byte(&self) -> (Option<u8>, usize) {
        if self.state == 2 {
            (byte_at(&PEM_END, self.boundary.prefix), PEM_END.len())
        } else {
            (byte_at(&PEM_BEGIN, self.boundary.prefix), PEM_BEGIN.len())
        }
    }
    fn boundary(&mut self, byte: u8, at: usize) -> Result<bool, Error> {
        let (expected, length) = self.prefix_byte();
        if let Some(expected) = expected {
            if expected != byte {
                if self.state == 2 {
                    return Err(Error::Pem);
                }
                self.boundary.discard = true;
                return Ok(false);
            }
            self.boundary.prefix = self.boundary.prefix.checked_add(1).ok_or(Error::Limit)?;
            if self.boundary.prefix == length {
                self.boundary.label_start = at.checked_add(1).ok_or(Error::Limit)?;
            }
            return Ok(false);
        }
        if self.boundary.suffix {
            if !pem_blank(byte) {
                return Err(Error::Pem);
            }
            return Ok(false);
        }
        if byte == b'-' {
            self.boundary.dashes = self.boundary.dashes.checked_add(1).ok_or(Error::Limit)?;
            if self.boundary.dashes == 5 {
                if self.boundary.separator {
                    return Err(Error::Pem);
                }
                self.boundary.suffix = true;
                return Ok(true);
            }
            return Ok(false);
        }
        if self.boundary.dashes > 1 {
            return Err(Error::Pem);
        }
        self.label_dash()?;
        let separated = byte == b' ';
        if label_byte_refused(self.boundary.label_len, self.boundary.separator, byte) {
            return Err(Error::Pem);
        }
        self.boundary.label_len = self.boundary.label_len.checked_add(1).ok_or(Error::Limit)?;
        self.boundary.separator = separated;
        Ok(false)
    }
    /// A single dash before another label character separates words of the label.
    fn label_dash(&mut self) -> Result<(), Error> {
        if self.boundary.dashes != 1 {
            return Ok(());
        }
        if self.boundary.label_len == 0 {
            return Err(Error::Pem);
        }
        if self.boundary.separator {
            return Err(Error::Pem);
        }
        self.boundary.label_len = self.boundary.label_len.checked_add(1).ok_or(Error::Limit)?;
        self.boundary.separator = true;
        self.boundary.dashes = 0;
        Ok(())
    }
    const fn clear_line(&mut self) {
        self.line_len = 0;
        self.boundary.prefix = 0;
        self.boundary.discard = false;
        self.boundary.label_len = 0;
        self.boundary.dashes = 0;
        self.boundary.separator = false;
        self.boundary.suffix = false;
    }
    fn advance_byte(&mut self, byte: u8) -> Result<Option<Fed<PemEvent>>, Error> {
        let at = self.position;
        self.position = self.position.checked_add(1).ok_or(Error::Limit)?;
        self.count_byte(byte)?;
        if matches!(byte, b'\r' | b'\n') {
            return self.end_line();
        }
        if self.state == 0 {
            if !self.boundary.discard {
                self.boundary(byte, at)?;
            }
            return Ok(None);
        }
        if matches!((self.state, self.line_len, byte), (1, 1, b'-')) {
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
        if self.line_len > MAX_PEM_LINE && !matches!(byte, b'\r' | b'\n') {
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
            start: self.boundary.label_start,
            end: self
                .boundary
                .label_start
                .checked_add(self.boundary.label_len)
                .ok_or(Error::Limit)?,
        })
    }
    fn end_line(&mut self) -> Result<Option<Fed<PemEvent>>, Error> {
        if self.state == 2 {
            return Err(Error::Pem);
        }
        let begin = (self.state == 0) & self.boundary.suffix;
        let label = self.label()?;
        if !begin {
            self.clear_line();
            return Ok(None);
        }
        self.labels[0] = label;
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
        if pem_blank(byte) {
            return Ok(None);
        }
        if self.padded {
            return Err(Error::Pem);
        }
        let digit = self.base64_digit(byte)?;
        let Some(shifted) = self.bits.checked_mul(64) else {
            return Err(Error::Pem);
        };
        let Some(bits) = shifted.checked_add(u32::from(digit)) else {
            return Err(Error::Pem);
        };
        self.bits = bits;
        self.have = self.have.checked_add(1).ok_or(Error::Pem)?;
        if self.have != 4 {
            return Ok(None);
        }
        let len = 3usize
            .checked_sub(usize::from(self.pads))
            .ok_or(Error::Pem)?;
        let [_, high, middle, low] = self.bits.to_be_bytes();
        let bytes = [high, middle, low];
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
impl Bytewise for PemBlocks {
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
impl Parse for PemBlocks {
    type Out = PemEvent;
    type Error = Error;
    fn next(&mut self) -> Option<Result<Fed<PemEvent>, Error>> {
        self.out.take()
    }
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
                        view.field(ViewName::Is("PEM label"), at, ViewValue::Text(bytes));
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

#[derive(Copy, Debug)]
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

// Written out, as Aeneas translates it without axioms.
#[allow(clippy::expl_impl_clone_on_copy)]
impl Clone for Frame {
    fn clone(&self) -> Self {
        *self
    }
}

impl Frame {
    fn child(&mut self, frame: Self) -> Result<(), Error> {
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
        use Kind::{
            AccessDescription, AlgorithmIdentifier, Attribute, AuthorityKeyIdentifier,
            BasicConstraints, Boolean, Certificate, CertificateExtensions, Crl, CrlExtensions,
            DistributionPoint, DistributionPointName, ExplicitVersion, Extension, Extensions,
            GeneralName, GeneralNames, Integer, Name, Octets, Oid, OtherValue, PublicKeyInfo,
            RelativeName, RevokedCertificate, TbsCertList, TbsCertificate, Time, Validity, Value,
            Version,
        };
        let seq = Tag::SEQUENCE;
        let context = |n| Tag::context(n).as_constructed();
        match self.kind {
            Certificate | Crl | RevokedCertificate | AlgorithmIdentifier | PublicKeyInfo => {
                self.select_signed_record_field(tag)
            }
            TbsCertificate => self.select_tbs_certificate(tag),
            TbsCertList => self.select_tbs_cert_list(tag),
            Attribute | AccessDescription => match self.next {
                0 => Self::select_field(tag, 0, Oid, Some(Tag::OID)),
                1 => Self::select_field(
                    tag,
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
            Validity if self.next < 2 => Self::select_field(tag, self.next, Time, None),
            Extension => match self.next {
                0 => Self::select_field(tag, 0, Oid, Some(Tag::OID)),
                1 if tag == Tag::BOOLEAN => Self::select_field(tag, 1, Boolean, Some(tag)),
                1 | 2 => Self::select_field(tag, 2, Octets, Some(Tag::OCTET_STRING)),
                _ => Err(Error::Shape),
            },
            BasicConstraints => match self.next {
                0 if tag == Tag::BOOLEAN => Self::select_field(tag, 0, Boolean, Some(tag)),
                0 | 1 if self.flags & 1 != 0 => {
                    Self::select_field(tag, 1, Integer, Some(Tag::INTEGER))
                }
                _ => Err(Error::Value),
            },
            AuthorityKeyIdentifier | DistributionPoint => self.select_ordered_context(tag),
            DistributionPointName if self.next == 0 => match tag {
                t if t == context(0) => Self::select_field(tag, 0, GeneralNames, Some(t)),
                t if t == context(1) => Self::select_field(tag, 0, RelativeName, Some(t)),
                _ => Err(Error::Shape),
            },
            GeneralName if self.tag == context(0) => match self.next {
                0 => Self::select_field(tag, 0, Oid, Some(Tag::OID)),
                1 => Self::select_field(tag, 1, OtherValue, Some(context(0))),
                _ => Err(Error::Shape),
            },
            GeneralName if self.tag == context(4) && self.next == 0 => {
                Self::select_field(tag, 0, Name, Some(seq))
            }
            CertificateExtensions | CrlExtensions if self.next == 0 => {
                Self::select_field(tag, 0, Extensions, Some(seq))
            }
            ExplicitVersion if self.next == 0 => {
                Self::select_field(tag, 0, Version, Some(Tag::INTEGER))
            }
            OtherValue if self.next == 0 => Self::select_field(tag, 0, Value, None),
            _ => self.select_item(tag),
        }
    }

    fn select_signed_record_field(&self, tag: Tag) -> Result<(Kind, usize), Error> {
        use Kind::{
            AlgorithmIdentifier, Bits, Certificate, Crl, Extensions, Integer, Oid, PublicKeyInfo,
            Raw, RevokedCertificate, TbsCertList, TbsCertificate, Time,
        };
        let seq = Tag::SEQUENCE;
        match self.kind {
            Certificate | Crl => match self.next {
                0 => Self::select_field(
                    tag,
                    0,
                    if self.kind == Certificate {
                        TbsCertificate
                    } else {
                        TbsCertList
                    },
                    Some(seq),
                ),
                1 => Self::select_field(tag, 1, AlgorithmIdentifier, Some(seq)),
                2 => Self::select_field(tag, 2, Bits, Some(Tag::BIT_STRING)),
                _ => Err(Error::Shape),
            },
            RevokedCertificate => match self.next {
                0 => Self::select_field(tag, 0, Integer, Some(Tag::INTEGER)),
                1 => Self::select_field(tag, 1, Time, None),
                2 => Self::select_field(tag, 2, Extensions, Some(seq)),
                _ => Err(Error::Shape),
            },
            AlgorithmIdentifier => match self.next {
                0 => Self::select_field(tag, 0, Oid, Some(Tag::OID)),
                1 if self.flags == 0 => Self::select_field(tag, 1, Raw, None),
                1 if self.flags == 2 => Self::select_field(tag, 1, Oid, Some(Tag::OID)),
                _ => Err(Error::Value),
            },
            PublicKeyInfo => match self.next {
                0 => Self::select_field(tag, 0, AlgorithmIdentifier, Some(seq)),
                1 => Self::select_field(tag, 1, Bits, Some(Tag::BIT_STRING)),
                _ => Err(Error::Shape),
            },
            _ => Err(Error::Shape),
        }
    }

    fn select_item(&self, tag: Tag) -> Result<(Kind, usize), Error> {
        use Kind::{
            AccessDescription, Attribute, AuthorityInfoAccess, CrlDistributionPoints,
            DistributionPoint, ExtendedKeyUsage, Extension, Extensions, GeneralName, GeneralNames,
            IssuerAltName, Name, Oid, Raw, Rdn, RelativeName, Revoked, RevokedCertificate,
            SubjectAltName, Value,
        };
        let seq = Tag::SEQUENCE;
        match self.kind {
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

    fn select_tbs_certificate(&self, tag: Tag) -> Result<(Kind, usize), Error> {
        use Kind::{
            AlgorithmIdentifier, Bits, CertificateExtensions, ExplicitVersion, Integer, Name,
            PublicKeyInfo, Validity,
        };
        let seq = Tag::SEQUENCE;
        let context = |n| Tag::context(n).as_constructed();
        match self.next {
            0 if tag == context(0) => Self::select_field(tag, 0, ExplicitVersion, Some(context(0))),
            0 | 1 => Self::select_field(tag, 1, Integer, Some(Tag::INTEGER)),
            2 => Self::select_field(tag, 2, AlgorithmIdentifier, Some(seq)),
            3 => Self::select_field(tag, 3, Name, Some(seq)),
            4 => Self::select_field(tag, 4, Validity, Some(seq)),
            5 => Self::select_field(tag, 5, Name, Some(seq)),
            6 => Self::select_field(tag, 6, PublicKeyInfo, Some(seq)),
            7 if tag == Tag::context(1) && self.flags & 3 != 0 => {
                Self::select_field(tag, 7, Bits, Some(tag))
            }
            7 | 8 if tag == Tag::context(2) && self.flags & 3 != 0 => {
                Self::select_field(tag, 8, Bits, Some(tag))
            }
            7..=9 if tag == context(3) && self.flags & 3 == 2 => {
                Self::select_field(tag, 9, CertificateExtensions, Some(tag))
            }
            _ => Err(Error::Version),
        }
    }

    fn select_tbs_cert_list(&self, tag: Tag) -> Result<(Kind, usize), Error> {
        use Kind::{AlgorithmIdentifier, CrlExtensions, Name, Revoked, Time, Version};
        let seq = Tag::SEQUENCE;
        let context = |n| Tag::context(n).as_constructed();
        match self.next {
            0 if tag == Tag::INTEGER => Self::select_field(tag, 0, Version, Some(tag)),
            0 | 1 => Self::select_field(tag, 1, AlgorithmIdentifier, Some(seq)),
            2 => Self::select_field(tag, 2, Name, Some(seq)),
            3 => Self::select_field(tag, 3, Time, None),
            4 if is_time(tag) => Self::select_field(tag, 4, Time, None),
            4 | 5 if tag == seq => Self::select_field(tag, 5, Revoked, Some(seq)),
            4..=6 if tag == context(0) && self.flags & 3 == 1 => {
                Self::select_field(tag, 6, CrlExtensions, Some(tag))
            }
            _ => Err(Error::Version),
        }
    }

    fn select_ordered_context(&self, tag: Tag) -> Result<(Kind, usize), Error> {
        use Kind::{
            AuthorityKeyIdentifier, DistributionPoint, DistributionPointName, GeneralNames,
            Integer, Octets, ReasonFlags,
        };
        if tag.class != Class::ContextSpecific {
            return Err(Error::Shape);
        }
        let (kind, slot, constructed) = match (self.kind, tag.number) {
            (AuthorityKeyIdentifier, 0) => (Octets, 0, false),
            (AuthorityKeyIdentifier, 1) => (GeneralNames, 1, true),
            (AuthorityKeyIdentifier, 2) => (Integer, 2, false),
            (DistributionPoint, 0) => (DistributionPointName, 0, true),
            (DistributionPoint, 1) => (ReasonFlags, 1, false),
            (DistributionPoint, 2) => (GeneralNames, 2, true),
            _ => return Err(Error::Shape),
        };
        if tag.constructed != constructed || slot < self.next {
            return Err(Error::Shape);
        }
        Ok((kind, slot))
    }

    fn select_field(
        tag: Tag,
        slot: usize,
        kind: Kind,
        required: Option<Tag>,
    ) -> Result<(Kind, usize), Error> {
        if required.is_some_and(|t| t != tag) || !accepts(kind, tag, required.is_some()) {
            return Err(Error::Shape);
        }
        Ok((kind, slot))
    }

    fn field(&mut self, tag: Tag) -> Result<(Kind, usize), Error> {
        let (kind, slot) = self.select(tag)?;
        self.next = slot.checked_add(1).ok_or(Error::Limit)?;
        self.count = self.count.checked_add(1).ok_or(Error::Limit)?;
        Ok((kind, slot))
    }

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

    const fn field_name(parent: Kind, slot: usize, kind: Kind) -> Label {
        use Field::{
            AccessMethod, Algorithm, CertificateAuthority, Critical, CrlIssuer, Identifier, Issuer,
            IssuerUniqueIdentifier, KeyIdentifier, Location, NextUpdate, NotAfter, NotBefore,
            Parameters, PathLength, PublicKey, Reasons, RevocationDate, SerialNumber, Signature,
            SignatureAlgorithm, Subject, SubjectUniqueIdentifier, ThisUpdate, ToBeSigned, Type,
        };
        use Kind::{
            AccessDescription, AlgorithmIdentifier, Attribute, AuthorityKeyIdentifier,
            BasicConstraints, Certificate, Crl, DistributionPoint, Extension, PublicKeyInfo,
            RevokedCertificate, TbsCertList, TbsCertificate, Validity,
        };
        let field = match (parent, slot) {
            (Certificate | Crl, 0) => ToBeSigned,
            (Certificate | Crl | TbsCertList, 1) | (TbsCertificate, 2) => SignatureAlgorithm,
            (Certificate | Crl, 2) => Signature,
            (TbsCertificate, 1) | (RevokedCertificate, 0) | (AuthorityKeyIdentifier, 2) => {
                SerialNumber
            }
            (TbsCertificate, 3) | (TbsCertList, 2) | (AuthorityKeyIdentifier, 1) => Issuer,
            (TbsCertificate, 5) => Subject,
            (TbsCertificate, 6) | (PublicKeyInfo, 1) => PublicKey,
            (TbsCertificate, 7) => IssuerUniqueIdentifier,
            (TbsCertificate, 8) => SubjectUniqueIdentifier,
            (TbsCertList, 3) => ThisUpdate,
            (TbsCertList, 4) => NextUpdate,
            (RevokedCertificate, 1) => RevocationDate,
            (AlgorithmIdentifier | PublicKeyInfo, 0) => Algorithm,
            (AlgorithmIdentifier, 1) => Parameters,
            (Attribute, 0) => Type,
            (Validity, 0) => NotBefore,
            (Validity, 1) => NotAfter,
            (Extension, 0) => Identifier,
            (Extension, 1) => Critical,
            (BasicConstraints, 0) => CertificateAuthority,
            (BasicConstraints, 1) => PathLength,
            (AuthorityKeyIdentifier, 0) => KeyIdentifier,
            (DistributionPoint, 1) => Reasons,
            (DistributionPoint, 2) => CrlIssuer,
            (AccessDescription, 0) => AccessMethod,
            (AccessDescription, 1) => Location,
            _ => return Self::kind_field_name(parent, slot, kind),
        };
        Label::Field(field)
    }

    /// The fields whose names are also kinds' names, given as those kinds,
    /// and every other node, given as its own kind.
    const fn kind_field_name(parent: Kind, slot: usize, kind: Kind) -> Label {
        use Kind::{
            Attribute, DistributionPoint, Extension, Extensions, Revoked, TbsCertList,
            TbsCertificate, Validity, Value, Version,
        };
        let named = match (parent, slot) {
            (TbsCertificate | TbsCertList, 0) => Version,
            (TbsCertificate, 4) => Validity,
            (TbsCertificate, 9) | (TbsCertList, 6) | (Kind::RevokedCertificate, 2) => Extensions,
            (TbsCertList, 5) => Revoked,
            (Attribute, 1) | (Extension, 2) => Value,
            (DistributionPoint, 0) => DistributionPoint,
            _ => kind,
        };
        Label::Kind(named)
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
        Self::select_field(tag, 0, kind, required)
    }

    const fn complete(&self) -> bool {
        use Kind::{
            AccessDescription, AlgorithmIdentifier, Attribute, AuthorityInfoAccess,
            AuthorityKeyIdentifier, Certificate, CertificateExtensions, Crl, CrlDistributionPoints,
            CrlExtensions, DistributionPoint, DistributionPointName, ExplicitVersion,
            ExtendedKeyUsage, Extension, Extensions, GeneralName, GeneralNames, IssuerAltName,
            OtherValue, PublicKeyInfo, Rdn, RelativeName, Revoked, RevokedCertificate,
            SubjectAltName, TbsCertList, TbsCertificate, Validity,
        };
        match self.kind {
            Certificate | Crl | Extension => self.next == 3,
            TbsCertificate => self.next >= 7,
            TbsCertList => self.next >= 4,
            RevokedCertificate => self.next >= 2,
            AlgorithmIdentifier => self.next >= 1 && (self.flags != 2 || self.next == 2),
            PublicKeyInfo | Attribute | Validity | AccessDescription => self.next == 2,
            ExplicitVersion
            | CertificateExtensions
            | CrlExtensions
            | DistributionPointName
            | OtherValue => self.next == 1,
            GeneralName => match self.tag.number {
                0 => self.next == 2,
                4 => self.next == 1,
                _ => true,
            },
            Rdn
            | RelativeName
            | Extensions
            | ExtendedKeyUsage
            | SubjectAltName
            | IssuerAltName
            | GeneralNames
            | CrlDistributionPoints
            | AuthorityInfoAccess
            | Revoked => self.count != 0,
            DistributionPoint => present(self.fields[0]) | present(self.fields[2]),
            AuthorityKeyIdentifier => present(self.fields[1]) == present(self.fields[2]),
            _ => true,
        }
    }

    const fn finish(&mut self) -> Result<(), Error> {
        use Kind::{
            AuthorityInfoAccess, CrlDistributionPoints, CrlNumber, CrlReason, ExtendedKeyUsage,
            Extensions, GeneralName, GeneralNames, IssuerAltName, KeyUsage, Name, Raw, Rdn,
            ReasonFlags, RelativeName, Revoked, SubjectAltName, SubjectKeyIdentifier, Time, Value,
        };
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
            self.fields[0] = self.body;
        }
        Ok(())
    }
}

/// Whether a field span was recorded: an absent optional field keeps the empty span.
const fn present(span: Span) -> bool {
    (span.start != Span::EMPTY.start) | (span.end != Span::EMPTY.end)
}

const fn is_time(tag: Tag) -> bool {
    matches!(tag, Tag::UTC_TIME | Tag::GENERALIZED_TIME)
}

/// Whether an `IA5String` is still IA5 (characters below 128) after this byte.
const fn ia5_byte(ascii: bool, byte: u8) -> bool {
    ascii & (byte < 128)
}
/// An ASCII letter (RFC 5234 ALPHA).
const fn is_letter(byte: u8) -> bool {
    ((byte >= b'a') & (byte <= b'z')) | ((byte >= b'A') & (byte <= b'Z'))
}
/// An ASCII digit (RFC 5234 DIGIT).
const fn is_digit(byte: u8) -> bool {
    (byte >= b'0') & (byte <= b'9')
}
/// An object identifier's contents read so far as one base-256 number, after
/// one more byte; `None` once it no longer fits in a `u128`.
fn oid_number(number: Option<u128>, byte: u8) -> Option<u128> {
    let Some(number) = number else {
        return None;
    };
    let Some(shifted) = number.checked_mul(256) else {
        return None;
    };
    shifted.checked_add(u128::from(byte))
}
/// The number of zero bits below the lowest one bit of `byte`; 8 for 0.
const fn trailing_zero_bits(byte: u8) -> u32 {
    let mut count = 0u32;
    while count < 8 {
        if (byte >> count) & 1 != 0 {
            return count;
        }
        count += 1;
    }
    8
}
/// Where a URI name is after this byte: 0 at the start, 1 in the scheme, 2
/// at the colon, 3 past it, 4 when the scheme is malformed.
const fn uri_state(uri: u8, byte: u8) -> u8 {
    match uri {
        0 => uri_first_state(byte),
        1 => uri_scheme_state(byte),
        2 | 3 => 3,
        _ => 4,
    }
}
/// A scheme starts with a letter (RFC 3986 3.1).
const fn uri_first_state(byte: u8) -> u8 {
    if is_letter(byte) { 1 } else { 4 }
}
/// A scheme is letters, digits, '+', '-' and '.' up to the colon.
const fn uri_scheme_state(byte: u8) -> u8 {
    if byte == b':' {
        return 2;
    }
    let scheme =
        is_letter(byte) | is_digit(byte) | (byte == b'+') | (byte == b'-') | (byte == b'.');
    if scheme { 1 } else { 4 }
}
/// Whether a boundary refuses this label byte after `label_len` label bytes,
/// the last a space or hyphen-minus when `separator` holds: a space neither
/// starts a label nor follows another separator, and a label holds only
/// printable ASCII (RFC 7468 3).
const fn label_byte_refused(label_len: usize, separator: bool, byte: u8) -> bool {
    let space = byte == b' ';
    ((label_len == 0) & space) | (separator & space) | (byte <= 31) | (byte >= 127)
}
/// The byte at `at`, if there is one. An index check, since `Option::copied` has no
/// definition in the translation.
const fn byte_at(bytes: &[u8], at: usize) -> Option<u8> {
    if at < bytes.len() {
        return Some(bytes[at]);
    }
    None
}
/// Whitespace that RFC 7468 parsers skip within a line (`W` but the line ends).
const fn pem_blank(byte: u8) -> bool {
    (byte == b' ') | (byte == b'\t') | (byte == 11) | (byte == 12)
}
/// The largest top-level item of this kind.
const fn max_length(kind: Kind) -> usize {
    match kind {
        Kind::Certificate | Kind::TbsCertificate => MAX_CERT,
        _ => MAX_CRL,
    }
}
fn accepts(kind: Kind, tag: Tag, implicit: bool) -> bool {
    use Kind::{
        Bits, Boolean, CrlNumber, CrlReason, GeneralName, Integer, KeyUsage, Octets, Oid, Raw, Rdn,
        ReasonFlags, SubjectKeyIdentifier, Time, Value, Version,
    };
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
    const fn name(self) -> &'static str {
        use Kind::{
            AccessDescription, AlgorithmIdentifier, Attribute, AuthorityInfoAccess,
            AuthorityKeyIdentifier, BasicConstraints, Bits, Boolean, Certificate,
            CertificateExtensions, Crl, CrlDistributionPoints, CrlExtensions, CrlNumber, CrlReason,
            DistributionPoint, DistributionPointName, ExplicitVersion, ExtendedKeyUsage, Extension,
            Extensions, GeneralName, GeneralNames, Integer, IssuerAltName, KeyUsage, Name, Octets,
            Oid, OtherValue, PublicKeyInfo, Raw, Rdn, ReasonFlags, RelativeName, Revoked,
            RevokedCertificate, SubjectAltName, SubjectKeyIdentifier, TbsCertList, TbsCertificate,
            Time, Validity, Value, Version,
        };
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Tree, same_in_any_room};
    use fictionet_codec::view;
    use std::vec::Vec;
    fn tlv(tag: u8, contents: &[u8]) -> Vec<u8> {
        let mut bytes = vec![tag];
        if let Ok(length @ 0..=127) = u8::try_from(contents.len()) {
            bytes.push(length);
        } else {
            let length = contents.len().to_be_bytes();
            let digits: Vec<_> = length.into_iter().skip_while(|b| *b == 0).collect();
            let digit_count =
                u8::try_from(digits.len()).expect("the byte width of usize fits in u8");
            bytes.push(128 | digit_count);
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
                let progress = parser.feed(&mut piece);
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
            let chunks = bytes.split_at(cut);
            assert_eq!(read(kind, bytes, &<[&[u8]; 2]>::from(chunks))?, whole);
        }
        let chunks: Vec<_> = bytes.chunks(1).collect();
        assert_eq!(read(kind, bytes, &chunks)?, whole);
        Ok(())
    }
    fn refused(kind: Kind, bytes: &[u8]) {
        let whole = read(kind, bytes, &[bytes]);
        assert!(whole.is_err(), "{kind:?} accepted a malformed value");
        for cut in 0..=bytes.len() {
            let chunks = bytes.split_at(cut);
            assert_eq!(read(kind, bytes, &<[&[u8]; 2]>::from(chunks)), whole);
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
            let encoded = same_in_any_room(|| emitter.clone());
            let (_, independent) =
                x509_parser::parse_x509_certificate(&encoded).map_err(|_| Error::Value)?;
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
                let progress = parser.feed(&mut piece);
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
                let chunks = bad.split_at(cut);
                assert!(pem(bad, &<[&[u8]; 2]>::from(chunks)).is_err());
            }
        }
        for label in [b" leading".as_slice(), b"trailing ", b"A--B", b"A  B"] {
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
            &[b'A'; 65],
            &[b'A'; 300],
            b"",
        ] {
            for length in [0_u8, 1, 2, 3, 47, 48, 49, 128] {
                let data: Vec<_> = (0..length).collect();
                let emitter = PemBlock { label, data: &data }.emitter()?;
                let wire = same_in_any_room(|| emitter.clone());
                let whole = pem(&wire, &[&wire])?;
                for cut in 0..=wire.len() {
                    let chunks = wire.split_at(cut);
                    assert_eq!(pem(&wire, &<[&[u8]; 2]>::from(chunks))?, whole);
                }
                let chunks: Vec<_> = wire.chunks(1).collect();
                assert_eq!(pem(&wire, &chunks)?, whole);
                let mut decoded = Vec::new();
                for event in whole {
                    match event.found() {
                        PemEvent::Data { bytes, len } => {
                            decoded.extend_from_slice(bytes.get(..len).ok_or(Error::Pem)?);
                        }
                        PemEvent::Begin { label: span } | PemEvent::End { label: span } => {
                            assert_eq!(span.of(&wire), Some(label));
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
        // RFC 7468 3: base64finl ends with eol even when it holds no characters.
        let emitter = PemBlock {
            label: b"CERTIFICATE",
            data: &[],
        }
        .emitter()?;
        assert_eq!(
            same_in_any_room(|| emitter.clone()),
            b"-----BEGIN CERTIFICATE-----\n\n-----END CERTIFICATE-----\n"
        );
        let plain = b"text\r\n-----BEGIN CERTIFICATE-----\rYQ==\r\n-----END CERTIFICATE-----";
        let whole = pem(plain, &[plain])?;
        for cut in 0..=plain.len() {
            let chunks = plain.split_at(cut);
            assert_eq!(pem(plain, &<[&[u8]; 2]>::from(chunks))?, whole);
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
                seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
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
                    let chunks = bytes.split_at(cut);
                    assert_eq!(read(kind, &bytes, &<[&[u8]; 2]>::from(chunks)), whole);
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
        let limit = u8::try_from(MAX_EXTENSIONS).map_err(|_| Error::Limit)?;
        for i in 0..limit {
            contents.extend(extension(&[42, 3, i], false, &tlv(5, &[])));
        }
        let wire = sequence(&[&contents]);
        read(Kind::Extensions, &wire, &[&wire])?;
        contents.extend(extension(&[42, 3, limit], false, &tlv(5, &[])));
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
            (Kind::GeneralName, tlv(134, b"z9+b-c.d:x")),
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
                let progress = parser.feed(&mut piece);
                let left = piece.len();
                assert_eq!(progress, left < before);
                assert!(!parser.feed(&mut piece));
                assert_eq!(piece.len(), left);
                let event = parser.next().ok_or(Error::Shape)??;
                if event.is_last() {
                    break;
                }
            }
            let left = piece.len();
            assert!(!parser.feed(&mut piece));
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
    fn x509_curve_and_ecdsa_algorithms_forbid_parameters() -> Result<(), Error> {
        let oids: [&[u8]; 5] = [
            // id-X25519 (1.3.101.110), RFC 8410 section 3.
            &[0x2b, 0x65, 0x6e],
            // id-X448 (1.3.101.111), RFC 8410 section 3.
            &[0x2b, 0x65, 0x6f],
            // id-Ed448 (1.3.101.113), RFC 8410 section 3.
            &[0x2b, 0x65, 0x71],
            // ecdsa-with-SHA224 (1.2.840.10045.4.3.1), RFC 5758 section 3.2.
            &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x01],
            // ecdsa-with-SHA512 (1.2.840.10045.4.3.4), RFC 5758 section 3.2.
            &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x04],
        ];
        let null = tlv(5, &[]);
        for algorithm in oids {
            let without = alg(algorithm, &[]);
            cuts(Kind::AlgorithmIdentifier, &without)?;
            assert_eq!(
                view::read(
                    &mut AlgorithmIdentifier::parser(),
                    &without,
                    0,
                    &mut Tree::default(),
                )?,
                without.len()
            );

            let oid_tlv = id(algorithm);
            let emitted = AlgorithmIdentifier {
                oid: Span {
                    start: 0,
                    end: oid_tlv.len(),
                },
                parameters: Span::EMPTY,
            }
            .emitter(&oid_tlv)?;
            assert_eq!(same_in_any_room(|| emitted.clone()), without);

            let with_null = alg(algorithm, &null);
            refused(Kind::AlgorithmIdentifier, &with_null);
            assert!(matches!(
                view::read(
                    &mut AlgorithmIdentifier::parser(),
                    &with_null,
                    0,
                    &mut Tree::default(),
                ),
                Err(Error::Value)
            ));

            let source = [oid_tlv.as_slice(), null.as_slice()].concat();
            assert!(matches!(
                AlgorithmIdentifier {
                    oid: Span {
                        start: 0,
                        end: oid_tlv.len(),
                    },
                    parameters: Span {
                        start: oid_tlv.len(),
                        end: source.len(),
                    },
                }
                .emitter(&source),
                Err(Error::Value)
            ));
        }
        Ok(())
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
    fn emit_tbs_cert_list(
        sig_alg: &[u8],
        authority: &[u8],
        updated: &[u8],
        revoked: &[u8],
    ) -> Result<Vec<u8>, Error> {
        let mut source = Vec::new();
        let mut push = |part: &[u8]| {
            let start = source.len();
            source.extend_from_slice(part);
            Span {
                start,
                end: source.len(),
            }
        };
        let fields = TbsCertList {
            version: Span::EMPTY,
            signature: push(sig_alg),
            issuer: push(authority),
            this_update: push(updated),
            next_update: Span::EMPTY,
            revoked: push(revoked),
            extensions: Span::EMPTY,
        };
        let emitted = fields.emitter(&source)?;
        Ok(same_in_any_room(|| emitted.clone()))
    }
    #[test]
    fn x509_crl_accepts_absent_and_nonempty_revoked_certificates() -> Result<(), Error> {
        let sig_alg = alg(oid::ED25519, &[]);
        let authority = name(b"ca");
        let updated = time();
        let sig = tlv(3, &[0, 7]);
        let one_revoked = sequence(&[&sequence(&[&tlv(2, &[1]), &updated])]);

        let tbs_absent = sequence(&[&sig_alg, &authority, &updated]);
        let tbs_one = sequence(&[&sig_alg, &authority, &updated, &one_revoked]);
        for (tbs_wire, revoked) in [(&tbs_absent, &[][..]), (&tbs_one, one_revoked.as_slice())] {
            let crl_wire = sequence(&[tbs_wire.as_slice(), &sig_alg, &sig]);
            cuts(Kind::TbsCertList, tbs_wire)?;
            cuts(Kind::Crl, &crl_wire)?;
            assert_eq!(
                view::read(
                    &mut TbsCertList::parser(),
                    tbs_wire,
                    0,
                    &mut Tree::default(),
                )?,
                tbs_wire.len()
            );
            assert_eq!(
                view::read(&mut Crl::parser(), &crl_wire, 0, &mut Tree::default())?,
                crl_wire.len()
            );
            assert_eq!(
                emit_tbs_cert_list(&sig_alg, &authority, &updated, revoked)?,
                *tbs_wire
            );
        }
        Ok(())
    }
    #[test]
    fn x509_crl_forbids_empty_revoked_certificates() {
        let sig_alg = alg(oid::ED25519, &[]);
        let authority = name(b"ca");
        let updated = time();
        let sig = tlv(3, &[0, 7]);
        let empty_revoked = sequence(&[]);
        let tbs_empty = sequence(&[&sig_alg, &authority, &updated, &empty_revoked]);
        let crl_empty = sequence(&[&tbs_empty, &sig_alg, &sig]);

        refused(Kind::TbsCertList, &tbs_empty);
        refused(Kind::Crl, &crl_empty);
        assert!(matches!(
            view::read(
                &mut TbsCertList::parser(),
                &tbs_empty,
                0,
                &mut Tree::default(),
            ),
            Err(Error::Shape)
        ));
        assert!(matches!(
            view::read(&mut Crl::parser(), &crl_empty, 0, &mut Tree::default()),
            Err(Error::Shape)
        ));
        assert!(matches!(
            emit_tbs_cert_list(&sig_alg, &authority, &updated, &empty_revoked),
            Err(Error::Shape)
        ));

        let v2_empty = sequence(&[
            &tlv(2, &[1]),
            &sig_alg,
            &authority,
            &updated,
            &empty_revoked,
            &tlv(
                0xa0,
                &sequence(&[&extension(oid::CRL_NUMBER, false, &tlv(2, &[1]))]),
            ),
        ]);
        refused(Kind::TbsCertList, &v2_empty);
        refused(Kind::Crl, &sequence(&[&v2_empty, &sig_alg, &sig]));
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
    fn x509_general_names_have_the_required_forms_and_contents() -> Result<(), Error> {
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
        // RFC 5280 4.2.1.13: reasons is [1] IMPLICIT ReasonFlags, a primitive BIT STRING.
        let full_name = tlv(0xa0, &tlv(0xa0, &tlv(0x86, b"http://example.com/ca.crl")));
        let reasons = [6, 64];
        cuts(
            Kind::DistributionPoint,
            &sequence(&[&full_name, &tlv(0x81, &reasons)]),
        )?;
        refused(
            Kind::DistributionPoint,
            &sequence(&[&full_name, &tlv(0xa1, &tlv(3, &reasons))]),
        );
        Ok(())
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
