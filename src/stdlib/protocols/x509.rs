//! X.509 certificates and CRLs: reading them into their parts and writing
//! them back, with PEM, and with no I/O.
//!
//! Certificate and CRL values implement `Wire`, while `PemBlocks` decodes a PEM
//! stream. This module supplies no signing, signature verification, trust-path
//! validation, TLS session, or certificate server layer.
//! [`ca`](fictionet::stdlib::services::ca) issues certificates using these types.
//!
//! A certificate binds a public key to a name. An issuer signs a
//! TBSCertificate (the part "to be signed") that holds a serial number,
//! the issuer's and subject's names, a validity period, the subject's
//! public key and a list of extensions. A certificate revocation list
//! (CRL) is a signed list of the serial numbers an issuer has revoked.
//! Both are DER, and both usually travel as PEM text or inside TLS, LDAP
//! and S/MIME. This module follows RFC 5280, writes names as RFC 4514
//! text, and reads and writes PEM as RFC 7468 describes.
//!
//! Nothing here reads a socket, and nothing here checks a signature. A
//! world that plays a server builds a [`TbsCertificate`], signs its bytes
//! with its own code, and joins them with [`Certificate::assemble`]. A
//! world that reads certificates the agent sends parses them with
//! [`Certificate::parse`] or [`Certificate::from_pem`], and reads the
//! common extensions with [`TbsCertificate::get`]. Whether a certificate
//! is trusted, and what its signature proves, is up to world code. The
//! bytes the signature covers are kept as they came, in
//! [`Certificate::tbs_der`].
//!
//! Every reader holds input to DER through [`asn1`], and
//! checks lengths, counts and versions, because the agent can send any
//! bytes it likes. Every list has a named limit, such as
//! [`MAX_EXTENSIONS`]. Every writer reads its own output back before it
//! returns it, so it never returns bytes a reader here refuses.
//! EC public keys require one curve OID as their algorithm parameters.
//! Ed25519 and ECDSA with SHA256 or SHA384 require absent parameters.
//! Unknown algorithms keep an optional opaque DER parameter element;
//! unknown curve OIDs are accepted. These rules apply on read and write.
//!
//! Readers relax a few rules that real certificates break. A field
//! written out at its default value (a critical flag or a cA flag of
//! FALSE, a certificate version of v1) is read, and left out when written
//! again. A key usage or reason bit string may end in zero bits. A time
//! may be a GeneralizedTime before 2050 or have a fraction of a second. A
//! CRL may hold an empty list of revoked certificates. Serial numbers may
//! be negative or longer than 20 bytes.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::asn1::{BitString, Oid, StringKind};
//! use fictionet::stdlib::protocols::x509::{
//!     AlgorithmIdentifier, BasicConstraints, Certificate, ExtensionValue, GeneralName, Name, PublicKeyInfo,
//!     PemBlock, PEM_CERTIFICATE, SubjectAltName, TbsCertificate, Time, Validity, Value, Version, oid,
//! };
//!
//! let id = |b: &[u8]| Oid::from_contents(b).unwrap();
//! let ecdsa_sha256 = AlgorithmIdentifier { oid: id(oid::ECDSA_WITH_SHA256), parameters: None };
//! let mut name = Name::default();
//! name.push(id(oid::COUNTRY), Value::Text { kind: StringKind::Printable, text: "US".into() });
//! name.push(id(oid::COMMON_NAME), Value::Text { kind: StringKind::Utf8, text: "www.example.com".into() });
//! // An uncompressed P-256 point, with the named curve as the parameter.
//! let p256 = vec![0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];
//! let mut point = vec![0x04];
//! point.extend_from_slice(&[0x11; 64]);
//! let tbs = TbsCertificate {
//!     version: Version::V3,
//!     serial: vec![0x12, 0x34],
//!     signature: ecdsa_sha256.clone(),
//!     issuer: name.clone(),
//!     // 2025-01-01 and 2035-01-01, midnight UTC.
//!     validity: Validity {
//!         not_before: Time::from_unix(1_735_689_600).unwrap(),
//!         not_after: Time::from_unix(2_051_222_400).unwrap(),
//!     },
//!     subject: name,
//!     public_key: PublicKeyInfo {
//!         algorithm: AlgorithmIdentifier { oid: id(oid::EC_PUBLIC_KEY), parameters: Some(p256) },
//!         key: BitString::new(point, 0).unwrap(),
//!     },
//!     issuer_unique_id: None,
//!     subject_unique_id: None,
//!     extensions: vec![
//!         BasicConstraints { ca: false, path_len: None }.to_extension(true).unwrap(),
//!         SubjectAltName(vec![GeneralName::Dns("www.example.com".into())]).to_extension(false).unwrap(),
//!     ],
//! };
//! let tbs_der = tbs.to_bytes().unwrap();
//! // The world signs `tbs_der` with its own key. These bytes stand in for
//! // the signature.
//! let signature = BitString::new(vec![0x30, 0x00], 0).unwrap();
//! let cert = Certificate::assemble(&tbs_der, ecdsa_sha256, signature).unwrap();
//! let pem = PemBlock::new(PEM_CERTIFICATE, &cert).unwrap().to_bytes().unwrap();
//! let pem = String::from_utf8(pem).unwrap();
//! assert!(pem.starts_with("-----BEGIN CERTIFICATE-----\n"));
//!
//! // What a client reads back.
//! let back = Certificate::from_pem(pem.as_bytes()).unwrap();
//! assert_eq!(back.tbs_der, tbs_der);
//! assert_eq!(back.tbs.subject.to_string(), "CN=www.example.com,C=US");
//! assert_eq!(back.tbs.validity.not_after.text(), "350101000000Z");
//! let san = back.tbs.get::<SubjectAltName>().unwrap().unwrap();
//! assert_eq!(san.0, [GeneralName::Dns("www.example.com".into())]);
//! ```

use fictionet::stdlib::codec::ascii;
use fictionet::stdlib::codec::base64::{self, Padding, encode as base64_encode};
use fictionet::stdlib::codec::civil::days_in_month;
use fictionet::stdlib::codec::{Decode, Step as DecodeStep, Wire};
use fictionet::stdlib::protocols::asn1::{
    self, BitString, Class, Element, Oid, Reader, Rules, StringKind, Tag, Writer,
};
use std::fmt;
use std::fmt::Write as _;

/// The longest certificate, in DER bytes, a reader accepts.
pub const MAX_CERT: usize = 64 * 1024;
/// The longest CRL, in DER bytes, a reader accepts.
pub const MAX_CRL: usize = asn1::MAX_INPUT;
/// The most relative distinguished names (the parts between commas) one
/// name may have.
pub const MAX_RDNS: usize = 64;
/// The most attributes one relative distinguished name may have.
pub const MAX_RDN_ATTRIBUTES: usize = 16;
/// The most extensions one certificate, CRL or CRL entry may have.
pub const MAX_EXTENSIONS: usize = 64;
/// The most general names one list of them may have, as in a subject
/// alternative name extension.
pub const MAX_GENERAL_NAMES: usize = 1024;
/// The most key purposes an extended key usage extension may list.
pub const MAX_KEY_PURPOSES: usize = 64;
/// The most distribution points a CRL distribution points extension may
/// list.
pub const MAX_DISTRIBUTION_POINTS: usize = 32;
/// The most access descriptions an authority information access extension
/// may list.
pub const MAX_ACCESS_DESCRIPTIONS: usize = 32;
/// The most revoked certificates one CRL may list.
pub const MAX_REVOKED: usize = 65_536;
/// Values kept as raw DER ([`Value::Raw`], algorithm parameters, other
/// names) are checked as if nested this deep, so a writer can place them
/// anywhere a certificate or extension holds them. Their bytes and the
/// enclosing SEQUENCE headers must fit within [`asn1::MAX_INPUT`].
pub const RAW_CHECK_DEPTH: usize = 8;
/// The most bytes one PEM block may decode to.
pub const MAX_PEM_DATA: usize = asn1::MAX_INPUT;
/// The longest line, in bytes, PEM text may have.
pub const MAX_PEM_LINE: usize = 64 * 1024;
/// The longest PEM label, such as `CERTIFICATE`.
pub const MAX_PEM_LABEL: usize = 64;
/// The most blocks [`pem_decode`] returns from one text.
pub const MAX_PEM_BLOCKS: usize = 256;
/// The PEM label of a certificate.
pub const PEM_CERTIFICATE: &str = "CERTIFICATE";
/// The PEM label of a CRL.
pub const PEM_CRL: &str = "X509 CRL";

/// Object identifiers this module and its callers use, as contents bytes.
/// Compare one with [`Oid::as_bytes`], and build an [`Oid`] from one with
/// [`Oid::from_contents`].
pub mod oid {
    /// 2.5.4.3, commonName (CN).
    pub const COMMON_NAME: &[u8] = &[0x55, 0x04, 0x03];
    /// 2.5.4.4, surname.
    pub const SURNAME: &[u8] = &[0x55, 0x04, 0x04];
    /// 2.5.4.5, serialNumber.
    pub const SERIAL_NUMBER: &[u8] = &[0x55, 0x04, 0x05];
    /// 2.5.4.6, countryName (C).
    pub const COUNTRY: &[u8] = &[0x55, 0x04, 0x06];
    /// 2.5.4.7, localityName (L).
    pub const LOCALITY: &[u8] = &[0x55, 0x04, 0x07];
    /// 2.5.4.8, stateOrProvinceName (ST).
    pub const STATE: &[u8] = &[0x55, 0x04, 0x08];
    /// 2.5.4.9, streetAddress (STREET).
    pub const STREET: &[u8] = &[0x55, 0x04, 0x09];
    /// 2.5.4.10, organizationName (O).
    pub const ORGANIZATION: &[u8] = &[0x55, 0x04, 0x0a];
    /// 2.5.4.11, organizationalUnitName (OU).
    pub const ORGANIZATIONAL_UNIT: &[u8] = &[0x55, 0x04, 0x0b];
    /// 0.9.2342.19200300.100.1.25, domainComponent (DC).
    pub const DOMAIN_COMPONENT: &[u8] =
        &[0x09, 0x92, 0x26, 0x89, 0x93, 0xf2, 0x2c, 0x64, 0x01, 0x19];
    /// 0.9.2342.19200300.100.1.1, userId (UID).
    pub const USER_ID: &[u8] = &[0x09, 0x92, 0x26, 0x89, 0x93, 0xf2, 0x2c, 0x64, 0x01, 0x01];
    /// 1.2.840.113549.1.9.1, emailAddress.
    pub const EMAIL_ADDRESS: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x01];

    /// 2.5.29.14, the subject key identifier extension.
    pub const SUBJECT_KEY_IDENTIFIER: &[u8] = &[0x55, 0x1d, 0x0e];
    /// 2.5.29.15, the key usage extension.
    pub const KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x0f];
    /// 2.5.29.17, the subject alternative name extension.
    pub const SUBJECT_ALT_NAME: &[u8] = &[0x55, 0x1d, 0x11];
    /// 2.5.29.18, the issuer alternative name extension.
    pub const ISSUER_ALT_NAME: &[u8] = &[0x55, 0x1d, 0x12];
    /// 2.5.29.19, the basic constraints extension.
    pub const BASIC_CONSTRAINTS: &[u8] = &[0x55, 0x1d, 0x13];
    /// 2.5.29.20, the CRL number extension.
    pub const CRL_NUMBER: &[u8] = &[0x55, 0x1d, 0x14];
    /// 2.5.29.21, the CRL entry's reason code extension.
    pub const REASON_CODE: &[u8] = &[0x55, 0x1d, 0x15];
    /// 2.5.29.31, the CRL distribution points extension.
    pub const CRL_DISTRIBUTION_POINTS: &[u8] = &[0x55, 0x1d, 0x1f];
    /// 2.5.29.32, the certificate policies extension.
    pub const CERTIFICATE_POLICIES: &[u8] = &[0x55, 0x1d, 0x20];
    /// 2.5.29.35, the authority key identifier extension.
    pub const AUTHORITY_KEY_IDENTIFIER: &[u8] = &[0x55, 0x1d, 0x23];
    /// 2.5.29.37, the extended key usage extension.
    pub const EXTENDED_KEY_USAGE: &[u8] = &[0x55, 0x1d, 0x25];
    /// 1.3.6.1.5.5.7.1.1, the authority information access extension.
    pub const AUTHORITY_INFO_ACCESS: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x01, 0x01];

    /// 1.3.6.1.5.5.7.3.1, the key purpose of a TLS server.
    pub const SERVER_AUTH: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01];
    /// 1.3.6.1.5.5.7.3.2, the key purpose of a TLS client.
    pub const CLIENT_AUTH: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x02];
    /// 1.3.6.1.5.5.7.3.3, the key purpose of code signing.
    pub const CODE_SIGNING: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x03];
    /// 1.3.6.1.5.5.7.3.4, the key purpose of signed or encrypted email.
    pub const EMAIL_PROTECTION: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x04];
    /// 1.3.6.1.5.5.7.3.8, the key purpose of time stamping.
    pub const TIME_STAMPING: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x08];
    /// 1.3.6.1.5.5.7.3.9, the key purpose of signing OCSP responses.
    pub const OCSP_SIGNING: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x09];

    /// 1.3.6.1.5.5.7.48.1, the access method of an OCSP responder.
    pub const OCSP: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x30, 0x01];
    /// 1.3.6.1.5.5.7.48.2, the access method of the issuer's certificate.
    pub const CA_ISSUERS: &[u8] = &[0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x30, 0x02];

    /// 1.2.840.113549.1.1.1, an RSA public key.
    pub const RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];
    /// 1.2.840.113549.1.1.11, an RSA signature over SHA-256.
    pub const SHA256_WITH_RSA: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b];
    /// 1.2.840.10045.2.1, an elliptic curve public key.
    pub const EC_PUBLIC_KEY: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];
    /// 1.2.840.10045.3.1.7, the P-256 curve.
    pub const PRIME256V1: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];
    /// 1.3.132.0.34, the P-384 curve.
    pub const SECP384R1: &[u8] = &[0x2b, 0x81, 0x04, 0x00, 0x22];
    /// 1.2.840.10045.4.3.2, an ECDSA signature over SHA-256.
    pub const ECDSA_WITH_SHA256: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02];
    /// 1.2.840.10045.4.3.3, an ECDSA signature over SHA-384.
    pub const ECDSA_WITH_SHA384: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03];
    /// 1.3.101.112, an Ed25519 key or signature.
    pub const ED25519: &[u8] = &[0x2b, 0x65, 0x70];
}

/// Why bytes are not the certificate, CRL, extension or PEM a reader
/// asked for, or why a writer could not write a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Encoding would change the value when parsed.
    Unwritable,
    /// The DER is malformed, or does not have the shape RFC 5280 gives it.
    Asn1(asn1::Error),
    /// The input is longer than its limit: [`MAX_CERT`], [`MAX_CRL`],
    /// [`MAX_PEM_DATA`] or [`MAX_PEM_LINE`].
    TooLong,
    /// A list is longer than its limit, such as [`MAX_EXTENSIONS`].
    TooMany,
    /// An unknown version number, or a field the version does not allow:
    /// unique identifiers in a v1 certificate, extensions in a certificate
    /// before v3, or extensions in a v1 CRL.
    Version,
    /// The signature algorithm outside the TBS part differs from the one
    /// inside it.
    SignatureMismatch,
    /// Two extensions in one list have the same identifier.
    DuplicateExtension,
    /// A list RFC 5280 says holds at least one item holds none.
    Empty,
    /// A value outside what the field allows: an unknown general name
    /// tag, a named bit past the 16 this module keeps, a time outside the
    /// years 1950 to 9999, a value RFC 5280 or the algorithm's own RFC
    /// forbids (such as a key usage with no bit set), a raw value a reader
    /// would read as another variant, or a signed object whose `tbs` no
    /// longer matches its `tbs_der`.
    Value,
    /// PEM text is malformed: a bad base64 line, a block with no end, or
    /// an end line whose label does not match.
    Pem,
    /// The PEM text holds no block with the label asked for.
    NoBlock,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Unwritable => f.write_str("value cannot be written without changing it"),
            Error::Asn1(_) => f.write_str("malformed DER"),
            Error::TooLong => f.write_str("input longer than its limit"),
            Error::TooMany => f.write_str("list longer than its limit"),
            Error::Version => f.write_str("unknown version, or a field the version does not allow"),
            Error::SignatureMismatch => f.write_str("outer and inner signature algorithms differ"),
            Error::DuplicateExtension => f.write_str("extension appears twice"),
            Error::Empty => f.write_str("list that needs an item is empty"),
            Error::Value => f.write_str("value outside what the field allows"),
            Error::Pem => f.write_str("malformed PEM"),
            Error::NoBlock => f.write_str("no PEM block with that label"),
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Error::Asn1(e) => Some(e),
            _ => None,
        }
    }
}

impl From<asn1::Error> for Error {
    fn from(e: asn1::Error) -> Error {
        Error::Asn1(e)
    }
}

/// Adds `item` to `list`, unless the list already holds `max` items.
fn push_limited<T>(list: &mut Vec<T>, item: T, max: usize) -> Result<(), Error> {
    if list.len() >= max {
        return Err(Error::TooMany);
    }
    list.push(item);
    Ok(())
}

/// The one element `der` holds, read under DER.
fn single(der: &[u8]) -> Result<Element<'_>, Error> {
    let mut r = Reader::new(der, Rules::Der);
    let e = r.read()?;
    r.finish()?;
    Ok(e)
}

/// A reader over the children of the one SEQUENCE `der` holds.
fn top_sequence(der: &[u8]) -> Result<Reader<'_>, Error> {
    let mut r = Reader::new(der, Rules::Der);
    let s = r.read_sequence()?;
    r.finish()?;
    Ok(s)
}

/// Runs `f` on a fresh writer and returns what it wrote.
fn build(f: impl FnOnce(&mut Writer)) -> Result<Vec<u8>, Error> {
    let mut w = Writer::new();
    f(&mut w);
    Ok(w.finish()?)
}

/// Checks `raw` is one DER element a writer could copy at
/// [`RAW_CHECK_DEPTH`].
fn check_raw(raw: &[u8]) -> Result<(), Error> {
    Ok(asn1::validate_der_wrapped(raw, RAW_CHECK_DEPTH)?)
}

/// The version of a certificate or CRL.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Version {
    /// Version 1 (number 0): no unique identifiers and no extensions.
    V1,
    /// Version 2 (number 1): unique identifiers in a certificate, and
    /// extensions in a CRL.
    V2,
    /// Version 3 (number 2): extensions in a certificate. CRLs have no v3.
    V3,
}

impl Version {
    /// The number written for the version: one less than its name.
    pub fn number(self) -> i64 {
        match self {
            Version::V1 => 0,
            Version::V2 => 1,
            Version::V3 => 2,
        }
    }

    /// The version a number stands for.
    pub fn from_number(n: i64) -> Result<Version, Error> {
        match n {
            0 => Ok(Version::V1),
            1 => Ok(Version::V2),
            2 => Ok(Version::V3),
            _ => Err(Error::Version),
        }
    }
}

/// An algorithm and its parameters, as a signature or a public key names
/// them.
///
/// EC public keys require a curve OID. Ed25519 and ECDSA with SHA256 or
/// SHA384 require absent parameters. Other algorithms keep an optional
/// opaque DER element. Curve OIDs need not be known to this module.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AlgorithmIdentifier {
    /// The algorithm, such as [`oid::ECDSA_WITH_SHA256`].
    pub oid: Oid,
    /// The parameters as one DER element, if any: `05 00` (NULL) for
    /// most RSA algorithms, a curve's identifier for an EC key.
    pub parameters: Option<Vec<u8>>,
}

fn read_alg(r: &mut Reader<'_>) -> Result<AlgorithmIdentifier, Error> {
    let mut s = r.read_sequence()?;
    let oid = s.read_oid()?;
    let parameters = if s.is_empty() {
        None
    } else {
        let e = s.read()?;
        check_raw(e.raw())?;
        Some(e.raw().to_vec())
    };
    s.finish()?;
    // The parameters the algorithms named in [`oid`] require: none for
    // Ed25519 (RFC 8410 section 3) and ECDSA signatures (RFC 5758 section
    // 3.2), and a curve for an EC public key (RFC 5480 section 2.1.1).
    match oid.as_bytes() {
        oid::ED25519 | oid::ECDSA_WITH_SHA256 | oid::ECDSA_WITH_SHA384 => {
            if parameters.is_some() {
                return Err(Error::Value);
            }
        }
        oid::EC_PUBLIC_KEY => {
            let mut p = Reader::new(parameters.as_deref().ok_or(Error::Value)?, Rules::Der);
            p.read_oid()?;
            p.finish()?;
        }
        _ => {}
    }
    Ok(AlgorithmIdentifier { oid, parameters })
}

fn write_alg(w: &mut Writer, a: &AlgorithmIdentifier) {
    w.sequence(|w| {
        w.oid(&a.oid);
        if let Some(p) = &a.parameters {
            w.encoded(p);
        }
    });
}

/// One attribute value in a name.
///
/// [`Wire::parse`] reads one DER attribute value. [`Wire::write`] writes
/// it as one DER element. A [`Value::Raw`] holding a string type the
/// reader decodes, such as UTF8String, is [`Error::Value`] on write.
/// Use [`Value::Text`] for those strings. Malformed DER and trailing
/// bytes are refused. Raw values must be valid at [`RAW_CHECK_DEPTH`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    /// A string of a type [`asn1`] decodes, such as a
    /// UTF8String or PrintableString, with the type it had.
    Text {
        /// The string type.
        kind: StringKind,
        /// The text.
        text: String,
    },
    /// Any other value, such as a TeletexString or an OCTET STRING, as
    /// one DER element.
    Raw(Vec<u8>),
}

impl Value {
    fn decode(der: &[u8]) -> Result<Self, Error> {
        read_value(&single(der)?)
    }

    /// The text, for a [`Value::Text`].
    pub fn as_text(&self) -> Option<&str> {
        match self {
            Value::Text { text, .. } => Some(text),
            Value::Raw(_) => None,
        }
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        check_value(self)?;
        build(|w| write_value(w, self))
    }
}

fn read_value(e: &Element<'_>) -> Result<Value, Error> {
    if let Some(kind) = StringKind::from_tag(e.tag()).filter(|k| k.is_decoded()) {
        return Ok(Value::Text {
            kind,
            text: e.text(kind)?,
        });
    }
    check_raw(e.raw())?;
    Ok(Value::Raw(e.raw().to_vec()))
}

/// Checks a [`Value::Raw`] is not a string a reader would read as
/// [`Value::Text`], so a written value reads back as itself.
fn check_value(v: &Value) -> Result<(), Error> {
    if let Value::Raw(raw) = v {
        let e = single(raw)?;
        if StringKind::from_tag(e.tag()).is_some_and(|k| k.is_decoded()) {
            return Err(Error::Value);
        }
    }
    Ok(())
}

/// [`check_value`] on every attribute of `attrs`.
fn check_attributes(attrs: &[Attribute]) -> Result<(), Error> {
    attrs.iter().try_for_each(|a| check_value(&a.value))
}

/// [`check_value`] on every attribute of `n`.
fn check_name(n: &Name) -> Result<(), Error> {
    n.rdns.iter().try_for_each(|rdn| check_attributes(rdn))
}

fn write_value(w: &mut Writer, v: &Value) {
    match v {
        Value::Text { kind, text } => w.text(*kind, text),
        Value::Raw(raw) => w.encoded(raw),
    }
}

/// One attribute of a name: a type, such as [`oid::COMMON_NAME`], and a
/// value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Attribute {
    /// The attribute type.
    pub oid: Oid,
    /// The value.
    pub value: Value,
}

/// A distinguished name: a sequence of relative distinguished names,
/// each a set of attributes, most general first (country before common
/// name). Its `Display` is the RFC 4514 text, which lists them the other
/// way round, such as `CN=www.example.com,O=Example Corp,C=US`.
///
/// [`Wire::parse`] reads a DER Name. [`Wire::write`] writes the DER used
/// by issuer and subject fields. Both refuse malformed attributes and
/// exceeded list limits. Reading also refuses trailing bytes. Writing
/// refuses attributes outside DER order and [`Value::Raw`] values the
/// reader would interpret as text.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Name {
    /// The relative distinguished names, in the order they are encoded.
    /// Attributes within each name must already be in DER order.
    /// [`Wire::write`] returns [`Error::Unwritable`] if sorting would change them.
    pub rdns: Vec<Vec<Attribute>>,
}

impl Name {
    /// Adds a relative distinguished name of one attribute at the end
    /// (the most specific place).
    pub fn push(&mut self, oid: Oid, value: Value) {
        self.rdns.push(vec![Attribute { oid, value }]);
    }

    /// The first value of the attribute type `oid` (contents bytes, as in
    /// [`oid`]), in encoding order.
    pub fn find(&self, oid: &[u8]) -> Option<&Value> {
        self.rdns
            .iter()
            .flatten()
            .find(|a| a.oid.as_bytes() == oid)
            .map(|a| &a.value)
    }

    /// The text of the last common name, the most specific one. It is
    /// `None` if that common name is a [`Value::Raw`], even when an
    /// earlier one is text.
    pub fn common_name(&self) -> Option<&str> {
        self.rdns
            .iter()
            .flatten()
            .rfind(|a| a.oid.as_bytes() == oid::COMMON_NAME)?
            .value
            .as_text()
    }

    fn decode(der: &[u8]) -> Result<Name, Error> {
        let mut r = Reader::new(der, Rules::Der);
        let n = read_name(&mut r)?;
        r.finish()?;
        Ok(n)
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        check_name(self)?;
        build(|w| write_name(w, self))
    }
}

fn read_name(r: &mut Reader<'_>) -> Result<Name, Error> {
    let mut seq = r.read_sequence()?;
    let mut rdns = Vec::new();
    while !seq.is_empty() {
        let set = seq.read_set_of()?;
        push_limited(&mut rdns, read_rdn(set)?, MAX_RDNS)?;
    }
    Ok(Name { rdns })
}

/// Reads the attributes of a relative distinguished name: a SET OF, with
/// at least one.
fn read_rdn(mut r: Reader<'_>) -> Result<Vec<Attribute>, Error> {
    let mut attrs = Vec::new();
    while !r.is_empty() {
        let mut s = r.read_sequence()?;
        let oid = s.read_oid()?;
        let value = read_value(&s.read()?)?;
        s.finish()?;
        push_limited(&mut attrs, Attribute { oid, value }, MAX_RDN_ATTRIBUTES)?;
    }
    if attrs.is_empty() {
        return Err(Error::Empty);
    }
    Ok(attrs)
}

fn write_rdn(w: &mut Writer, attrs: &[Attribute]) {
    w.set_of(|w| {
        for a in attrs {
            w.sequence(|w| {
                w.oid(&a.oid);
                write_value(w, &a.value);
            });
        }
    });
}

fn write_name(w: &mut Writer, n: &Name) {
    w.sequence(|w| {
        for rdn in &n.rdns {
            write_rdn(w, rdn);
        }
    });
}

/// The short name RFC 4514 section 3 gives an attribute type, if any.
fn short_name(oid: &[u8]) -> Option<&'static str> {
    Some(match oid {
        oid::COMMON_NAME => "CN",
        oid::LOCALITY => "L",
        oid::STATE => "ST",
        oid::ORGANIZATION => "O",
        oid::ORGANIZATIONAL_UNIT => "OU",
        oid::COUNTRY => "C",
        oid::STREET => "STREET",
        oid::DOMAIN_COMPONENT => "DC",
        oid::USER_ID => "UID",
        _ => return None,
    })
}

fn push_hex(out: &mut String, b: &[u8]) {
    for byte in b {
        out.push(char::from(ascii::hex_lower(byte >> 4)));
        out.push(char::from(ascii::hex_lower(*byte)));
    }
}

/// Appends `s` as an RFC 4514 attribute value, with the characters
/// section 2.4 names escaped, and control characters as hex pairs.
fn escape_value(out: &mut String, s: &str) {
    for (i, c) in s.char_indices() {
        let first = i == 0;
        let last = i + c.len_utf8() == s.len();
        match c {
            '"' | '+' | ',' | ';' | '<' | '>' | '\\' => {
                out.push('\\');
                out.push(c);
            }
            ' ' if first || last => out.push_str("\\ "),
            '#' if first => out.push_str("\\#"),
            c if c < ' ' || c == '\x7f' => {
                let _ = write!(out, "\\{:02x}", c as u32);
            }
            c => out.push(c),
        }
    }
}

fn write_attribute(out: &mut String, a: &Attribute) {
    match (short_name(a.oid.as_bytes()), &a.value) {
        (Some(short), Value::Text { text, .. }) => {
            out.push_str(short);
            out.push('=');
            escape_value(out, text);
        }
        (short, value) => {
            match short {
                Some(s) => out.push_str(s),
                None => {
                    let _ = write!(out, "{}", a.oid);
                }
            }
            out.push('=');
            match value.to_bytes() {
                Ok(der) => {
                    out.push('#');
                    push_hex(out, &der);
                }
                // A value no writer can encode is shown as text.
                Err(_) => escape_value(out, value.as_text().unwrap_or("")),
            }
        }
    }
}

impl fmt::Display for Name {
    /// The RFC 4514 text: relative distinguished names last first, joined
    /// by `,`, and the attributes of each joined by `+`. Types with a
    /// short name in section 3 use it, with their value as text. Other
    /// types are written in dotted decimal, with their value as `#` and
    /// the hex of its DER, as section 2.4 requires.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut out = String::new();
        for (i, rdn) in self.rdns.iter().rev().enumerate() {
            if i > 0 {
                out.push(',');
            }
            for (j, a) in rdn.iter().enumerate() {
                if j > 0 {
                    out.push('+');
                }
                write_attribute(&mut out, a);
            }
        }
        f.write_str(&out)
    }
}

/// A point in time, as a certificate writes it: a UTCTime for the years
/// 1950 to 2049, and a GeneralizedTime otherwise (RFC 5280 4.1.2.5).
/// [`Time::from_unix`] gives only those forms. Readers also take a
/// GeneralizedTime for an earlier year, and one with a fraction of a
/// second, which RFC 5280 forbids.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Time {
    /// A UTCTime, such as `"250101000000Z"`.
    Utc(String),
    /// A GeneralizedTime, such as `"20500101000000Z"`.
    Generalized(String),
}

/// The first and last seconds [`Time::from_unix`] takes: the start of
/// 1950 and the end of 9999.
const UNIX_RANGE: std::ops::RangeInclusive<i64> = -631_152_000..=253_402_300_799;

impl Time {
    /// The time `secs` seconds after 1970-01-01 00:00:00 UTC, in the form
    /// RFC 5280 asks for. Times before 1950 or after 9999 are
    /// [`Error::Value`].
    pub fn from_unix(secs: i64) -> Result<Time, Error> {
        if !UNIX_RANGE.contains(&secs) {
            return Err(Error::Value);
        }
        let (y, m, d) = civil_from_days(secs.div_euclid(86_400));
        let rem = secs.rem_euclid(86_400);
        let (hh, mm, ss) = (rem / 3600, rem % 3600 / 60, rem % 60);
        Ok(if y < 2050 {
            Time::Utc(format!("{:02}{m:02}{d:02}{hh:02}{mm:02}{ss:02}Z", y % 100))
        } else {
            Time::Generalized(format!("{y:04}{m:02}{d:02}{hh:02}{mm:02}{ss:02}Z"))
        })
    }

    /// The text.
    pub fn text(&self) -> &str {
        match self {
            Time::Utc(s) | Time::Generalized(s) => s,
        }
    }

    /// Seconds since 1970-01-01 00:00:00 UTC, with any fraction dropped.
    /// A UTCTime's two-digit years 50 to 99 are 19xx, the rest 20xx. A
    /// GeneralizedTime's leap second, second 60, has no Unix time of its
    /// own and counts as the first second of the next minute, as POSIX
    /// counts it. Text not in the form DER allows gives `None`.
    pub fn unix(&self) -> Option<i64> {
        let (year, rest, last_second) = match self {
            Time::Utc(s) => {
                let b = s.as_bytes();
                if b.len() != 13 || b[12] != b'Z' {
                    return None;
                }
                let yy = digits(b, 0, 2)?;
                (if yy >= 50 { 1900 + yy } else { 2000 + yy }, &b[2..12], 59)
            }
            Time::Generalized(s) => {
                let b = s.as_bytes();
                if b.len() < 15 || b.last() != Some(&b'Z') {
                    return None;
                }
                // Nothing but `Z`, or a fraction and `Z`, after the seconds.
                let tail = &b[14..b.len() - 1];
                if let Some((&dot, frac)) = tail.split_first()
                    && (dot != b'.' || frac.is_empty() || !frac.iter().all(u8::is_ascii_digit))
                {
                    return None;
                }
                (digits(b, 0, 4)?, &b[4..14], 60)
            }
        };
        let (month, day) = (digits(rest, 0, 2)?, digits(rest, 2, 2)?);
        let (hour, minute, second) = (
            digits(rest, 4, 2)?,
            digits(rest, 6, 2)?,
            digits(rest, 8, 2)?,
        );
        if !(1..=12).contains(&month)
            || day < 1
            || day > i64::from(days_in_month(year, month as u8))
        {
            return None;
        }
        if hour > 23 || minute > 59 || second > last_second {
            return None;
        }
        Some(days_from_civil(year, month, day) * 86_400 + hour * 3600 + minute * 60 + second)
    }
}

impl Time {
    /// Whether the text has a fraction of a second other than zero.
    fn has_fraction(&self) -> bool {
        match self {
            Time::Utc(_) => false,
            Time::Generalized(s) => s
                .split_once('.')
                .is_some_and(|(_, f)| f.bytes().any(|c| c.is_ascii_digit() && c != b'0')),
        }
    }
}

/// The number written in `b[i..i + n]`, if all of them are digits.
fn digits(b: &[u8], i: usize, n: usize) -> Option<i64> {
    let s = b.get(i..i.checked_add(n)?)?;
    s.iter().try_fold(0i64, |v, &c| {
        c.is_ascii_digit().then(|| v * 10 + i64::from(c - b'0'))
    })
}

/// Days since 1970-01-01 of a date in the proleptic Gregorian calendar.
fn days_from_civil(y: i64, m: i64, d: i64) -> i64 {
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}

/// The date `z` days after 1970-01-01. `z` is within [`UNIX_RANGE`].
fn civil_from_days(z: i64) -> (i64, i64, i64) {
    let z = z + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    (yoe + era * 400 + i64::from(m <= 2), m, d)
}

fn read_time(r: &mut Reader<'_>) -> Result<Time, Error> {
    let tag = r.peek()?.tag();
    if tag.same_type(Tag::UTC_TIME) {
        Ok(Time::Utc(r.read_utc_time()?))
    } else if tag.same_type(Tag::GENERALIZED_TIME) {
        Ok(Time::Generalized(r.read_generalized_time()?))
    } else {
        Err(asn1::Error::Unexpected {
            expected: Tag::UTC_TIME,
            found: tag,
        }
        .into())
    }
}

fn is_time(r: &Reader<'_>) -> bool {
    r.peek()
        .is_ok_and(|e| e.tag().same_type(Tag::UTC_TIME) || e.tag().same_type(Tag::GENERALIZED_TIME))
}

fn write_time(w: &mut Writer, t: &Time) {
    match t {
        Time::Utc(s) => w.utc_time(s),
        Time::Generalized(s) => w.generalized_time(s),
    }
}

/// When a certificate may be used: from `not_before` to `not_after`, both
/// included.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Validity {
    /// The first moment the certificate is valid.
    pub not_before: Time,
    /// The last moment the certificate is valid.
    pub not_after: Time,
}

impl Validity {
    /// Whether the time `secs` seconds after the Unix epoch falls in the
    /// period. A `not_before` with a fraction of a second starts at the
    /// next whole second. A time whose text cannot be read gives `false`.
    pub fn contains(&self, secs: i64) -> bool {
        match (self.not_before.unix(), self.not_after.unix()) {
            (Some(a), Some(b)) => {
                let a = if self.not_before.has_fraction() {
                    a.saturating_add(1)
                } else {
                    a
                };
                a <= secs && secs <= b
            }
            _ => false,
        }
    }
}

/// A subject's public key and the algorithm it is for.
///
/// [`Wire::parse`] and [`Wire::write`] read and write SubjectPublicKeyInfo
/// DER. Both refuse malformed key bits and algorithm parameters. Reading
/// also refuses trailing bytes. Writing refuses values that change when
/// encoded.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PublicKeyInfo {
    /// The key's algorithm and parameters, such as
    /// [`oid::EC_PUBLIC_KEY`] with a curve.
    pub algorithm: AlgorithmIdentifier,
    /// The key, in the algorithm's own encoding.
    pub key: BitString<'static>,
}

impl PublicKeyInfo {
    fn encode(&self) -> Result<Vec<u8>, Error> {
        build(|w| write_spki(w, self))
    }

    fn decode(der: &[u8]) -> Result<PublicKeyInfo, Error> {
        let mut r = Reader::new(der, Rules::Der);
        let k = read_spki(&mut r)?;
        r.finish()?;
        Ok(k)
    }
}

fn read_spki(r: &mut Reader<'_>) -> Result<PublicKeyInfo, Error> {
    let mut s = r.read_sequence()?;
    let algorithm = read_alg(&mut s)?;
    let key = s.read_bit_string()?.into_owned();
    s.finish()?;
    Ok(PublicKeyInfo { algorithm, key })
}

fn write_spki(w: &mut Writer, k: &PublicKeyInfo) {
    w.sequence(|w| {
        write_alg(w, &k.algorithm);
        w.bit_string_value(&k.key);
    });
}

/// One extension: its identifier, whether a reader that does not know it
/// must refuse the certificate, and its value's DER.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Extension {
    /// The extension's identifier, such as [`oid::SUBJECT_ALT_NAME`].
    pub oid: Oid,
    /// Whether the extension is critical. A reader takes an explicit
    /// FALSE, and a writer leaves FALSE out, as DER requires.
    pub critical: bool,
    /// The value's DER: the contents of the extnValue OCTET STRING. Read
    /// it with the matching [`ExtensionValue`] type.
    pub value: Vec<u8>,
}

/// Reads an Extensions list: at least one, at most [`MAX_EXTENSIONS`],
/// with no identifier twice.
fn read_extensions(r: &mut Reader<'_>) -> Result<Vec<Extension>, Error> {
    let mut seq = r.read_sequence()?;
    let mut list: Vec<Extension> = Vec::new();
    while !seq.is_empty() {
        let mut s = seq.read_sequence()?;
        let oid = s.read_oid()?;
        let critical = match s.read_optional(Tag::BOOLEAN)? {
            Some(e) => e.boolean()?,
            None => false,
        };
        let value = s.read_octet_string()?.into_owned();
        s.finish()?;
        if list.iter().any(|x| x.oid == oid) {
            return Err(Error::DuplicateExtension);
        }
        push_limited(
            &mut list,
            Extension {
                oid,
                critical,
                value,
            },
            MAX_EXTENSIONS,
        )?;
    }
    // Extensions ::= SEQUENCE SIZE (1..MAX) OF Extension.
    if list.is_empty() {
        return Err(Error::Empty);
    }
    Ok(list)
}

fn write_extensions(w: &mut Writer, list: &[Extension]) {
    w.sequence(|w| {
        for x in list {
            w.sequence(|w| {
                w.oid(&x.oid);
                if x.critical {
                    w.boolean(true);
                }
                w.octet_string(&x.value);
            });
        }
    });
}

/// The extension in `list` with the identifier `oid`.
fn find_extension<'a>(list: &'a [Extension], oid: &[u8]) -> Option<&'a Extension> {
    list.iter().find(|x| x.oid.as_bytes() == oid)
}

/// The typed value of the extension `T` in `list`, if it is there.
fn get_extension<T: ExtensionValue>(list: &[Extension]) -> Result<Option<T>, Error> {
    find_extension(list, T::OID)
        .map(|x| T::parse(&x.value))
        .transpose()
}

/// An extension's value, read and written with its own type.
pub trait ExtensionValue: Wire<ParseError = Error, WriteError = Error> {
    /// The extension's identifier, as contents bytes.
    const OID: &'static [u8];

    /// An extension holding this value.
    fn to_extension(&self, critical: bool) -> Result<Extension, Error> {
        Ok(Extension {
            oid: Oid::from_contents(Self::OID)?,
            critical,
            value: self.to_bytes()?,
        })
    }
}

/// Reads named bits (X.680 22.7) into a `u16`: bit `i` of the string is
/// `1 << i`. A set bit past 15 is [`Error::Value`].
fn read_bits(b: &BitString<'_>) -> Result<u16, Error> {
    let mut v = 0u16;
    for i in 0..b.len() {
        if b.bit(i) == Some(true) {
            if i >= 16 {
                return Err(Error::Value);
            }
            v |= 1 << i;
        }
    }
    Ok(v)
}

/// Writes named bits, without trailing zero bits, as DER requires
/// (X.690 11.2.2).
fn write_bits(w: &mut Writer, v: u16) {
    let n = 16 - v.leading_zeros() as usize;
    let mut bytes = vec![0u8; n.div_ceil(8)];
    for i in 0..n {
        if v & (1 << i) != 0 {
            bytes[i / 8] |= 0x80 >> (i % 8);
        }
    }
    let unused = (bytes.len() * 8 - n) as u8;
    w.bit_string(&bytes, unused);
}

/// The basic constraints extension (RFC 5280 4.2.1.9): whether the
/// subject is a CA, and how many CAs may follow it in a chain. A path
/// length without `ca` is [`Error::Value`], as section 4.2.1.9 forbids it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct BasicConstraints {
    /// Whether the subject is a certificate authority.
    pub ca: bool,
    /// The most intermediate CA certificates that may follow this one. A
    /// reader refuses one past `u64::MAX`.
    pub path_len: Option<u64>,
}

impl ExtensionValue for BasicConstraints {
    const OID: &'static [u8] = oid::BASIC_CONSTRAINTS;
}

impl BasicConstraints {
    fn decode(der: &[u8]) -> Result<Self, Error> {
        let mut s = top_sequence(der)?;
        let ca = match s.read_optional(Tag::BOOLEAN)? {
            Some(e) => e.boolean()?,
            None => false,
        };
        let path_len = if s.is_empty() {
            None
        } else {
            Some(s.read_u64()?)
        };
        s.finish()?;
        if path_len.is_some() && !ca {
            return Err(Error::Value);
        }
        Ok(BasicConstraints { ca, path_len })
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        build(|w| {
            w.sequence(|w| {
                if self.ca {
                    w.boolean(true);
                }
                if let Some(n) = self.path_len {
                    w.integer_u64(n);
                }
            })
        })
    }
}

/// The key usage extension (RFC 5280 4.2.1.3): what the key may be used
/// for. Bit `i` of the named bit string is `1 << i` here. A reader takes
/// trailing zero bits, which DER leaves out (X.690 11.2.2), and a writer
/// leaves them out. At least one bit must be set (section 4.2.1.3), so
/// `KeyUsage(0)` is [`Error::Value`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct KeyUsage(
    /// Named usage bits, with bit zero in the low bit.
    pub u16,
);

impl KeyUsage {
    /// Signatures other than on certificates and CRLs.
    pub const DIGITAL_SIGNATURE: u16 = 1 << 0;
    /// Signatures that bind the signer to content (nonRepudiation).
    pub const CONTENT_COMMITMENT: u16 = 1 << 1;
    /// Encrypting keys, as RSA key transport does.
    pub const KEY_ENCIPHERMENT: u16 = 1 << 2;
    /// Encrypting data directly.
    pub const DATA_ENCIPHERMENT: u16 = 1 << 3;
    /// Key agreement, as ECDH does.
    pub const KEY_AGREEMENT: u16 = 1 << 4;
    /// Signing certificates.
    pub const KEY_CERT_SIGN: u16 = 1 << 5;
    /// Signing CRLs.
    pub const CRL_SIGN: u16 = 1 << 6;
    /// With key agreement, only encrypting.
    pub const ENCIPHER_ONLY: u16 = 1 << 7;
    /// With key agreement, only decrypting.
    pub const DECIPHER_ONLY: u16 = 1 << 8;

    /// Whether every bit in `bits` is set.
    pub fn contains(self, bits: u16) -> bool {
        self.0 & bits == bits
    }
}

impl ExtensionValue for KeyUsage {
    const OID: &'static [u8] = oid::KEY_USAGE;
}

impl KeyUsage {
    fn decode(der: &[u8]) -> Result<Self, Error> {
        let mut r = Reader::new(der, Rules::Der);
        let b = r.read_bit_string()?;
        r.finish()?;
        match read_bits(&b)? {
            0 => Err(Error::Value),
            v => Ok(KeyUsage(v)),
        }
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        build(|w| write_bits(w, self.0))
    }
}

/// The extended key usage extension (RFC 5280 4.2.1.12): the purposes
/// the key may be used for, such as [`oid::SERVER_AUTH`]. It lists at
/// least one.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ExtendedKeyUsage(
    /// The allowed key purpose identifiers.
    pub Vec<Oid>,
);

impl ExtendedKeyUsage {
    /// Whether the purpose `oid` (contents bytes) is listed.
    pub fn contains(&self, oid: &[u8]) -> bool {
        self.0.iter().any(|o| o.as_bytes() == oid)
    }
}

impl ExtensionValue for ExtendedKeyUsage {
    const OID: &'static [u8] = oid::EXTENDED_KEY_USAGE;
}

impl ExtendedKeyUsage {
    fn decode(der: &[u8]) -> Result<Self, Error> {
        let mut s = top_sequence(der)?;
        let mut list = Vec::new();
        while !s.is_empty() {
            push_limited(&mut list, s.read_oid()?, MAX_KEY_PURPOSES)?;
        }
        if list.is_empty() {
            return Err(Error::Empty);
        }
        Ok(ExtendedKeyUsage(list))
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        build(|w| {
            w.sequence(|w| {
                for o in &self.0 {
                    w.oid(o);
                }
            })
        })
    }
}

/// A general name (RFC 5280 4.2.1.6): one of the forms a subject or
/// issuer may be named by besides its distinguished name. Readers and
/// writers refuse with [`Error::Value`] the names section 4.2.1.6 forbids:
/// an empty email address, DNS name, URI or directory name, the DNS name
/// `" "`, a URI with no scheme or nothing after it, and an IP address that
/// is not 4 or 16 bytes.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum GeneralName {
    /// `[0]` otherName: a type and a value as one DER element.
    Other {
        /// The type of name.
        type_id: Oid,
        /// The value, as one DER element.
        value: Vec<u8>,
    },
    /// `[1]` rfc822Name: an email address.
    Email(String),
    /// `[2]` dNSName: a host name, such as `www.example.com` or
    /// `*.example.com`.
    Dns(String),
    /// `[4]` directoryName: a distinguished name.
    Directory(Name),
    /// `[6]` uniformResourceIdentifier: a URI.
    Uri(String),
    /// `[7]` iPAddress: 4 bytes for IPv4, 16 for IPv6.
    Ip(Vec<u8>),
    /// `[8]` registeredID: an object identifier.
    RegisteredId(Oid),
    /// `[3]` x400Address or `[5]` ediPartyName, kept as one DER element.
    /// A writer refuses any other tag with [`Error::Value`].
    Unsupported(Vec<u8>),
}

impl GeneralName {
    /// Maps an IP literal to an IP address and any other host to a DNS name.
    pub fn from_host(host: &str) -> Self {
        match host.parse::<std::net::IpAddr>() {
            Ok(std::net::IpAddr::V4(ip)) => Self::Ip(ip.octets().to_vec()),
            Ok(std::net::IpAddr::V6(ip)) => Self::Ip(ip.octets().to_vec()),
            Err(_) => Self::Dns(host.into()),
        }
    }

    /// The address of an [`GeneralName::Ip`] of 4 or 16 bytes.
    pub fn ip_addr(&self) -> Option<std::net::IpAddr> {
        let GeneralName::Ip(b) = self else {
            return None;
        };
        if let Ok(a) = <[u8; 4]>::try_from(b.as_slice()) {
            return Some(a.into());
        }
        <[u8; 16]>::try_from(b.as_slice()).ok().map(Into::into)
    }
}

/// Whether `s` starts with a URI scheme and a colon, and has something
/// after them (RFC 3986 section 3.1, RFC 5280 section 4.2.1.6).
fn absolute_uri(s: &str) -> bool {
    let Some((scheme, rest)) = s.split_once(':') else {
        return false;
    };
    let mut b = scheme.bytes();
    b.next().is_some_and(|c| c.is_ascii_alphabetic())
        && b.all(|c| c.is_ascii_alphanumeric() || matches!(c, b'+' | b'-' | b'.'))
        && !rest.is_empty()
}

/// Checks `g` holds a name RFC 5280 section 4.2.1.6 allows, and, for a
/// [`GeneralName::Unsupported`], a tag a reader reads back as that
/// variant.
fn check_general_name(g: &GeneralName) -> Result<(), Error> {
    let ok = match g {
        GeneralName::Email(s) => !s.is_empty(),
        GeneralName::Dns(s) => !s.is_empty() && s != " ",
        GeneralName::Uri(s) => absolute_uri(s),
        GeneralName::Ip(b) => b.len() == 4 || b.len() == 16,
        GeneralName::Directory(n) => {
            check_name(n)?;
            !n.rdns.is_empty()
        }
        GeneralName::Unsupported(raw) => {
            let t = single(raw)?.tag();
            t.class == Class::ContextSpecific && t.constructed && matches!(t.number, 3 | 5)
        }
        GeneralName::Other { .. } | GeneralName::RegisteredId(_) => true,
    };
    if ok { Ok(()) } else { Err(Error::Value) }
}

/// [`check_general_name`] on every name of `list`.
fn check_general_names(list: &[GeneralName]) -> Result<(), Error> {
    list.iter().try_for_each(check_general_name)
}

fn read_general_name(e: &Element<'_>) -> Result<GeneralName, Error> {
    let g = read_general_name_unchecked(e)?;
    check_general_name(&g)?;
    Ok(g)
}

fn read_general_name_unchecked(e: &Element<'_>) -> Result<GeneralName, Error> {
    let t = e.tag();
    if t.class != Class::ContextSpecific {
        return Err(Error::Value);
    }
    Ok(match t.number {
        0 => {
            let mut s = e.reader()?;
            let type_id = s.read_oid()?;
            let mut v = s.read_explicit(0)?;
            let value = v.read()?;
            v.finish()?;
            s.finish()?;
            check_raw(value.raw())?;
            GeneralName::Other {
                type_id,
                value: value.raw().to_vec(),
            }
        }
        1 => GeneralName::Email(e.text(StringKind::Ia5)?),
        2 => GeneralName::Dns(e.text(StringKind::Ia5)?),
        3 | 5 => {
            if !t.constructed {
                return Err(asn1::Error::Primitive.into());
            }
            check_raw(e.raw())?;
            GeneralName::Unsupported(e.raw().to_vec())
        }
        4 => {
            let mut s = e.reader()?;
            let n = read_name(&mut s)?;
            s.finish()?;
            GeneralName::Directory(n)
        }
        6 => GeneralName::Uri(e.text(StringKind::Ia5)?),
        7 => GeneralName::Ip(e.octet_string()?.into_owned()),
        8 => GeneralName::RegisteredId(e.oid()?),
        _ => return Err(Error::Value),
    })
}

fn write_general_name(w: &mut Writer, g: &GeneralName) {
    match g {
        GeneralName::Other { type_id, value } => w.constructed(Tag::context(0), |w| {
            w.oid(type_id);
            w.explicit(0, |w| w.encoded(value));
        }),
        GeneralName::Email(s) => w.implicit(Tag::context(1), |w| w.text(StringKind::Ia5, s)),
        GeneralName::Dns(s) => w.implicit(Tag::context(2), |w| w.text(StringKind::Ia5, s)),
        GeneralName::Directory(n) => w.explicit(4, |w| write_name(w, n)),
        GeneralName::Uri(s) => w.implicit(Tag::context(6), |w| w.text(StringKind::Ia5, s)),
        GeneralName::Ip(b) => w.primitive(Tag::context(7), b),
        GeneralName::RegisteredId(o) => w.implicit(Tag::context(8), |w| w.oid(o)),
        GeneralName::Unsupported(raw) => w.encoded(raw),
    }
}

/// Reads GeneralNames: at least one, at most [`MAX_GENERAL_NAMES`].
fn read_general_names(mut r: Reader<'_>) -> Result<Vec<GeneralName>, Error> {
    let mut list = Vec::new();
    while !r.is_empty() {
        let e = r.read()?;
        push_limited(&mut list, read_general_name(&e)?, MAX_GENERAL_NAMES)?;
    }
    if list.is_empty() {
        return Err(Error::Empty);
    }
    Ok(list)
}

fn write_general_names(w: &mut Writer, list: &[GeneralName]) {
    for g in list {
        write_general_name(w, g);
    }
}

/// Reads one SEQUENCE OF GeneralName that fills `der`.
fn general_names_from_der(der: &[u8]) -> Result<Vec<GeneralName>, Error> {
    read_general_names(top_sequence(der)?)
}

/// The subject alternative name extension (RFC 5280 4.2.1.6): the host
/// names, addresses and other names the certificate is for. It lists at
/// least one.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct SubjectAltName(
    /// The subject names.
    pub Vec<GeneralName>,
);

impl ExtensionValue for SubjectAltName {
    const OID: &'static [u8] = oid::SUBJECT_ALT_NAME;
}

impl SubjectAltName {
    fn decode(der: &[u8]) -> Result<Self, Error> {
        general_names_from_der(der).map(SubjectAltName)
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        check_general_names(&self.0)?;
        build(|w| w.sequence(|w| write_general_names(w, &self.0)))
    }
}

/// The subject key identifier extension (RFC 5280 4.2.1.2): bytes that
/// name the subject's key, often a hash of it.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct SubjectKeyIdentifier(
    /// The identifier bytes.
    pub Vec<u8>,
);

impl ExtensionValue for SubjectKeyIdentifier {
    const OID: &'static [u8] = oid::SUBJECT_KEY_IDENTIFIER;
}

impl SubjectKeyIdentifier {
    fn decode(der: &[u8]) -> Result<Self, Error> {
        let mut r = Reader::new(der, Rules::Der);
        let id = r.read_octet_string()?.into_owned();
        r.finish()?;
        Ok(SubjectKeyIdentifier(id))
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        build(|w| w.octet_string(&self.0))
    }
}

/// The authority key identifier extension (RFC 5280 4.2.1.1): which key
/// of the issuer signed the certificate or CRL.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct AuthorityKeyIdentifier {
    /// `[0]` the issuer's subject key identifier.
    pub key_id: Option<Vec<u8>>,
    /// `[1]` the names of the issuer's issuer. It is present exactly when
    /// `serial` is (RFC 5280 appendix A.2), or the value is
    /// [`Error::Value`].
    pub issuer: Option<Vec<GeneralName>>,
    /// `[2]` the serial number of the issuer's certificate, as
    /// minimal two's-complement bytes. Writers refuse redundant sign bytes.
    pub serial: Option<Vec<u8>>,
}

impl ExtensionValue for AuthorityKeyIdentifier {
    const OID: &'static [u8] = oid::AUTHORITY_KEY_IDENTIFIER;
}

impl AuthorityKeyIdentifier {
    fn decode(der: &[u8]) -> Result<Self, Error> {
        let mut s = top_sequence(der)?;
        let key_id = s
            .read_optional(Tag::context(0))?
            .map(|e| e.octet_string().map(|b| b.into_owned()))
            .transpose()?;
        let issuer = s
            .read_optional(Tag::context(1))?
            .map(|e| read_general_names(e.reader()?))
            .transpose()?;
        let serial = s
            .read_optional(Tag::context(2))?
            .map(|e| e.integer().map(|i| i.as_bytes().to_vec()))
            .transpose()?;
        s.finish()?;
        // Both or neither (RFC 5280 appendix A.2).
        if issuer.is_some() != serial.is_some() {
            return Err(Error::Value);
        }
        Ok(AuthorityKeyIdentifier {
            key_id,
            issuer,
            serial,
        })
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        if let Some(names) = &self.issuer {
            check_general_names(names)?;
        }
        build(|w| {
            w.sequence(|w| {
                if let Some(id) = &self.key_id {
                    w.primitive(Tag::context(0), id);
                }
                if let Some(names) = &self.issuer {
                    w.constructed(Tag::context(1), |w| write_general_names(w, names));
                }
                if let Some(serial) = &self.serial {
                    w.implicit(Tag::context(2), |w| w.integer_bytes(serial));
                }
            })
        })
    }
}

/// Reasons a CRL may cover (RFC 5280 4.2.1.13). Bit `i` of the named bit
/// string is `1 << i` here.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ReasonFlags(
    /// Named revocation reason bits.
    pub u16,
);

impl ReasonFlags {
    /// The key was compromised.
    pub const KEY_COMPROMISE: u16 = 1 << 1;
    /// The CA's key was compromised.
    pub const CA_COMPROMISE: u16 = 1 << 2;
    /// The subject's name or other details changed.
    pub const AFFILIATION_CHANGED: u16 = 1 << 3;
    /// The certificate was replaced.
    pub const SUPERSEDED: u16 = 1 << 4;
    /// The certificate is no longer needed.
    pub const CESSATION_OF_OPERATION: u16 = 1 << 5;
    /// The certificate is on hold.
    pub const CERTIFICATE_HOLD: u16 = 1 << 6;
    /// A privilege in the certificate was withdrawn.
    pub const PRIVILEGE_WITHDRAWN: u16 = 1 << 7;
    /// An attribute authority's key was compromised.
    pub const AA_COMPROMISE: u16 = 1 << 8;
}

/// Where a distribution point is: a list of names, or a name relative to
/// the CRL issuer's.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DistributionPointName {
    /// `[0]` fullName: general names, usually one URI.
    Full(Vec<GeneralName>),
    /// `[1]` nameRelativeToCRLIssuer: a relative distinguished name to add
    /// to the CRL issuer's name.
    RelativeToIssuer(Vec<Attribute>),
}

/// One CRL distribution point (RFC 5280 4.2.1.13). It has a name, a CRL
/// issuer or both. A CRL issuer lists only directory names, and a
/// relative name goes with at most one. Other points are [`Error::Value`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct DistributionPoint {
    /// Where the CRL is.
    pub name: Option<DistributionPointName>,
    /// The reasons the CRL covers, if not all of them.
    pub reasons: Option<ReasonFlags>,
    /// Who signs the CRL, if not the certificate's issuer.
    pub crl_issuer: Option<Vec<GeneralName>>,
}

fn read_distribution_point(mut s: Reader<'_>) -> Result<DistributionPoint, Error> {
    let name = match s.read_optional(Tag::context(0))? {
        Some(e) => {
            let mut inner = e.reader()?;
            let c = inner.read()?;
            inner.finish()?;
            let t = c.tag();
            Some(match (t.class, t.number) {
                (Class::ContextSpecific, 0) => {
                    DistributionPointName::Full(read_general_names(c.reader()?)?)
                }
                (Class::ContextSpecific, 1) => {
                    DistributionPointName::RelativeToIssuer(read_rdn(c.set_of_reader()?)?)
                }
                _ => return Err(Error::Value),
            })
        }
        None => None,
    };
    let reasons = s
        .read_optional(Tag::context(1))?
        .map(|e| {
            e.bit_string()
                .map_err(Error::from)
                .and_then(|b| read_bits(&b))
        })
        .transpose()?
        .map(ReasonFlags);
    let crl_issuer = s
        .read_optional(Tag::context(2))?
        .map(|e| read_general_names(e.reader()?))
        .transpose()?;
    s.finish()?;
    let p = DistributionPoint {
        name,
        reasons,
        crl_issuer,
    };
    check_distribution_point(&p)?;
    Ok(p)
}

/// Checks the rules RFC 5280 section 4.2.1.13 gives a point's fields, and
/// the names it holds.
fn check_distribution_point(p: &DistributionPoint) -> Result<(), Error> {
    match &p.name {
        Some(DistributionPointName::Full(names)) => check_general_names(names)?,
        Some(DistributionPointName::RelativeToIssuer(attrs)) => check_attributes(attrs)?,
        None => {}
    }
    if let Some(names) = &p.crl_issuer {
        check_general_names(names)?;
        if !names.iter().all(|g| matches!(g, GeneralName::Directory(_))) {
            return Err(Error::Value);
        }
    }
    let relative = matches!(p.name, Some(DistributionPointName::RelativeToIssuer(_)));
    let issuers = p.crl_issuer.as_ref().map_or(0, Vec::len);
    if (p.name.is_none() && p.crl_issuer.is_none()) || (relative && issuers > 1) {
        return Err(Error::Value);
    }
    Ok(())
}

fn write_distribution_point(w: &mut Writer, p: &DistributionPoint) {
    w.sequence(|w| {
        match &p.name {
            Some(DistributionPointName::Full(names)) => {
                w.explicit(0, |w| {
                    w.constructed(Tag::context(0), |w| write_general_names(w, names))
                });
            }
            Some(DistributionPointName::RelativeToIssuer(attrs)) => {
                w.explicit(0, |w| w.implicit(Tag::context(1), |w| write_rdn(w, attrs)));
            }
            None => {}
        }
        if let Some(r) = p.reasons {
            w.implicit(Tag::context(1), |w| write_bits(w, r.0));
        }
        if let Some(names) = &p.crl_issuer {
            w.constructed(Tag::context(2), |w| write_general_names(w, names));
        }
    });
}

/// The CRL distribution points extension (RFC 5280 4.2.1.13): where to
/// fetch the CRLs that cover the certificate. It lists at least one.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct CrlDistributionPoints(
    /// The distribution points, in order.
    pub Vec<DistributionPoint>,
);

impl ExtensionValue for CrlDistributionPoints {
    const OID: &'static [u8] = oid::CRL_DISTRIBUTION_POINTS;
}

impl CrlDistributionPoints {
    fn decode(der: &[u8]) -> Result<Self, Error> {
        let mut s = top_sequence(der)?;
        let mut list = Vec::new();
        while !s.is_empty() {
            push_limited(
                &mut list,
                read_distribution_point(s.read_sequence()?)?,
                MAX_DISTRIBUTION_POINTS,
            )?;
        }
        if list.is_empty() {
            return Err(Error::Empty);
        }
        Ok(CrlDistributionPoints(list))
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        self.0.iter().try_for_each(check_distribution_point)?;
        build(|w| {
            w.sequence(|w| {
                for p in &self.0 {
                    write_distribution_point(w, p);
                }
            })
        })
    }
}

/// One way to reach information about the issuer: a method, such as
/// [`oid::OCSP`] or [`oid::CA_ISSUERS`], and a location, usually a URI.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AccessDescription {
    /// What the location offers.
    pub method: Oid,
    /// Where it is.
    pub location: GeneralName,
}

/// The authority information access extension (RFC 5280 4.2.2.1): where
/// the issuer's OCSP responder and certificate are. It lists at least
/// one.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct AuthorityInfoAccess(
    /// The access descriptions, in order.
    pub Vec<AccessDescription>,
);

impl ExtensionValue for AuthorityInfoAccess {
    const OID: &'static [u8] = oid::AUTHORITY_INFO_ACCESS;
}

impl AuthorityInfoAccess {
    fn decode(der: &[u8]) -> Result<Self, Error> {
        let mut s = top_sequence(der)?;
        let mut list = Vec::new();
        while !s.is_empty() {
            let mut d = s.read_sequence()?;
            let method = d.read_oid()?;
            let location = read_general_name(&d.read()?)?;
            d.finish()?;
            push_limited(
                &mut list,
                AccessDescription { method, location },
                MAX_ACCESS_DESCRIPTIONS,
            )?;
        }
        if list.is_empty() {
            return Err(Error::Empty);
        }
        Ok(AuthorityInfoAccess(list))
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        self.0
            .iter()
            .try_for_each(|d| check_general_name(&d.location))?;
        build(|w| {
            w.sequence(|w| {
                for d in &self.0 {
                    w.sequence(|w| {
                        w.oid(&d.method);
                        write_general_name(w, &d.location);
                    });
                }
            })
        })
    }
}

/// The issuer alternative name extension (RFC 5280 4.2.1.7): other names
/// for the issuer, in the same form as [`SubjectAltName`]. It lists at
/// least one. Certificates and CRLs may both carry it.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct IssuerAltName(
    /// The issuer names.
    pub Vec<GeneralName>,
);

impl ExtensionValue for IssuerAltName {
    const OID: &'static [u8] = oid::ISSUER_ALT_NAME;
}

impl IssuerAltName {
    fn decode(der: &[u8]) -> Result<Self, Error> {
        general_names_from_der(der).map(IssuerAltName)
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        check_general_names(&self.0)?;
        build(|w| w.sequence(|w| write_general_names(w, &self.0)))
    }
}

/// The CRL number extension (RFC 5280 5.2.3): a number that grows with
/// each CRL an issuer makes. It is held as two's-complement bytes, most
/// significant first, since RFC 5280 allows up to 20 of them. It is never
/// negative.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct CrlNumber(
    /// The number as minimal nonnegative integer bytes.
    pub Vec<u8>,
);

impl CrlNumber {
    /// The CRL number `n`.
    pub fn from_u64(n: u64) -> CrlNumber {
        let mut b = vec![0];
        b.extend_from_slice(&n.to_be_bytes());
        CrlNumber(minimal_int(&b).to_vec())
    }

    /// The number, if it fits in a `u64`.
    pub fn to_u64(&self) -> Option<u64> {
        asn1::Integer::from_bytes(minimal_int(&self.0))
            .ok()?
            .to_u64()
    }
}

impl ExtensionValue for CrlNumber {
    const OID: &'static [u8] = oid::CRL_NUMBER;
}

impl CrlNumber {
    fn decode(der: &[u8]) -> Result<Self, Error> {
        let mut r = Reader::new(der, Rules::Der);
        let n = r.read_integer()?;
        r.finish()?;
        if n.is_negative() {
            return Err(Error::Value);
        }
        Ok(CrlNumber(n.as_bytes().to_vec()))
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        build(|w| w.integer_bytes(&self.0))
    }
}

/// The reason code CRL entry extension (RFC 5280 5.3.1): why a
/// certificate was revoked. Read it with [`RevokedCertificate::get`]. The
/// values are those of the CRLReason ENUMERATED. Value 7 is not used, and
/// a reader or writer refuses it and any value past 10 with
/// [`Error::Value`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CrlReason(
    /// The CRLReason enumeration value.
    pub u8,
);

impl CrlReason {
    /// No reason given.
    pub const UNSPECIFIED: u8 = 0;
    /// The key was compromised.
    pub const KEY_COMPROMISE: u8 = 1;
    /// The CA's key was compromised.
    pub const CA_COMPROMISE: u8 = 2;
    /// The subject's name or other details changed.
    pub const AFFILIATION_CHANGED: u8 = 3;
    /// The certificate was replaced.
    pub const SUPERSEDED: u8 = 4;
    /// The certificate is no longer needed.
    pub const CESSATION_OF_OPERATION: u8 = 5;
    /// The certificate is on hold.
    pub const CERTIFICATE_HOLD: u8 = 6;
    /// A delta CRL takes the certificate off hold.
    pub const REMOVE_FROM_CRL: u8 = 8;
    /// A privilege in the certificate was withdrawn.
    pub const PRIVILEGE_WITHDRAWN: u8 = 9;
    /// An attribute authority's key was compromised.
    pub const AA_COMPROMISE: u8 = 10;
}

impl ExtensionValue for CrlReason {
    const OID: &'static [u8] = oid::REASON_CODE;
}

impl CrlReason {
    fn decode(der: &[u8]) -> Result<Self, Error> {
        let mut r = Reader::new(der, Rules::Der);
        let n = r.read_enumerated()?;
        r.finish()?;
        match n.to_i64() {
            Some(v @ (0..=6 | 8..=10)) => Ok(CrlReason(v as u8)),
            _ => Err(Error::Value),
        }
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        build(|w| w.enumerated(i64::from(self.0)))
    }
}

/// `b`, a two's-complement integer, without the leading bytes that do
/// not change its value. An empty slice stays empty.
fn minimal_int(b: &[u8]) -> &[u8] {
    let mut b = b;
    while let [first, second, ..] = b {
        if (*first == 0 && second & 0x80 == 0) || (*first == 0xff && second & 0x80 != 0) {
            b = &b[1..];
        } else {
            break;
        }
    }
    b
}

/// The part of a certificate its issuer signs (RFC 5280 4.1).
///
/// [`Wire::parse`] reads one DER TBSCertificate within [`MAX_CERT`]. It
/// refuses malformed fields, invalid versions, and exceeded list limits.
/// [`Wire::write`] writes the bytes to sign. The issuer signs them with
/// its own code and passes them to [`Certificate::assemble`]. Writing
/// applies the same field and size checks. It also refuses non-minimal
/// serials and attributes outside DER order.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TbsCertificate {
    /// The version. Extensions need [`Version::V3`]; unique identifiers
    /// need v2 or v3.
    pub version: Version,
    /// The serial number, as two's-complement bytes, most significant
    /// first. RFC 5280 asks for a positive number of at most 20 bytes.
    /// Readers accept any DER integer. Writers require minimal sign bytes.
    pub serial: Vec<u8>,
    /// The signature algorithm. It must match
    /// [`Certificate::signature_algorithm`].
    pub signature: AlgorithmIdentifier,
    /// Who signed the certificate. It may not be empty (RFC 5280
    /// 4.1.2.4), or the certificate is [`Error::Empty`].
    pub issuer: Name,
    /// When the certificate may be used.
    pub validity: Validity,
    /// Who the certificate is for. It may be empty only when a critical
    /// subject alternative name extension says who (RFC 5280 4.1.2.6);
    /// otherwise an empty subject is [`Error::Value`].
    pub subject: Name,
    /// The subject's public key.
    pub public_key: PublicKeyInfo,
    /// `[1]` the issuer's unique identifier, which RFC 5280 says not to
    /// write.
    pub issuer_unique_id: Option<BitString<'static>>,
    /// `[2]` the subject's unique identifier, which RFC 5280 says not to
    /// write.
    pub subject_unique_id: Option<BitString<'static>>,
    /// The extensions, in order. Read the common ones with
    /// [`TbsCertificate::get`].
    pub extensions: Vec<Extension>,
}

impl TbsCertificate {
    fn decode(der: &[u8]) -> Result<TbsCertificate, Error> {
        if der.len() > MAX_CERT {
            return Err(Error::TooLong);
        }
        read_tbs(single(der)?)
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        check_name(&self.issuer)?;
        check_name(&self.subject)?;
        build(|w| self.write_fields(w))
    }

    fn write_fields(&self, w: &mut Writer) {
        w.sequence(|w| {
            if self.version != Version::V1 {
                w.explicit(0, |w| w.integer_i64(self.version.number()));
            }
            w.integer_bytes(&self.serial);
            write_alg(w, &self.signature);
            write_name(w, &self.issuer);
            w.sequence(|w| {
                write_time(w, &self.validity.not_before);
                write_time(w, &self.validity.not_after);
            });
            write_name(w, &self.subject);
            write_spki(w, &self.public_key);
            if let Some(id) = &self.issuer_unique_id {
                w.implicit(Tag::context(1), |w| w.bit_string_value(id));
            }
            if let Some(id) = &self.subject_unique_id {
                w.implicit(Tag::context(2), |w| w.bit_string_value(id));
            }
            if !self.extensions.is_empty() {
                w.explicit(3, |w| write_extensions(w, &self.extensions));
            }
        });
    }

    /// The extension with the identifier `oid` (contents bytes, as in
    /// [`oid`]).
    pub fn extension(&self, oid: &[u8]) -> Option<&Extension> {
        find_extension(&self.extensions, oid)
    }

    /// The value of the extension `T`, such as
    /// `tbs.get::<SubjectAltName>()`. It is `Ok(None)` if the certificate
    /// does not have one, and an error if its value is malformed.
    pub fn get<T: ExtensionValue>(&self) -> Result<Option<T>, Error> {
        get_extension(&self.extensions)
    }
}

fn read_tbs(e: Element<'_>) -> Result<TbsCertificate, Error> {
    if !e.tag().same_type(Tag::SEQUENCE) {
        return Err(asn1::Error::Unexpected {
            expected: Tag::SEQUENCE,
            found: e.tag(),
        }
        .into());
    }
    let mut s = e.reader()?;
    let version = match s.read_optional(Tag::context(0))? {
        Some(e) => {
            let mut v = e.reader()?;
            let n = v.read_i64()?;
            v.finish()?;
            Version::from_number(n)?
        }
        None => Version::V1,
    };
    let serial = s.read_integer()?.as_bytes().to_vec();
    let signature = read_alg(&mut s)?;
    let issuer = read_name(&mut s)?;
    let mut v = s.read_sequence()?;
    let validity = Validity {
        not_before: read_time(&mut v)?,
        not_after: read_time(&mut v)?,
    };
    v.finish()?;
    let subject = read_name(&mut s)?;
    let public_key = read_spki(&mut s)?;
    let issuer_unique_id = s
        .read_optional(Tag::context(1))?
        .map(|e| e.bit_string().map(BitString::into_owned))
        .transpose()?;
    let subject_unique_id = s
        .read_optional(Tag::context(2))?
        .map(|e| e.bit_string().map(BitString::into_owned))
        .transpose()?;
    let extensions = match s.read_optional(Tag::context(3))? {
        Some(e) => {
            let mut x = e.reader()?;
            let list = read_extensions(&mut x)?;
            x.finish()?;
            list
        }
        None => Vec::new(),
    };
    s.finish()?;
    let has_ids = issuer_unique_id.is_some() || subject_unique_id.is_some();
    if (has_ids && version == Version::V1) || (!extensions.is_empty() && version != Version::V3) {
        return Err(Error::Version);
    }
    if issuer.rdns.is_empty() {
        return Err(Error::Empty);
    }
    if subject.rdns.is_empty()
        && !find_extension(&extensions, oid::SUBJECT_ALT_NAME).is_some_and(|x| x.critical)
    {
        return Err(Error::Value);
    }
    Ok(TbsCertificate {
        version,
        serial,
        signature,
        issuer,
        validity,
        subject,
        public_key,
        issuer_unique_id,
        subject_unique_id,
        extensions,
    })
}

/// A certificate: the signed part, read and as bytes, and the signature.
///
/// [`Wire::parse`] reads exactly one DER certificate of at most
/// [`MAX_CERT`] bytes. It refuses invalid TBS fields and mismatched
/// signature algorithms. [`Wire::write`] writes [`Certificate::tbs_der`],
/// the algorithm, and the signature, preserving the signed bytes.
/// It refuses with [`Error::Unwritable`] if `tbs` no longer matches those
/// bytes. Field and size checks still apply.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Certificate {
    /// The signed part, read.
    pub tbs: TbsCertificate,
    /// The signed part's DER, exactly as it came: the bytes the signature
    /// covers. [`Certificate::write`] writes these, not `tbs`, and
    /// refuses with [`Error::Unwritable`] when `tbs` is not what they read as.
    /// To change a field, change a [`TbsCertificate`], sign its
    /// [`TbsCertificate::write`] again and [`Certificate::assemble`].
    pub tbs_der: Vec<u8>,
    /// The signature algorithm, the same as `tbs.signature`.
    pub signature_algorithm: AlgorithmIdentifier,
    /// The signature, in the algorithm's own encoding.
    pub signature: BitString<'static>,
}

impl Certificate {
    fn decode(der: &[u8]) -> Result<Certificate, Error> {
        if der.len() > MAX_CERT {
            return Err(Error::TooLong);
        }
        let mut s = top_sequence(der)?;
        let tbs_e = s.read()?;
        let tbs = read_tbs(tbs_e)?;
        let signature_algorithm = read_alg(&mut s)?;
        let signature = s.read_bit_string()?.into_owned();
        s.finish()?;
        if tbs.signature != signature_algorithm {
            return Err(Error::SignatureMismatch);
        }
        Ok(Certificate {
            tbs,
            tbs_der: tbs_e.raw().to_vec(),
            signature_algorithm,
            signature,
        })
    }

    /// Joins signed TBSCertificate bytes, such as
    /// [`TbsCertificate::write`] gave, with their signature.
    pub fn assemble(
        tbs_der: &[u8],
        signature_algorithm: AlgorithmIdentifier,
        signature: BitString<'static>,
    ) -> Result<Certificate, Error> {
        let tbs = TbsCertificate::parse(tbs_der)?;
        if tbs.signature != signature_algorithm {
            return Err(Error::SignatureMismatch);
        }
        let cert = Certificate {
            tbs,
            tbs_der: tbs_der.to_vec(),
            signature_algorithm,
            signature,
        };
        cert.to_bytes()?;
        Ok(cert)
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        build(|w| {
            w.sequence(|w| {
                w.encoded(&self.tbs_der);
                write_alg(w, &self.signature_algorithm);
                w.bit_string_value(&self.signature);
            })
        })
    }

    /// Reads the first `CERTIFICATE` block of PEM text. Text after that
    /// block is not read.
    pub fn from_pem(text: &[u8]) -> Result<Certificate, Error> {
        Certificate::parse(&first_pem_block(text, PEM_CERTIFICATE)?)
    }
}

/// One revoked certificate in a CRL.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RevokedCertificate {
    /// The certificate's serial number, as minimal two's-complement bytes.
    pub serial: Vec<u8>,
    /// When it was revoked.
    pub revocation_date: Time,
    /// The entry's extensions, such as a reason code. They need a v2 CRL.
    pub extensions: Vec<Extension>,
}

impl RevokedCertificate {
    /// The entry extension with the identifier `oid` (contents bytes).
    pub fn extension(&self, oid: &[u8]) -> Option<&Extension> {
        find_extension(&self.extensions, oid)
    }

    /// The value of the entry extension `T`, such as
    /// `entry.get::<CrlReason>()`. It is `Ok(None)` if the entry does not
    /// have one, and an error if its value is malformed.
    pub fn get<T: ExtensionValue>(&self) -> Result<Option<T>, Error> {
        get_extension(&self.extensions)
    }
}

/// The part of a CRL its issuer signs (RFC 5280 5.1).
///
/// [`Wire::parse`] reads one DER TBSCertList within [`MAX_CRL`]. It
/// refuses malformed fields, invalid versions, and exceeded list limits.
/// [`Wire::write`] writes the bytes to sign and applies the same checks.
/// It also refuses non-minimal serials and attributes outside DER order.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TbsCertList {
    /// [`Version::V2`] when the CRL has extensions, and otherwise
    /// [`Version::V1`]. CRLs have no v3.
    pub version: Version,
    /// The signature algorithm. It must match
    /// [`Crl::signature_algorithm`].
    pub signature: AlgorithmIdentifier,
    /// Who signed the CRL. It may not be empty (RFC 5280 5.1.2.3), or the
    /// CRL is [`Error::Empty`].
    pub issuer: Name,
    /// When the CRL was issued.
    pub this_update: Time,
    /// When the next CRL will be issued.
    pub next_update: Option<Time>,
    /// The revoked certificates. An empty list is not written, as RFC
    /// 5280 asks. A reader takes an empty one too.
    pub revoked: Vec<RevokedCertificate>,
    /// The CRL's extensions, such as a CRL number.
    pub extensions: Vec<Extension>,
}

impl TbsCertList {
    fn decode(der: &[u8]) -> Result<TbsCertList, Error> {
        if der.len() > MAX_CRL {
            return Err(Error::TooLong);
        }
        read_tbs_crl(single(der)?)
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        check_name(&self.issuer)?;
        build(|w| self.write_fields(w))
    }

    fn write_fields(&self, w: &mut Writer) {
        w.sequence(|w| {
            if self.version != Version::V1 {
                w.integer_i64(self.version.number());
            }
            write_alg(w, &self.signature);
            write_name(w, &self.issuer);
            write_time(w, &self.this_update);
            if let Some(t) = &self.next_update {
                write_time(w, t);
            }
            if !self.revoked.is_empty() {
                w.sequence(|w| {
                    for r in &self.revoked {
                        w.sequence(|w| {
                            w.integer_bytes(&r.serial);
                            write_time(w, &r.revocation_date);
                            if !r.extensions.is_empty() {
                                write_extensions(w, &r.extensions);
                            }
                        });
                    }
                });
            }
            if !self.extensions.is_empty() {
                w.explicit(0, |w| write_extensions(w, &self.extensions));
            }
        });
    }

    /// The CRL extension with the identifier `oid` (contents bytes).
    pub fn extension(&self, oid: &[u8]) -> Option<&Extension> {
        find_extension(&self.extensions, oid)
    }

    /// The value of the CRL extension `T`, such as
    /// `tbs.get::<AuthorityKeyIdentifier>()`.
    pub fn get<T: ExtensionValue>(&self) -> Result<Option<T>, Error> {
        get_extension(&self.extensions)
    }
}

fn read_tbs_crl(e: Element<'_>) -> Result<TbsCertList, Error> {
    if !e.tag().same_type(Tag::SEQUENCE) {
        return Err(asn1::Error::Unexpected {
            expected: Tag::SEQUENCE,
            found: e.tag(),
        }
        .into());
    }
    let mut s = e.reader()?;
    let version = match s.peek()?.tag().same_type(Tag::INTEGER) {
        // If present, the version must be v2 (RFC 5280 5.1.2.1).
        true => match Version::from_number(s.read_i64()?)? {
            Version::V2 => Version::V2,
            _ => return Err(Error::Version),
        },
        false => Version::V1,
    };
    let signature = read_alg(&mut s)?;
    let issuer = read_name(&mut s)?;
    let this_update = read_time(&mut s)?;
    let next_update = if is_time(&s) {
        Some(read_time(&mut s)?)
    } else {
        None
    };
    let mut revoked = Vec::new();
    if let Some(list) = s.read_optional(Tag::SEQUENCE)? {
        let mut list = list.reader()?;
        while !list.is_empty() {
            let mut r = list.read_sequence()?;
            let serial = r.read_integer()?.as_bytes().to_vec();
            let revocation_date = read_time(&mut r)?;
            let extensions = if r.is_empty() {
                Vec::new()
            } else {
                read_extensions(&mut r)?
            };
            r.finish()?;
            push_limited(
                &mut revoked,
                RevokedCertificate {
                    serial,
                    revocation_date,
                    extensions,
                },
                MAX_REVOKED,
            )?;
        }
    }
    let extensions = match s.read_optional(Tag::context(0))? {
        Some(e) => {
            let mut x = e.reader()?;
            let list = read_extensions(&mut x)?;
            x.finish()?;
            list
        }
        None => Vec::new(),
    };
    s.finish()?;
    let any_extensions = !extensions.is_empty() || revoked.iter().any(|r| !r.extensions.is_empty());
    if any_extensions && version != Version::V2 {
        return Err(Error::Version);
    }
    if issuer.rdns.is_empty() {
        return Err(Error::Empty);
    }
    Ok(TbsCertList {
        version,
        signature,
        issuer,
        this_update,
        next_update,
        revoked,
        extensions,
    })
}

/// A certificate revocation list: the signed part, read and as bytes, and
/// the signature.
///
/// [`Wire::parse`] reads exactly one DER CRL of at most [`MAX_CRL`]
/// bytes. It refuses invalid TBS fields and mismatched signature algorithms.
/// [`Wire::write`] preserves [`Crl::tbs_der`] and appends the algorithm
/// and signature. It refuses with [`Error::Unwritable`] if `tbs` no longer
/// matches those bytes. Field and size checks still apply.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Crl {
    /// The signed part, read.
    pub tbs: TbsCertList,
    /// The signed part's DER, exactly as it came. [`Crl::write`] writes
    /// these, not `tbs`, and refuses with [`Error::Unwritable`] when `tbs` is
    /// not what they read as.
    pub tbs_der: Vec<u8>,
    /// The signature algorithm, the same as `tbs.signature`.
    pub signature_algorithm: AlgorithmIdentifier,
    /// The signature.
    pub signature: BitString<'static>,
}

impl Crl {
    fn decode(der: &[u8]) -> Result<Crl, Error> {
        if der.len() > MAX_CRL {
            return Err(Error::TooLong);
        }
        let mut s = top_sequence(der)?;
        let tbs_e = s.read()?;
        let tbs = read_tbs_crl(tbs_e)?;
        let signature_algorithm = read_alg(&mut s)?;
        let signature = s.read_bit_string()?.into_owned();
        s.finish()?;
        if tbs.signature != signature_algorithm {
            return Err(Error::SignatureMismatch);
        }
        Ok(Crl {
            tbs,
            tbs_der: tbs_e.raw().to_vec(),
            signature_algorithm,
            signature,
        })
    }

    /// Joins signed TBSCertList bytes with their signature.
    pub fn assemble(
        tbs_der: &[u8],
        signature_algorithm: AlgorithmIdentifier,
        signature: BitString<'static>,
    ) -> Result<Crl, Error> {
        let tbs = TbsCertList::parse(tbs_der)?;
        if tbs.signature != signature_algorithm {
            return Err(Error::SignatureMismatch);
        }
        let crl = Crl {
            tbs,
            tbs_der: tbs_der.to_vec(),
            signature_algorithm,
            signature,
        };
        crl.to_bytes()?;
        Ok(crl)
    }

    fn encode(&self) -> Result<Vec<u8>, Error> {
        build(|w| {
            w.sequence(|w| {
                w.encoded(&self.tbs_der);
                write_alg(w, &self.signature_algorithm);
                w.bit_string_value(&self.signature);
            })
        })
    }

    /// Whether the CRL lists the serial number `serial` (two's-complement
    /// bytes, as [`TbsCertificate::serial`] holds them). Numbers compare
    /// by value, so `00 05` matches `05`. It reads `tbs`, so it is only as
    /// good as `tbs` matching `tbs_der`, which [`Crl::write`] checks.
    pub fn is_revoked(&self, serial: &[u8]) -> bool {
        let serial = minimal_int(serial);
        self.tbs
            .revoked
            .iter()
            .any(|r| minimal_int(&r.serial) == serial)
    }

    /// Reads the first `X509 CRL` block of PEM text. Text after that block
    /// is not read.
    pub fn from_pem(text: &[u8]) -> Result<Crl, Error> {
        Crl::parse(&first_pem_block(text, PEM_CRL)?)
    }
}

// PEM (RFC 7468).

const PEM_BEGIN: &[u8] = b"-----BEGIN ";
const PEM_END: &[u8] = b"-----END ";
const PEM_DASHES: &[u8] = b"-----";
/// The most base64 characters one block may hold.
const MAX_PEM_CHARS: usize = MAX_PEM_DATA.div_ceil(3) * 4;

/// One PEM block: a label, such as `CERTIFICATE`, and the bytes its
/// base64 holds.
///
/// [`Wire::parse`] accepts exactly one block with at most [`MAX_PEM_FRAME`]
/// encoded bytes, including whitespace. [`pem_decode`] reads a bundle and applies per-line and decoded-data bounds.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PemBlock {
    /// The label, from the `-----BEGIN` line.
    pub label: String,
    /// The decoded bytes.
    pub data: Vec<u8>,
}

impl PemBlock {
    /// Builds a PEM block from a wire value. Refuses labels RFC 7468 does
    /// not allow, values their writer refuses, and data over [`MAX_PEM_DATA`].
    pub fn new<T: Wire>(label: &str, value: &T) -> Result<Self, Error>
    where
        Error: From<T::WriteError>,
    {
        if !valid_label(label.as_bytes()) {
            return Err(Error::Pem);
        }
        let data = value.to_bytes()?;
        if data.len() > MAX_PEM_DATA {
            return Err(Error::TooLong);
        }
        Ok(Self {
            label: label.into(),
            data,
        })
    }

    fn encode(&self) -> Result<String, Error> {
        if !valid_label(self.label.as_bytes()) {
            return Err(Error::Pem);
        }
        if self.data.len() > MAX_PEM_DATA {
            return Err(Error::TooLong);
        }
        let b64 = base64_encode(&self.data);
        let mut out = String::with_capacity(b64.len() + b64.len() / 64 + 2 * self.label.len() + 40);
        let _ = writeln!(out, "-----BEGIN {}-----", self.label);
        for line in b64.as_bytes().chunks(64) {
            out.push_str(std::str::from_utf8(line).unwrap_or_default());
            out.push('\n');
        }
        let _ = writeln!(out, "-----END {}-----", self.label);
        Ok(out)
    }
}

/// Whether `l` is a label RFC 7468 section 3 allows: printable ASCII but
/// `-`, with single spaces or hyphens between, at most [`MAX_PEM_LABEL`]
/// bytes. An empty label is allowed.
fn valid_label(l: &[u8]) -> bool {
    let labelchar = |c: u8| (0x21..=0x7e).contains(&c) && c != b'-';
    if l.len() > MAX_PEM_LABEL {
        return false;
    }
    if l.is_empty() {
        return true;
    }
    if !labelchar(l[0])
        || !labelchar(l[l.len() - 1])
        || !l.iter().all(|&c| labelchar(c) || c == b'-' || c == b' ')
    {
        return false;
    }
    l.windows(2).all(|p| labelchar(p[0]) || labelchar(p[1]))
}

/// The label of a `-----BEGIN label-----` line, which may end in spaces
/// or tabs.
fn begin_label(line: &[u8]) -> Option<&str> {
    let end = line
        .iter()
        .rposition(|&c| !matches!(c, b' ' | b'\t'))
        .map_or(0, |i| i + 1);
    let label = line[..end]
        .strip_prefix(PEM_BEGIN)?
        .strip_suffix(PEM_DASHES)?;
    valid_label(label)
        .then(|| std::str::from_utf8(label).ok())
        .flatten()
}

/// A block whose `-----BEGIN` line has been read.
#[derive(Debug)]
struct OpenBlock {
    label: String,
    /// The `-----END label-----` marker that closes it.
    marker: Vec<u8>,
    /// The base64 characters so far, without whitespace.
    chars: Vec<u8>,
}

/// What [`Scanner::step`] did.
enum Step {
    /// The text holds no complete line to read.
    Need,
    /// A line of this many bytes, newline included, was read.
    Line(usize),
    /// A block closed after this many bytes.
    Block(PemBlock, usize),
}

/// Reads PEM text a line at a time. Lines end in `\n` or `\r`, so a
/// `\r\n` ends a line and leaves an empty one (RFC 7468 section 3 allows
/// all three). Spaces, tabs, vertical tabs and form feeds are ignored in
/// base64 lines, and lines outside blocks are text and skipped.
#[derive(Debug, Default)]
struct Scanner {
    open: Option<OpenBlock>,
}

impl Scanner {
    /// Reads the next line of `b`.
    fn step(&mut self, b: &[u8]) -> Result<Step, Error> {
        let nl = b.iter().position(|&c| matches!(c, b'\n' | b'\r'));
        let Some(open) = &mut self.open else {
            let Some(n) = nl else {
                return if b.len() > MAX_PEM_LINE {
                    Err(Error::TooLong)
                } else {
                    Ok(Step::Need)
                };
            };
            if n > MAX_PEM_LINE {
                return Err(Error::TooLong);
            }
            if let Some(label) = begin_label(&b[..n]) {
                let marker = [PEM_END, label.as_bytes(), PEM_DASHES].concat();
                self.open = Some(OpenBlock {
                    label: label.to_owned(),
                    marker,
                    chars: Vec::new(),
                });
            }
            return Ok(Step::Line(n + 1));
        };
        // The end marker closes the block as soon as it is all there.
        // Anything after it on its line is text outside the block.
        if b.starts_with(&open.marker) {
            let used = open.marker.len();
            let data = base64::decode(&open.chars, Padding::Required).ok_or(Error::Pem)?;
            // The last group of four characters may hold up to two bytes
            // past the limit, which `Wire::write` would refuse.
            if data.len() > MAX_PEM_DATA {
                return Err(Error::TooLong);
            }
            let label = std::mem::take(&mut open.label);
            self.open = None;
            return Ok(Step::Block(PemBlock { label, data }, used));
        }
        let Some(n) = nl else {
            if !open.marker.starts_with(b) && b.len() > MAX_PEM_LINE {
                return Err(Error::TooLong);
            }
            return Ok(Step::Need);
        };
        if n > MAX_PEM_LINE {
            return Err(Error::TooLong);
        }
        for &c in &b[..n] {
            match c {
                b' ' | b'\t' | 0x0b | 0x0c => {}
                c if c == b'=' || base64::digit(c).is_some() => {
                    if open.chars.len() >= MAX_PEM_CHARS {
                        return Err(Error::TooLong);
                    }
                    open.chars.push(c);
                }
                _ => return Err(Error::Pem),
            }
        }
        Ok(Step::Line(n + 1))
    }
}

/// Every PEM block in `text`, in order, with the text around them
/// skipped. A block with no end line is [`Error::Pem`], and more than
/// [`MAX_PEM_BLOCKS`] blocks is [`Error::TooMany`].
pub fn pem_decode(text: &[u8]) -> Result<Vec<PemBlock>, Error> {
    let mut scanner = Scanner::default();
    let mut pos = 0;
    let mut blocks = Vec::new();
    loop {
        match scanner.step(&text[pos..])? {
            Step::Need => break,
            Step::Line(n) => pos += n,
            Step::Block(p, n) => {
                push_limited(&mut blocks, p, MAX_PEM_BLOCKS)?;
                pos += n;
            }
        }
    }
    if scanner.open.is_some() {
        return Err(Error::Pem);
    }
    Ok(blocks)
}

/// The data of the first block labeled `label` in `text`. Text after it
/// is not read, and blocks before it are not kept.
fn first_pem_block(text: &[u8], label: &str) -> Result<Vec<u8>, Error> {
    let mut scanner = Scanner::default();
    let mut pos = 0;
    loop {
        match scanner.step(text.get(pos..).unwrap_or_default())? {
            Step::Need if scanner.open.is_some() => return Err(Error::Pem),
            Step::Need => return Err(Error::NoBlock),
            Step::Line(n) => pos += n,
            Step::Block(p, _) if p.label == label => return Ok(p.data),
            Step::Block(_, n) => pos += n,
        }
    }
}

/// The most encoded bytes in one streamed PEM block, through its end marker.
///
/// This allows twice the maximum base64 size plus two maximum-length lines
/// for boundaries and whitespace. [`PemBlocks`] retains the whole block in
/// the stream buffer so any unfinished block is reported as truncation.
pub const MAX_PEM_FRAME: usize = 2 * MAX_PEM_CHARS + 2 * MAX_PEM_LINE;

impl Wire for PemBlock {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one block bounded by [`MAX_PEM_FRAME`]. An optional
    /// final LF, CR, or CRLF is accepted. Surrounding text and other blocks
    /// are refused. Decoded data is bounded by [`MAX_PEM_DATA`]. The encoded
    /// size includes whitespace. [`pem_decode`] applies per-line and
    /// decoded-data bounds.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() > MAX_PEM_FRAME {
            return Err(Error::TooLong);
        }
        if !bytes.starts_with(PEM_BEGIN) {
            return Err(Error::Pem);
        }
        let mut scanner = Scanner::default();
        let mut rest = bytes;
        loop {
            match scanner.step(rest)? {
                Step::Line(n) => {
                    if scanner.open.is_none() {
                        return Err(Error::Pem);
                    }
                    rest = rest.get(n..).ok_or(Error::Pem)?;
                }
                Step::Block(block, n) => {
                    let tail = rest.get(n..).ok_or(Error::Pem)?;
                    return if matches!(tail, b"" | b"\n" | b"\r" | b"\r\n") {
                        Ok(block)
                    } else {
                        Err(Error::Pem)
                    };
                }
                Step::Need => return Err(Error::Pem),
            }
        }
    }

    /// Appends the block as text: the `-----BEGIN` line, the base64 in lines of
    /// 64 characters, and the `-----END` line, each ending in `\n`. A
    /// label RFC 7468 does not allow is [`Error::Pem`], and data longer
    /// than [`MAX_PEM_DATA`] is [`Error::TooLong`].
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let text = self.encode()?;
        out.extend_from_slice(text.as_bytes());
        Ok(())
    }
}

/// Reads PEM blocks without holding input bytes.
///
/// Use with [`Stream<PemBlocks>`](fictionet::stdlib::codec::Stream). The buffer holds at most the larger of
/// the configured whole-block limit and [`MAX_PEM_LINE`], plus one byte to
/// refuse oversized input. Blocks are bounded by [`MAX_PEM_FRAME`], including
/// whitespace. [`pem_decode`] applies per-line and decoded-data bounds.
/// Text lines outside blocks are skipped, including the final line at EOF,
/// and obey only [`MAX_PEM_LINE`]. Partial blocks return [`fictionet::stdlib::codec::Step::Need`],
/// including at EOF, so the stream reports truncation. An end marker completes
/// an item without consuming its optional line ending. Framing errors are
/// reported once. Scan positions are relative to the unread start.
#[derive(Clone, Debug)]
pub struct PemBlocks {
    limit: usize,
    line: usize,
    searched: usize,
    label_end: Option<usize>,
}

impl PemBlocks {
    /// Creates a decoder with the whole-block limit [`MAX_PEM_FRAME`].
    pub fn new() -> Self {
        Self::with_limit(MAX_PEM_FRAME)
    }

    /// Sets the encoded block limit, clamped to [`MAX_PEM_FRAME`].
    /// Zero refuses every block. All lines obey [`MAX_PEM_LINE`]; text lines
    /// outside blocks do not count against the block limit.
    pub fn with_limit(limit: usize) -> Self {
        Self {
            limit: limit.min(MAX_PEM_FRAME),
            line: 0,
            searched: 0,
            label_end: None,
        }
    }

    /// The maximum encoded block size, through its end marker.
    pub fn limit(&self) -> usize {
        self.limit
    }

    fn reset(&mut self) {
        self.line = 0;
        self.searched = 0;
        self.label_end = None;
    }
}

impl Default for PemBlocks {
    fn default() -> Self {
        Self::new()
    }
}

impl Decode for PemBlocks {
    type Item = PemBlock;
    type Error = Error;
    const NAME: &'static str = "PEM";

    fn capacity(&self) -> usize {
        self.limit.max(MAX_PEM_LINE).saturating_add(1)
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<DecodeStep<PemBlock>, Error> {
        // Bound direct calls as well as Stream input. Do not inspect a later
        // block before returning the current item.
        let input = input.get(..self.capacity()).unwrap_or(input);
        loop {
            let rest = input.get(self.line..).ok_or(Error::Pem)?;
            if let Some(label_end) = self.label_end {
                let label = input.get(PEM_BEGIN.len()..label_end).ok_or(Error::Pem)?;
                if let Some(tail) = rest
                    .strip_prefix(PEM_END)
                    .and_then(|b| b.strip_prefix(label))
                    && tail.starts_with(PEM_DASHES)
                {
                    let marker_len = PEM_END
                        .len()
                        .saturating_add(label.len())
                        .saturating_add(PEM_DASHES.len());
                    let used = self.line.saturating_add(marker_len);
                    if used > self.limit {
                        return Err(Error::TooLong);
                    }
                    let block = <PemBlock as Wire>::parse(input.get(..used).ok_or(Error::Pem)?)?;
                    self.reset();
                    return Ok(DecodeStep::Item(block, used));
                }
            }
            let newline = input
                .get(self.searched..)
                .and_then(|b| b.iter().position(|c| matches!(c, b'\n' | b'\r')))
                .map(|n| self.searched.saturating_add(n));
            let Some(end) = newline else {
                if rest.len() > MAX_PEM_LINE
                    || (self.label_end.is_some() && input.len() > self.limit)
                {
                    return Err(Error::TooLong);
                }
                if eof && self.label_end.is_none() && !input.is_empty() {
                    self.reset();
                    return Ok(DecodeStep::Skip(input.len()));
                }
                self.searched = input.len();
                return Ok(DecodeStep::Need);
            };
            if end.saturating_sub(self.line) > MAX_PEM_LINE {
                return Err(Error::TooLong);
            }
            if self.label_end.is_none() {
                let line = input.get(..end).ok_or(Error::Pem)?;
                match begin_label(line) {
                    Some(label) => {
                        self.label_end = Some(PEM_BEGIN.len().saturating_add(label.len()))
                    }
                    None => {
                        self.reset();
                        return Ok(DecodeStep::Skip(end.saturating_add(1)));
                    }
                }
            }
            if end >= self.limit {
                return Err(Error::TooLong);
            }
            self.line = end.saturating_add(1);
            self.searched = self.line;
        }
    }
}

/// Encodes and checks equality once, keeping the decoder's error policy.
/// For signed objects, equality includes the TBS fields and their original DER.
fn encode_checked<T: PartialEq>(
    value: &T,
    encode: impl FnOnce(&T) -> Result<Vec<u8>, Error>,
    decode: impl FnOnce(&[u8]) -> Result<T, Error>,
) -> Result<Vec<u8>, Error> {
    let der = encode(value)?;
    if decode(&der)? != *value {
        return Err(Error::Unwritable);
    }
    Ok(der)
}

macro_rules! x509_wire {
    ($item:ty) => {
        x509_wire!($item, Self::decode);
    };
    ($item:ty, $decode:expr) => {
        impl Wire for $item {
            type ParseError = Error;
            type WriteError = Error;

            /// Reads one complete DER value. Refuses malformed fields,
            /// trailing bytes, and exceeded limits. See this type's docs.
            fn parse(bytes: &[u8]) -> Result<Self, Error> {
                Self::decode(bytes)
            }

            /// Appends DER. Refuses invalid fields, exceeded limits, and
            /// values that change when encoded. See this type's docs.
            /// Leaves the destination unchanged on error.
            fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
                let der = encode_checked(self, Self::encode, $decode)?;
                out.extend_from_slice(&der);
                Ok(())
            }
        }
    };
}

x509_wire!(CrlReason);
x509_wire!(CrlNumber);
x509_wire!(IssuerAltName);
x509_wire!(AuthorityInfoAccess);
x509_wire!(CrlDistributionPoints);
x509_wire!(AuthorityKeyIdentifier);
x509_wire!(SubjectKeyIdentifier);
x509_wire!(SubjectAltName);
x509_wire!(ExtendedKeyUsage);
x509_wire!(KeyUsage);
x509_wire!(BasicConstraints);
// Value's field checks keep their errors; only decoding the output maps to Unwritable.
x509_wire!(Value, |der| Value::decode(der)
    .map_err(|_| Error::Unwritable));
x509_wire!(Name);
x509_wire!(PublicKeyInfo);
x509_wire!(TbsCertificate);
x509_wire!(Certificate);
x509_wire!(TbsCertList);
x509_wire!(Crl);

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{
        AuthorityInfoAccess, AuthorityKeyIdentifier, BasicConstraints, Certificate, Crl,
        CrlDistributionPoints, CrlNumber, CrlReason, Error, ExtendedKeyUsage, ExtensionValue,
        IssuerAltName, KeyUsage, Name, PEM_CERTIFICATE, PEM_CRL, PemBlock, PublicKeyInfo,
        RevokedCertificate, SubjectAltName, SubjectKeyIdentifier, TbsCertList, TbsCertificate,
        Value,
    };

    use fictionet::stdlib::codec::Wire;
    use fictionet::stdlib::test_support::assert_write;

    /// Checks DER and PEM round trips on one input, and that a certificate
    /// or CRL whose tbs changed after reading no longer writes.
    pub fn check(data: &[u8]) {
        if let Ok(value) = Certificate::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Crl::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = TbsCertificate::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = TbsCertList::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Name::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = PublicKeyInfo::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Value::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(c) = Certificate::parse(data) {
            assert_eq!(c.to_bytes().unwrap(), data);
            let tbs = c.tbs.to_bytes().unwrap();
            assert_eq!(TbsCertificate::parse(&tbs).unwrap(), c.tbs);
            let _ = (
                c.tbs.subject.to_string(),
                c.tbs.issuer.to_string(),
                c.tbs.validity.contains(0),
            );
            let pem = PemBlock::new(PEM_CERTIFICATE, &c)
                .unwrap()
                .to_bytes()
                .unwrap();
            assert_eq!(Certificate::from_pem(&pem).unwrap(), c);
            for x in &c.tbs.extensions {
                check_extension_value(&x.value);
            }
            // A tbs changed after reading no longer matches the bytes.
            let mut changed = c.clone();
            changed.tbs.serial.push(0);
            assert_eq!(changed.to_bytes(), Err(Error::Unwritable));
        }
        if let Ok(c) = Crl::parse(data) {
            assert_eq!(c.to_bytes().unwrap(), data);
            let tbs = c.tbs.to_bytes().unwrap();
            assert_eq!(TbsCertList::parse(&tbs).unwrap(), c.tbs);
            let _ = c.tbs.issuer.to_string();
            for x in c
                .tbs
                .extensions
                .iter()
                .chain(c.tbs.revoked.iter().flat_map(|r| &r.extensions))
            {
                check_extension_value(&x.value);
            }
            if let Some(r) = c.tbs.revoked.first() {
                assert!(c.is_revoked(&r.serial));
            }
            let pem = PemBlock::new(PEM_CRL, &c).unwrap().to_bytes().unwrap();
            assert_eq!(Crl::from_pem(&pem).unwrap(), c);
            let mut changed = c.clone();
            let date = changed.tbs.this_update.clone();
            changed.tbs.revoked.push(RevokedCertificate {
                serial: vec![1],
                revocation_date: date,
                extensions: Vec::new(),
            });
            assert_eq!(changed.to_bytes(), Err(Error::Unwritable));
        }
        if let Ok(n) = Name::parse(data) {
            assert_eq!(Name::parse(&n.to_bytes().unwrap()).unwrap(), n);
            let _ = n.to_string();
        }
        check_extension_value(data);
    }

    /// Checks extension parsing, writing, and extension bytes.
    pub fn round_trip<T: ExtensionValue + PartialEq + std::fmt::Debug>(data: &[u8]) {
        if let Ok(value) = T::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(v) = T::parse(data) {
            let der = v.to_bytes().unwrap();
            assert_eq!(T::parse(&der).unwrap(), v);
            assert_eq!(v.to_extension(true).unwrap().value, der);
        }
    }

    /// Checks each supported typed extension.
    pub fn check_extension_value(data: &[u8]) {
        round_trip::<BasicConstraints>(data);
        round_trip::<KeyUsage>(data);
        round_trip::<ExtendedKeyUsage>(data);
        round_trip::<SubjectAltName>(data);
        round_trip::<SubjectKeyIdentifier>(data);
        round_trip::<AuthorityKeyIdentifier>(data);
        round_trip::<CrlDistributionPoints>(data);
        round_trip::<AuthorityInfoAccess>(data);
        round_trip::<IssuerAltName>(data);
        round_trip::<CrlNumber>(data);
        round_trip::<CrlReason>(data);
    }
}

