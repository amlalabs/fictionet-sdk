//! The little X.509 and key handling the conformance server needs: the
//! subject public key of a peer certificate, and key files in PEM.

use fictionet_crypto::{
    EcdsaP256Sha256, EcdsaP384Sha384, Ed25519, RsaPssSha256, RsaPssSha384, RsaPssSha512, Signature,
};
use rustls::pki_types::pem::PemObject;
use rustls::pki_types::{CertificateDer, PrivateKeyDer};

const RSA: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];
const EC: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];
const P256: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];
const P384: &[u8] = &[0x2b, 0x81, 0x04, 0x00, 0x22];
const ED25519: &[u8] = &[0x2b, 0x65, 0x70];

/// One DER element: its tag, its contents and what follows it.
fn element(bytes: &[u8]) -> Option<(u8, &[u8], &[u8])> {
    let (&tag, rest) = bytes.split_first()?;
    let (&first, rest) = rest.split_first()?;
    let (length, rest) = if first < 0x80 {
        (usize::from(first), rest)
    } else {
        let count = usize::from(first & 0x7f);
        if count == 0 || count > 4 || rest.len() < count {
            return None;
        }
        let length = rest[..count]
            .iter()
            .fold(0usize, |length, byte| (length << 8) | usize::from(*byte));
        (length, &rest[count..])
    };
    if rest.len() < length {
        return None;
    }
    Some((tag, &rest[..length], &rest[length..]))
}

/// A certificate's public key, by algorithm.
#[derive(Debug, PartialEq, Eq)]
pub enum PublicKey {
    /// An rsaEncryption key: the DER `RSAPublicKey`.
    Rsa(Vec<u8>),
    /// A P-256 point, SEC1 encoded.
    P256(Vec<u8>),
    /// A P-384 point, SEC1 encoded.
    P384(Vec<u8>),
    /// An Ed25519 key.
    Ed25519(Vec<u8>),
    /// Any other algorithm.
    Other,
}

/// The subject public key of a DER certificate, or `None` when the
/// certificate does not decode (RFC 5280 section 4.1).
pub fn public_key(certificate: &[u8]) -> Option<PublicKey> {
    let (0x30, certificate, _) = element(certificate)? else {
        return None;
    };
    let (0x30, tbs, _) = element(certificate)? else {
        return None;
    };
    let mut rest = tbs;
    let (tag, _, after) = element(rest)?;
    if tag == 0xa0 {
        rest = after;
    }
    // serialNumber, signature, issuer, validity, subject.
    for _ in 0..5 {
        rest = element(rest)?.2;
    }
    let (0x30, info, _) = element(rest)? else {
        return None;
    };
    let (0x30, algorithm, after) = element(info)? else {
        return None;
    };
    let (0x03, bits, _) = element(after)? else {
        return None;
    };
    let (&0, key) = bits.split_first()? else {
        return None;
    };
    let (0x06, oid, parameters) = element(algorithm)? else {
        return None;
    };
    let key = key.to_vec();
    Some(if oid == RSA {
        PublicKey::Rsa(key)
    } else if oid == ED25519 {
        PublicKey::Ed25519(key)
    } else if oid == EC {
        match element(parameters) {
            Some((0x06, P256, _)) => PublicKey::P256(key),
            Some((0x06, P384, _)) => PublicKey::P384(key),
            _ => PublicKey::Other,
        }
    } else {
        PublicKey::Other
    })
}

/// Why a `CertificateVerify` signature was refused.
#[derive(Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The scheme does not fit the certificate's key (RFC 8446 section 4.4.3).
    Mismatch,
    /// The signature does not verify.
    Invalid,
}

/// Check a TLS 1.3 `CertificateVerify` signature with main's
/// `fictionet_crypto` (RFC 8446 section 4.4.3).
pub fn verify(
    key: &PublicKey,
    scheme: u16,
    message: &[u8],
    signature: &[u8],
) -> Result<(), Refusal> {
    let checked = match (scheme, key) {
        (0x0403, PublicKey::P256(public)) => EcdsaP256Sha256::verify(public, message, signature),
        (0x0503, PublicKey::P384(public)) => EcdsaP384Sha384::verify(public, message, signature),
        (0x0807, PublicKey::Ed25519(public)) => Ed25519::verify(public, message, signature),
        (0x0804, PublicKey::Rsa(public)) => RsaPssSha256::verify(public, message, signature),
        (0x0805, PublicKey::Rsa(public)) => RsaPssSha384::verify(public, message, signature),
        (0x0806, PublicKey::Rsa(public)) => RsaPssSha512::verify(public, message, signature),
        _ => return Err(Refusal::Mismatch),
    };
    checked.map_err(|_| Refusal::Invalid)
}

/// The certificate chain in a PEM file, leaf first.
pub fn chain(path: &str) -> Vec<Vec<u8>> {
    CertificateDer::pem_file_iter(path)
        .unwrap_or_else(|error| panic!("{path}: {error}"))
        .map(|certificate| certificate.unwrap().to_vec())
        .collect()
}

/// The private key in a PEM file, as PKCS#8 or PKCS#1 DER. A SEC1 EC key
/// is wrapped in PKCS#8 (RFC 5915 section 3, RFC 5208 section 5), the
/// only EC form ring takes.
pub fn private_key(path: &str) -> Vec<u8> {
    let key = PrivateKeyDer::from_pem_file(path).unwrap_or_else(|error| panic!("{path}: {error}"));
    match key {
        PrivateKeyDer::Pkcs8(key) => key.secret_pkcs8_der().to_vec(),
        PrivateKeyDer::Pkcs1(key) => key.secret_pkcs1_der().to_vec(),
        PrivateKeyDer::Sec1(key) => wrap_sec1(key.secret_sec1_der()),
        _ => panic!("{path}: unsupported key"),
    }
}

fn encode(tag: u8, contents: &[u8]) -> Vec<u8> {
    let mut out = vec![tag];
    let length = contents.len();
    if length < 0x80 {
        out.push(u8::try_from(length).unwrap());
    } else {
        let bytes = u32::try_from(length).unwrap().to_be_bytes();
        let skip = bytes.iter().take_while(|byte| **byte == 0).count();
        out.push(0x80 | u8::try_from(4 - skip).unwrap());
        out.extend_from_slice(&bytes[skip..]);
    }
    out.extend_from_slice(contents);
    out
}

fn wrap_sec1(sec1: &[u8]) -> Vec<u8> {
    // ECPrivateKey: version, privateKey, [0] parameters, [1] publicKey.
    let (_, body, _) = element(sec1).expect("SEC1 key");
    let mut rest = element(body).expect("version").2;
    rest = element(rest).expect("private key").2;
    let mut curve = None;
    while let Some((tag, contents, after)) = element(rest) {
        if tag == 0xa0 {
            curve = Some(contents.to_vec());
        }
        rest = after;
    }
    let curve = curve.expect("SEC1 key names its curve");
    let mut algorithm = encode(0x06, EC);
    algorithm.extend_from_slice(&curve);
    let mut info = encode(0x02, &[0]);
    info.extend_from_slice(&encode(0x30, &algorithm));
    info.extend_from_slice(&encode(0x04, sec1));
    encode(0x30, &info)
}
