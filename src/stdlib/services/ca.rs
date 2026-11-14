//! Certificate authorities for simulated TLS sites.
//!
//! Keys and serial numbers come from the run's seeded randomness. A root
//! made by [`Ca::new`] is valid from 2000 through 2100. Leaf validity is
//! chosen by the world, independently of the host's clock. The keys are
//! the ones [`keys`](super::keys) makes.

use std::sync::Arc;

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::layer::Budget;
use fictionet::stdlib::protocols::asn1::{BitString, Oid, StringKind, Writer};
use fictionet::stdlib::services::keys::{Key, KeyKind};
use fictionet::stdlib::{protocols::x509, services::tls};
use fictionet::Error;
use p256::ecdsa::signature::Signer;
use rsa::pkcs1::EncodeRsaPublicKey;
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};
use x509::{ExtensionValue, oid};

/// The DER NULL element used for RSA algorithm parameters.
const NULL_PARAMETERS: &[u8] = &[0x05, 0x00];

/// A certificate authority and its signing key.
pub struct Ca {
    certificate: x509::Certificate,
    key: Key,
}

/// A server certificate chain, key, and validity interval.
pub struct Leaf {
    /// The leaf followed by its issuing CAs.
    pub chain: Vec<CertificateDer<'static>>,
    /// The leaf's private key.
    pub key: PrivateKeyDer<'static>,
    /// The dates supplied when the leaf was issued.
    pub validity: x509::Validity,
}

fn id(bytes: &[u8]) -> Oid {
    Oid::from_contents(bytes).expect("a certificate algorithm identifier")
}

/// The signature algorithm a certificate signed by `key` names.
fn algorithm(key: &Key) -> x509::AlgorithmIdentifier {
    match key {
        Key::P256(_) => x509::AlgorithmIdentifier {
            oid: id(oid::ECDSA_WITH_SHA256),
            parameters: None,
        },
        Key::P384(_) => x509::AlgorithmIdentifier {
            oid: id(oid::ECDSA_WITH_SHA384),
            parameters: None,
        },
        // RFC 4055 section 5: RSA signature parameters are NULL.
        Key::Rsa(_) => x509::AlgorithmIdentifier {
            oid: id(oid::SHA256_WITH_RSA),
            parameters: Some(NULL_PARAMETERS.to_vec()),
        },
        // RFC 8410 section 3: Ed25519 parameters are absent.
        Key::Ed25519(_) => x509::AlgorithmIdentifier {
            oid: id(oid::ED25519),
            parameters: None,
        },
    }
}

/// The subject public key info: the algorithm with its parameters, and
/// the key in that algorithm's own encoding.
fn public_key_info(key: &Key) -> x509::PublicKeyInfo {
    let (algorithm, key) = match key {
        Key::P256(k) => (
            x509::AlgorithmIdentifier {
                oid: id(oid::EC_PUBLIC_KEY),
                parameters: Some(curve_parameters(oid::PRIME256V1)),
            },
            k.verifying_key().to_sec1_point(false).as_bytes().to_vec(),
        ),
        Key::P384(k) => (
            x509::AlgorithmIdentifier {
                oid: id(oid::EC_PUBLIC_KEY),
                parameters: Some(curve_parameters(oid::SECP384R1)),
            },
            k.verifying_key().to_sec1_point(false).as_bytes().to_vec(),
        ),
        // RFC 4055 section 1.2: the algorithm is rsaEncryption with NULL
        // parameters, and the key is the DER of RSAPublicKey.
        Key::Rsa(k) => (
            x509::AlgorithmIdentifier {
                oid: id(oid::RSA_ENCRYPTION),
                parameters: Some(NULL_PARAMETERS.to_vec()),
            },
            k.to_public_key()
                .to_pkcs1_der()
                .expect("an RSA public key encodes")
                .as_bytes()
                .to_vec(),
        ),
        // RFC 8410 section 4: the key is the 32 public key octets.
        Key::Ed25519(k) => (
            x509::AlgorithmIdentifier {
                oid: id(oid::ED25519),
                parameters: None,
            },
            k.public_key().to_vec(),
        ),
    };
    x509::PublicKeyInfo {
        algorithm,
        key: BitString::new(key, 0).expect("a public key is whole bytes"),
    }
}

/// The private key as a PKCS#8 document, for PEM text.
fn document(key: &Key) -> Result<p256::pkcs8::SecretDocument, Error> {
    Ok(p256::pkcs8::SecretDocument::try_from(
        key.to_pkcs8().as_slice(),
    )?)
}

/// The DER of a named-curve parameter: the curve's object identifier.
fn curve_parameters(curve: &[u8]) -> Vec<u8> {
    let mut writer = Writer::new();
    writer.oid(&id(curve));
    writer.finish().expect("a certificate curve identifier")
}

fn subject(cn: &str) -> x509::Name {
    let mut name = x509::Name::default();
    name.push(
        id(oid::COMMON_NAME),
        x509::Value::Text {
            kind: StringKind::Utf8,
            text: cn.chars().take(64).collect(),
        },
    );
    name
}

fn tbs(fcx: &Cx, key: &Key, name: x509::Name, validity: x509::Validity) -> x509::TbsCertificate {
    let mut serial = vec![0; 16];
    fcx.fill_random(&mut serial);
    serial[0] = (serial[0] & 0x7f) | 1;
    x509::TbsCertificate {
        version: x509::Version::V3,
        serial,
        signature: algorithm(key),
        issuer: name.clone(),
        validity,
        subject: name,
        public_key: public_key_info(key),
        issuer_unique_id: None,
        subject_unique_id: None,
        extensions: Vec::new(),
    }
}

fn sign(key: &Key, tbs: x509::TbsCertificate) -> Result<x509::Certificate, Error> {
    let bytes = tbs.to_bytes()?;
    let signature = match key {
        Key::P256(key) => {
            let signature: p256::ecdsa::Signature = key.sign(&bytes);
            signature.to_der().as_bytes().to_vec()
        }
        Key::P384(key) => {
            let signature: p384::ecdsa::Signature = key.sign(&bytes);
            signature.to_der().as_bytes().to_vec()
        }
        Key::Rsa(key) => {
            // RSASSA-PKCS1-v1_5 over the SHA-256 of the signed bytes.
            let hash = ring::digest::digest(&ring::digest::SHA256, &bytes);
            key.sign(rsa::Pkcs1v15Sign::new::<rsa::sha2::Sha256>(), hash.as_ref())?
        }
        // RFC 8410 section 6: the 64-byte Ed25519 signature of the signed bytes.
        Key::Ed25519(key) => key.sign(&bytes),
    };
    Ok(x509::Certificate::assemble(
        &bytes,
        algorithm(key),
        BitString::new(signature, 0)?,
    )?)
}

/// A key that signs certificates, the primitive under [`Ca`]. A world
/// reaches for it only when it must build a certificate chain field by
/// field, such as a look-alike enterprise CA whose exact subject names,
/// extensions and criticality a sandboxed client should recognize. For an
/// ordinary simulated site, [`Ca`] is simpler.
///
/// Keys and signatures are deterministic in `fcx`'s seed, so a seeded run
/// makes the same chain every time.
pub struct SigningKey(Key);

impl SigningKey {
    /// Generates a key of `kind` from `fcx`'s randomness.
    pub fn generate(fcx: &Cx, kind: KeyKind) -> SigningKey {
        SigningKey(fcx.with_entropy(|entropy| Key::generate(entropy, kind)))
    }

    /// The signature algorithm this key signs with, for a certificate's
    /// `signature` field (which must match, or signing fails).
    pub fn algorithm(&self) -> x509::AlgorithmIdentifier {
        algorithm(&self.0)
    }

    /// The subject public key info to put in a certificate this key is for.
    pub fn public_key_info(&self) -> x509::PublicKeyInfo {
        public_key_info(&self.0)
    }

    /// The subject (and, from the issuer's key, authority) key identifier:
    /// the SHA-1 of the subject public key, as issuers compute it.
    pub fn key_identifier(&self) -> Vec<u8> {
        ring::digest::digest(
            &ring::digest::SHA1_FOR_LEGACY_USE_ONLY,
            self.public_key_info().key.bytes(),
        )
        .as_ref()
        .to_vec()
    }

    /// Signs `tbs` with this key and assembles the certificate. The caller
    /// sets every field, including `tbs.signature`, which must be
    /// [`algorithm`](Self::algorithm). No extension is added or changed.
    pub fn sign(&self, tbs: x509::TbsCertificate) -> Result<x509::Certificate, Error> {
        sign(&self.0, tbs)
    }

    /// The private key as PKCS#8 DER, for a server configuration.
    pub fn private_key_der(&self) -> Result<PrivatePkcs8KeyDer<'static>, Error> {
        Ok(PrivatePkcs8KeyDer::from(self.0.to_pkcs8()))
    }
}

impl Ca {
    /// Makes a self-signed root with a key from `fcx`.
    pub fn new(fcx: &Cx, common_name: &str) -> Result<Self, Error> {
        Self::self_signed(
            fcx,
            subject(common_name),
            x509::Validity {
                not_before: x509::Time::from_unix(946684800)?,
                not_after: x509::Time::from_unix(4102444800)?,
            },
            None,
            KeyKind::P256,
        )
    }

    /// Makes a self-signed CA with the given subject, validity, path length, and key type.
    pub fn self_signed(
        fcx: &Cx,
        subject: x509::Name,
        validity: x509::Validity,
        path_len: Option<u64>,
        kind: KeyKind,
    ) -> Result<Self, Error> {
        let key = SigningKey::generate(fcx, kind).0;
        let mut tbs = tbs(fcx, &key, subject, validity);
        let mut identifier = vec![0; 20];
        fcx.fill_random(&mut identifier);
        tbs.extensions = vec![
            x509::SubjectKeyIdentifier(identifier).to_extension(false)?,
            x509::BasicConstraints { ca: true, path_len }.to_extension(true)?,
            x509::KeyUsage(x509::KeyUsage::KEY_CERT_SIGN | x509::KeyUsage::CRL_SIGN)
                .to_extension(true)?,
        ];
        let certificate = sign(&key, tbs)?;
        Ok(Self { certificate, key })
    }

    /// Reads a CA certificate and its PKCS#8 P-256, P-384, Ed25519, or RSA key from PEM text.
    /// Fails if the certificate is not a CA or its public key differs.
    pub fn from_pem(cert_pem: &str, key_pem: &str) -> Result<Self, Error> {
        let certificate = x509::Certificate::from_pem(cert_pem.as_bytes())?;
        let (label, document) = p256::pkcs8::SecretDocument::from_pem(key_pem)?;
        if label != "PRIVATE KEY" {
            return Err(Error::msg("a CA key must be a PKCS#8 PRIVATE KEY"));
        }
        let key = Key::from_pkcs8(document.as_bytes())?;
        let public_key = public_key_info(&key);
        if !certificate
            .tbs
            .get::<x509::BasicConstraints>()?
            .is_some_and(|c| c.ca)
            || certificate.tbs.public_key != public_key
        {
            return Err(Error::msg("CA certificate and key do not match"));
        }
        Ok(Self { certificate, key })
    }

    /// The CA certificate as PEM text.
    pub fn cert_pem(&self) -> String {
        String::from_utf8(
            x509::PemBlock::new("CERTIFICATE", &self.certificate)
                .unwrap()
                .to_bytes()
                .unwrap(),
        )
        .unwrap()
    }

    /// The private signing key as PKCS#8 PEM text, for worlds that persist a CA.
    pub fn key_pem(&self) -> String {
        document(&self.key)
            .unwrap()
            .to_pem("PRIVATE KEY", p256::pkcs8::LineEnding::LF)
            .unwrap()
            .to_string()
    }

    /// The CA certificate as DER bytes.
    pub fn cert_der(&self) -> CertificateDer<'static> {
        self.certificate.to_bytes().unwrap().into()
    }

    /// Issues a server leaf for DNS names and textual IP addresses.
    pub fn issue(&self, fcx: &Cx, names: &[&str], validity: x509::Validity) -> Result<Leaf, Error> {
        let cn = names
            .first()
            .ok_or_else(|| Error::msg("a leaf needs at least one name"))?;
        let key = SigningKey::generate(fcx, KeyKind::P256).0;
        let mut tbs = tbs(fcx, &key, subject(cn), validity.clone());
        let names = x509::SubjectAltName(
            names
                .iter()
                .map(|name| x509::GeneralName::from_host(name))
                .collect(),
        );
        tbs.extensions = vec![
            x509::BasicConstraints {
                ca: false,
                path_len: None,
            }
            .to_extension(true)?,
            names.to_extension(false)?,
            x509::ExtendedKeyUsage(vec![id(oid::SERVER_AUTH)]).to_extension(false)?,
        ];
        let cert = self.sign(tbs)?;
        Ok(Leaf {
            chain: vec![cert.to_bytes()?.into(), self.cert_der()],
            key: PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(key.to_pkcs8())),
            validity,
        })
    }

    /// Sets the issuer and signature algorithm, then signs a certificate.
    pub fn sign(&self, mut tbs: x509::TbsCertificate) -> Result<x509::Certificate, Error> {
        if tbs.extension(oid::AUTHORITY_KEY_IDENTIFIER).is_none()
            && let Some(identifier) = self.certificate.tbs.get::<x509::SubjectKeyIdentifier>()?
        {
            tbs.extensions.push(
                x509::AuthorityKeyIdentifier {
                    key_id: Some(identifier.0),
                    issuer: None,
                    serial: None,
                }
                .to_extension(false)?,
            );
        }
        tbs.issuer = self.certificate.tbs.subject.clone();
        tbs.signature = algorithm(&self.key);
        sign(&self.key, tbs)
    }
}

impl Leaf {
    /// The issued certificate and key for any TLS implementation.
    pub fn certified_key(self) -> Arc<tls::CertifiedKey> {
        Arc::new(tls::CertifiedKey {
            chain: self.chain,
            key: self.key,
        })
    }

    /// Builds a TLS server configuration with the
    /// [`session_store`](tls::session_store) its connections share, paid
    /// for from `sessions`, the budget of whatever keeps it. Each
    /// connection's [`run_state`](tls::run_state) supplies its clock and
    /// randomness.
    pub fn server_config(self, sessions: &Budget) -> Result<tls::SelectedConfig, Error> {
        let config = tls::config_builder()
            .with_safe_default_protocol_versions()?
            .with_no_client_auth()
            .with_single_cert(self.chain, self.key)?;
        Ok(tls::SelectedConfig {
            config: Arc::new(config),
            sessions: Some(tls::session_store(sessions)?),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

}
