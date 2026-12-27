use fictionet_proto_json::Limits;

use crate::indexed::object;
use crate::json::member_eq;
use crate::{Base64Url, Error, JsonBase64, JsonObject};

/// Raw Ed25519 public key octets.
pub const PUBLIC_KEY_BYTES: usize = 32;
/// Raw Ed25519 private seed octets.
pub const PRIVATE_KEY_BYTES: usize = 32;
/// The base64url size of an Ed25519 key or SHA-256 digest.
pub const ENCODED_KEY_BYTES: usize = 43;
/// Size of the UTF-8 RFC 7638 canonical form for an Ed25519 OKP key.
pub const THUMBPRINT_INPUT_BYTES: usize = 79;
/// Size of an `AAuth` Ed25519 public JWK emitted by this codec.
pub const PUBLIC_JWK_BYTES: usize = 95;

const PREFIX: [u8; 34] = *b"{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"";
const JWK_SUFFIX: [u8; 18] = *b"\",\"alg\":\"Ed25519\"}";

/// The Ed25519 public key carried by an OKP JWK.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PublicJwk {
    /// Compressed public key.
    pub x: [u8; PUBLIC_KEY_BYTES],
}

/// Key material from an OKP JWK. The private value, when present, is a seed.
pub struct Jwk {
    /// Public part.
    pub public: PublicJwk,
    /// Private seed, if the JWK contains one.
    pub d: Option<[u8; PRIVATE_KEY_BYTES]>,
}

/// SHA-256 interface for RFC 7638 thumbprints.
pub trait Sha256 {
    /// SHA-256 digest of the input octets.
    fn digest(input: &[u8]) -> [u8; PUBLIC_KEY_BYTES];
}

fn decode_key<B: Base64Url, J: JsonObject>(
    doc: &J,
    source: &[u8],
    value: usize,
) -> Result<[u8; PUBLIC_KEY_BYTES], Error> {
    let mut text = [0; ENCODED_KEY_BYTES];
    let written = doc.copy_text(source, value, &mut text)?;
    if written != ENCODED_KEY_BYTES {
        return Err(Error::Key);
    }
    let mut key = [0; PUBLIC_KEY_BYTES];
    let len = B::decode(&text, &mut key)?;
    if len != PUBLIC_KEY_BYTES {
        return Err(Error::Key);
    }
    Ok(key)
}

/// RFC 7517 §4.3 says `use` and `key_ops` should not be used together and
/// must agree when they are. This codec refuses a key that has both.
fn key_use<J: JsonObject>(doc: &J, source: &[u8]) -> Result<(), Error> {
    let Some(_use) = doc.member(source, b"use") else {
        return Ok(());
    };
    let Some(_operations) = doc.member(source, b"key_ops") else {
        return Ok(());
    };
    Err(Error::Key)
}

fn public_members<B: Base64Url, J: JsonObject>(doc: &J, source: &[u8]) -> Result<PublicJwk, Error> {
    key_use(doc, source)?;
    if !member_eq(doc, source, b"alg", b"Ed25519") {
        return Err(Error::Algorithm);
    }
    if !member_eq(doc, source, b"kty", b"OKP") {
        return Err(Error::Key);
    }
    if !member_eq(doc, source, b"crv", b"Ed25519") {
        return Err(Error::Key);
    }
    let Some(value) = doc.member(source, b"x") else {
        return Err(Error::Key);
    };
    Ok(PublicJwk {
        x: decode_key::<B, J>(doc, source, value)?,
    })
}

/// Reads public or private key material from a parsed JWK object.
fn key_members<B: Base64Url, J: JsonObject>(doc: &J, source: &[u8]) -> Result<Jwk, Error> {
    let public = public_members::<B, J>(doc, source)?;
    let d = match doc.member(source, b"d") {
        None => None,
        Some(value) => Some(decode_key::<B, J>(doc, source, value)?),
    };
    Ok(Jwk { public, d })
}

/// Reads a public key from a parsed JWK object that has no private seed.
fn public_key_members<B: Base64Url, J: JsonObject>(
    doc: &J,
    source: &[u8],
) -> Result<PublicJwk, Error> {
    if let Some(_value) = doc.member(source, b"d") {
        return Err(Error::Key);
    }
    public_members::<B, J>(doc, source)
}

/// Parses public or private key material from an `AAuth`-profile Ed25519 JWK.
/// The application supplies the key provenance and any private-key
/// consistency checks it requires.
///
/// # Errors
///
/// Returns an error for invalid JSON, algorithm, key type, curve or octets.
pub fn decode_jwk<const VALUES: usize>(source: &[u8], limits: Limits) -> Result<Jwk, Error> {
    let doc = object::<VALUES>(source, limits)?;
    key_members::<JsonBase64, _>(&doc, source)
}

/// Parses a public `AAuth`-profile Ed25519 JWK.
///
/// # Errors
///
/// Returns an error for invalid key material or the presence of a private seed.
pub fn decode_public_jwk<const VALUES: usize>(
    source: &[u8],
    limits: Limits,
) -> Result<PublicJwk, Error> {
    let doc = object::<VALUES>(source, limits)?;
    public_key_members::<JsonBase64, _>(&doc, source)
}

fn write_key_members<B: Base64Url>(key: &PublicJwk, output: &mut [u8]) -> Result<(), Error> {
    output[..34].copy_from_slice(&PREFIX);
    let written = B::encode(&key.x, &mut output[34..77])?;
    if written != ENCODED_KEY_BYTES {
        return Err(Error::Key);
    }
    Ok(())
}

/// Emits the required public `AAuth` JWK members, including its algorithm.
///
/// # Errors
///
/// Returns an error if the supplied base64url implementation fails.
pub fn encode_public_jwk<B: Base64Url>(
    key: &PublicJwk,
    output: &mut [u8; PUBLIC_JWK_BYTES],
) -> Result<(), Error> {
    write_key_members::<B>(key, output)?;
    output[77..].copy_from_slice(&JWK_SUFFIX);
    Ok(())
}

/// Emits the UTF-8 JSON input to the RFC 7638 hash, with only the required
/// public members serialized in lexicographic order.
///
/// # Errors
///
/// Returns an error if the supplied base64url implementation fails.
pub fn thumbprint_input<B: Base64Url>(
    key: &PublicJwk,
    output: &mut [u8; THUMBPRINT_INPUT_BYTES],
) -> Result<(), Error> {
    write_key_members::<B>(key, output)?;
    output[77] = b'"';
    output[78] = b'}';
    Ok(())
}

/// Emits the unpadded base64url SHA-256 thumbprint of the public JWK.
///
/// # Errors
///
/// Returns an error if the supplied base64url implementation fails.
pub fn thumbprint<B: Base64Url, H: Sha256>(
    key: &PublicJwk,
    output: &mut [u8; ENCODED_KEY_BYTES],
) -> Result<(), Error> {
    let mut input = [0; THUMBPRINT_INPUT_BYTES];
    thumbprint_input::<B>(key, &mut input)?;
    let digest = H::digest(&input);
    let written = B::encode(&digest, output)?;
    if written != ENCODED_KEY_BYTES {
        return Err(Error::Key);
    }
    Ok(())
}
