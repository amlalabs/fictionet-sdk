//! Buffer-oriented JOSE for the fully specified Ed25519 algorithm.

#![no_std]
// Option's question mark and Result::map_or have no Aeneas definitions.
#![allow(clippy::question_mark, clippy::option_if_let_else)]

mod compact;
mod indexed;
mod json;
mod jwk;
mod jwt;
mod uri;

pub use compact::{
    Base64Url, Compact, DecodedJws, SIGNATURE_BYTES, decode_jws, encode_jws, encode_signing_input,
};
pub use fictionet_proto_json::Limits as JsonLimits;
pub use indexed::JsonBase64;
pub use json::{JsonObject, Kind, Span, Value};
pub use jwk::{
    ENCODED_KEY_BYTES, Jwk, PRIVATE_KEY_BYTES, PUBLIC_JWK_BYTES, PUBLIC_KEY_BYTES, PublicJwk,
    Sha256, THUMBPRINT_INPUT_BYTES, decode_jwk, decode_public_jwk, encode_public_jwk, thumbprint,
    thumbprint_input,
};
pub use jwt::{
    Recipient, RegisteredClaims, Verification, VerifiedJwt, VerifyEd25519, Workspace, check_header,
    parse_claims, validate_claims, verify_jws, verify_jwt,
};
pub use uri::{is_uri, string_or_uri};

/// A wire or buffer failure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// The token does not have exactly two compact delimiters.
    Compact,
    /// A segment is not canonical unpadded base64url.
    Base64,
    /// An output buffer or configured input capacity is too small.
    Capacity,
    /// The Ed25519 signature has the wrong size.
    Signature,
    /// A JSON object or member has an invalid shape.
    Json,
    /// The protected header or key does not name Ed25519.
    Algorithm,
    /// The protected type does not match the expected type.
    Type,
    /// The header names an unsupported critical extension.
    Critical,
    /// The key is not a public Ed25519 OKP key.
    Key,
    /// A present `aud` claim does not identify the recipient.
    Audience,
    /// The current time is not before the `exp` claim.
    Expired,
    /// The current time is before the `nbf` claim.
    NotYetValid,
    /// A `StringOrURI` claim contains `:` and is not a URI.
    Uri,
}
