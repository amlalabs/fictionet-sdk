use fictionet_proto_json::Order;

use crate::indexed::IndexedParser;
use crate::json::{ParseObject, member_eq};
use crate::uri::string_or_uri;
use crate::{
    Base64Url, Error, JsonBase64, JsonLimits, JsonObject, Kind, PUBLIC_KEY_BYTES, SIGNATURE_BYTES,
    Span, Value, decode_jws,
};

/// Capacity-bounded Ed25519 verification supplied by the caller.
///
/// This operation must implement the `PureEdDSA` verification contract with
/// the RFC 8032 Ed25519 parameters.
pub trait VerifyEd25519 {
    /// Returns whether this signature is valid for the supplied key and message.
    fn verify(
        public_key: &[u8; PUBLIC_KEY_BYTES],
        message: &[u8],
        signature: &[u8; SIGNATURE_BYTES],
    ) -> Verification;
}

/// The signature verifier's result.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verification {
    /// The signature verified.
    Valid,
    /// The signature failed verification.
    Invalid,
}

/// Checks an already parsed protected header against a caller-selected JWT type.
///
/// Both the algorithm and the explicit type are compared exactly.
/// This profile has no critical extensions, uses base64url payloads and
/// has no nested content (`cty`).
///
/// # Errors
///
/// Returns an error if the algorithm, type or extensions are unsupported.
pub fn check_header<J: JsonObject>(
    doc: &J,
    source: &[u8],
    expected_type: &[u8],
) -> Result<(), Error> {
    if !member_eq(doc, source, b"alg", b"Ed25519") {
        return Err(Error::Algorithm);
    }
    if expected_type.is_empty() {
        return Err(Error::Type);
    }
    if !member_eq(doc, source, b"typ", expected_type) {
        return Err(Error::Type);
    }
    if let Some(_value) = doc.member(source, b"crit") {
        return Err(Error::Critical);
    }
    if let Some(_value) = doc.member(source, b"b64") {
        return Err(Error::Critical);
    }
    // RFC 7519 §§5.2 and 7.2 step 8: a `cty` names the content of a nested
    // JWT, which this profile does not process.
    if let Some(_value) = doc.member(source, b"cty") {
        return Err(Error::Type);
    }
    Ok(())
}

/// Source spans of registered JWT claim values. Missing claims are allowed; applications
/// decide which claims to require and when a value is acceptable.
#[derive(Clone, Copy, Debug)]
pub struct RegisteredClaims {
    /// Issuer string.
    pub iss: Option<Span>,
    /// Subject string.
    pub sub: Option<Span>,
    /// Audience string or array of strings.
    pub aud: Option<Span>,
    /// Expiration `NumericDate`.
    pub exp: Option<Span>,
    /// Not-before `NumericDate`.
    pub nbf: Option<Span>,
    /// Issued-at `NumericDate`.
    pub iat: Option<Span>,
    /// JWT identifier string.
    pub jti: Option<Span>,
}

fn optional_string<J: JsonObject>(
    doc: &J,
    source: &[u8],
    key: &[u8],
) -> Result<Option<Span>, Error> {
    let Some(value) = doc.member(source, key) else {
        return Ok(None);
    };
    match doc.kind(value) {
        Kind::String => Ok(Some(doc.span(value))),
        _ => Err(Error::Json),
    }
}

fn optional_date<J: JsonObject>(doc: &J, source: &[u8], key: &[u8]) -> Result<Option<Span>, Error> {
    let Some(value) = doc.member(source, key) else {
        return Ok(None);
    };
    match doc.kind(value) {
        Kind::Number => Ok(Some(doc.span(value))),
        _ => Err(Error::Json),
    }
}

fn audience<J: JsonObject>(doc: &J, source: &[u8]) -> Result<Option<Span>, Error> {
    let Some(value) = doc.member(source, b"aud") else {
        return Ok(None);
    };
    match doc.kind(value) {
        Kind::String => Ok(Some(doc.span(value))),
        Kind::Array => {
            if doc.strings(value) {
                Ok(Some(doc.span(value)))
            } else {
                Err(Error::Json)
            }
        }
        _ => Err(Error::Json),
    }
}

/// Projects registered claims from an already parsed JWT claims object.
///
/// `StringOrURI` semantics and the audience, date and replay checks belong
/// to the caller's claims policy. `NumericDate` spelling is preserved.
///
/// # Errors
///
/// Returns an error if any present registered claim has the wrong JSON kind.
pub fn parse_claims<J: JsonObject>(doc: &J, source: &[u8]) -> Result<RegisteredClaims, Error> {
    Ok(RegisteredClaims {
        iss: optional_string(doc, source, b"iss")?,
        sub: optional_string(doc, source, b"sub")?,
        aud: audience(doc, source)?,
        exp: optional_date(doc, source, b"exp")?,
        nbf: optional_date(doc, source, b"nbf")?,
        iat: optional_date(doc, source, b"iat")?,
        jti: optional_string(doc, source, b"jti")?,
    })
}

/// The recipient that validates a JWT's claims.
#[derive(Clone, Copy, Debug)]
pub struct Recipient<'a> {
    /// The name, as UTF-8 octets, by which a present `aud` claim must identify
    /// this recipient.
    pub audience: &'a [u8],
    /// The recipient's clock, in seconds since 1970-01-01T00:00:00Z.
    pub now: u64,
}

/// RFC 7519 §4.1.3: a present `aud` claim must identify the recipient.
fn check_audience<J: JsonObject>(doc: &J, source: &[u8], audience: &[u8]) -> Result<(), Error> {
    let Some(value) = doc.member(source, b"aud") else {
        return Ok(());
    };
    let named = match doc.kind(value) {
        Kind::String => doc.string_eq(source, value, audience),
        Kind::Array => doc.has_string(source, value, audience),
        _ => false,
    };
    if named {
        return Ok(());
    }
    Err(Error::Audience)
}

/// RFC 7519 §4.1.4: the current time must be before a present `exp`.
/// RFC 7519 §4.1.5: it must be at or after a present `nbf`. No leeway is
/// allowed for clock skew.
fn check_dates<J: JsonObject>(doc: &J, source: &[u8], now: u64) -> Result<(), Error> {
    if let Some(date) = doc.member(source, b"exp") {
        let order = doc.number_order(source, date, now)?;
        if !matches!(order, Order::Greater) {
            return Err(Error::Expired);
        }
    }
    if let Some(date) = doc.member(source, b"nbf") {
        let order = doc.number_order(source, date, now)?;
        if matches!(order, Order::Greater) {
            return Err(Error::NotYetValid);
        }
    }
    Ok(())
}

/// RFC 7519 §2: a `StringOrURI` value that contains `:` is a URI. The
/// string's octets are read into `text`.
fn text_uri<J: JsonObject>(
    doc: &J,
    source: &[u8],
    value: Value,
    text: &mut [u8],
) -> Result<(), Error> {
    let written = doc.copy_text(source, value, text)?;
    if string_or_uri(&text[..written]) {
        return Ok(());
    }
    Err(Error::Uri)
}

/// RFC 7519 §§4.1.1 and 4.1.2: a present `iss` or `sub` is a `StringOrURI`.
fn claim_uri<J: JsonObject>(
    doc: &J,
    source: &[u8],
    key: &[u8],
    text: &mut [u8],
) -> Result<(), Error> {
    let Some(value) = doc.member(source, key) else {
        return Ok(());
    };
    text_uri(doc, source, value, text)
}

/// RFC 7519 §4.1.3: each audience value is a `StringOrURI`.
fn audience_uris<J: JsonObject>(doc: &J, source: &[u8], text: &mut [u8]) -> Result<(), Error> {
    let Some(value) = doc.member(source, b"aud") else {
        return Ok(());
    };
    if matches!(doc.kind(value), Kind::String) {
        return text_uri(doc, source, value, text);
    }
    let mut index = 0;
    while let Some(element) = doc.element(value, index) {
        text_uri(doc, source, element, text)?;
        index += 1;
    }
    Ok(())
}

/// Projects the registered claims of a parsed claims object and applies the
/// recipient's RFC 7519 checks.
///
/// `iss`, `sub` and each `aud` value are `StringOrURI`, a present `aud`
/// names the recipient, and the current time is before `exp` and at or
/// after `nbf`. Each string claim is read into `text` for its URI check,
/// so `text` must hold the longest one.
///
/// # Errors
///
/// Returns an error if a present registered claim has the wrong JSON kind
/// or is no `StringOrURI`, `aud` does not identify the recipient, the token
/// has expired, it is not yet valid, or `text` is too small.
pub fn validate_claims<J: JsonObject>(
    doc: &J,
    source: &[u8],
    recipient: &Recipient<'_>,
    text: &mut [u8],
) -> Result<RegisteredClaims, Error> {
    let claims = parse_claims(doc, source)?;
    claim_uri(doc, source, b"iss", text)?;
    claim_uri(doc, source, b"sub", text)?;
    audience_uris(doc, source, text)?;
    check_audience(doc, source, recipient.audience)?;
    check_dates(doc, source, recipient.now)?;
    Ok(claims)
}

/// Output buffers and reusable JSON workspace for typed JWS verification.
pub struct Workspace<'a> {
    /// Receives the protected header, then remains available to the caller.
    pub header: &'a mut [u8],
    /// Receives the payload, then remains available to the caller.
    pub payload: &'a mut [u8],
    /// Holds each `iss`, `sub` and `aud` value while its RFC 7519
    /// `StringOrURI` form is checked, so it must fit the longest one.
    pub text: &'a mut [u8],
    /// JSON bounds for the protected header and claims.
    pub json_limits: JsonLimits,
}

/// Decodes a compact JWS with `B`, parses its protected header with `P`,
/// checks it, then verifies the signature with `V` over the original
/// protected header and payload segments.
fn verify_compact<B: Base64Url, P: ParseObject, V: VerifyEd25519>(
    wire: &[u8],
    expected_type: &[u8],
    public_key: &[u8; PUBLIC_KEY_BYTES],
    workspace: &mut Workspace<'_>,
) -> Result<usize, Error> {
    let decoded = decode_jws::<B>(wire, workspace.header, workspace.payload)?;
    let header = &workspace.header[..decoded.header_bytes];
    let document = P::object(header, workspace.json_limits)?;
    check_header(&document, header, expected_type)?;
    let verdict = V::verify(public_key, &wire[..decoded.signing_end], &decoded.signature);
    match verdict {
        Verification::Valid => Ok(decoded.payload_bytes),
        Verification::Invalid => Err(Error::Signature),
    }
}

/// Decodes a JWS, checks its protected header, then verifies the signature
/// over the original protected header and payload segments.
///
/// The public key must come from the caller's trust policy. On success, returns the decoded
/// payload size in bytes.
///
/// # Errors
///
/// Returns an error when decoding, header checks or verification fail.
pub fn verify_jws<const VALUES: usize, V: VerifyEd25519>(
    wire: &[u8],
    expected_type: &[u8],
    public_key: &[u8; PUBLIC_KEY_BYTES],
    workspace: &mut Workspace<'_>,
) -> Result<usize, Error> {
    verify_compact::<JsonBase64, IndexedParser<VALUES>, V>(
        wire,
        expected_type,
        public_key,
        workspace,
    )
}

/// The payload length and value spans in its JSON claims object.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedJwt {
    /// Length of the original decoded claims JSON.
    pub payload_bytes: usize,
    /// The registered claims projected from that JSON.
    pub claims: RegisteredClaims,
}

/// Verifies a typed JWT and applies the recipient's RFC 7519 claim checks.
///
/// Parses the registered claims and checks the audience, expiry and
/// not-before claims. On success the claim spans index the decoded payload.
/// Issuer, subject and replay policy remain with the application.
///
/// # Errors
///
/// Returns an error on an invalid typed JWS, malformed registered claims,
/// an audience that does not identify the recipient, an expired token or a
/// token that is not yet valid.
pub fn verify_jwt<const VALUES: usize, V: VerifyEd25519>(
    wire: &[u8],
    expected_type: &[u8],
    public_key: &[u8; PUBLIC_KEY_BYTES],
    recipient: &Recipient<'_>,
    workspace: &mut Workspace<'_>,
) -> Result<VerifiedJwt, Error> {
    verify_compact_jwt::<JsonBase64, IndexedParser<VALUES>, V>(
        wire,
        expected_type,
        public_key,
        recipient,
        workspace,
    )
}

/// Verifies a compact JWS as [`verify_compact`] does, parses its payload
/// with `P` as the JWT claims and applies the recipient's checks.
fn verify_compact_jwt<B: Base64Url, P: ParseObject, V: VerifyEd25519>(
    wire: &[u8],
    expected_type: &[u8],
    public_key: &[u8; PUBLIC_KEY_BYTES],
    recipient: &Recipient<'_>,
    workspace: &mut Workspace<'_>,
) -> Result<VerifiedJwt, Error> {
    let payload_bytes = verify_compact::<B, P, V>(wire, expected_type, public_key, workspace)?;
    let payload = &workspace.payload[..payload_bytes];
    let document = P::object(payload, workspace.json_limits)?;
    let claims = validate_claims(&document, payload, recipient, workspace.text)?;
    Ok(VerifiedJwt {
        payload_bytes,
        claims,
    })
}
