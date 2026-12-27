//! JOSE interoperability, rejection and buffer tests.

use fictionet_crypto::{Ed25519, SignatureVerifier};
use fictionet_kdf::IncrementalHash;
use fictionet_proto_jose::{
    ENCODED_KEY_BYTES, Error, JsonBase64, PUBLIC_JWK_BYTES, Recipient, Sha256, Span,
    THUMBPRINT_INPUT_BYTES, Verification, VerifyEd25519, Workspace, decode_jwk, decode_jws,
    decode_public_jwk, encode_jws, encode_public_jwk, encode_signing_input, thumbprint,
    thumbprint_input, verify_jws, verify_jwt,
};
use fictionet_proto_json::Limits;

const LIMITS: Limits = Limits {
    input_bytes_max: 512,
    object_members_max: 16,
    depth_max: 4,
    string_bytes_max: 128,
};
const TYPE: &[u8] = b"aa-agent+jwt";
const HEADER: &[u8] = br#"{"\u0061lg":"Ed25519","typ":"aa-agent+jwt"}"#;
const CLAIMS: &[u8] =
    br#"{"iss":"issuer","sub":"guest","aud":["proxy"],"exp":1800.25,"nbf":1700,"iat":1700,"jti":"once"}"#;
/// A recipient that `CLAIMS` names (`aud`) at a time between its `nbf` and `exp`.
const RECIPIENT: Recipient<'static> = Recipient {
    audience: b"proxy",
    now: 1750,
};
const SIGNING_INPUT: &[u8] = concat!(
    "eyJcdTAwNjFsZyI6IkVkMjU1MTkiLCJ0eXAiOiJhYS1hZ2VudCtqd3QifQ.",
    "eyJpc3MiOiJpc3N1ZXIiLCJzdWIiOiJndWVzdCIsImF1ZCI6WyJwcm94eSJdLCJleHAiOjE4MDAuMjUs",
    "Im5iZiI6MTcwMCwiaWF0IjoxNzAwLCJqdGkiOiJvbmNlIn0",
)
.as_bytes();
const SIGNATURE_B64: &[u8] =
    b"oWwLLFcZp5Bn2C5nguGOXKwpmvY8we_nWk55urZXmekEDXTVDyc7hxcXhqv7BkUTAuDS9lqeuuVsO5ACQaOTDQ";
const JWK: &[u8] = concat!(
    r#"{"x":"11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo","#,
    r#""alg":"Ed25519","kid":"key-one","kty":"OKP","crv":"Ed25519"}"#,
)
.as_bytes();
const PRIVATE_JWK: &[u8] = concat!(
    r#"{"x":"11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo","#,
    r#""d":"nWGxne_9WmC6hEr0kuwsxERJxWl7MmkZcDusAxyuf2A","#,
    r#""alg":"Ed25519","kty":"OKP","crv":"Ed25519"}"#,
)
.as_bytes();
const PUBLIC_KEY: [u8; 32] = [
    0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7, 0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
    0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25, 0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a,
];

struct Verify;

impl VerifyEd25519 for Verify {
    fn verify(public_key: &[u8; 32], message: &[u8], signature: &[u8; 64]) -> Verification {
        match Ed25519::verify_signature(public_key, message, signature) {
            Ok(()) => Verification::Valid,
            Err(_) => Verification::Invalid,
        }
    }
}

struct Digest;

impl Sha256 for Digest {
    fn digest(input: &[u8]) -> [u8; 32] {
        let mut context = fictionet_crypto::Sha256::start();
        fictionet_crypto::Sha256::update(&mut context, input);
        let mut out = [0; 32];
        fictionet_crypto::Sha256::finish(context, &mut out);
        out
    }
}

fn wire() -> Vec<u8> {
    [SIGNING_INPUT, b".", SIGNATURE_B64].concat()
}

#[test]
fn openssl_signed_jwt_round_trips_exact_wire() {
    let wire = wire();
    let mut header = [0; 128];
    let mut claims = [0; 256];
    let mut output = [0; 512];
    let jws = decode_jws::<JsonBase64>(&wire, &mut header, &mut claims).unwrap();
    assert_eq!(&header[..jws.header_bytes], HEADER);
    assert_eq!(&claims[..jws.payload_bytes], CLAIMS);
    assert_eq!(&wire[..jws.signing_end], SIGNING_INPUT);
    let n = encode_signing_input::<JsonBase64>(HEADER, CLAIMS, &mut output).unwrap();
    assert_eq!(&output[..n], SIGNING_INPUT);
    let n = encode_jws::<JsonBase64>(HEADER, CLAIMS, &jws.signature, &mut output).unwrap();
    assert_eq!(&output[..n], wire);
    let mut workspace = Workspace {
        header: &mut header,
        payload: &mut claims,
        text: &mut [0; 128],
        json_limits: LIMITS,
    };
    let jwt =
        verify_jwt::<24, Verify>(&wire, TYPE, &PUBLIC_KEY, &RECIPIENT, &mut workspace).unwrap();
    assert_eq!(jwt.payload_bytes, CLAIMS.len());
    let value = |span: Option<Span>| {
        let span = span.unwrap();
        &workspace.payload[span.start..span.end]
    };
    assert_eq!(value(jwt.claims.iss), br#""issuer""#);
    assert_eq!(value(jwt.claims.sub), br#""guest""#);
    assert_eq!(value(jwt.claims.aud), br#"["proxy"]"#);
    assert_eq!(value(jwt.claims.exp), b"1800.25");
    assert_eq!(value(jwt.claims.nbf), b"1700");
    assert_eq!(value(jwt.claims.iat), b"1700");
    assert_eq!(value(jwt.claims.jti), br#""once""#);

    let reordered_header = br#"{"typ":"aa-agent+jwt","alg":"Ed25519"}"#;
    let n =
        encode_jws::<JsonBase64>(reordered_header, CLAIMS, &jws.signature, &mut output).unwrap();
    assert_eq!(
        verify_jwt::<24, Verify>(&output[..n], TYPE, &PUBLIC_KEY, &RECIPIENT, &mut workspace)
            .unwrap_err(),
        Error::Signature
    );
}

#[test]
fn recipient_audience_expiry_and_not_before() {
    let mut header = [0; 128];
    let mut claims = [0; 256];
    let mut workspace = Workspace {
        header: &mut header,
        payload: &mut claims,
        text: &mut [0; 128],
        json_limits: LIMITS,
    };
    let wire = wire();
    let at = |audience: &'static [u8], now: u64| Recipient { audience, now };
    let mut check = |recipient: Recipient<'static>| {
        verify_jwt::<24, Verify>(&wire, TYPE, &PUBLIC_KEY, &recipient, &mut workspace).err()
    };
    // RFC 7519 4.1.3: `aud` is ["proxy"].
    assert_eq!(check(at(b"other", 1750)), Some(Error::Audience));
    assert_eq!(check(at(b"prox", 1750)), Some(Error::Audience));
    // RFC 7519 4.1.4: `exp` is 1800.25; the time must be before it.
    assert_eq!(check(at(b"proxy", 1800)), None);
    assert_eq!(check(at(b"proxy", 1801)), Some(Error::Expired));
    // RFC 7519 4.1.5: `nbf` is 1700; the time must be at or after it.
    assert_eq!(check(at(b"proxy", 1700)), None);
    assert_eq!(check(at(b"proxy", 1699)), Some(Error::NotYetValid));
}

#[test]
fn typed_and_compact_refusals() {
    let mut header = [0; 128];
    let mut claims = [0; 256];
    let mut workspace = Workspace {
        header: &mut header,
        payload: &mut claims,
        text: &mut [0; 128],
        json_limits: LIMITS,
    };
    let wire = wire();
    assert_eq!(
        verify_jwt::<24, Verify>(
            &wire,
            b"aa-person+jwt",
            &PUBLIC_KEY,
            &RECIPIENT,
            &mut workspace
        )
        .unwrap_err(),
        Error::Type
    );
    let mut modified = wire.clone();
    modified[SIGNING_INPUT.len() + 1] = b'p';
    assert_eq!(
        verify_jwt::<24, Verify>(&modified, TYPE, &PUBLIC_KEY, &RECIPIENT, &mut workspace)
            .unwrap_err(),
        Error::Signature
    );
    modified.push(b'.');
    assert_eq!(
        verify_jwt::<24, Verify>(&modified, TYPE, &PUBLIC_KEY, &RECIPIENT, &mut workspace)
            .unwrap_err(),
        Error::Compact
    );
    modified.pop();
    modified.push(b'=');
    assert!(
        verify_jwt::<24, Verify>(&modified, TYPE, &PUBLIC_KEY, &RECIPIENT, &mut workspace).is_err()
    );
}

#[test]
fn protected_header_refusals() {
    let mut header = [0; 128];
    let mut claims = [0; 256];
    let mut workspace = Workspace {
        header: &mut header,
        payload: &mut claims,
        text: &mut [0; 128],
        json_limits: LIMITS,
    };
    let cases: &[(&[u8], Error)] = &[
        (br#"{"alg":"none","typ":"aa-agent+jwt"}"#, Error::Algorithm),
        (br#"{"alg":"EdDSA","typ":"aa-agent+jwt"}"#, Error::Algorithm),
        (br#"{"alg":"HS256","typ":"aa-agent+jwt"}"#, Error::Algorithm),
        (br#"{"alg":"Ed25519"}"#, Error::Type),
        (
            br#"{"alg":"Ed25519","typ":"application/aa-agent+jwt"}"#,
            Error::Type,
        ),
        (br#"{"alg":"Ed25519","typ":"AA-agent+jwt"}"#, Error::Type),
        (
            br#"{"alg":"Ed25519","typ":"aa-ag\u00e9nt+jwt"}"#,
            Error::Type,
        ),
        (
            br#"{"alg":"Ed25519","typ":"aa-agent+jwt","crit":["test"],"test":1}"#,
            Error::Critical,
        ),
        (
            br#"{"alg":"Ed25519","typ":"aa-agent+jwt","b64":false}"#,
            Error::Critical,
        ),
        (
            br#"{"alg":"Ed25519","typ":"aa-agent+jwt","cty":"JWT"}"#,
            Error::Type,
        ),
        (
            br#"{"alg":"Ed25519","\u0061lg":"none","typ":"aa-agent+jwt"}"#,
            Error::Json,
        ),
    ];
    let mut output = [0; 512];
    for (raw, expected) in cases {
        let n = encode_jws::<JsonBase64>(raw, CLAIMS, &[0; 64], &mut output).unwrap();
        let actual =
            verify_jwt::<24, Verify>(&output[..n], TYPE, &PUBLIC_KEY, &RECIPIENT, &mut workspace);
        assert_eq!(actual.unwrap_err(), *expected);
    }
}

#[test]
fn rfc_okp_thumbprint_and_public_exports() {
    let key = decode_public_jwk::<16>(JWK, LIMITS).unwrap();
    assert_eq!(key.x, PUBLIC_KEY);
    let pair = decode_jwk::<16>(PRIVATE_JWK, LIMITS).unwrap();
    assert_eq!(pair.public, key);
    assert_eq!(pair.d.unwrap()[0], 0x9d);
    assert_eq!(
        decode_public_jwk::<16>(PRIVATE_JWK, LIMITS).unwrap_err(),
        Error::Key
    );

    let mut canonical = [0; THUMBPRINT_INPUT_BYTES];
    thumbprint_input::<JsonBase64>(&key, &mut canonical).unwrap();
    assert_eq!(
        &canonical,
        br#"{"crv":"Ed25519","kty":"OKP","x":"11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo"}"#
    );
    let mut output = [0; ENCODED_KEY_BYTES];
    thumbprint::<JsonBase64, Digest>(&key, &mut output).unwrap();
    assert_eq!(&output, b"kPrK_qmxVWaYVA9wwBF6Iuo3vVzz7TxHCTwXBygrS4k");
    let mut from_private = [0; ENCODED_KEY_BYTES];
    thumbprint::<JsonBase64, Digest>(&pair.public, &mut from_private).unwrap();
    assert_eq!(from_private, output);

    let mut emitted = [0; PUBLIC_JWK_BYTES];
    encode_public_jwk::<JsonBase64>(&key, &mut emitted).unwrap();
    assert_eq!(decode_public_jwk::<16>(&emitted, LIMITS).unwrap(), key);
}

/// RFC 7515 §10.13: names and values compare after escape processing, as
/// UTF-8, outside ASCII too. A header that passes reaches the signature check.
#[test]
fn header_values_compare_as_utf8_after_escapes() {
    let mut header = [0; 128];
    let mut claims = [0; 256];
    let mut workspace = Workspace {
        header: &mut header,
        payload: &mut claims,
        text: &mut [0; 128],
        json_limits: LIMITS,
    };
    let expected = "t\u{e9}+jwt";
    let cases: &[(&[u8], Error)] = &[
        (
            br#"{"alg":"Ed25519","typ":"t\u00e9+jwt"}"#,
            Error::Signature,
        ),
        (
            "{\"alg\":\"Ed25519\",\"typ\":\"t\u{e9}+jwt\"}".as_bytes(),
            Error::Signature,
        ),
        (
            br#"{"alg":"Ed25519","typ":"t\u00c3\u00a9+jwt"}"#,
            Error::Type,
        ),
        (br#"{"alg":"Ed25519","typ":"te+jwt"}"#, Error::Type),
    ];
    let mut output = [0; 512];
    for (raw, error) in cases {
        let n = encode_jws::<JsonBase64>(raw, CLAIMS, &[0; 64], &mut output).unwrap();
        let actual = verify_jwt::<24, Verify>(
            &output[..n],
            expected.as_bytes(),
            &PUBLIC_KEY,
            &RECIPIENT,
            &mut workspace,
        );
        assert_eq!(actual.unwrap_err(), *error);
    }
}

#[test]
fn jwk_decodes_escapes_and_skips_unicode_extension_names() {
    let escaped = br#"{"kty":"OKP","crv":"Ed25519","alg":"Ed25519","\u0080":null,"x":"\u00311qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo"}"#;
    assert_eq!(
        decode_public_jwk::<16>(escaped, LIMITS).unwrap().x,
        PUBLIC_KEY
    );
    let non_ascii = br#"{"kty":"OKP","crv":"Ed25519","alg":"Ed25519","x":"\u00801qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo"}"#;
    assert_eq!(
        decode_public_jwk::<16>(non_ascii, LIMITS).unwrap_err(),
        Error::Capacity
    );
}

#[test]
fn jwk_requires_ed25519_algorithm() {
    let jwk = str::from_utf8(JWK).unwrap();
    for algorithm in [
        "",
        r#""alg":"none","#,
        r#""alg":"HS256","#,
        r#""alg":"EdDSA","#,
    ] {
        let input = jwk.replace(r#""alg":"Ed25519","#, algorithm);
        assert_eq!(
            decode_public_jwk::<16>(input.as_bytes(), LIMITS).unwrap_err(),
            Error::Algorithm
        );
        assert!(matches!(
            decode_jwk::<16>(input.as_bytes(), LIMITS),
            Err(Error::Algorithm)
        ));
    }
}

#[test]
fn jwk_with_both_use_and_key_ops_is_refused() {
    let jwk = str::from_utf8(JWK).unwrap();
    let only_use = jwk.replace(r#""kid":"key-one""#, r#""use":"sig""#);
    let only_operations = jwk.replace(r#""kid":"key-one""#, r#""key_ops":["verify"]"#);
    let both = jwk.replace(r#""kid":"key-one""#, r#""use":"enc","key_ops":["verify"]"#);
    let agreeing = jwk.replace(r#""kid":"key-one""#, r#""use":"sig","key_ops":["verify"]"#);
    let key = decode_public_jwk::<16>(JWK, LIMITS).unwrap();
    assert_eq!(
        decode_public_jwk::<16>(only_use.as_bytes(), LIMITS),
        Ok(key)
    );
    assert_eq!(
        decode_public_jwk::<16>(only_operations.as_bytes(), LIMITS),
        Ok(key)
    );
    for refused in [both, agreeing] {
        assert_eq!(
            decode_public_jwk::<16>(refused.as_bytes(), LIMITS),
            Err(Error::Key)
        );
        assert!(matches!(
            decode_jwk::<16>(refused.as_bytes(), LIMITS),
            Err(Error::Key)
        ));
    }
}

#[test]
fn capacity_and_base64_tail_are_bounded() {
    let wire = wire();
    assert_eq!(
        decode_jws::<JsonBase64>(&wire, &mut [0; 2], &mut [0; 256]).unwrap_err(),
        Error::Capacity
    );
    assert_eq!(
        encode_jws::<JsonBase64>(HEADER, CLAIMS, &[0; 64], &mut [0; 2]).unwrap_err(),
        Error::Capacity
    );
    let mut changed = wire;
    *changed.last_mut().unwrap() = b'R';
    assert_eq!(
        decode_jws::<JsonBase64>(&changed, &mut [0; 128], &mut [0; 256]).unwrap_err(),
        Error::Base64
    );
}

#[test]
fn valid_signature_does_not_accept_a_mixed_audience() {
    let wire = concat!(
        "eyJcdTAwNjFsZyI6IkVkMjU1MTkiLCJ0eXAiOiJhYS1hZ2VudCtqd3QifQ.",
        "eyJhdWQiOlsicHJveHkiLDFdfQ.",
        "wNClMArUuWmCY7eEK1z6xGGCpcCEMXm0iYwMVSFAypK2Hp7W0Tg9z7LIgEvI2qEssg_CO-kosBmSfo-NVM7sCA",
    )
    .as_bytes();
    let mut workspace = Workspace {
        header: &mut [0; 128],
        payload: &mut [0; 128],
        text: &mut [0; 128],
        json_limits: LIMITS,
    };
    assert!(verify_jws::<24, Verify>(wire, TYPE, &PUBLIC_KEY, &mut workspace).is_ok());
    assert_eq!(
        verify_jwt::<24, Verify>(wire, TYPE, &PUBLIC_KEY, &RECIPIENT, &mut workspace).unwrap_err(),
        Error::Json
    );
}

#[test]
fn valid_signature_does_not_accept_duplicate_decoded_claim_names() {
    let wire = concat!(
        "eyJcdTAwNjFsZyI6IkVkMjU1MTkiLCJ0eXAiOiJhYS1hZ2VudCtqd3QifQ.",
        "eyJleHAiOjE4MDAsIlx1MDA2NXhwIjoxODAxfQ.",
        "8FVIxw1eOvQs9UoXMFseMt2j4lBCmRFcZ-oAnUkF3VbwFyjrPjFPGKuwHRz2iFjaGPF5vZRG8h3fqUig77VlCQ",
    )
    .as_bytes();
    let mut workspace = Workspace {
        header: &mut [0; 128],
        payload: &mut [0; 128],
        text: &mut [0; 128],
        json_limits: LIMITS,
    };
    let payload_bytes = verify_jws::<24, Verify>(wire, TYPE, &PUBLIC_KEY, &mut workspace).unwrap();
    assert_eq!(
        &workspace.payload[..payload_bytes],
        br#"{"exp":1800,"\u0065xp":1801}"#
    );
    assert_eq!(
        verify_jwt::<24, Verify>(wire, TYPE, &PUBLIC_KEY, &RECIPIENT, &mut workspace).unwrap_err(),
        Error::Json
    );
}

#[test]
fn string_or_uri_claims() {
    // RFC 7519 2: a StringOrURI value that contains ':' must be a URI.
    let refused_issuer = concat!(
        "eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0In0.",
        "eyJpc3MiOiIxOngiLCJhdWQiOiJwcm94eSJ9.",
        "QgnfToX4mkjcbHpL7_37IvRstXvqrz_rI_cJ_zQhbF_sb0TF7XPv59-t5594p3nBHjZP585Hn0W7ixBzP8yOAA",
    )
    .as_bytes();
    let accepted = concat!(
        "eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0In0.",
        "eyJpc3MiOiJodHRwczovL2lzc3Vlci5leGFtcGxlIiwic3ViIjoiY2Fmw6kiLCJhdWQiOlsicHJveHkiLCJ1cm46YTpiIl19.",
        "I3JaXp5wI8qvCCKIySXo54VN4AgwRA4IkLcSJ67WXOy7OE0yZSmkUHOqhNjqVQbO4n2SVOgri-NyH0uWJHxPBQ",
    )
    .as_bytes();
    let refused_audience = concat!(
        "eyJhbGciOiJFZDI1NTE5IiwidHlwIjoiYWEtYWdlbnQrand0In0.",
        "eyJhdWQiOlsicHJveHkiLCJhIGI6YyJdfQ.",
        "4D8imsjG0GFYw_XYTKk30Gbj3nwf6LsS97qFId9KAQ4lImRZTqUzW6dXTWHebsTqgBrSKpjRpvlquAqCbtSvDw",
    )
    .as_bytes();
    let mut workspace = Workspace {
        header: &mut [0; 128],
        payload: &mut [0; 128],
        text: &mut [0; 128],
        json_limits: LIMITS,
    };
    assert_eq!(
        verify_jwt::<24, Verify>(
            refused_issuer,
            TYPE,
            &PUBLIC_KEY,
            &RECIPIENT,
            &mut workspace
        )
        .unwrap_err(),
        Error::Uri
    );
    assert!(
        verify_jwt::<24, Verify>(accepted, TYPE, &PUBLIC_KEY, &RECIPIENT, &mut workspace).is_ok()
    );
    assert_eq!(
        verify_jwt::<24, Verify>(
            refused_audience,
            TYPE,
            &PUBLIC_KEY,
            &RECIPIENT,
            &mut workspace
        )
        .unwrap_err(),
        Error::Uri
    );
    let mut small = Workspace {
        header: &mut [0; 128],
        payload: &mut [0; 128],
        text: &mut [0; 4],
        json_limits: LIMITS,
    };
    assert_eq!(
        verify_jwt::<24, Verify>(accepted, TYPE, &PUBLIC_KEY, &RECIPIENT, &mut small).unwrap_err(),
        Error::Capacity
    );
}
