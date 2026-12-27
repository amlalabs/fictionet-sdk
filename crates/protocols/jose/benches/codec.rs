//! Compact JWS and verified JWT throughput with fixed caller-owned buffers.

use divan::{Bencher, black_box};
use fictionet_bench_support::Bench;
use fictionet_crypto::{Ed25519, Random, Sign, SignatureVerifier};
use fictionet_proto_jose::{
    JsonBase64, Recipient, Verification, VerifyEd25519, Workspace, decode_jws, encode_jws,
    encode_signing_input, verify_jwt,
};
use fictionet_proto_json::Limits;

const TOKEN_TYPE: &[u8] = b"aa-agent+jwt";
const HEADER: &[u8] = br#"{"alg":"Ed25519","typ":"aa-agent+jwt"}"#;
const CLAIMS: &[u8] = br#"{"iss":"issuer","aud":"proxy","exp":1800000000,"sub":"guest"}"#;
/// A recipient that `CLAIMS` names, before its expiry.
const RECIPIENT: Recipient<'static> = Recipient {
    audience: b"proxy",
    now: 1_700_000_000,
};

struct Verifier;

impl VerifyEd25519 for Verifier {
    fn verify(public_key: &[u8; 32], message: &[u8], signature: &[u8; 64]) -> Verification {
        match Ed25519::verify_signature(public_key, message, signature) {
            Ok(()) => Verification::Valid,
            Err(_) => Verification::Invalid,
        }
    }
}

struct UnusedRandom;

impl Random for UnusedRandom {
    fn fill(&mut self, out: &mut [u8]) {
        out.fill(0);
    }
}

fn main() {
    fictionet_bench_support::main();
}

#[divan::bench]
fn compact_decode(bencher: Bencher<'_, '_>) {
    let mut wire = [0; 512];
    let n = encode_jws::<JsonBase64>(HEADER, CLAIMS, &[7; 64], &mut wire).unwrap();
    let wire = &wire[..n];
    let mut header = [0; 128];
    let mut claims = [0; 256];
    let result = decode_jws::<JsonBase64>(wire, &mut header, &mut claims).unwrap();
    assert_eq!(&header[..result.header_bytes], HEADER);
    assert_eq!(&claims[..result.payload_bytes], CLAIMS);
    Bench::new(bencher)
        .bytes(wire.len())
        .run(|| decode_jws::<JsonBase64>(black_box(wire), &mut header, &mut claims).unwrap());
}

#[divan::bench]
fn compact_encode(bencher: Bencher<'_, '_>) {
    let mut wire = [0; 512];
    let n = encode_jws::<JsonBase64>(HEADER, CLAIMS, &[7; 64], &mut wire).unwrap();
    assert_eq!(wire[n - 87], b'.');
    Bench::new(bencher).bytes(n).run(|| {
        encode_jws::<JsonBase64>(black_box(HEADER), black_box(CLAIMS), &[7; 64], &mut wire).unwrap()
    });
}

#[divan::bench]
fn jwt_verify(bencher: Bencher<'_, '_>) {
    let signing_key = Ed25519::private(&[7; 32]).unwrap();
    let public_key = signing_key.verifying_key().to_bytes();
    let mut wire = [0; 512];
    let mut signature = [0; 64];
    let n = encode_signing_input::<JsonBase64>(HEADER, CLAIMS, &mut wire).unwrap();
    // Ed25519 signing is deterministic and does not draw randomness.
    let mut unused_random = UnusedRandom;
    let signed =
        Ed25519::sign(&signing_key, &mut unused_random, &wire[..n], &mut signature).unwrap();
    assert_eq!(signed, signature.len());
    let n = encode_jws::<JsonBase64>(HEADER, CLAIMS, &signature, &mut wire).unwrap();
    let wire = &wire[..n];
    let mut workspace = Workspace {
        header: &mut [0; 128],
        payload: &mut [0; 256],
        text: &mut [0; 128],
        json_limits: Limits {
            input_bytes_max: 256,
            object_members_max: 8,
            depth_max: 1,
            string_bytes_max: 64,
        },
    };
    let verified =
        verify_jwt::<8, Verifier>(wire, TOKEN_TYPE, &public_key, &RECIPIENT, &mut workspace)
            .unwrap();
    assert_eq!(&workspace.payload[..verified.payload_bytes], CLAIMS);
    let expiry = verified.claims.exp.unwrap();
    assert_eq!(&workspace.payload[expiry.start..expiry.end], b"1800000000");
    Bench::new(bencher).bytes(n).run(|| {
        verify_jwt::<8, Verifier>(
            black_box(wire),
            TOKEN_TYPE,
            &public_key,
            &RECIPIENT,
            &mut workspace,
        )
        .unwrap()
    });
}
