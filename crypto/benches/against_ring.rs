//! This crate's primitives against ring, and the key schedule constructions
//! core took over against the code here, each checked to agree first.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::crypto::{self as core_crypto, IncrementalHash};
use fictionet_crypto::{
    Aead, Aes128Gcm, Aes256Gcm, ChaCha20Poly1305, EcdsaP256Sha256, Ed25519, Hash, KeyExchange,
    P256, P384, RsaPssSha256, Sha256, Sha384, Sign, Signature, X25519, X25519MlKem768, tls13,
};
use ring::{aead, agreement, digest, hkdf, rand, signature};
use signature::KeyPair;
use std::hint::black_box;

struct CoreSha256;

impl IncrementalHash for CoreSha256 {
    const OUT: usize = 32;
    const BLOCK: usize = 64;
    type State = sha2::Sha256;

    fn start() -> Self::State {
        <sha2::Sha256 as sha2::Digest>::new()
    }

    fn update(state: &mut Self::State, data: &[u8]) {
        sha2::Digest::update(state, data);
    }

    fn finish(state: Self::State, out: &mut [u8]) {
        out.copy_from_slice(&sha2::Digest::finalize(state));
    }
}

/// A TLS 1.3 key-schedule construction (RFC 8446 7.1, RFC 5869).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Operation {
    Hmac,
    Extract,
    Expand,
    Label,
    Schedule,
    Nonce,
}

/// One construction, built by this crate's code (`old`) or core's, on
/// normal sizes or the largest ones.
#[derive(Clone, Copy)]
struct Construction {
    core: bool,
    operation: Operation,
    hostile: bool,
}

impl std::fmt::Display for Construction {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{} {:?} {}",
            if self.core { "core" } else { "old" },
            self.operation,
            if self.hostile { "hostile" } else { "normal" }
        )
    }
}

fn constructions() -> Vec<Construction> {
    let mut all = Vec::new();
    for operation in [
        Operation::Hmac,
        Operation::Extract,
        Operation::Expand,
        Operation::Label,
        Operation::Schedule,
        Operation::Nonce,
    ] {
        for hostile in [false, true] {
            for core in [false, true] {
                all.push(Construction {
                    core,
                    operation,
                    hostile,
                });
            }
        }
    }
    all
}

/// The inputs of one size class, and room for every output.
struct Work {
    key: Vec<u8>,
    text: Vec<u8>,
    info: Vec<u8>,
    label: Vec<u8>,
    context: Vec<u8>,
    expanded: Vec<u8>,
    digest: [u8; 32],
    nonce: [u8; 12],
    schedule: ScheduleOutput,
}

impl Work {
    fn new(hostile: bool) -> Self {
        Self {
            key: vec![7; if hostile { 4096 } else { 32 }],
            text: vec![3; if hostile { 16384 } else { 64 }],
            info: vec![5; if hostile { 1024 } else { 32 }],
            label: vec![b'x'; if hostile { 249 } else { 3 }],
            context: vec![9; if hostile { 255 } else { 32 }],
            expanded: vec![0; if hostile { 255 * 32 } else { 44 }],
            digest: [0; 32],
            nonce: [0; 12],
            schedule: ([0; 32], [0; 32], [0; 16], [0; 12], [0; 32]),
        }
    }

    /// Runs `operation` once, by core's code or the old code, into this
    /// work's outputs.
    fn run(&mut self, core: bool, operation: Operation) {
        match operation {
            Operation::Hmac => self.hmac(core),
            Operation::Extract => self.extract(core),
            Operation::Expand => self.expand(core),
            Operation::Label => self.label(core),
            Operation::Schedule => self.schedule(core),
            Operation::Nonce => self.nonce(core),
        }
    }

    /// HMAC of the text under the key, into the digest.
    fn hmac(&mut self, core: bool) {
        if core {
            core_crypto::hmac::<CoreSha256>(
                black_box(&self.key),
                black_box(&self.text),
                &mut self.digest,
            );
        } else {
            self.digest = Sha256::hmac(black_box(&self.key), &[black_box(&self.text)]);
        }
        black_box(&self.digest);
    }

    /// HKDF-Extract of the text with the key as salt, into the digest.
    fn extract(&mut self, core: bool) {
        if core {
            core_crypto::hkdf_extract::<CoreSha256>(
                Some(black_box(&self.key)),
                black_box(&self.text),
                &mut self.digest,
            );
        } else {
            self.digest = Sha256::hkdf_extract(black_box(&self.key), black_box(&self.text));
        }
        black_box(&self.digest);
    }

    /// HKDF-Expand of the key with the info, into the expanded output.
    fn expand(&mut self, core: bool) {
        if core {
            core_crypto::hkdf_expand::<CoreSha256>(
                black_box(&self.key),
                black_box(&self.info),
                &mut self.expanded,
            )
            .unwrap();
        } else {
            Sha256::hkdf_expand(
                black_box(&self.key),
                &[black_box(&self.info)],
                &mut self.expanded,
            )
            .unwrap();
        }
        black_box(&self.expanded);
    }

    /// HKDF-Expand-Label of the key with the label and context, into the
    /// expanded output.
    fn label(&mut self, core: bool) {
        if core {
            core_crypto::expand_label::<CoreSha256>(
                black_box(&self.key),
                black_box(&self.label),
                black_box(&self.context),
                &mut self.expanded,
            )
            .unwrap();
        } else {
            tls13::expand_label::<Sha256>(
                black_box(&self.key),
                black_box(&self.label),
                black_box(&self.context),
                &mut self.expanded,
            )
            .unwrap();
        }
        black_box(&self.expanded);
    }

    /// The key schedule from the key as shared secret and the digest as
    /// transcript, into the schedule output.
    fn schedule(&mut self, core: bool) {
        self.schedule = if core {
            core_schedule(black_box(&self.key), black_box(&self.digest))
        } else {
            old_schedule(black_box(&self.key), black_box(&self.digest))
        };
        black_box(&self.schedule);
    }

    /// The record nonce for the largest sequence number, into the nonce.
    fn nonce(&mut self, core: bool) {
        if core {
            core_crypto::xor_nonce(black_box(&[3; 12]), black_box(u64::MAX), &mut self.nonce);
        } else {
            self.nonce = tls13::nonce(black_box(&[3; 12]), black_box(u64::MAX));
        }
        black_box(&self.nonce);
    }

    /// Every output, to compare two runs.
    fn outputs(&self) -> (Vec<u8>, [u8; 32], [u8; 12], ScheduleOutput) {
        (
            self.expanded.clone(),
            self.digest,
            self.nonce,
            self.schedule,
        )
    }
}

/// The constructions core took over from this crate, by both codes. One
/// call is one construction.
#[divan::bench(args = constructions())]
fn construction(bencher: Bencher<'_, '_>, case: Construction) {
    let mut old = Work::new(case.hostile);
    let mut new = Work::new(case.hostile);
    old.run(false, case.operation);
    new.run(true, case.operation);
    assert!(
        old.outputs() == new.outputs(),
        "core and the old code agree on {case}"
    );
    let mut work = Work::new(case.hostile);
    Bench::new(bencher)
        .case(case)
        .run(|| work.run(case.core, case.operation));
}

type ScheduleOutput = ([u8; 32], [u8; 32], [u8; 16], [u8; 12], [u8; 32]);

fn old_schedule(shared: &[u8], transcript: &[u8; 32]) -> ScheduleOutput {
    let handshake = tls13::Early::<Sha256>::new(None).handshake(shared).unwrap();
    let traffic = handshake.client_traffic(transcript).unwrap();
    let master = handshake.master().unwrap();
    let application = master.client_traffic(transcript).unwrap();
    let (key, iv) = tls13::traffic_keys::<Sha256, 16>(&application).unwrap();
    let verify = tls13::verify_data::<Sha256>(&traffic, transcript).unwrap();
    (traffic, application, key, iv, verify)
}

fn core_schedule(shared: &[u8], transcript: &[u8; 32]) -> ScheduleOutput {
    use core_crypto::tls13 as schedule;
    let mut early = [0; 32];
    let mut handshake = [0; 32];
    let mut traffic = [0; 32];
    let mut master = [0; 32];
    let mut application = [0; 32];
    let mut key = [0; 16];
    let mut iv = [0; 12];
    let mut verify = [0; 32];
    schedule::early_secret::<CoreSha256>(None, &mut early);
    schedule::handshake_secret::<CoreSha256>(&early, Some(shared), &mut handshake).unwrap();
    schedule::schedule_secret::<CoreSha256>(
        &handshake,
        schedule::ScheduleLabel::ClientHandshakeTraffic,
        transcript,
        &mut traffic,
    )
    .unwrap();
    schedule::master_secret::<CoreSha256>(&handshake, &mut master).unwrap();
    schedule::schedule_secret::<CoreSha256>(
        &master,
        schedule::ScheduleLabel::ClientApplicationTraffic,
        transcript,
        &mut application,
    )
    .unwrap();
    schedule::traffic_key::<CoreSha256>(&application, &mut key).unwrap();
    schedule::traffic_iv::<CoreSha256>(&application, &mut iv).unwrap();
    schedule::verify_data::<CoreSha256>(&traffic, transcript, &mut verify).unwrap();
    (traffic, application, key, iv, verify)
}

fn rsa_pss_vector() -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    fn hex(s: &str) -> Vec<u8> {
        s.as_bytes()
            .as_chunks::<2>()
            .0
            .iter()
            .map(|p| u8::from_str_radix(std::str::from_utf8(p).unwrap(), 16).unwrap())
            .collect()
    }
    // Wycheproof testvectors_v1/rsa_pss_2048_sha256_mgf1_32_test.json, first valid case.
    (
        hex(
            "3082010a0282010100a2b451a07d0aa5f96e455671513550514a8a5b462ebef717094fa1fee82224e637f9746d3f7cafd31878d80325b6ef5a1700f65903b469429e89d6eac8845097b5ab393189db92512ed8a7711a1253facd20f79c15e8247f3d3e42e46e48c98e254a2fe9765313a03eff8f17e1a029397a1fa26a8dce26f490ed81299615d9814c22da610428e09c7d9658594266f5c021d0fceca08d945a12be82de4d1ece6b4c03145b5d3495d4ed5411eb878daf05fd7afc3e09ada0f1126422f590975a1969816f48698bcbba1b4d9cae79d460d8f9f85e7975005d9bc22c4e5ac0f7c1a45d12569a62807d3b9a02e5a530e773066f453d1f5b4c2e9cf7820283f742b9d50203010001",
        ),
        hex(""),
        hex(
            "4f01e0c12b08625ecac89a69231906edf826380f37c959a96690d046316d68ffce9d5c471694fcebfc6b45534864689256e4fc81c78e583f675d0c94b449647451e81beff01a11a516d5e5ce3f1a910437cb8a3a5096b19fb15f4524a35b23d89cdba12cf5b71aac1047b28c562df7c5542c34ce23a182cf7e0e231934b17294799d44877a1d68ef1b8f073619b7618e6b7c22db20030d98cf591ffc3d4da5f58613ecd5ecfc3b40a1d02f40891ca43695cd4c088b05a8054c89c595a47e274816f35384226f74459ee63e25a1bfc03c360490552ec38343f8ace502f065303b00bc0ec320711b211fde92e57feb9013c3609342495ec0d7cabdec21e54acc38",
        ),
    )
}

fn main() {
    fictionet_bench_support::main();
}

#[divan::bench]
fn rsa_pss_verify(bencher: Bencher<'_, '_>) {
    let (public, message, signature) = rsa_pss_vector();
    Bench::new(bencher)
        .run(|| RsaPssSha256::verify(&public, black_box(&message), &signature).unwrap());
}

#[divan::bench]
fn ring_rsa_pss_verify(bencher: Bencher<'_, '_>) {
    let (public, message, signature) = rsa_pss_vector();
    let key = signature::UnparsedPublicKey::new(&signature::RSA_PSS_2048_8192_SHA256, &public);
    Bench::new(bencher).run(|| key.verify(black_box(&message), &signature).unwrap());
}

trait RingAead: Aead {
    fn ring() -> &'static aead::Algorithm;
}

macro_rules! ring_aead {
    ($type:ty, $algorithm:ident) => {
        impl RingAead for $type {
            fn ring() -> &'static aead::Algorithm {
                &aead::$algorithm
            }
        }
    };
}
ring_aead!(Aes128Gcm, AES_128_GCM);
ring_aead!(Aes256Gcm, AES_256_GCM);
ring_aead!(ChaCha20Poly1305, CHACHA20_POLY1305);

/// `N` zero octets sealed by ring, with its tag.
fn ring_sealed<T: RingAead, const N: usize>() -> ([u8; N], aead::Tag) {
    let key = aead::LessSafeKey::new(aead::UnboundKey::new(T::ring(), &vec![1; T::KEY]).unwrap());
    let mut data = [0; N];
    let tag = key
        .seal_in_place_separate_tag(
            aead::Nonce::assume_unique_for_key([0; 12]),
            aead::Aad::from(b"header"),
            &mut data,
        )
        .unwrap();
    (data, tag)
}

#[divan::bench(types = [Aes128Gcm, Aes256Gcm, ChaCha20Poly1305], consts = [64, 1350, 16384])]
fn seal<T: RingAead, const N: usize>(bencher: Bencher<'_, '_>) {
    let key = T::new(&vec![1; T::KEY]).unwrap();
    // The same key, nonce and data give ring's bytes.
    let (expected, expected_tag) = ring_sealed::<T, N>();
    let mut data = [0; N];
    let mut tag = [0; 16];
    key.seal(&[0; 12], b"header", &mut data, &mut tag).unwrap();
    assert!(data == expected && tag == expected_tag.as_ref());
    Bench::new(bencher).steady_state().bytes(N).run_with(
        || [0; N],
        |mut data| {
            let mut tag = [0; 16];
            key.seal(&[0; 12], b"header", &mut data, &mut tag).unwrap();
            (data, tag)
        },
    );
}

#[divan::bench(types = [Aes128Gcm, Aes256Gcm, ChaCha20Poly1305], consts = [64, 1350, 16384])]
fn ring_seal<T: RingAead, const N: usize>(bencher: Bencher<'_, '_>) {
    let key = aead::LessSafeKey::new(aead::UnboundKey::new(T::ring(), &vec![1; T::KEY]).unwrap());
    Bench::new(bencher).bytes(N).run_with(
        || [0; N],
        |mut data| {
            let tag = key
                .seal_in_place_separate_tag(
                    aead::Nonce::assume_unique_for_key([0; 12]),
                    aead::Aad::from(b"header"),
                    &mut data,
                )
                .unwrap();
            (data, tag)
        },
    );
}

#[divan::bench(types = [Aes128Gcm, Aes256Gcm, ChaCha20Poly1305], consts = [64, 1350, 16384])]
fn open<T: RingAead, const N: usize>(bencher: Bencher<'_, '_>) {
    let key = T::new(&vec![1; T::KEY]).unwrap();
    let (data, tag) = ring_sealed::<T, N>();
    let tag: [u8; 16] = tag.as_ref().try_into().unwrap();
    // Opening checks the tag, so every call does the whole work.
    Bench::new(bencher).steady_state().bytes(N).run_with(
        || data,
        |mut data| {
            key.open(&[0; 12], b"header", &mut data, &tag).unwrap();
            data
        },
    );
}

#[divan::bench(types = [Aes128Gcm, Aes256Gcm, ChaCha20Poly1305], consts = [64, 1350, 16384])]
fn ring_open<T: RingAead, const N: usize>(bencher: Bencher<'_, '_>) {
    let key = aead::LessSafeKey::new(aead::UnboundKey::new(T::ring(), &vec![1; T::KEY]).unwrap());
    let (data, tag) = ring_sealed::<T, N>();
    Bench::new(bencher).bytes(N).run_with(
        || data,
        |mut data| {
            key.open_in_place_separate_tag(
                aead::Nonce::assume_unique_for_key([0; 12]),
                aead::Aad::from(b"header"),
                tag,
                &mut data,
                0..,
            )
            .unwrap();
            data
        },
    );
}

trait RingHash: Hash {
    fn ring() -> &'static digest::Algorithm;
}
impl RingHash for Sha256 {
    fn ring() -> &'static digest::Algorithm {
        &digest::SHA256
    }
}
impl RingHash for Sha384 {
    fn ring() -> &'static digest::Algorithm {
        &digest::SHA384
    }
}

fn our_hash<T: Hash>(data: &[u8]) -> T::Out {
    let mut hash = T::new();
    hash.update(data);
    hash.finish()
}

#[divan::bench(types = [Sha256, Sha384], consts = [64, 16384])]
fn hash<T: RingHash, const N: usize>(bencher: Bencher<'_, '_>) {
    assert_eq!(
        our_hash::<T>(&[0; N]).as_ref(),
        digest::digest(T::ring(), &[0; N]).as_ref(),
        "the same digest as ring"
    );
    Bench::new(bencher)
        .steady_state()
        .bytes(N)
        .run(|| our_hash::<T>(black_box(&[0; N])));
}

#[divan::bench(types = [Sha256, Sha384], consts = [64, 16384])]
fn ring_hash<T: RingHash, const N: usize>(bencher: Bencher<'_, '_>) {
    Bench::new(bencher)
        .bytes(N)
        .run(|| digest::digest(T::ring(), black_box(&[0; N])));
}

fn our_hkdf_expand() -> [u8; 32] {
    let mut out = [0; 32];
    Sha256::hkdf_expand(black_box(&[1; 32]), &[b"info"], &mut out).unwrap();
    out
}

fn ring_expand() -> [u8; 32] {
    let prk = hkdf::Prk::new_less_safe(hkdf::HKDF_SHA256, black_box(&[1; 32]));
    let mut out = [0; 32];
    prk.expand(&[b"info"], hkdf::HKDF_SHA256)
        .unwrap()
        .fill(&mut out)
        .unwrap();
    out
}

#[divan::bench]
fn hkdf_expand(bencher: Bencher<'_, '_>) {
    assert_eq!(our_hkdf_expand(), ring_expand(), "the same keys as ring");
    Bench::new(bencher).run(our_hkdf_expand);
}

#[divan::bench]
fn ring_hkdf_expand(bencher: Bencher<'_, '_>) {
    Bench::new(bencher).run(ring_expand);
}

#[divan::bench(types = [X25519, P256, P384, X25519MlKem768])]
fn exchange<T: KeyExchange>(bencher: Bencher<'_, '_>) {
    Bench::new(bencher).run(|| {
        let mut random = |out: &mut [u8]| out.fill(42);
        let (secret, offer) = T::offer(&mut random);
        let (answer, shared) = T::answer(&mut random, offer.as_ref()).unwrap();
        let finished = T::finish(&secret, answer.as_ref()).unwrap();
        assert!(shared.as_ref() == finished.as_ref(), "both sides agree");
    });
}

#[divan::bench(args = [&agreement::X25519, &agreement::ECDH_P256, &agreement::ECDH_P384])]
fn ring_exchange(bencher: Bencher<'_, '_>, algorithm: &'static agreement::Algorithm) {
    let random = rand::SystemRandom::new();
    Bench::new(bencher).case(format!("{algorithm:?}")).run(|| {
        let a = agreement::EphemeralPrivateKey::generate(algorithm, &random).unwrap();
        let b = agreement::EphemeralPrivateKey::generate(algorithm, &random).unwrap();
        let a_public = a.compute_public_key().unwrap();
        let b_public = b.compute_public_key().unwrap();
        let mut first = [0u8; 66];
        let mut second = [0u8; 66];
        agreement::agree_ephemeral(
            a,
            &agreement::UnparsedPublicKey::new(algorithm, b_public),
            |shared| first[..shared.len()].copy_from_slice(shared),
        )
        .unwrap();
        agreement::agree_ephemeral(
            b,
            &agreement::UnparsedPublicKey::new(algorithm, a_public),
            |shared| second[..shared.len()].copy_from_slice(shared),
        )
        .unwrap();
        assert!(first == second, "both sides agree");
    });
}

#[divan::bench]
fn ecdsa_sign(bencher: Bencher<'_, '_>) {
    let key = EcdsaP256Sha256::private(&[1; 32]).unwrap();
    let public = key.verifying_key().to_sec1_point(false);
    Bench::new(bencher).run(|| {
        let mut out = [0; 72];
        let len = EcdsaP256Sha256::sign(
            &key,
            &mut |_: &mut [u8]| {},
            black_box(b"message"),
            &mut out,
        )
        .unwrap();
        (out, len)
    });
    let mut out = [0; 72];
    let len = EcdsaP256Sha256::sign(&key, &mut |_: &mut [u8]| {}, b"message", &mut out).unwrap();
    EcdsaP256Sha256::verify(public.as_bytes(), b"message", &out[..len])
        .expect("the signature verifies");
}

#[divan::bench]
fn ring_ecdsa_sign(bencher: Bencher<'_, '_>) {
    let public = EcdsaP256Sha256::private(&[1; 32])
        .unwrap()
        .verifying_key()
        .to_sec1_point(false);
    let random = rand::SystemRandom::new();
    let key = signature::EcdsaKeyPair::from_private_key_and_public_key(
        &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
        &[1; 32],
        public.as_bytes(),
        &random,
    )
    .unwrap();
    Bench::new(bencher).run(|| key.sign(&random, black_box(b"message")).unwrap());
}

#[divan::bench]
fn ecdsa_verify(bencher: Bencher<'_, '_>) {
    let key = EcdsaP256Sha256::private(&[1; 32]).unwrap();
    let public = key.verifying_key().to_sec1_point(false);
    let mut out = [0; 72];
    let len = EcdsaP256Sha256::sign(&key, &mut |_: &mut [u8]| {}, b"message", &mut out).unwrap();
    Bench::new(bencher).run(|| {
        EcdsaP256Sha256::verify(public.as_bytes(), black_box(b"message"), &out[..len]).unwrap();
    });
}

#[divan::bench]
fn ring_ecdsa_verify(bencher: Bencher<'_, '_>) {
    let key = EcdsaP256Sha256::private(&[1; 32]).unwrap();
    let public = key.verifying_key().to_sec1_point(false);
    let mut out = [0; 72];
    let len = EcdsaP256Sha256::sign(&key, &mut |_: &mut [u8]| {}, b"message", &mut out).unwrap();
    let key =
        signature::UnparsedPublicKey::new(&signature::ECDSA_P256_SHA256_ASN1, public.as_bytes());
    Bench::new(bencher).run(|| key.verify(black_box(b"message"), &out[..len]).unwrap());
}

#[divan::bench]
fn ed25519_verify(bencher: Bencher<'_, '_>) {
    let key = signature::Ed25519KeyPair::from_seed_unchecked(&[1; 32]).unwrap();
    let signed = key.sign(b"message");
    Bench::new(bencher).run(|| {
        Ed25519::verify(
            key.public_key().as_ref(),
            black_box(b"message"),
            signed.as_ref(),
        )
        .unwrap();
    });
}

#[divan::bench]
fn ring_ed25519_verify(bencher: Bencher<'_, '_>) {
    let key = signature::Ed25519KeyPair::from_seed_unchecked(&[1; 32]).unwrap();
    let signed = key.sign(b"message");
    let key = signature::UnparsedPublicKey::new(&signature::ED25519, key.public_key());
    Bench::new(bencher).run(|| key.verify(black_box(b"message"), signed.as_ref()).unwrap());
}
