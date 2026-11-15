use fictionet_crypto::*;
use ring::{aead, agreement, digest, hkdf, rand, signature};
use signature::KeyPair;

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

#[divan::bench]
fn rsa_pss_verify(bencher: divan::Bencher) {
    let (public, message, signature) = rsa_pss_vector();
    bencher.bench_local(|| {
        RsaPssSha256::verify(&public, divan::black_box(&message), &signature).unwrap()
    });
}

#[divan::bench]
fn ring_rsa_pss_verify(bencher: divan::Bencher) {
    let (public, message, signature) = rsa_pss_vector();
    let key = signature::UnparsedPublicKey::new(&signature::RSA_PSS_2048_8192_SHA256, &public);
    bencher.bench_local(|| key.verify(divan::black_box(&message), &signature).unwrap());
}

fn main() {
    divan::main();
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

#[divan::bench(types = [Aes128Gcm, Aes256Gcm, ChaCha20Poly1305], consts = [64, 1350, 16384])]
fn seal<T: RingAead, const N: usize>(bencher: divan::Bencher) {
    let key = T::new(&vec![1; T::KEY]).unwrap();
    bencher
        .with_inputs(|| [0; N])
        .bench_local_values(|mut data| {
            let mut tag = [0; 16];
            key.seal(&[0; 12], b"header", &mut data, &mut tag).unwrap();
            divan::black_box((data, tag))
        });
}

#[divan::bench(types = [Aes128Gcm, Aes256Gcm, ChaCha20Poly1305], consts = [64, 1350, 16384])]
fn ring_seal<T: RingAead, const N: usize>(bencher: divan::Bencher) {
    let key = aead::LessSafeKey::new(aead::UnboundKey::new(T::ring(), &vec![1; T::KEY]).unwrap());
    bencher
        .with_inputs(|| [0; N])
        .bench_local_values(|mut data| {
            let tag = key
                .seal_in_place_separate_tag(
                    aead::Nonce::assume_unique_for_key([0; 12]),
                    aead::Aad::from(b"header"),
                    &mut data,
                )
                .unwrap();
            divan::black_box((data, tag))
        });
}

#[divan::bench(types = [Aes128Gcm, Aes256Gcm, ChaCha20Poly1305], consts = [64, 1350, 16384])]
fn open<T: RingAead, const N: usize>(bencher: divan::Bencher) {
    let key = T::new(&vec![1; T::KEY]).unwrap();
    let mut data = [0; N];
    let mut tag = [0; 16];
    key.seal(&[0; 12], b"header", &mut data, &mut tag).unwrap();
    bencher.with_inputs(|| data).bench_local_values(|mut data| {
        key.open(&[0; 12], b"header", &mut data, &tag).unwrap();
        divan::black_box(data)
    });
}

#[divan::bench(types = [Aes128Gcm, Aes256Gcm, ChaCha20Poly1305], consts = [64, 1350, 16384])]
fn ring_open<T: RingAead, const N: usize>(bencher: divan::Bencher) {
    let key = aead::LessSafeKey::new(aead::UnboundKey::new(T::ring(), &vec![1; T::KEY]).unwrap());
    let mut data = [0; N];
    let tag = key
        .seal_in_place_separate_tag(
            aead::Nonce::assume_unique_for_key([0; 12]),
            aead::Aad::from(b"header"),
            &mut data,
        )
        .unwrap();
    bencher.with_inputs(|| data).bench_local_values(|mut data| {
        key.open_in_place_separate_tag(
            aead::Nonce::assume_unique_for_key([0; 12]),
            aead::Aad::from(b"header"),
            tag,
            &mut data,
            0..,
        )
        .unwrap();
        divan::black_box(data)
    });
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

#[divan::bench(types = [Sha256, Sha384], consts = [64, 16384])]
fn hash<T: RingHash, const N: usize>() -> T::Out {
    let mut hash = T::new();
    hash.update(divan::black_box(&[0; N]));
    hash.finish()
}

#[divan::bench(types = [Sha256, Sha384], consts = [64, 16384])]
fn ring_hash<T: RingHash, const N: usize>() -> digest::Digest {
    digest::digest(T::ring(), divan::black_box(&[0; N]))
}

#[divan::bench]
fn hkdf_expand() -> [u8; 32] {
    let mut out = [0; 32];
    Sha256::hkdf_expand(divan::black_box(&[1; 32]), &[b"info"], &mut out).unwrap();
    out
}

#[divan::bench]
fn ring_hkdf_expand() -> [u8; 32] {
    let prk = hkdf::Prk::new_less_safe(hkdf::HKDF_SHA256, divan::black_box(&[1; 32]));
    let mut out = [0; 32];
    prk.expand(&[b"info"], hkdf::HKDF_SHA256)
        .unwrap()
        .fill(&mut out)
        .unwrap();
    out
}

#[divan::bench(types = [X25519, P256, P384, X25519MlKem768])]
fn exchange<T: KeyExchange>() {
    let mut random = |out: &mut [u8]| out.fill(42);
    let (secret, offer) = T::offer(&mut random);
    let (answer, shared) = T::answer(&mut random, offer.as_ref()).unwrap();
    let finished = T::finish(&secret, answer.as_ref()).unwrap();
    divan::black_box((shared, finished));
}

#[divan::bench(args = [&agreement::X25519, &agreement::ECDH_P256, &agreement::ECDH_P384])]
fn ring_exchange(algorithm: &'static agreement::Algorithm) {
    let random = rand::SystemRandom::new();
    let a = agreement::EphemeralPrivateKey::generate(algorithm, &random).unwrap();
    let b = agreement::EphemeralPrivateKey::generate(algorithm, &random).unwrap();
    let a_public = a.compute_public_key().unwrap();
    let b_public = b.compute_public_key().unwrap();
    agreement::agree_ephemeral(
        a,
        &agreement::UnparsedPublicKey::new(algorithm, b_public),
        |shared| {
            divan::black_box(shared);
        },
    )
    .unwrap();
    agreement::agree_ephemeral(
        b,
        &agreement::UnparsedPublicKey::new(algorithm, a_public),
        |shared| {
            divan::black_box(shared);
        },
    )
    .unwrap();
}

#[divan::bench]
fn ecdsa_sign(bencher: divan::Bencher) {
    let key = EcdsaP256Sha256::private(&[1; 32]).unwrap();
    bencher.bench_local(|| {
        let mut out = [0; 72];
        EcdsaP256Sha256::sign(
            &key,
            &mut |_: &mut [u8]| {},
            divan::black_box(b"message"),
            &mut out,
        )
        .unwrap();
        divan::black_box(out)
    });
}

#[divan::bench]
fn ring_ecdsa_sign(bencher: divan::Bencher) {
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
    bencher.bench_local(|| key.sign(&random, divan::black_box(b"message")).unwrap());
}

#[divan::bench]
fn ecdsa_verify(bencher: divan::Bencher) {
    let key = EcdsaP256Sha256::private(&[1; 32]).unwrap();
    let public = key.verifying_key().to_sec1_point(false);
    let mut out = [0; 72];
    let len = EcdsaP256Sha256::sign(&key, &mut |_: &mut [u8]| {}, b"message", &mut out).unwrap();
    bencher.bench_local(|| {
        EcdsaP256Sha256::verify(public.as_bytes(), divan::black_box(b"message"), &out[..len])
            .unwrap()
    });
}

#[divan::bench]
fn ring_ecdsa_verify(bencher: divan::Bencher) {
    let key = EcdsaP256Sha256::private(&[1; 32]).unwrap();
    let public = key.verifying_key().to_sec1_point(false);
    let mut out = [0; 72];
    let len = EcdsaP256Sha256::sign(&key, &mut |_: &mut [u8]| {}, b"message", &mut out).unwrap();
    let key =
        signature::UnparsedPublicKey::new(&signature::ECDSA_P256_SHA256_ASN1, public.as_bytes());
    bencher.bench_local(|| {
        key.verify(divan::black_box(b"message"), &out[..len])
            .unwrap()
    });
}

#[divan::bench]
fn ed25519_verify(bencher: divan::Bencher) {
    let key = signature::Ed25519KeyPair::from_seed_unchecked(&[1; 32]).unwrap();
    let signed = key.sign(b"message");
    bencher.bench_local(|| {
        Ed25519::verify(
            key.public_key().as_ref(),
            divan::black_box(b"message"),
            signed.as_ref(),
        )
        .unwrap()
    });
}

#[divan::bench]
fn ring_ed25519_verify(bencher: divan::Bencher) {
    let key = signature::Ed25519KeyPair::from_seed_unchecked(&[1; 32]).unwrap();
    let signed = key.sign(b"message");
    let key = signature::UnparsedPublicKey::new(&signature::ED25519, key.public_key());
    bencher.bench_local(|| {
        key.verify(divan::black_box(b"message"), signed.as_ref())
            .unwrap()
    });
}
