//! The signature schemes against published vectors (RFC 6979, RFC 8032 and
//! Wycheproof RSA), with tampered messages, signatures and keys refused.

use fictionet_crypto::*;

#[test]
fn published_rsa_acceptance_and_rejection() {
    rsa_properties::<RsaPkcs1Sha256>(&RSA_PKCS1_SHA256);
    rsa_properties::<RsaPkcs1Sha384>(&RSA_PKCS1_SHA384);
    rsa_properties::<RsaPkcs1Sha512>(&RSA_PKCS1_SHA512);
    rsa_properties::<RsaPssSha256>(&RSA_PSS_SHA256);
    rsa_properties::<RsaPssSha384>(&RSA_PSS_SHA384);
    rsa_properties::<RsaPssSha512>(&RSA_PSS_SHA512);
}

fn hex(s: &str) -> Vec<u8> {
    let s: String = s.chars().filter(|c| !c.is_whitespace()).collect();
    assert_eq!(s.len() % 2, 0);
    s.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|p| u8::from_str_radix(std::str::from_utf8(p).unwrap(), 16).unwrap())
        .collect()
}

struct CountingRandom(usize);

impl Random for CountingRandom {
    fn fill(&mut self, out: &mut [u8]) {
        self.0 += out.len();
        out.fill(42);
    }
}

fn properties<S: Sign>(
    private: &[u8],
    public: &[u8],
    other_public: &[u8],
    message: &[u8],
    published: &[u8],
) {
    let key = S::private(private).unwrap();
    let mut random = CountingRandom(0);
    let mut signature = [0; 104];
    let len = S::sign(&key, &mut random, message, &mut signature).unwrap();
    let mut again = [0; 104];
    let again_len = S::sign(&key.clone(), &mut random, message, &mut again).unwrap();
    assert_eq!(&signature[..len], &again[..again_len]);
    assert_eq!(&signature[..len], published);
    assert_eq!(random.0, 0);
    S::verify_signature(public, message, published).unwrap();
    S::verify_signature(public, message, &signature[..len]).unwrap();
    assert!(S::verify_signature(other_public, message, &signature[..len]).is_err());
    let mut changed_message = message.to_vec();
    if let Some(byte) = changed_message.first_mut() {
        *byte ^= 1;
    } else {
        changed_message.push(1);
    }
    assert_eq!(
        S::verify_signature(public, &changed_message, &signature[..len]),
        Err(Error::Signature)
    );
    for i in 0..len {
        let mut changed = signature;
        changed[i] ^= 1;
        assert!(S::verify_signature(public, message, &changed[..len]).is_err());
    }
    for len in [0, private.len() - 1, private.len() + 1] {
        assert!(matches!(S::private(&vec![1; len]), Err(Error::Length)));
    }
    for size in [0, len - 1] {
        assert_eq!(
            S::sign(&key, &mut random, message, &mut vec![0; size]),
            Err(Error::Length)
        );
    }
    for size in [0, len - 1, len + 1] {
        assert!(S::verify_signature(public, message, &vec![0; size]).is_err());
    }
    for size in [0, public.len() - 1, public.len() + 1] {
        assert!(S::verify_signature(&vec![0; size], message, published).is_err());
    }
    // The output is capacity, so a buffer larger than the signature must work.
    let mut larger = vec![0; len + 1];
    let used = S::sign(&key, &mut random, message, &mut larger).unwrap();
    S::verify_signature(public, message, &larger[..used]).unwrap();

    // Public key derivation must match the published public key and enforce capacity.
    assert_eq!(S::PUBLIC, public.len());
    let mut derived = vec![0; S::PUBLIC];
    assert_eq!(S::public(&key, &mut derived), Ok(S::PUBLIC));
    assert_eq!(derived.as_slice(), public);
    let mut larger_pub = vec![0xff; S::PUBLIC + 1];
    assert_eq!(S::public(&key, &mut larger_pub), Ok(S::PUBLIC));
    assert_eq!(&larger_pub[..S::PUBLIC], public);
    for size in [0, S::PUBLIC - 1] {
        assert_eq!(S::public(&key, &mut vec![0; size]), Err(Error::Length));
    }
}

struct SequenceRandom {
    draws: Vec<u8>,
    pos: usize,
}

impl SequenceRandom {
    const fn new(draws: Vec<u8>) -> Self {
        Self { draws, pos: 0 }
    }
}

impl Random for SequenceRandom {
    fn fill(&mut self, out: &mut [u8]) {
        for slot in out.iter_mut() {
            *slot = self.draws[self.pos % self.draws.len()];
            self.pos += 1;
        }
    }
}

fn generate_properties<S: Sign>(scalar_len: usize) {
    // First draw is all zeros (invalid ECDSA scalar), second draw is valid distinct bytes.
    let mut seed_a = vec![0u8; scalar_len];
    seed_a.extend((0..scalar_len).map(|i| (i as u8).wrapping_add(7)));
    let mut rng_a1 = SequenceRandom::new(seed_a.clone());
    let mut rng_a2 = SequenceRandom::new(seed_a);
    let key_a1 = S::generate(&mut rng_a1);
    let key_a2 = S::generate(&mut rng_a2);

    let mut pub_a1 = vec![0u8; S::PUBLIC];
    let mut pub_a2 = vec![0u8; S::PUBLIC];
    assert_eq!(S::public(&key_a1, &mut pub_a1), Ok(S::PUBLIC));
    assert_eq!(S::public(&key_a2, &mut pub_a2), Ok(S::PUBLIC));
    assert_eq!(pub_a1, pub_a2);

    // A different seed produces a distinct public key.
    let seed_b: Vec<u8> = (0..scalar_len)
        .map(|i| (i as u8).wrapping_add(99))
        .collect();
    let mut rng_b = SequenceRandom::new(seed_b);
    let key_b = S::generate(&mut rng_b);
    let mut pub_b = vec![0u8; S::PUBLIC];
    assert_eq!(S::public(&key_b, &mut pub_b), Ok(S::PUBLIC));
    assert_ne!(pub_a1, pub_b);

    // Signatures made with the generated private key verify under its derived public key.
    let mut sign_rng = CountingRandom(0);
    let mut sig = [0u8; 104];
    let msg = b"generated key verification";
    let sig_len = S::sign(&key_a1, &mut sign_rng, msg, &mut sig).unwrap();
    S::verify_signature(&pub_a1, msg, &sig[..sig_len]).unwrap();
    assert!(S::verify_signature(&pub_b, msg, &sig[..sig_len]).is_err());
}

#[test]
fn generate_and_public_derivation() {
    generate_properties::<EcdsaP256Sha256>(32);
    generate_properties::<EcdsaP384Sha384>(48);
    generate_properties::<Ed25519>(32);
}

#[test]
fn published_ecdsa() {
    use p256::elliptic_curve::sec1::ToSec1Point;
    // RFC 6979 Appendix A.2.5, SHA-256, message "sample". DER encodes the published r and s.
    let private = hex("C9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721");
    let public = hex(
        "04 60FED4BA255A9D31C961EB74C6356D68C049B8923B61FA6CE669622E60F29FB6
                           7903FE1008B8BC99A41AE9E95628BC64F2F1B20C2D7E9F5177A3C294D4462299",
    );
    let signature = hex(
        "3046022100 EFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716
                         022100 F7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8",
    );
    let other = p256::SecretKey::from_slice(&[1; 32])
        .unwrap()
        .public_key()
        .to_sec1_point(false);
    properties::<EcdsaP256Sha256>(&private, &public, other.as_bytes(), b"sample", &signature);
    assert!(matches!(
        EcdsaP256Sha256::private(&[0; 32]),
        Err(Error::Key)
    ));
    // RFC 6979 Appendix A.2.6, SHA-384, message "sample".
    let private = hex(
        "6B9D3DAD2E1B8C1C05B19875B6659F4DE23C3B667BF297BA9AA47740787137D896D5724E4C70A825F872C9EA60D2EDF5",
    );
    let public = hex("04 EC3A4E415B4E19A4568618029F427FA5DA9A8BC4AE92E02E06AAE5286B300C64DEF8F0EA9055866064A254515480BC13
                           8015D9B72D7D57244EA8EF9AC0C621896708A59367F9DFB9F54CA84B3F1C9DB1288B231C3AE0D4FE7344FD2533264720");
    let signature = hex("3066023100 94EDBB92A5ECB8AAD4736E56C691916B3F88140666CE9FA73D64C4EA95AD133C81A648152E44ACF96E36DD1E80FABE46
                         023100 99EF4AEB15F178CEA1FE40DB2603138F130E740A19624526203B6351D0A3A94FA329C145786E679E7B82C71A38628AC8");
    let other = p384::SecretKey::from_slice(&[1; 48])
        .unwrap()
        .public_key()
        .to_sec1_point(false);
    properties::<EcdsaP384Sha384>(&private, &public, other.as_bytes(), b"sample", &signature);
    assert!(matches!(
        EcdsaP384Sha384::private(&[0; 48]),
        Err(Error::Key)
    ));
}

#[test]
fn published_ed25519() {
    // RFC 8032 section 7.1, TEST 1. The signature is copied as four original lines.
    let private = hex("9d61b19deffd5a60ba844af492ec2cc4 4449c5697b326919703bac031cae7f60");
    let public = hex("d75a980182b10ab7d54bfed3c964073a 0ee172f3daa62325af021a68f707511a");
    let signature = hex("e5564300c360ac729086e2cc806e828a
                         84877f1eb8e5d974d873e06522490155
                         5fb8821590a33bacc61e39701cf9b46b
                         d25bf5f0595bbe24655141438e7a100b");
    let other = ed25519_dalek::SigningKey::from_bytes(&[1; 32]).verifying_key();
    properties::<Ed25519>(&private, &public, other.as_bytes(), b"", &signature);
}

/// An RSA verification case: a DER public key, a message with its valid
/// signature, and a message with an invalid one, all as hex.
struct RsaCase {
    public: &'static str,
    message: &'static str,
    signature: &'static str,
    bad_message: &'static str,
    bad_signature: &'static str,
}

/// Wycheproof `testvectors_v1/rsa_signature_2048_sha256_test.json`:
/// the first valid and first invalid case.
const RSA_PKCS1_SHA256: RsaCase = RsaCase {
    public: "\
        3082010a0282010100a2b451a07d0aa5f96e455671513550514a8a5b462ebef717094fa1fee82224\
        e637f9746d3f7cafd31878d80325b6ef5a1700f65903b469429e89d6eac8845097b5ab393189db92\
        512ed8a7711a1253facd20f79c15e8247f3d3e42e46e48c98e254a2fe9765313a03eff8f17e1a029\
        397a1fa26a8dce26f490ed81299615d9814c22da610428e09c7d9658594266f5c021d0fceca08d94\
        5a12be82de4d1ece6b4c03145b5d3495d4ed5411eb878daf05fd7afc3e09ada0f1126422f590975a\
        1969816f48698bcbba1b4d9cae79d460d8f9f85e7975005d9bc22c4e5ac0f7c1a45d12569a62807d\
        3b9a02e5a530e773066f453d1f5b4c2e9cf7820283f742b9d50203010001",
    message: "",
    signature: "\
        840f5dac53106dd1f9c57219224cf51289290c42f20466875ba8e830ac5690e541536fcc8ab03b73\
        1f82bf66d83f194e7e180b3963ec7a2f3f7904a7ce49aed47da4d4b79421eaf937d301b3e6961692\
        97b797c32c076a12be4de0b58e003c5123051a84a10c62f8dac2f42a8640008eb3c7cccd6760ff5b\
        51b689763922582845f048fb8150e5a7a6ca2eccc7bdc85349ad5b26c52137a79fa3fe5c29ab5cd7\
        615013219c1941b6708e9c3c23feff5febaf0c8ebca5750b54e3e6e99a3e876b396f27860b7f3ec4\
        e9191703c6332d944f6f69751167680c79c4f6b57f1cc8755d24b6ec158ccdbacdb23107a33cb6b3\
        32516c13274d1f9dccc21dced869e486",
    bad_message: "313233343030",
    bad_signature: "\
        8a0e82d4f334aca72a718b6f8f643f69c6048d619d5eba71263a5d2d3ac7a7af133b780c7595ca2c\
        982c006e861948f543cd0210c758691f9626842c25de2843ea314ca8eff285d47e0cffa54180af41\
        6004017034962a80a5959c3d3f1bfc154a4824462a93c014f6dfe920824f414a6e30e0e5944d480b\
        99949ec7bf64c4a7461575933b17d7d6b0178b5192392ace3ed8469e8ac1dacae51ad5d3ad73dcb2\
        13e056d04596e64d8c0703def3110c7cecc93ba8ac8059f0f3d66b89d8712c62b41d407e4b4a104f\
        4569558b0290c213cad6d0653898b9df8f4a453ab07d13bfb7598d505abbd0c4987e4f1ac66e1a52\
        3e113e370ab7cf990f0cc63f50f4f0a4",
};

/// Wycheproof `testvectors_v1/rsa_signature_2048_sha384_test.json`:
/// the first valid and first invalid case.
const RSA_PKCS1_SHA384: RsaCase = RsaCase {
    public: "\
        3082010a0282010100cda6fa5ca76bfe0492ec57e0a3bfff7272dc8d1e25ad1fb338aa050f02c104\
        e63133d6b5b7c4985ebbae9ac036a5b9c03074d60aec8e25baf392a0c430ff05b88e948805d3dd74\
        511d8885250a7b574215ada015c559076686e253ccc96c0815b1291ee787cc3363b4f77d930eb998\
        d7c582b24cea9ce21de9722791989863a27ebc80a00de5bd2f9228775e5a4ceb054d58c9be36a054\
        336971a13642dd9510dd696aa268db3aab2299d5d88f8e562434d1427094d3df8e72d1ef69b4ed34\
        d12bac375223b2a25cf227f735f816e85e17239304769a6082154cd15899fc1eaefb69b748a3e5ed\
        24d38372597de3e4e2a27b951d6ac7db182d6809d8ff511b7f0203010001",
    message: "",
    signature: "\
        c5b6f5fd8ea320880e9e27b0026b1d63bcd1152c72855853294b7683a759dee042be8bb0c350b0c3\
        1aea76e1ba2c6d79920c3e21b6e97b6cf46fabf92a701a7555540dd7c325e7c657fd9a079bc5a589\
        23d2ccaef51014acd6fc6e5296960362a94688f2cb2675d5062c5101c3875399b95143511e6ea156\
        ebbdd32c9ef8b061dc66e2c912bf2ae37e3ddcfd5f32a72412db8ba7a1ce3b44ea4c6e2a858b3f3c\
        b198cf41914e4970b03edb1bf81f8abea6371b469d2e80883d7760c0707dac808fb55e588b285153\
        b8ee5c32ffe90197991a567499d5ed62a6b810581901cf8abf086ddf84c10b03ad6845c977ec72d0\
        2028308cbd19daea2668865f00a23ab5",
    bad_message: "313233343030",
    bad_signature: "\
        3c1d887865eccd6eb7d794756f93819c8126fb018d483b6cea67e10364d2455505e228c95106d493\
        538c60d1203ca317aef7926e09e088a39e198915fcaaf316346db4ce62908464838efb7bca14041c\
        e4477fd55422b94396dd79883f9024d46b8f9838ca7b5851e2d935329365c917ca03e1c44443a960\
        2ae1cfb95ef89d9c7315f7e0b287a39d8133243c75ec0303339d88e937504b118ecedef756f746c6\
        a8b244d86ad9e02d02b24ee5e616455deea86beb334af9e294289cee20a7a135448739dcd48400da\
        80f15e060c312d4b981d63dba827ddb2751a89bc421ca600dbd5cc8915a1da43baa34d09e668d2cf\
        5847cd55b705d5e7fb7d355c42c88d4a",
};

/// Wycheproof `testvectors_v1/rsa_signature_2048_sha512_test.json`:
/// the first valid and first invalid case.
const RSA_PKCS1_SHA512: RsaCase = RsaCase {
    public: "\
        3082010a0282010100c2c4a860236d3c9096a076d6ba5107e0f7bd81e1ba916f7375724bd2b0b0b6\
        3956813715a3457ab0458b71fb35a45b27f9ef7ac3e579dea45dfbfd07819ed6b7021aa5336c5844\
        2aadd96ca9ee9d32473e9d9278562b4d10258ade6a98fb1c7cfdc3b3716ef5dec58cf73b359f3895\
        99b4b5865a9863519eb001c324387da755450db341309360e3807c0565b8e2c44fbd5e6e8d04d006\
        d7ee768b8e8436082a90fa0e837f32f46087ab4a0d9be28aa7da1794ceb0172a7f50ed20f6df641e\
        fbcbfd2aac89775c761a7310093c671c977fa18b0d6e01fb25f7a432b42c65359784c689205719c1\
        cf6e3a65dae2da434c326dde81bb6ffffbdbf6de5c16bba7490203010001",
    message: "",
    signature: "\
        b03dd72dc84b305ea811267a489aba10a1dc54b59f92e58546a2f0b6883f543512d621951352ef12\
        abafe4bd6e10c2e5b0eabbbbf1d081b66e535fc9b8ad379040c3c71ec8f2b4f5d319f5d2a0240a76\
        7ddb4de1fbc878b2c5e8e1e260217bbd70971789fedb8c677fc8193f67e4637239607c7b9d351186\
        8ccc0df372374abc685c9b4b74b2c5f11758f809b19bb3b5c464db870fea61ddfa5e18be2c4106f3\
        e165fe85a7f8241db2806d0fc3c45d8a7f1eb4ca411a46ac411b81c04fd8c4ced5eff497da6bcb8e\
        2fbe1f95cf4c3e761fc3037c82276f7ebfb7e6cc8534cb4fd34192074f580c6e31008df4f1404ae8\
        dbcb111503d4bdfe6e7107a1ab5cd8c6",
    bad_message: "313233343030",
    bad_signature: "\
        93611a697f527bb2d6e4193ea34e079e0b8ec8e4a516962a74cc91c157528bcf4654beb487f5eac5\
        ed445f858fcf8461e63fc657a57bd8226d980b212fb5e61111e0c654e0a6aa0c959f20001f6345a6\
        0ab14b8ef5631a81cdc552a04ad3f17eef287b011ce401be17900e79b4b045c12a90412a852131a1\
        b9ae7c31051e8fe6f066b4f7e1d8e9997aef10a8c516fa3d782c9aed73dcbaa1d9794de7300c607c\
        17607740f091c2dde354b58c0ed9d4b8fdc43e249847b494821bc9560fbc3c57f363e5d2bfcc488c\
        041f123fc379c7bc80a9ea6ae98b7fb76058f9260c0f5fa1000a7f865e5a63d1d279fc7f45277518\
        6608cae1f3b640594d4b3fd8af4a5a4c",
};

/// Wycheproof `testvectors_v1/rsa_pss_2048_sha256_mgf1_32_test.json`:
/// the first valid and first invalid case.
const RSA_PSS_SHA256: RsaCase = RsaCase {
    public: "\
        3082010a0282010100a2b451a07d0aa5f96e455671513550514a8a5b462ebef717094fa1fee82224\
        e637f9746d3f7cafd31878d80325b6ef5a1700f65903b469429e89d6eac8845097b5ab393189db92\
        512ed8a7711a1253facd20f79c15e8247f3d3e42e46e48c98e254a2fe9765313a03eff8f17e1a029\
        397a1fa26a8dce26f490ed81299615d9814c22da610428e09c7d9658594266f5c021d0fceca08d94\
        5a12be82de4d1ece6b4c03145b5d3495d4ed5411eb878daf05fd7afc3e09ada0f1126422f590975a\
        1969816f48698bcbba1b4d9cae79d460d8f9f85e7975005d9bc22c4e5ac0f7c1a45d12569a62807d\
        3b9a02e5a530e773066f453d1f5b4c2e9cf7820283f742b9d50203010001",
    message: "",
    signature: "\
        4f01e0c12b08625ecac89a69231906edf826380f37c959a96690d046316d68ffce9d5c471694fceb\
        fc6b45534864689256e4fc81c78e583f675d0c94b449647451e81beff01a11a516d5e5ce3f1a9104\
        37cb8a3a5096b19fb15f4524a35b23d89cdba12cf5b71aac1047b28c562df7c5542c34ce23a182cf\
        7e0e231934b17294799d44877a1d68ef1b8f073619b7618e6b7c22db20030d98cf591ffc3d4da5f5\
        8613ecd5ecfc3b40a1d02f40891ca43695cd4c088b05a8054c89c595a47e274816f35384226f7445\
        9ee63e25a1bfc03c360490552ec38343f8ace502f065303b00bc0ec320711b211fde92e57feb9013\
        c3609342495ec0d7cabdec21e54acc38",
    bad_message: "313233343030",
    bad_signature: "\
        67d1d1c0a398148625317c3f5e44b738bdf461c27a59594b39ebb2aebef233c7809379e54411411b\
        82d2e7ac88f989b58373d532c758baea121878ce9759441738d121881c1fa2d04421f02dd565b127\
        70d844611ed1873a0b64d822709a6b78d6d3892b294404bce6711001d6c3a54546c76a1d17819674\
        b0be904497a233b466fe4becc832dee740f9ab79e5b9f5db0b0f9aac0084ba05cebf42303b5ca2ad\
        95e3d61b29ed6475545c02e93e7b0e118af92f5cddb1faeb2cbc23c9e69c120e29df7fe31991e887\
        b3b29e77688c60e80be65cccf3d7861a7a14c39e6a6e5645568e2cc5e4a17b75db1dd415aadb45e1\
        12a9b582b2ff6e82a43d7a7347b7b56d",
};

/// Wycheproof `testvectors_v1/rsa_pss_2048_sha384_mgf1_48_test.json`:
/// the first valid and first invalid case.
const RSA_PSS_SHA384: RsaCase = RsaCase {
    public: "\
        3082010a0282010100cda6fa5ca76bfe0492ec57e0a3bfff7272dc8d1e25ad1fb338aa050f02c104\
        e63133d6b5b7c4985ebbae9ac036a5b9c03074d60aec8e25baf392a0c430ff05b88e948805d3dd74\
        511d8885250a7b574215ada015c559076686e253ccc96c0815b1291ee787cc3363b4f77d930eb998\
        d7c582b24cea9ce21de9722791989863a27ebc80a00de5bd2f9228775e5a4ceb054d58c9be36a054\
        336971a13642dd9510dd696aa268db3aab2299d5d88f8e562434d1427094d3df8e72d1ef69b4ed34\
        d12bac375223b2a25cf227f735f816e85e17239304769a6082154cd15899fc1eaefb69b748a3e5ed\
        24d38372597de3e4e2a27b951d6ac7db182d6809d8ff511b7f0203010001",
    message: "",
    signature: "\
        0e899239050ab21c102394e6d22090f51a225112a73257413b7fbc9dc5c479aa21537cbe2b126b69\
        b7857d97c58b5425cbd67b41e8b17c37d6df0bb0d73bd468103ac09a11ee5edaa42dad5080765b53\
        9921c031994cd02b367b586477ddf45a280499cc31d5f2853874836c0ed0c220cd388e698d94f10d\
        20f696030af751ba9ebe44a19341a9f539ceebee0c0da6ec6333da9c7bfd44b6e48ef29bc07c43e9\
        f0d829a888b6b19dd282dbe29e93d80c46a6fd0416c912967319b5c967c85002654f75ea03f5ad1e\
        3c7e5c696c01d0bbfbfbe22d3a5ead904c8d810b655443da34d76e2f71ff58401bc0d93adcd38175\
        c94a2ae6a2b4b8066b53a9fc38fa5740",
    bad_message: "313233343030",
    bad_signature: "\
        243c6bba129527fcd13b07b335a5203cb3d54965f0ff9ff6bcb24d9b410f360abb6ac198d434da1e\
        8071b18920540af6ee6ba3107557cb8c01ac00dd929c201b62f89401131d3db209e8c238a9458f16\
        0d966343afe088a2e35d034d91992505326ddf2d882cb1b26791fa13fd8756ff55efbb3ae800da65\
        a7cf78ad88bce6a83c3f42de3da0738e0cb18ac979ef11d798e73b5e8a49dcf88a112115e319750a\
        c828287b1e500512c0997fe094aa0309671291b0767cceab19340d2ba225887cafb8f4a772ffa822\
        22228c220bf8a6e1f4ea44ffaeab73315e880a4696a7d11c763e4b9d6c71aca3aecc27bde372c444\
        071c3df971e2b22f9e7c937d57ae6ad5",
};

/// Wycheproof `testvectors_v1/rsa_pss_4096_sha512_mgf1_64_test.json`:
/// the first valid and first invalid case.
const RSA_PSS_SHA512: RsaCase = RsaCase {
    public: "\
        3082020a0282020100c9a765c2661b4674cff3480e9a5e462ad0ad2fc9bc6fbef62847b3113d2099\
        1f653967971c28252753f5fbacce012c2a8ab592914d269efafa724fa4b920e340930c106f7b36f7\
        9cebf0e62e88e0e476888e9f0e22186acdb6c4523a232b65b4ff2cc22dc44f8a559527d79d7cd7dc\
        f3773212f7bb9aa133c31165cc663690bf123d73923c838929ccafee59d6c7095b8d4a74baf2d192\
        c9a4e87c4e12bc58013078b28a7789e82e9f31de1f4d6a2aa6e80632be8e4bdf263e8d49b09416fb\
        19c488c07ad8af722ab79182b23028a71e065d02412a9eebc46d7d8f4e03d79238d8c0cb4a97a9a1\
        200ebb6ec64042ebeccad9567526eeef12c17d94c1049c889970b96e94cc353172a268a49c5e8bee\
        13c15b39dec44f2c7a1aa37a7a0b6f72290acada32b1d8af1fc3dc8a89487ba81347cbeb1350925d\
        30f923958106b49959c871e7c1dba55da0772e362cf8621d78610868b894e16e5dfec96874a93a4c\
        f379b47e7e318ce315066d70ee3938140a60148f205085cef8a7700ca3c53d52a5756a63b3b16f15\
        3062b61262a68496210c8be4ef3f9029ca0ea0e3b3a0d5d6d226edbbf44daf8f045dc286ded3c4ec\
        4db6b45347079f33eaf98e3c95b4b60e79ef4a3093feec543703422ba74a118511c2193b54fe8b63\
        3866ed2c705ccbc6e7d9d3656809ec3d3356e7400a9648ec37505041e3e31af1c02eefe924a67047\
        d30203010001",
    message: "",
    signature: "\
        bbb7dab2ab26bb86660f02822cac2ce6317872ed07b83022e693c9ad38ca746437cb3601e26a39ed\
        4ee528e023a9f418d16c88bf0096e5e83aae2365ea8aae415f7012f5a303ad2bc37f9749d307ef9a\
        1e4b6a48e49770f46dec1b3a29c96d14bad91a441413012cc4a032f8b31d110fc1df22d0ad173be0\
        6ab6b81f557d85115b62cc5c557744048771d10ba187f39b28b6166c7560145192ad1e9f3b61a6bf\
        9bbfc61ea567ed5c95a807716644ecce8f33de35cccc7813a57605d5754db66a38c744ca7a468bba\
        3a0dac4046e472bcd98757383c5fe1c227763b3b1597f17e69f11599c16e7175d70cca60b719c008\
        e0629288679644015352c169cac298259cf5724671e316f4c914b522bb507d7f5afb3e9599901aa7\
        7ce431102a925cf3a66bd1708a8ed1f3428aa9aafe41fc433ea3ea0e5326efa65b42ffe1bc3b7eaf\
        d1c52302ecf7d3aa326067b6ed892af9ccb0ca0ca8dc1fa111bae768fed2213de448f8aef2497de8\
        3a2d046b7d9a4c1c487bf3892022a243dff3e3c3ba713032c5f6bc63d1f206d1831aaab55129787f\
        fcb18b164edecc6fbfb90284b3dfa6a28557b72864b1b8a63d8ad406339badab7b724dec46e4cfaa\
        c2b545537aeb3ec2b72d6266172eabd22dc276a626663940201bb08a6c91d59fcee8205667a54cb7\
        be5770cf6eb5fdbf4a6b76fcc5a7b34b6a56f1bf89ea8ff25ec364dbdfd5159e",
    bad_message: "313233343030",
    bad_signature: "\
        587b5619eaf818a1eafbc475ffe48009874aa959d9989f51b5e4241f9eccdc0c081d7a0c0b4cae96\
        57f0c1307b4b1d78a56859b81d75a3eb45a599f4ba695608909da05ac0bfca62832bf944738ce669\
        62455875ab4af87284abd40caf7751fd70fdff9adb834a6e8a502c2eec37785de104c5de5849e37c\
        0fe25b95fecf86dd0ecf1fe077072d13ee8c3dbfe9843aed1ae693a52f2270a497a5bcc253211721\
        1ba87993a2f808bf69fe20a959457b5869bb3c4234ca5edc43810774498017552b2472cd66db3237\
        26eeedb94325dd44cd387b2ce98e780d2da8b4898e5d417750ed918b652f16aebb8fcf3a333923cc\
        1c9275257cf870423eb88e715fc3acc3bef4c3437250b07acb31f4c5be53e94015bc93fc82b0faa6\
        e721999bb43926a7dd2405701cf648a54fbbd314840a0f2e9f4be069027c7cbaba97f0e39131ff61\
        bb9d4d12b092061435b924fa44cee843f702311299b0681e0fea42ae31a3dc3cb343be9b3e174d45\
        7515bd06ab5e1f5d1345fab7c3a12c82dd6c527e39e3fcc417c191d16dd7baf36925f1e041611557\
        610effc81e0dde0abeefbfde4ab546d4309baf668375b5187a2e8a8b85f6136511108829bc3eb06c\
        c0eb1448cf246cf4a38eca8508b73ed7c232165f5b5afe911df589216fd97a543d0d0adb47928875\
        daeaea26c7bc3542e3117f091fb45e12f12d51620c877d731552fc5b7248331b",
};

fn rsa_properties<S: SignatureVerifier>(case: &RsaCase) {
    use rsa::pkcs1::EncodeRsaPublicKey;
    let public: &[u8] = &hex(case.public);
    let message: &[u8] = &hex(case.message);
    let signature: &[u8] = &hex(case.signature);
    let bad_message: &[u8] = &hex(case.bad_message);
    let bad_signature: &[u8] = &hex(case.bad_signature);
    S::verify_signature(public, message, signature).unwrap();
    assert_eq!(
        S::verify_signature(public, bad_message, bad_signature),
        Err(Error::Signature)
    );
    let mut changed_message = message.to_vec();
    changed_message.push(1);
    assert_eq!(
        S::verify_signature(public, &changed_message, signature),
        Err(Error::Signature)
    );
    for i in 0..signature.len() {
        let mut changed = signature.to_vec();
        changed[i] ^= 1;
        assert_eq!(
            S::verify_signature(public, message, &changed),
            Err(Error::Signature)
        );
    }
    for size in [0, signature.len() - 1, signature.len() + 1] {
        assert_eq!(
            S::verify_signature(public, message, &vec![0; size]),
            Err(Error::Signature)
        );
    }
    for size in [0, public.len() - 1, public.len() + 1] {
        assert_eq!(
            S::verify_signature(&vec![0; size], message, signature),
            Err(Error::Key)
        );
    }
    let weak = rsa::RsaPublicKey::new(
        rsa::BigUint::from_bytes_be(&[0xff; 128]),
        rsa::BigUint::from(65537u32),
    )
    .unwrap();
    assert_eq!(
        S::verify_signature(weak.to_pkcs1_der().unwrap().as_bytes(), message, signature),
        Err(Error::Key)
    );
    let other = rsa::RsaPublicKey::new(
        rsa::BigUint::from_bytes_be(&[0xff; 256]),
        rsa::BigUint::from(65537u32),
    )
    .unwrap();
    assert_eq!(
        S::verify_signature(other.to_pkcs1_der().unwrap().as_bytes(), message, signature),
        Err(Error::Signature)
    );
}
