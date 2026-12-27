//! Driving key exchange, AEAD seal and open, transcript hashing and signature
//! verification solely through [`CryptoProvider`], against RFC 8448 section 6.

use fictionet_crypto::RustCrypto;
use fictionet_crypto_traits::{
    Aead, CryptoProvider, Error, KeyExchange, Random, SignatureVerifier,
};
use fictionet_kdf::IncrementalHash;

fn hex(text: &str) -> Vec<u8> {
    let digits: Vec<u8> = text
        .bytes()
        .filter(|b| !b.is_ascii_whitespace())
        .map(|b| match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => panic!("invalid hex digit"),
        })
        .collect();
    assert_eq!(digits.len() % 2, 0);
    digits
        .as_chunks::<2>()
        .0
        .iter()
        .map(|[hi, lo]| hi * 16 + lo)
        .collect()
}

struct Printed<'a>(&'a [u8]);

impl Random for Printed<'_> {
    fn fill(&mut self, out: &mut [u8]) {
        out.copy_from_slice(self.0);
    }
}

// RFC 8448 section 6 handshake messages.
const CLIENT_HELLO: &str = "\
    01 00 00 bc 03 03 6a 47 22 36 32 8b 83 af 40 38 6d 3a 3e 1f 1c e6 24 fa
    4e d8 9a b8 65 a4 ff 0f 41 44 ce 3a e2 33 00 00 06 13 01 13 03 13 02 01
    00 00 8d 00 00 00 0b 00 09 00 00 06 73 65 72 76 65 72 ff 01 00 01 00 00
    0a 00 14 00 12 00 1d 00 17 00 18 00 19 01 00 01 01 01 02 01 03 01 04 00
    33 00 26 00 24 00 1d 00 20 08 9c c2 67 1f 73 8d 9a 67 1e 5b 2e 46 49 81
    d0 5b 76 e3 61 aa 22 ae a9 1f 1d 49 ca 10 a7 a3 62 00 2b 00 03 02 03 04
    00 0d 00 20 00 1e 04 03 05 03 06 03 02 03 08 04 08 05 08 06 04 01 05 01
    06 01 02 01 04 02 05 02 06 02 02 02 00 2d 00 02 01 01 00 1c 00 02 40 01";

const SERVER_HELLO: &str = "\
    02 00 00 56 03 03 3b 50 fd f1 c3 d5 72 e4 0e 68 95 3e 7f ff 4e 27 58 45
    9c 59 af a0 58 2c 0e a0 32 87 42 55 fe 6e 00 13 01 00 00 2e 00 33 00 24
    00 1d 00 20 6c 2e 50 e8 65 91 9a 6b 5a 12 df af 91 8f 92 b4 42 56 7b 0f
    89 bc 54 47 8c 69 21 36 66 58 f0 62 00 2b 00 02 03 04";

const ENCRYPTED_EXTENSIONS: &str = "\
    08 00 00 24 00 22 00 0a 00 14 00 12 00 1d 00 17 00 18 00 19 01 00 01 01
    01 02 01 03 01 04 00 1c 00 02 40 01 00 00 00 00";

const CERTIFICATE_REQUEST: &str = "\
    0d 00 00 27 00 00 24 00 0d 00 20 00 1e 04 03 05 03 06 03 02 03 08 04 08
    05 08 06 04 01 05 01 06 01 02 01 04 02 05 02 06 02 02 02";

const SERVER_CERTIFICATE: &str = "\
    0b 00 01 3b 00 00 01 37 00 01 32 30 82 01 2e 30 81 d5 a0 03 02 01 02 02
    01 07 30 0a 06 08 2a 86 48 ce 3d 04 03 02 30 13 31 11 30 0f 06 03 55 04
    03 13 08 65 63 64 73 61 32 35 36 30 1e 17 0d 31 36 30 37 33 30 30 31 32
    34 30 30 5a 17 0d 32 36 30 37 33 30 30 31 32 34 30 30 5a 30 13 31 11 30
    0f 06 03 55 04 03 13 08 65 63 64 73 61 32 35 36 30 59 30 13 06 07 2a 86
    48 ce 3d 02 01 06 08 2a 86 48 ce 3d 03 01 07 03 42 00 04 08 d5 30 16 15
    75 f4 cf e7 f1 54 ee 34 48 18 00 86 00 1e 88 43 1a 79 ee 62 ee 6e 2f 83
    ef 38 ba 61 e9 fb 37 f3 4e 00 7a 7d f4 d2 f5 b5 6d 1f 04 ec e4 5d 62 1f
    46 84 06 f5 c3 a1 51 58 94 8d d0 a3 1a 30 18 30 09 06 03 55 1d 13 04 02
    30 00 30 0b 06 03 55 1d 0f 04 04 03 02 07 80 30 0a 06 08 2a 86 48 ce 3d
    04 03 02 03 48 00 30 45 02 21 00 df 30 fd 45 07 f5 ed d2 2c 1a 6f f8 6d
    b4 79 ca 69 3f ee ca 3b 71 b3 f9 ef 55 6b 29 37 c0 59 4d 02 20 62 e2 a4
    72 50 d3 20 fe a8 3c 7e 2d cb 5b 76 a5 0e 02 00 c0 9a db d1 3f ee 94 6e
    51 3e 01 1d 11 00 00";

const SERVER_CERTIFICATE_VERIFY: &str = "\
    0f 00 00 4b 04 03 00 47 30 45 02 21 00 d7 a4 d3 4b d5 4f 55 fe e1 a8 96
    25 67 8c 3d d5 e5 f6 0d ac 73 ec 94 0c 5c 7b 93 04 a0 20 84 a9 02 20 28
    9f 59 5e d4 88 b9 ac 68 9a 3d 19 2b 1a 8b b3 8f 34 af 78 74 c0 59 c9 80
    6a 1f 38 26 93 53 e8";

const SERVER_FINISHED: &str = "\
    14 00 00 20 93 b7 0c df 47 81 98 5b 96 34 5c aa c7 01 b4 e7 50 d3 04 2d
    f1 a6 89 d8 fa ca 81 22 51 11 3c 11";

const SERVER_FLIGHT_RECORD: &str = "\
    17 03 03 02 16 6d 0a 7a c0 79 b3 2a 94 aa 68 c4 e2 89 3e 8b d0 d3 c1 85
    f5 49 c2 36 fb bc e3 d6 47 f0 8f 3c 94 a2 bf 42 4d 87 08 88 36 05 ad 89
    55 f9 77 18 b0 21 3d ea d1 3d fb 23 eb b8 38 1d a5 82 75 66 12 bc b5 a5
    d4 08 47 71 9f be 9f 17 9b fa e6 56 f3 ec fd 59 a4 c0 d3 51 32 ce 41 8a
    7e 46 f6 b6 a6 06 22 f8 a6 c0 6b 28 d8 33 60 16 35 63 be 9c 37 f9 7e b9
    02 32 69 24 a7 2b 3e d8 c8 38 12 77 d1 58 1c ab 9c 37 15 ac 24 01 39 84
    67 ad 7e bf ab 3d 0c 34 19 e7 50 10 4f 7d 62 c5 02 79 01 f2 e4 cd 4c a5
    b8 07 1e b0 3d 3c 73 2d 83 21 50 66 df c4 d2 91 d4 c1 ff 3b 8d 7e 42 98
    f6 77 d4 d5 1d ea 11 68 d8 f1 6c b2 7b a4 02 66 31 3a 1f ed f9 e2 3c c7
    7f 76 54 50 f9 e9 6f 05 d0 8f 3d a2 45 b1 4d 49 46 f0 7e c8 1e ed 6d 56
    f2 6b d5 74 f0 b7 f7 c7 04 70 37 c1 6f ce 3b 23 75 4e 66 2f ad 73 e2 b7
    21 3f 6a f2 96 76 9c 99 a1 d3 8e 62 32 e0 ec 8d c4 f8 4d 6a a6 f7 de 38
    87 be 00 57 86 2f 90 18 e0 ab 39 67 05 aa 40 90 ab 5f 2d ff 63 25 a5 57
    e7 32 0d 4e ff d4 6b b4 f9 97 d1 63 20 7c ce 66 65 29 4a a4 46 55 41 e3
    fe 37 ee 73 50 65 9e a5 50 d6 dc b6 af 3c 51 88 52 c7 a1 4c 3c c1 5b c3
    2b 32 73 bd f1 75 1d a1 84 20 31 35 b1 17 d3 00 20 4f b1 2d 58 ca 9a c3
    4b 68 ec a2 70 30 83 2f 7a 4b 46 d2 a5 57 57 f6 3f e8 f6 e8 5a c4 74 69
    e6 19 8d a8 8a 64 58 6b f2 3c 69 59 0d e8 22 26 3b e7 5f d8 36 84 72 40
    c4 8f 8c 14 5c d6 bd 69 89 62 e7 ed c2 34 eb e5 92 31 35 1e ef 8d 76 52
    cf 3b 08 ab 3a f6 e5 ec 74 c5 8a 8d a3 4b 39 f9 b0 d6 c4 27 9a 9a 1f 82
    07 17 29 e7 05 9d d7 f7 b9 5b 94 33 c4 68 4c e1 89 1a 6d 33 43 2d 52 ed
    db 0b 8c ee 91 81 d4 03 ec cc 12 99 1f 1a d4 aa 62 c3 60 49 71 3a 7b b1
    35 fd da 66 61 a0 5a 93 f8 c1 6f";

fn drive_key_exchange<P: CryptoProvider>() {
    let client_private = hex(
        "c0 40 b2 bb 8f 3a dd d2 0f d4 05 8c 54 70 03 a3 c6 f9 c1 cd 91 5d 5e 53
        5c 87 d8 d1 91 aa f0 71",
    );
    let server_private = hex(
        "73 82 a5 ad 1c dd 20 56 ae 18 cc 70 8b d0 07 d9 81 30 db e2 cd 4d 9e ad
        9b 96 95 2b ec bb 08 88",
    );
    let expected_client_share = hex(
        "08 9c c2 67 1f 73 8d 9a 67 1e 5b 2e 46 49 81 d0 5b 76 e3 61 aa 22 ae a9
        1f 1d 49 ca 10 a7 a3 62",
    );
    let expected_server_reply = hex(
        "6c 2e 50 e8 65 91 9a 6b 5a 12 df af 91 8f 92 b4 42 56 7b 0f 89 bc 54 47
        8c 69 21 36 66 58 f0 62",
    );
    let expected_secret = hex(
        "7d c1 14 f6 47 5d fa 79 77 be 73 6e f7 cb eb c4 8c 70 32 9e 8e 9a 74 b4
        d7 03 3c 43 f9 59 7d 4f",
    );

    let mut share = vec![0; P::X25519::SHARE];
    let active = P::X25519::start(&mut Printed(&client_private), &mut share).unwrap();
    assert_eq!(share, expected_client_share);

    let mut reply = vec![0; P::X25519::REPLY];
    let mut server_secret = vec![0; P::X25519::SECRET];
    P::X25519::start_and_complete(
        &mut Printed(&server_private),
        &share,
        &mut reply,
        &mut server_secret,
    )
    .unwrap();
    assert_eq!(reply, expected_server_reply);
    assert_eq!(server_secret, expected_secret);

    let mut client_secret = vec![0; P::X25519::SECRET];
    P::X25519::complete(&active, &reply, &mut client_secret).unwrap();
    assert_eq!(client_secret, expected_secret);
}

fn drive_aead<P: CryptoProvider>() {
    let key = hex("6c b6 e6 06 19 d8 c7 35 5c 5d 4c 4b c2 be 90 d5");
    let nonce: [u8; 12] = hex("64 f2 39 53 0c 3b 88 8f de 85 e0 be")
        .try_into()
        .unwrap();
    let record = hex(SERVER_FLIGHT_RECORD);
    let aad = &record[..5];
    let expected_ciphertext = &record[5..record.len() - 16];
    let expected_tag: [u8; 16] = record[record.len() - 16..].try_into().unwrap();

    let mut inner_plaintext = Vec::new();
    for message in [
        ENCRYPTED_EXTENSIONS,
        CERTIFICATE_REQUEST,
        SERVER_CERTIFICATE,
        SERVER_CERTIFICATE_VERIFY,
        SERVER_FINISHED,
    ] {
        inner_plaintext.extend_from_slice(&hex(message));
    }
    // RFC 8446 section 5.2: inner content type 22 (handshake).
    inner_plaintext.push(22);

    let cipher = P::Aes128Gcm::new_from_slice(&key).unwrap();
    let mut sealed = inner_plaintext.clone();
    let mut tag = [0; 16];
    cipher
        .encrypt_in_place_detached(&nonce, aad, &mut sealed, &mut tag)
        .unwrap();
    assert_eq!(sealed, expected_ciphertext);
    assert_eq!(tag, expected_tag);

    let mut opened = expected_ciphertext.to_vec();
    cipher
        .decrypt_in_place_detached(&nonce, aad, &mut opened, &expected_tag)
        .unwrap();
    assert_eq!(opened, inner_plaintext);

    let mut bad_tag = expected_tag;
    bad_tag[0] ^= 1;
    assert_eq!(
        cipher.decrypt_in_place_detached(&nonce, aad, &mut sealed, &bad_tag),
        Err(Error::Tag)
    );
}

fn drive_signature<P: CryptoProvider>() {
    let mut transcript = P::Sha256::start();
    for message in [
        CLIENT_HELLO,
        SERVER_HELLO,
        ENCRYPTED_EXTENSIONS,
        CERTIFICATE_REQUEST,
        SERVER_CERTIFICATE,
    ] {
        P::Sha256::update(&mut transcript, &hex(message));
    }
    let mut hash = vec![0; P::Sha256::OUT];
    P::Sha256::finish(transcript, &mut hash);

    // RFC 8446 section 4.4.3: 64 spaces, context string, 0x00, transcript hash.
    let mut content = vec![0x20; 64];
    content.extend_from_slice(b"TLS 1.3, server CertificateVerify");
    content.push(0);
    content.extend_from_slice(&hash);

    // The server certificate's subjectPublicKey bit string contents (uncompressed P-256 point).
    let public_key = hex(
        "04 08 d5 30 16 15 75 f4 cf e7 f1 54 ee 34 48 18 00 86 00 1e 88 43 1a 79
        ee 62 ee 6e 2f 83 ef 38 ba 61 e9 fb 37 f3 4e 00 7a 7d f4 d2 f5 b5 6d 1f
        04 ec e4 5d 62 1f 46 84 06 f5 c3 a1 51 58 94 8d d0",
    );
    // CertificateVerify signature bytes (after 4-byte handshake header, 2-byte scheme, 2-byte length).
    let verify_message = hex(SERVER_CERTIFICATE_VERIFY);
    let signature = &verify_message[8..];

    P::EcdsaSecp256r1Sha256::verify_signature(&public_key, &content, signature).unwrap();

    let mut bad_signature = signature.to_vec();
    bad_signature[signature.len() - 1] ^= 1;
    assert_eq!(
        P::EcdsaSecp256r1Sha256::verify_signature(&public_key, &content, &bad_signature),
        Err(Error::Signature)
    );
}

fn rfc8448_through_provider<P: CryptoProvider>() {
    drive_key_exchange::<P>();
    drive_aead::<P>();
    drive_signature::<P>();
}

#[test]
fn rust_crypto_provider_matches_rfc8448() {
    rfc8448_through_provider::<RustCrypto>();
}
