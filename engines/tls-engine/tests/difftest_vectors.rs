//! RFC 8448 vectors for the key schedule, Finished and application records.

use fictionet_crypto::{Hash, KeyExchange, Random, Sha256, X25519, tls13};
use fictionet_engine_tls::record::{Aead, HEADER, Traffic, UsageLimit};

#[path = "../benches/support/aead.rs"]
mod aead;
#[path = "../../../protocols/tls/tests/support/mod.rs"]
mod vectors;
use vectors::hex;

fn array<const N: usize>(input: &str) -> [u8; N] {
    hex(input).try_into().unwrap()
}

fn digest(bytes: &[u8]) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(bytes);
    hash.finish()
}

struct Draw([u8; 32]);
impl Random for Draw {
    fn fill(&mut self, out: &mut [u8]) {
        out.copy_from_slice(&self.0);
    }
}

#[test]
fn published_x25519_shares_and_shared_secret() {
    let mut client = Draw(array(
        "49 af 42 ba 7f 79 94 85 2d 71 3e f2 78 4b cb ca a7 91 1d e2 6a dc 56 42 cb 63 45 40 e7 ea 50 05",
    ));
    let mut server = Draw(array(
        "b1 58 0e ea df 6d d5 89 b8 ef 4f 2d 56 52 57 8c c8 10 e9 98 01 91 ec 8d 05 83 08 ce a2 16 a2 1e",
    ));
    let (private, offer) = X25519::offer(&mut client);
    assert_eq!(
        offer,
        array(
            "99 38 1d e5 60 e4 bd 43 d2 3d 8e 43 5a 7d ba fe b3 c0 6e 51 c1 3c ae 4d 54 13 69 1e 52 9a af 2c"
        )
    );
    let (answer, shared) = X25519::answer(&mut server, &offer).unwrap();
    assert_eq!(
        answer,
        array(
            "c9 82 88 76 11 20 95 fe 66 76 2b db f7 c6 72 e1 56 d6 cc 25 3b 83 3d f1 dd 69 b1 b0 4e 75 1f 0f"
        )
    );
    let expected = array(
        "8b d4 05 4f b5 5b 9d 63 fd fb ac f9 f0 4b 9f 0d 35 e6 d6 3f 53 75 63 ef d4 62 72 90 0f 89 49 2d",
    );
    assert_eq!(shared, expected);
    assert_eq!(X25519::finish(&private, &answer).unwrap(), expected);
    assert_eq!(
        X25519::finish(&private, &[0; 32]),
        Err(fictionet_crypto::Error::Share)
    );
}

#[test]
fn published_transcript_secrets_keys_finished_and_resumption() {
    let mut transcript = hex(vectors::CLIENT_HELLO);
    transcript.extend(hex(vectors::SERVER_HELLO));
    let hello_hash = array(
        "86 0c 06 ed c0 78 58 ee 8e 78 f0 e7 42 8c 58 ed d6 b4 3f 2c a3 e6 e9 5f 02 ed 06 3c f0 e1 ca d8",
    );
    assert_eq!(digest(&transcript), hello_hash);
    let shared = hex(
        "8b d4 05 4f b5 5b 9d 63 fd fb ac f9 f0 4b 9f 0d 35 e6 d6 3f 53 75 63 ef d4 62 72 90 0f 89 49 2d",
    );
    let handshake = tls13::Early::<Sha256>::new(None)
        .handshake(&shared)
        .unwrap();
    let client = handshake.client_traffic(&hello_hash).unwrap();
    let server = handshake.server_traffic(&hello_hash).unwrap();
    assert_eq!(
        client,
        array(
            "b3 ed db 12 6e 06 7f 35 a7 80 b3 ab f4 5e 2d 8f 3b 1a 95 07 38 f5 2e 96 00 74 6a 0e 27 a5 5a 21"
        )
    );
    assert_eq!(
        server,
        array(
            "b6 7b 7d 69 0c c1 6c 4e 75 e5 42 13 cb 2d 37 b4 e9 c9 12 bc de d9 10 5d 42 be fd 59 d3 91 ad 38"
        )
    );
    assert_eq!(
        tls13::traffic_keys::<Sha256, 16>(&client).unwrap(),
        (
            array("db fa a6 93 d1 76 2c 5b 66 6a f5 d9 50 25 8d 01"),
            array("5b d3 c7 1b 83 6e 0b 76 bb 73 26 5f")
        )
    );
    assert_eq!(
        tls13::traffic_keys::<Sha256, 16>(&server).unwrap(),
        (
            array("3f ce 51 60 09 c2 17 27 d0 f2 e4 e8 6e e4 03 bc"),
            array("5d 31 3e b2 67 12 76 ee 13 00 0b 30")
        )
    );
    assert_eq!(
        tls13::finished_key::<Sha256>(&server).unwrap(),
        array(
            "00 8d 3b 66 f8 16 ea 55 9f 96 b5 37 e8 85 c3 1f c0 68 bf 49 2c 65 2f 01 f2 88 a1 d8 cd c1 9f c8"
        )
    );
    let server_finished_hash = array(
        "96 08 10 2a 0f 1c cc 6d b6 25 0b 7b 7e 41 7b 1a 00 0e aa da 3d aa e4 77 7a 76 86 c9 ff 83 df 13",
    );
    assert_eq!(
        tls13::verify_data::<Sha256>(&client, &server_finished_hash).unwrap(),
        array(
            "a8 ec 43 6d 67 76 34 ae 52 5a c1 fc eb e1 1a 03 9e c1 76 94 fa c6 e9 85 27 b6 42 f2 ed d5 ce 61"
        )
    );
    published_application_schedule(&handshake.master().unwrap(), server_finished_hash);
}

fn published_application_schedule(master: &tls13::Master<Sha256>, server_finished_hash: [u8; 32]) {
    let client_app = master.client_traffic(&server_finished_hash).unwrap();
    let server_app = master.server_traffic(&server_finished_hash).unwrap();
    assert_eq!(
        client_app,
        array(
            "9e 40 64 6c e7 9a 7f 9d c0 5a f8 88 9b ce 65 52 87 5a fa 0b 06 df 00 87 f7 92 eb b7 c1 75 04 a5"
        )
    );
    assert_eq!(
        server_app,
        array(
            "a1 1a f9 f0 55 31 f8 56 ad 47 11 6b 45 a9 50 32 82 04 b4 f4 4b fb 6b 3a 4b 4f 1f 3f cb 63 16 43"
        )
    );
    assert_eq!(
        tls13::traffic_keys::<Sha256, 16>(&client_app).unwrap(),
        (
            array("17 42 2d da 59 6e d5 d9 ac d8 90 e3 c6 3f 50 51"),
            array("5b 78 92 3d ee 08 57 90 33 e5 23 d9")
        )
    );
    assert_eq!(
        tls13::traffic_keys::<Sha256, 16>(&server_app).unwrap(),
        (
            array("9f 02 28 3b 6c 9c 07 ef c2 6b b9 f2 ac 92 e3 56"),
            array("cf 78 2b 88 dd 83 54 9a ad f1 e9 84")
        )
    );
    assert_eq!(
        master.exporter(&server_finished_hash).unwrap(),
        array(
            "fe 22 f8 81 17 6e da 18 eb 8f 44 52 9e 67 92 c5 0c 9a 3f 89 45 2f 68 d8 ae 31 1b 43 09 d3 cf 50"
        )
    );
    let finished_hash = array(
        "20 91 45 a9 6e e8 e2 a1 22 ff 81 00 47 cc 95 26 84 65 8d 60 49 e8 64 29 42 6d b8 7c 54 ad 14 3d",
    );
    let resumption = master.resumption(&finished_hash).unwrap();
    assert_eq!(
        resumption,
        array(
            "7d f2 35 f2 03 1d 2a 05 12 87 d0 2b 02 41 b0 bf da f8 6c c8 56 23 1f 2d 5a ba 46 c4 34 ec 19 6c"
        )
    );
    assert_eq!(
        tls13::ticket_psk::<Sha256>(&resumption, &[0, 0]).unwrap(),
        array(
            "4e cd 0e b6 ec 3b 4d 87 f5 d6 02 8f 92 2c a4 c5 85 1a 27 7f d4 13 11 c9 e6 2d 2c 94 92 e1 c4 f3"
        )
    );
}

fn published_record<A: Aead>(
    send: A,
    receive: A,
    key_iv: [u8; 12],
    kind: u8,
    payload: &[u8],
    expected: &[u8],
) {
    let mut tx = Traffic::new(send, key_iv, UsageLimit::SequenceSpace).unwrap();
    let mut rx = Traffic::new(receive, key_iv, UsageLimit::SequenceSpace).unwrap();
    let mut wire = vec![0; expected.len()];
    wire[HEADER..HEADER + payload.len()].copy_from_slice(payload);
    assert_eq!(
        tx.seal(kind, &mut wire, payload.len(), 0).unwrap(),
        expected.len()
    );
    assert_eq!(wire, expected);
    let opened = rx.open(&mut wire).unwrap();
    assert_eq!((opened.kind, opened.content), (kind, payload.len()));
    assert_eq!(&wire[HEADER..HEADER + opened.content], payload);
    assert_eq!((tx.next_sequence(), rx.next_sequence()), (Some(1), Some(1)));
}

#[test]
fn published_finished_and_application_ciphertexts() {
    let _ = aead::peer_keys();
    let finished = hex(
        "14 00 00 20 a8 ec 43 6d 67 76 34 ae 52 5a c1 fc eb e1 1a 03 9e c1 76 94 fa c6 e9 85 27 b6 42 f2 ed d5 ce 61",
    );
    let protected = hex(
        "17 03 03 00 35 75 ec 4d c2 38 cc e6 0b 29 80 44 a7 1e 21 9c 56 cc 77 b0 51 7f e9 b9 3c 7a 4b fc 44 d8 7f 38 f8 03 38 ac 98 fc 46 de b3 84 bd 1c ae ac ab 68 67 d7 26 c4 05 46",
    );
    let key = array("db fa a6 93 d1 76 2c 5b 66 6a f5 d9 50 25 8d 01");
    let iv = array("5b d3 c7 1b 83 6e 0b 76 bb 73 26 5f");
    published_record(
        aead::RustCrypto::new(&key),
        aead::RustCrypto::new(&key),
        iv,
        22,
        &finished,
        &protected,
    );
    published_record(
        aead::Ring::new(&key),
        aead::Ring::new(&key),
        iv,
        22,
        &finished,
        &protected,
    );
    let payload: Vec<u8> = (0..50).collect();
    let protected = hex(
        "17 03 03 00 43 a2 3f 70 54 b6 2c 94 d0 af fa fe 82 28 ba 55 cb ef ac ea 42 f9 14 aa 66 bc ab 3f 2b 98 19 a8 a5 b4 6b 39 5b d5 4a 9a 20 44 1e 2b 62 97 4e 1f 5a 62 92 a2 97 70 14 bd 1e 3d ea e6 3a ee bb 21 69 49 15 e4",
    );
    let key = array("17 42 2d da 59 6e d5 d9 ac d8 90 e3 c6 3f 50 51");
    let iv = array("5b 78 92 3d ee 08 57 90 33 e5 23 d9");
    published_record(
        aead::RustCrypto::new(&key),
        aead::RustCrypto::new(&key),
        iv,
        23,
        &payload,
        &protected,
    );
    published_record(
        aead::Ring::new(&key),
        aead::Ring::new(&key),
        iv,
        23,
        &payload,
        &protected,
    );
}
