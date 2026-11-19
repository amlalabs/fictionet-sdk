//! TLS 1.3 application-data records, head to head: one record of 64, 1460
//! or 16384 content octets sealed by one side and opened by the other, per
//! call, with AES-128-GCM.
//!
//! Versions: the newest release of each crate that was at least two weeks
//! old on 2026-11-18, pinned exactly in Cargo.toml. rustls 0.23.46
//! (2026-10-14; the 0.24 releases are development previews), boring 5.4.0
//! (2026-10-30; 5.5.0 and 5.5.1 came out in the last two weeks), ring
//! 0.17.14 and rcgen 0.14.10.
//!
//! The rows, and what each covers that the others also cover:
//!
//! - `ours`: tls-shape's `Traffic::seal` then `Traffic::open`, with its
//!   `Aead` contract implemented by ring's AES-128-GCM. A call copies the
//!   plaintext into the record buffer, as a sender must, and the receiver
//!   finds it in place. This is the record layer: header, nonce, inner
//!   content type, padding scan, record limits, sequence numbers and the
//!   AEAD.
//! - `ours_null`: the same with an AEAD that does nothing: the record
//!   layer's own work alone.
//! - `rustls_records`: the same work through rustls's public record API,
//!   `crypto::cipher`: the `TLS13_AES_128_GCM_SHA256` suite's AEAD from the
//!   ring provider, its `MessageEncrypter` (which also allocates the record)
//!   and `MessageDecrypter`, plus `OutboundOpaqueMessage::encode` for the
//!   header. Same cipher crate (ring), same key, same cipher: this is the
//!   like-for-like row with `ours`.
//! - `rustls_connection`: a whole rustls client and server after a real
//!   handshake in memory. A call is `writer().write_all`, `write_tls` into a
//!   buffer, the peer's `read_tls`, `process_new_packets` and
//!   `reader().read` of the bytes. Over `rustls_records` it adds the
//!   plaintext queue, the fragmenter, the outgoing and incoming TLS buffers,
//!   the deframer and the copy out to the reader.
//! - `boring_connection`: `BoringSSL` through the `boring` crate, a whole
//!   connection after a real handshake over an in-memory duplex: the
//!   client's `ssl_write`, then the server's `ssl_read` of the same bytes.
//!   It is the counterpart of `rustls_connection`, not of `ours`.
//!   `BoringSSL` uses its own AES-GCM, not ring's, so its rows differ in the
//!   cipher as well as in the protocol code.
//!
//! Gaps. tls-shape is a spike: the record layer and handshake reassembly,
//! with no handshake, no key schedule driving it, no connection buffering
//! and no alerts; so only `ours` against `rustls_records` compares like with
//! like, and nothing here has a counterpart for the two connection rows.
//! Neither rustls nor `BoringSSL` offers a null cipher or a framing-only
//! record path through its public API (in rustls the framing lives inside
//! each provider's encrypter), so `ours_null` has no counterpart.
//!
//! Every benchmark checks before timing that the bytes delivered are the
//! bytes sent, and every call checks the delivered length; records sealed
//! by `ours` open under rustls's decrypter and rustls's open under ours.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::io::{self, Read, Write};
use std::rc::Rc;
use std::sync::Arc;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_engine_tls_shape::{Aead, Epoch, HEADER, NONCE, RECORD_LIMIT, Secret, TAG, Traffic};
use ring::aead::{AES_128_GCM, Aad, LessSafeKey, Nonce, UnboundKey};
use rustls::crypto::cipher::{
    InboundOpaqueMessage, Iv, MessageDecrypter, MessageEncrypter, OutboundChunks,
    OutboundPlainMessage,
};
use rustls::crypto::ring::cipher_suite::TLS13_AES_128_GCM_SHA256;
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer, ServerName};
use rustls::{
    ClientConfig, ClientConnection, ConnectionTrafficSecrets, ContentType, ProtocolVersion,
    RootCertStore, ServerConfig, ServerConnection,
};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

const SIZES: [usize; 3] = [64, 1460, 16384];

/// The plaintext of a record of `size` octets.
fn plaintext(size: usize) -> Vec<u8> {
    (1_u8..=251).cycle().take(size).collect()
}

/// ring's AES-128-GCM behind tls-shape's AEAD contract: the header is the
/// additional data, the inner plaintext is sealed in place and the tag
/// follows it.
struct RingAead(LessSafeKey);

impl RingAead {
    fn new(key: &[u8; 16]) -> Self {
        Self(LessSafeKey::new(
            UnboundKey::new(&AES_128_GCM, key).unwrap(),
        ))
    }
}

impl Aead for RingAead {
    fn seal(&self, nonce: &[u8; NONCE], record: &mut [u8], inner: usize) {
        let (header, rest) = record.split_at_mut(HEADER);
        let (body, tail) = rest.split_at_mut(inner);
        let tag = self
            .0
            .seal_in_place_separate_tag(
                Nonce::assume_unique_for_key(*nonce),
                Aad::from(&*header),
                body,
            )
            .expect("a record within the AEAD's limits");
        tail[..TAG].copy_from_slice(tag.as_ref());
    }

    fn open(&self, nonce: &[u8; NONCE], record: &mut [u8], inner: usize) -> bool {
        let (header, rest) = record.split_at_mut(HEADER);
        let tag: [u8; TAG] = rest[inner..inner + TAG].try_into().unwrap();
        self.0
            .open_in_place_separate_tag(
                Nonce::assume_unique_for_key(*nonce),
                Aad::from(&*header),
                ring::aead::Tag::from(tag),
                &mut rest[..inner],
                0..,
            )
            .is_ok()
    }
}

/// Does nothing: the record layer alone.
struct Null;

impl Aead for Null {
    fn seal(&self, _: &[u8; NONCE], _: &mut [u8], _: usize) {}
    fn open(&self, _: &[u8; NONCE], _: &mut [u8], _: usize) -> bool {
        true
    }
}

const fn traffic<A: Aead>(aead: A, iv: [u8; NONCE]) -> Traffic<A> {
    Traffic::keyed(
        Epoch::Application(false),
        aead,
        iv,
        Secret::empty(),
        u64::MAX,
    )
}

/// A self-signed certificate for "localhost" and its key.
struct Identity {
    certificate: CertificateDer<'static>,
    key: Vec<u8>,
    certificate_pem: String,
    key_pem: String,
}

fn identity() -> Identity {
    let made = rcgen::generate_simple_self_signed(vec!["localhost".to_owned()]).unwrap();
    Identity {
        certificate: made.cert.der().clone(),
        key: made.signing_key.serialize_der(),
        certificate_pem: made.cert.pem(),
        key_pem: made.signing_key.serialize_pem(),
    }
}

/// A ring provider offering only `TLS13_AES_128_GCM_SHA256`.
fn provider() -> Arc<rustls::crypto::CryptoProvider> {
    let mut provider = rustls::crypto::ring::default_provider();
    provider.cipher_suites = vec![TLS13_AES_128_GCM_SHA256];
    Arc::new(provider)
}

/// A rustls client and server, TLS 1.3 only, AES-128-GCM only.
fn rustls_pair(identity: &Identity, extract: bool) -> (ClientConnection, ServerConnection) {
    let mut roots = RootCertStore::empty();
    roots.add(identity.certificate.clone()).unwrap();
    let mut client = ClientConfig::builder_with_provider(provider())
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap()
        .with_root_certificates(roots)
        .with_no_client_auth();
    client.enable_secret_extraction = extract;
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(identity.key.clone()));
    let mut server = ServerConfig::builder_with_provider(provider())
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(vec![identity.certificate.clone()], key)
        .unwrap();
    server.enable_secret_extraction = extract;
    let name = ServerName::try_from("localhost").unwrap();
    let mut client = ClientConnection::new(Arc::new(client), name).unwrap();
    let mut server = ServerConnection::new(Arc::new(server)).unwrap();
    // The handshake, and the session tickets after it, until neither side
    // has anything to send.
    let mut wire = Vec::new();
    loop {
        let mut moved = false;
        while client.wants_write() {
            client.write_tls(&mut wire).unwrap();
        }
        if !wire.is_empty() {
            moved = true;
            server.read_tls(&mut &wire[..]).unwrap();
            server.process_new_packets().unwrap();
            wire.clear();
        }
        while server.wants_write() {
            server.write_tls(&mut wire).unwrap();
        }
        if !wire.is_empty() {
            moved = true;
            client.read_tls(&mut &wire[..]).unwrap();
            client.process_new_packets().unwrap();
            wire.clear();
        }
        if !moved {
            break;
        }
    }
    assert!(!client.is_handshaking() && !server.is_handshaking());
    assert_eq!(
        client.negotiated_cipher_suite().map(|suite| suite.suite()),
        Some(TLS13_AES_128_GCM_SHA256.suite())
    );
    (client, server)
}

/// The client-to-server traffic key of a real rustls handshake: its bytes
/// and IV, and rustls's own encrypter and decrypter for it.
struct Keys {
    key: [u8; 16],
    iv: [u8; NONCE],
    encrypter: Box<dyn MessageEncrypter>,
    decrypter: Box<dyn MessageDecrypter>,
}

fn keys(identity: &Identity) -> Keys {
    let (client, server) = rustls_pair(identity, true);
    let aead = TLS13_AES_128_GCM_SHA256.tls13().unwrap().aead_alg;
    let ConnectionTrafficSecrets::Aes128Gcm { key: sending, iv } =
        client.dangerous_extract_secrets().unwrap().tx.1
    else {
        panic!("AES-128-GCM was negotiated");
    };
    let ConnectionTrafficSecrets::Aes128Gcm {
        key: receiving,
        iv: _,
    } = server.dangerous_extract_secrets().unwrap().rx.1
    else {
        panic!("AES-128-GCM was negotiated");
    };
    assert_eq!(sending.as_ref(), receiving.as_ref(), "one direction's key");
    let key: [u8; 16] = sending.as_ref().try_into().unwrap();
    let iv: [u8; NONCE] = iv.as_ref().try_into().unwrap();
    Keys {
        key,
        iv,
        encrypter: aead.encrypter(sending, Iv::from(iv)),
        decrypter: aead.decrypter(receiving, Iv::from(iv)),
    }
}

/// One record through tls-shape: the plaintext copied in, sealed, opened.
/// Gives the content length the receiver found.
fn ours_record<A: Aead>(
    writer: &mut Traffic<A>,
    reader: &mut Traffic<A>,
    record: &mut [u8],
    data: &[u8],
) -> usize {
    record[HEADER..HEADER + data.len()].copy_from_slice(data);
    let Ok(total) = writer.seal(23, black_box(&mut *record), data.len(), 0) else {
        panic!("seal");
    };
    let Ok(opened) = reader.open(black_box(&mut *record), total) else {
        panic!("open");
    };
    opened.content
}

/// One record through rustls's record API at sequence `sequence`: sealed
/// into a new record, its header written, opened in place. Gives the
/// plaintext length the receiver found.
fn rustls_record(
    encrypter: &mut dyn MessageEncrypter,
    decrypter: &mut dyn MessageDecrypter,
    data: &[u8],
    sequence: u64,
) -> usize {
    let plain = OutboundPlainMessage {
        typ: ContentType::ApplicationData,
        version: ProtocolVersion::TLSv1_2,
        payload: OutboundChunks::Single(data),
    };
    let mut wire = encrypter.encrypt(plain, sequence).unwrap().encode();
    let message = InboundOpaqueMessage::new(
        ContentType::ApplicationData,
        ProtocolVersion::TLSv1_2,
        &mut black_box(&mut wire)[HEADER..],
    );
    let opened = decrypter.decrypt(message, sequence).unwrap();
    assert_eq!(opened.typ, ContentType::ApplicationData);
    opened.payload.len()
}

/// Records sealed by tls-shape open under rustls, and rustls's open under
/// tls-shape, with the same plaintext: the two are the same protocol.
fn check_interop(keys: &mut Keys, size: usize) {
    let data = plaintext(size);
    let mut record = vec![0u8; RECORD_LIMIT];
    let mut writer = traffic(RingAead::new(&keys.key), keys.iv);
    record[HEADER..HEADER + size].copy_from_slice(&data);
    let total = writer.seal(23, &mut record, size, 0).ok().unwrap();
    let message = InboundOpaqueMessage::new(
        ContentType::ApplicationData,
        ProtocolVersion::TLSv1_2,
        &mut record[HEADER..total],
    );
    let opened = keys.decrypter.decrypt(message, 0).unwrap();
    assert_eq!(opened.payload, &data[..], "rustls opens tls-shape's record");
    let plain = OutboundPlainMessage {
        typ: ContentType::ApplicationData,
        version: ProtocolVersion::TLSv1_2,
        payload: OutboundChunks::Single(&data),
    };
    let mut wire = keys.encrypter.encrypt(plain, 0).unwrap().encode();
    let mut reader = traffic(RingAead::new(&keys.key), keys.iv);
    let length = wire.len();
    let opened = reader.open(&mut wire, length).ok().unwrap();
    assert_eq!(opened.kind, 23);
    assert_eq!(&wire[HEADER..HEADER + opened.content], &data[..]);
}

/// tls-shape with ring's AES-128-GCM.
#[divan::bench(args = SIZES)]
fn ours(bencher: Bencher<'_, '_>, size: usize) {
    let mut keys = keys(&identity());
    check_interop(&mut keys, size);
    let data = plaintext(size);
    let mut writer = traffic(RingAead::new(&keys.key), keys.iv);
    let mut reader = traffic(RingAead::new(&keys.key), keys.iv);
    let mut record = vec![0u8; RECORD_LIMIT];
    assert_eq!(
        ours_record(&mut writer, &mut reader, &mut record, &data),
        size
    );
    assert_eq!(&record[HEADER..HEADER + size], &data[..]);
    let mut delivered = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(size)
        .bytes(size)
        .run(|| {
            delivered +=
                ours_record(&mut writer, &mut reader, &mut record, black_box(&data)) as u64;
        });
    assert_eq!(
        delivered,
        size as u64 * calls,
        "every record delivered whole"
    );
}

/// tls-shape's record layer alone.
#[divan::bench(args = SIZES)]
fn ours_null(bencher: Bencher<'_, '_>, size: usize) {
    let data = plaintext(size);
    let mut writer = traffic(Null, [7; NONCE]);
    let mut reader = traffic(Null, [7; NONCE]);
    let mut record = vec![0u8; RECORD_LIMIT];
    assert_eq!(
        ours_record(&mut writer, &mut reader, &mut record, &data),
        size
    );
    assert_eq!(&record[HEADER..HEADER + size], &data[..]);
    let mut delivered = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(size)
        .bytes(size)
        .run(|| {
            delivered +=
                ours_record(&mut writer, &mut reader, &mut record, black_box(&data)) as u64;
        });
    assert_eq!(
        delivered,
        size as u64 * calls,
        "every record delivered whole"
    );
}

/// rustls's record layer, through its public cipher API.
#[divan::bench(args = SIZES)]
fn rustls_records(bencher: Bencher<'_, '_>, size: usize) {
    let mut keys = keys(&identity());
    check_interop(&mut keys, size);
    let data = plaintext(size);
    let (encrypter, decrypter) = (&mut *keys.encrypter, &mut *keys.decrypter);
    // Sequence 0 went to the interoperability check.
    let mut sequence = 1u64;
    let mut delivered = 0u64;
    let calls = Bench::new(bencher).case(size).bytes(size).run(|| {
        delivered += rustls_record(encrypter, decrypter, black_box(&data), sequence) as u64;
        sequence += 1;
    });
    assert_eq!(
        delivered,
        size as u64 * calls,
        "every record delivered whole"
    );
}

/// One record through a whole rustls connection. Gives the octets the
/// server's reader gave back.
fn rustls_exchange(
    client: &mut ClientConnection,
    server: &mut ServerConnection,
    wire: &mut Vec<u8>,
    data: &[u8],
    out: &mut [u8],
) -> usize {
    client.writer().write_all(data).unwrap();
    wire.clear();
    while client.wants_write() {
        client.write_tls(wire).unwrap();
    }
    let mut incoming = &wire[..];
    while !incoming.is_empty() {
        server.read_tls(&mut incoming).unwrap();
        server.process_new_packets().unwrap();
    }
    let mut read = 0;
    while read < data.len() {
        read += server.reader().read(&mut out[read..]).unwrap();
    }
    read
}

#[divan::bench(args = SIZES)]
fn rustls_connection(bencher: Bencher<'_, '_>, size: usize) {
    let (mut client, mut server) = rustls_pair(&identity(), false);
    let data = plaintext(size);
    let mut wire = Vec::new();
    let mut out = vec![0u8; size];
    assert_eq!(
        rustls_exchange(&mut client, &mut server, &mut wire, &data, &mut out),
        size
    );
    assert_eq!(out, data, "the server reads what the client wrote");
    let mut delivered = 0u64;
    let calls = Bench::new(bencher).case(size).bytes(size).run(|| {
        delivered += rustls_exchange(
            &mut client,
            &mut server,
            &mut wire,
            black_box(&data),
            &mut out,
        ) as u64;
    });
    assert_eq!(
        delivered,
        size as u64 * calls,
        "every record delivered whole"
    );
}

/// One end of an in-memory duplex: reads what the other end wrote, and
/// would block when there is nothing.
struct End {
    incoming: Rc<RefCell<VecDeque<u8>>>,
    outgoing: Rc<RefCell<VecDeque<u8>>>,
}

impl Read for End {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let mut incoming = self.incoming.borrow_mut();
        if incoming.is_empty() {
            return Err(io::ErrorKind::WouldBlock.into());
        }
        incoming.read(buf)
    }
}

impl Write for End {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.outgoing.borrow_mut().extend(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn duplex() -> (End, End) {
    let a = Rc::new(RefCell::new(VecDeque::new()));
    let b = Rc::new(RefCell::new(VecDeque::new()));
    (
        End {
            incoming: a.clone(),
            outgoing: b.clone(),
        },
        End {
            incoming: b,
            outgoing: a,
        },
    )
}

type Boring = boring::ssl::SslStream<End>;

/// A `BoringSSL` client and server, TLS 1.3, after a real handshake.
fn boring_pair(identity: &Identity) -> (Boring, Boring) {
    use boring::pkey::PKey;
    use boring::ssl::{HandshakeError, Ssl, SslContext, SslMethod, SslVerifyMode, SslVersion};
    use boring::x509::X509;

    let mut server = SslContext::builder(SslMethod::tls()).unwrap();
    server
        .set_certificate(&X509::from_pem(identity.certificate_pem.as_bytes()).unwrap())
        .unwrap();
    server
        .set_private_key(&PKey::private_key_from_pem(identity.key_pem.as_bytes()).unwrap())
        .unwrap();
    server
        .set_min_proto_version(Some(SslVersion::TLS1_3))
        .unwrap();
    let mut client = SslContext::builder(SslMethod::tls()).unwrap();
    client
        .set_min_proto_version(Some(SslVersion::TLS1_3))
        .unwrap();
    // The certificate check is handshake work; the records do not see it.
    client.set_verify(SslVerifyMode::NONE);
    let (near, far) = duplex();
    let mut client = Some(Ssl::new(&client.build()).unwrap().connect(near));
    let mut server = Some(Ssl::new(&server.build()).unwrap().accept(far));
    let (mut done_client, mut done_server) = (None, None);
    while done_client.is_none() || done_server.is_none() {
        if let Some(step) = client.take() {
            match step {
                Ok(stream) => done_client = Some(stream),
                Err(HandshakeError::WouldBlock(mid)) => client = Some(mid.handshake()),
                Err(error) => panic!("client handshake: {error}"),
            }
        }
        if let Some(step) = server.take() {
            match step {
                Ok(stream) => done_server = Some(stream),
                Err(HandshakeError::WouldBlock(mid)) => server = Some(mid.handshake()),
                Err(error) => panic!("server handshake: {error}"),
            }
        }
    }
    let (client, mut server) = (done_client.unwrap(), done_server.unwrap());
    assert_eq!(client.ssl().version_str(), "TLSv1.3");
    let cipher = client.ssl().current_cipher().unwrap().standard_name();
    assert_eq!(cipher, Some("TLS_AES_128_GCM_SHA256"), "AES-128-GCM");
    // The server's session tickets wait in the client's incoming bytes; a
    // read takes them before the records start.
    let mut nothing = [0u8; 1];
    let mut client = client;
    match client.ssl_read(&mut nothing) {
        Err(error) if error.code() == boring::ssl::ErrorCode::WANT_READ => {}
        other => panic!("only tickets were waiting: {other:?}"),
    }
    match server.ssl_read(&mut nothing) {
        Err(error) if error.code() == boring::ssl::ErrorCode::WANT_READ => {}
        other => panic!("nothing was waiting: {other:?}"),
    }
    (client, server)
}

/// One record through `BoringSSL`: the client writes, the server reads.
/// Gives the octets the server read.
fn boring_exchange(client: &mut Boring, server: &mut Boring, data: &[u8], out: &mut [u8]) -> usize {
    assert_eq!(client.ssl_write(data).unwrap(), data.len());
    let mut read = 0;
    while read < data.len() {
        read += server.ssl_read(&mut out[read..]).unwrap();
    }
    read
}

#[divan::bench(args = SIZES)]
fn boring_connection(bencher: Bencher<'_, '_>, size: usize) {
    let (mut client, mut server) = boring_pair(&identity());
    let data = plaintext(size);
    let mut out = vec![0u8; size];
    assert_eq!(
        boring_exchange(&mut client, &mut server, &data, &mut out),
        size
    );
    assert_eq!(out, data, "the server reads what the client wrote");
    let mut delivered = 0u64;
    let calls = Bench::new(bencher).case(size).bytes(size).run(|| {
        delivered += boring_exchange(&mut client, &mut server, black_box(&data), &mut out) as u64;
    });
    assert_eq!(
        delivered,
        size as u64 * calls,
        "every record delivered whole"
    );
    assert!(
        server.get_ref().incoming.borrow().is_empty(),
        "the server read every record"
    );
}
