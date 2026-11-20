//! Record processing with the same AES-128-GCM provider and inputs on both sides.
//! rustls allocates each sealed record; our caller reuses its record buffer.
//! Opening gets a fresh copy of identical ciphertext outside the measured call.
//! The ring adapter opens in place without a failed-open backup buffer.
//! Endpoint rows include application copying and output consumption. rustls
//! establishes real TLS connections before timing. Our output FIFO pressure
//! has no equivalent slot-based rustls operation and is measured alone.
//! Hello rows have different scope: ours reads syntax and spans, while rustls
//! also parses typed extensions. Their ratio is not a like-for-like speedup.
use std::hint::black_box;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::ChaCha20;
use fictionet_engine_tls::control::{Connection, Output};
use fictionet_engine_tls::delivery::{Receive, Received};
use fictionet_engine_tls::handshake::{Epoch, MessageFragment, Receiver};
use fictionet_engine_tls::read::Read;
use fictionet_engine_tls::record::{Aead, HEADER, NONCE, Traffic, UsageLimit};
use fictionet_engine_tls::send::SendState;
use fictionet_engine_tls::share::HelloState;
use fictionet_engine_tls::transport::{Session, Transport};
use fictionet_engine_tls::write::Write;
use rustls::crypto::cipher::{InboundOpaqueMessage, OutboundChunks, OutboundPlainMessage};
use rustls::internal::msgs::codec::Codec;
use rustls::internal::msgs::message::MessagePayload;
use rustls::{ClientConnection, ContentType, ProtocolVersion, ServerConnection};

#[path = "support/aead.rs"]
mod aead;
#[path = "support/conformance.rs"]
mod conformance;
#[path = "support/endpoint.rs"]
mod endpoint;
#[path = "../../../protocols/tls/tests/support/mod.rs"]
mod vectors;

use aead::{KEY, peer_keys};
const IV: [u8; NONCE] = [0x9a; NONCE];
const SIZES: [usize; 2] = [64, 16384];
const BULK: usize = 64;

type Directions<A> = Write<A, Read<A, Receive<SendState<HelloState<ChaCha20, [u8; 32]>>>>>;
type Endpoint<A> = Transport<
    Session<Connection<Vec<u8>, Directions<A>>, [u8; 64], 4>,
    Output<Received<Vec<u8>>>,
    16,
>;

fn main() {
    println!(
        "State descriptors in bytes: ours endpoint {}, ours traffic {}, ours receiver {}, rustls client {}, rustls server {}",
        size_of::<Endpoint<aead::Ring>>(),
        size_of::<Traffic<aead::Ring>>(),
        size_of::<Receiver>(),
        size_of::<ClientConnection>(),
        size_of::<ServerConnection>()
    );
    println!(
        "Native RustCrypto descriptors in bytes: endpoint {}, traffic {}. Endpoint has four ticket slots and sixteen output slots.",
        size_of::<Endpoint<aead::RustCrypto>>(),
        size_of::<Traffic<aead::RustCrypto>>()
    );
    println!(
        "Descriptors exclude pointees: ring opens in place without a backup buffer; record and handshake buffers are caller owned. rustls connection descriptors also exclude heap buffers, keys and shared configuration. Endpoint receive rows preseal outside timing, copy application bytes to reusable storage, and consume each output. FIFO pressure rows include drain, retry when full, and queue restoration; rustls has no equivalent slot FIFO pressure."
    );
    endpoint::describe();
    fictionet_bench_support::main();
}

trait Cipher: Aead {
    fn keyed() -> Self;
}
impl Cipher for aead::Ring {
    fn keyed() -> Self {
        Self::new(&KEY)
    }
}
impl Cipher for aead::RustCrypto {
    fn keyed() -> Self {
        Self::new(&KEY)
    }
}

fn traffic<A: Aead>(cipher: A) -> Traffic<A> {
    Traffic::new(cipher, IV, UsageLimit::SequenceSpace).unwrap()
}

fn plaintext(size: usize) -> Vec<u8> {
    (0..size)
        .map(|i| i.to_le_bytes()[0].wrapping_mul(17))
        .collect()
}

const fn message(payload: &[u8]) -> OutboundPlainMessage<'_> {
    OutboundPlainMessage {
        typ: ContentType::ApplicationData,
        version: ProtocolVersion::TLSv1_3,
        payload: OutboundChunks::Single(payload),
    }
}

fn incoming(wire: &mut [u8]) -> InboundOpaqueMessage<'_> {
    InboundOpaqueMessage::new(
        ContentType::ApplicationData,
        ProtocolVersion::TLSv1_2,
        &mut wire[HEADER..],
    )
}

#[divan::bench(types = [aead::Ring, aead::RustCrypto], args = SIZES)]
fn ours_seal<A: Cipher>(bencher: Bencher<'_, '_>, size: usize) {
    let payload = plaintext(size);
    let mut tx = traffic(A::keyed());
    let mut wire = vec![0; HEADER + size + 17];
    wire[HEADER..HEADER + size].copy_from_slice(&payload);
    tx.seal(23, &mut wire, size, 0).unwrap();
    let (_, mut rx) = peer_keys();
    assert_eq!(rx.decrypt(incoming(&mut wire), 0).unwrap().payload, payload);
    Bench::new(bencher).case(size).bytes(size).run(|| {
        wire[HEADER..HEADER + size].copy_from_slice(black_box(&payload));
        let count = black_box(&mut tx)
            .seal(23, black_box(&mut wire), size, 0)
            .unwrap();
        black_box(&wire[..count]);
        count
    });
}

#[divan::bench(args = SIZES)]
fn rustls_seal(bencher: Bencher<'_, '_>, size: usize) {
    let payload = plaintext(size);
    let (mut tx, _) = peer_keys();
    let mut wire = tx.encrypt(message(&payload), 0).unwrap().encode();
    let mut rx = traffic(aead::Ring::keyed());
    assert_eq!(rx.open(&mut wire).unwrap().content, size);
    assert_eq!(&wire[HEADER..HEADER + size], payload);
    let mut sequence = 1;
    Bench::new(bencher).case(size).bytes(size).run(|| {
        let wire = black_box(&mut tx)
            .encrypt(message(black_box(&payload)), sequence)
            .unwrap()
            .encode();
        sequence += 1;
        black_box(wire)
    });
}

struct Borrowed<'a, A>(&'a A);
impl<A: Aead> Aead for Borrowed<'_, A> {
    fn expansion(&self) -> usize {
        self.0.expansion()
    }
    fn seal(&self, nonce: &[u8; NONCE], wire: &mut [u8], inner: usize) {
        self.0.seal(nonce, wire, inner);
    }
    fn open(&self, nonce: &[u8; NONCE], wire: &mut [u8], inner: usize) -> bool {
        self.0.open(nonce, wire, inner)
    }
}

#[divan::bench(types = [aead::Ring, aead::RustCrypto], args = SIZES)]
fn ours_open<A: Cipher>(bencher: Bencher<'_, '_>, size: usize) {
    let payload = plaintext(size);
    let cipher = A::keyed();
    let (mut tx, _) = peer_keys();
    let wire = tx.encrypt(message(&payload), 0).unwrap().encode();
    let mut checked = wire.clone();
    let mut rx = traffic(Borrowed(&cipher));
    assert_eq!(rx.open(&mut checked).unwrap().content, size);
    assert_eq!(&checked[HEADER..HEADER + size], payload);
    Bench::new(bencher).case(size).bytes(size).run_with(
        || (traffic(Borrowed(&cipher)), wire.clone()),
        |(mut rx, mut wire)| {
            let opened = black_box(&mut rx).open(black_box(&mut wire)).unwrap();
            black_box(&wire[HEADER..HEADER + opened.content]);
            (wire, opened.content)
        },
    );
}

#[divan::bench(args = SIZES)]
fn rustls_open(bencher: Bencher<'_, '_>, size: usize) {
    let payload = plaintext(size);
    let (mut tx, mut rx) = peer_keys();
    let wire = tx.encrypt(message(&payload), 0).unwrap().encode();
    let mut checked = wire.clone();
    assert_eq!(
        rx.decrypt(incoming(&mut checked), 0).unwrap().payload,
        payload
    );
    Bench::new(bencher).case(size).bytes(size).run_with(
        || wire.clone(),
        |mut wire| {
            let opened = black_box(&mut rx)
                .decrypt(incoming(black_box(&mut wire)), 0)
                .unwrap();
            black_box(opened.payload);
            let count = opened.payload.len();
            (wire, count)
        },
    );
}

#[divan::bench(types = [aead::Ring, aead::RustCrypto], args = SIZES)]
fn ours_bulk<A: Cipher>(bencher: Bencher<'_, '_>, size: usize) {
    let payload = plaintext(size);
    let mut wire = vec![0; HEADER + size + 17];
    let mut tx = traffic(A::keyed());
    let mut rx = traffic(A::keyed());
    let mut delivered = 0u64;
    let calls = Bench::new(bencher).case(size).bytes(size * BULK).run(|| {
        for _ in 0..BULK {
            wire[HEADER..HEADER + size].copy_from_slice(black_box(&payload));
            tx.seal(23, black_box(&mut wire), size, 0).unwrap();
            let opened = rx.open(black_box(&mut wire)).unwrap();
            assert_eq!(opened.content, size);
            black_box(&wire[HEADER..HEADER + opened.content]);
            delivered += opened.content as u64;
        }
        black_box(delivered)
    });
    assert_eq!(delivered, calls * (size * BULK) as u64);
    assert_eq!(&wire[HEADER..HEADER + size], payload);
}

#[divan::bench(args = SIZES)]
fn rustls_bulk(bencher: Bencher<'_, '_>, size: usize) {
    let payload = plaintext(size);
    let (mut tx, mut rx) = peer_keys();
    let mut sequence = 0;
    let mut delivered = 0u64;
    let calls = Bench::new(bencher).case(size).bytes(size * BULK).run(|| {
        for _ in 0..BULK {
            let mut wire = tx
                .encrypt(message(black_box(&payload)), sequence)
                .unwrap()
                .encode();
            let opened = rx
                .decrypt(incoming(black_box(&mut wire)), sequence)
                .unwrap();
            sequence += 1;
            assert_eq!(opened.payload.len(), size);
            black_box(opened.payload);
            delivered += opened.payload.len() as u64;
        }
        black_box(delivered)
    });
    assert_eq!(delivered, calls * (size * BULK) as u64);
    let mut wire = tx.encrypt(message(&payload), sequence).unwrap().encode();
    assert_eq!(
        rx.decrypt(incoming(&mut wire), sequence).unwrap().payload,
        payload
    );
}

#[divan::bench(args = [1, 2])]
fn ours_handshake(bencher: Bencher<'_, '_>, kind: u8) {
    let wire = vectors::hex(if kind == 1 {
        vectors::CLIENT_HELLO
    } else {
        vectors::SERVER_HELLO
    });
    let mut receiver = Receiver::new(Vec::new());
    assert!(
        matches!(receiver.next_message(&wire, 0, Epoch::Plaintext).unwrap(), MessageFragment::Direct { end, .. } if end == wire.len())
    );
    Bench::new(bencher).case(kind).bytes(wire.len()).run(|| {
        black_box(&mut receiver)
            .next_message(black_box(&wire), 0, Epoch::Plaintext)
            .unwrap()
    });
}

#[divan::bench(args = [1, 2])]
fn rustls_handshake(bencher: Bencher<'_, '_>, kind: u8) {
    let wire = vectors::hex(if kind == 1 {
        vectors::CLIENT_HELLO
    } else {
        vectors::SERVER_HELLO
    });
    let parsed =
        MessagePayload::new(ContentType::Handshake, ProtocolVersion::TLSv1_3, &wire).unwrap();
    let MessagePayload::Handshake { parsed, .. } = parsed else {
        panic!("expected handshake");
    };
    let encoded = parsed.get_encoding();
    assert_eq!(encoded[0], kind);
    assert_eq!(&encoded[6..38], &wire[6..38]);
    match fictionet_proto_tls::body::decode(kind, &encoded[4..]).unwrap() {
        fictionet_proto_tls::body::Body::ClientHello(hello) => assert_eq!(
            &encoded[4 + hello.suites.start..4 + hello.suites.end],
            &[0x13, 1, 0x13, 3, 0x13, 2]
        ),
        fictionet_proto_tls::body::Body::ServerHello(hello) => assert_eq!(hello.suite, 0x1301),
        _ => panic!("expected hello fields"),
    }
    Bench::new(bencher).case(kind).bytes(wire.len()).run(|| {
        MessagePayload::new(
            ContentType::Handshake,
            ProtocolVersion::TLSv1_3,
            black_box(&wire),
        )
        .unwrap()
    });
}
