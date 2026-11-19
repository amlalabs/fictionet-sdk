use std::hint::black_box;
use std::io::{Read as _, Write as _};
use std::sync::Arc;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::{ChaCha20, Piece, Source};
use fictionet_engine_tls::control::{Connection, Output, Progress, Side};
use fictionet_engine_tls::delivery::{ContentStep, Receive, Received};
use fictionet_engine_tls::exporter::Exporters;
use fictionet_engine_tls::handshake::{Epoch, Receiver};
use fictionet_engine_tls::read::{EarlyReception, Read, ReadKey};
use fictionet_engine_tls::record::{Aead, HEADER, SendBuffer, Traffic, WriteKey};
use fictionet_engine_tls::send::SendState;
use fictionet_engine_tls::share::{HelloState, Phase, Shares};
use fictionet_engine_tls::tickets::Tickets;
use fictionet_engine_tls::transport::{Effect, ReadState, Session, Transport};
use fictionet_engine_tls::write::{EarlyWrite, Write};
use rustls::crypto::ring::cipher_suite::TLS13_AES_128_GCM_SHA256;
use rustls::pki_types::{PrivatePkcs8KeyDer, ServerName};
use rustls::{ClientConfig, ClientConnection, RootCertStore, ServerConfig, ServerConnection};

use super::{BULK, Cipher, SIZES, aead, incoming, peer_keys, plaintext, traffic};

const SLOTS: usize = 16;
type Directions<A> = Write<A, Read<A, Receive<SendState<HelloState<ChaCha20, [u8; 32]>>>>>;
type Endpoint<B, A> =
    Transport<Session<Connection<B, Directions<A>>, [u8; 64], 4>, Output<Received<B>>, SLOTS>;

/// Prints the owned capacities of the application benchmark fixture.
pub fn describe() {
    println!(
        "Application fixture descriptors in bytes: ring {}, RustCrypto {}. Each keeps four empty inline ticket slots and sixteen inline output slots. Handshake scratch and ring backup capacity are zero. Receive storage is one owned wire buffer per record and a reusable plaintext destination; send storage is one reusable {} byte buffer plus a reusable wire destination with payload length plus 22 bytes of capacity. Both send implementations copy to that destination. rustls heap buffers and shared configuration are not included in its descriptor sizes.",
        size_of::<Endpoint<Vec<u8>, aead::Ring>>(),
        size_of::<Endpoint<Vec<u8>, aead::RustCrypto>>(),
        HEADER + fictionet_engine_tls::record::CIPHERTEXT_LIMIT,
    );
}

fn endpoint<B, A: Cipher>() -> Endpoint<B, A> {
    let mut progress = Progress::new(Side::Server);
    progress.client_finished = true;
    progress.server_finished = true;
    Transport::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters::new(),
                state: Write {
                    early: EarlyWrite::Unavailable,
                    key: WriteKey::Protected(traffic(A::keyed())),
                    canceled: false,
                    state: Read {
                        key: ReadKey::Protected {
                            epoch: Epoch::Application(false),
                            traffic: traffic(A::keyed()),
                        },
                        early_key: None,
                        early: EarlyReception::Regular,
                        early_skipped_bytes: 0,
                        early_skip_limit_bytes: 0,
                        state: Receive {
                            receiver: Receiver::new(Vec::new()),
                            read_canceled: false,
                            auth_response_pending: false,
                            early_skip_ended: true,
                            early_received_bytes: 0,
                            early_limit_bytes: 0,
                            handshake: SendState {
                                key_update_pending: false,
                                early_sent_bytes: 0,
                                handshake: HelloState {
                                    phase: Phase::Connected,
                                    shares: Shares::new(&[]),
                                    entropy: ChaCha20,
                                },
                            },
                        },
                    },
                },
            },
            tickets: Tickets::new(),
        },
        0,
    )
    .unwrap()
}

fn sealed<A: Aead>(sender: &mut Traffic<A>, payload: &[u8]) -> Vec<u8> {
    let mut wire = vec![0; HEADER + payload.len() + 17];
    wire[HEADER..HEADER + payload.len()].copy_from_slice(payload);
    sender.seal(23, &mut wire, payload.len(), 0).unwrap();
    wire
}

fn consume<A: Aead>(tls: &mut Endpoint<Vec<u8>, A>, output: &mut [u8]) -> usize {
    let Some(Effect::Protocol(Output::Protocol(Received::Application(payload)))) = tls.next()
    else {
        panic!("the next output is application data");
    };
    output.copy_from_slice(payload.as_ref());
    black_box(&output);
    payload.len()
}

fn receive<A: Aead>(tls: &mut Endpoint<Vec<u8>, A>, wire: Vec<u8>, output: &mut [u8]) -> usize {
    assert!(matches!(
        tls.receive_content(Piece::new(wire)),
        ContentStep::Taken
    ));
    consume(tls, output)
}

fn check_receive<A: Cipher>(payload: &[u8]) {
    let (mut sender, _) = peer_keys();
    let wire = sender.encrypt(super::message(payload), 0).unwrap().encode();
    let mut tls = endpoint::<Vec<u8>, A>();
    let mut output = vec![0; payload.len()];
    assert_eq!(receive(&mut tls, wire, &mut output), payload.len());
    assert_eq!(output, payload);
    assert!(tls.next().is_none());
    assert_eq!(read_sequence(&tls), Some(1));
}

#[divan::bench(types = [aead::Ring, aead::RustCrypto], args = SIZES)]
fn ours_receive<A: Cipher>(bencher: Bencher<'_, '_>, size: usize) {
    let payload = plaintext(size);
    check_receive::<A>(&payload);
    let mut sender = traffic(A::keyed());
    let mut tls = endpoint::<Vec<u8>, A>();
    let mut output = vec![0; size];
    let mut delivered = 0u64;
    let calls = Bench::new(bencher)
        .case(size)
        .bytes(size * BULK)
        .steady_state()
        .run_with(
            || std::array::from_fn::<_, BULK, _>(|_| sealed(&mut sender, &payload)),
            |records| {
                for wire in records {
                    delivered += receive(black_box(&mut tls), black_box(wire), &mut output) as u64;
                }
                black_box(delivered)
            },
        );
    assert_eq!(delivered, calls * (size * BULK) as u64);
    assert_eq!(output, payload);
}

fn send<B: AsRef<[u8]>, A: Aead>(
    tls: &mut Endpoint<B, A>,
    payload: B,
    buffer: SendBuffer,
    wire: &mut Vec<u8>,
) -> (SendBuffer, usize) {
    assert!(tls.application(Piece::new(payload), buffer).is_ok());
    let Some(Effect::Protocol(Output::Record(record))) = tls.next() else {
        panic!("the next output is an application record");
    };
    wire.clear();
    wire.extend_from_slice(record.wire());
    let count = black_box(wire.as_slice()).len();
    (record.recycle(), count)
}

fn check_send<A: Cipher>(payload: &[u8]) {
    let mut tls = endpoint::<&[u8], A>();
    let mut wire = Vec::with_capacity(payload.len() + HEADER + 17);
    let (_, count) = send(&mut tls, payload, SendBuffer::new(), &mut wire);
    assert_eq!(count, payload.len() + HEADER + 17);
    let (_, mut reader) = peer_keys();
    assert_eq!(
        reader.decrypt(incoming(&mut wire), 0).unwrap().payload,
        payload
    );
    assert!(tls.next().is_none());
}

#[divan::bench(types = [aead::Ring, aead::RustCrypto], args = SIZES)]
fn ours_send<A: Cipher>(bencher: Bencher<'_, '_>, size: usize) {
    let payload = plaintext(size);
    check_send::<A>(&payload);
    let mut tls = endpoint::<&[u8], A>();
    let mut buffer = Some(SendBuffer::new());
    let mut wire = Vec::with_capacity(size + HEADER + 17);
    let mut written = 0u64;
    let calls = Bench::new(bencher)
        .case(size)
        .bytes(size * BULK)
        .steady_state()
        .run(|| {
            for _ in 0..BULK {
                let (recycled, count) = send(
                    black_box(&mut tls),
                    black_box(payload.as_slice()),
                    buffer.take().unwrap(),
                    &mut wire,
                );
                buffer = Some(recycled);
                written += count as u64;
            }
            black_box(written)
        });
    assert_eq!(written, calls * ((size + HEADER + 17) * BULK) as u64);
}

fn read_sequence<A: Aead>(tls: &Endpoint<Vec<u8>, A>) -> Option<u64> {
    let ReadState::Open(session) = tls.read_state() else {
        panic!("the application endpoint is open");
    };
    let ReadKey::Protected { traffic, .. } = &session.state.state.state.key else {
        panic!("the read key is protected");
    };
    traffic.next_sequence()
}

fn counters<A: Aead>(tls: &Endpoint<Vec<u8>, A>) -> [u64; 6] {
    let ReadState::Open(session) = tls.read_state() else {
        panic!("the application endpoint is open");
    };
    let read = &session.state.state.state;
    let WriteKey::Protected(write) = &session.state.state.key else {
        panic!("the write key is protected");
    };
    [
        read_sequence(tls).unwrap(),
        write.next_sequence().unwrap(),
        read.early_skipped_bytes,
        read.state.early_received_bytes,
        read.state.handshake.early_sent_bytes,
        read.state.receiver.pending().len() as u64,
    ]
}

fn fill<A>(tls: &mut Endpoint<Vec<u8>, A>, free: usize) {
    for marker in 0..SLOTS - free {
        assert!(
            tls.emit(Output::Protocol(Received::PeerAlert(
                u8::try_from(marker).unwrap()
            )))
            .is_ok()
        );
    }
    assert!(tls.output_room(free));
    assert!(!tls.output_room(free + 1));
}

fn drain_marker<A>(tls: &mut Endpoint<Vec<u8>, A>, marker: usize) {
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Protocol(Received::PeerAlert(value))))
            if usize::from(value) == marker
    ));
}

fn pressure<A: Aead>(
    tls: &mut Endpoint<Vec<u8>, A>,
    wire: Vec<u8>,
    output: &mut [u8],
    free: usize,
) -> usize {
    let mut first_marker = 0;
    match tls.receive_content(Piece::new(wire)) {
        ContentStep::Taken => assert!(free > 0),
        ContentStep::Blocked(wire) => {
            assert_eq!(free, 0);
            drain_marker(tls, 0);
            first_marker = 1;
            assert!(matches!(tls.receive_content(wire), ContentStep::Taken));
        }
        ContentStep::Handshake(_) => panic!("the record is application data"),
    }
    for marker in first_marker..SLOTS - free {
        drain_marker(tls, marker);
    }
    let count = consume(tls, output);
    assert!(tls.next().is_none());
    fill(tls, free);
    count
}

fn check_pressure<A: Cipher>(payload: &[u8], free: usize) {
    let mut tls = endpoint::<Vec<u8>, A>();
    fill(&mut tls, free);
    let wire = sealed(&mut traffic(A::keyed()), payload);
    let owner = wire.as_ptr();
    let original = wire.clone();
    let before = counters(&tls);
    let mut output = vec![0; payload.len()];
    if free == 0 {
        let ContentStep::Blocked(returned) = tls.receive_content(Piece::new(wire)) else {
            panic!("the full output FIFO refuses the record");
        };
        assert_eq!(returned.as_ref(), original);
        assert_eq!(returned.buffer().as_ptr(), owner);
        assert_eq!(counters(&tls), before);
        assert!(!tls.output_room(1));
        drain_marker(&mut tls, 0);
        assert!(matches!(tls.receive_content(returned), ContentStep::Taken));
        for marker in 1..SLOTS {
            drain_marker(&mut tls, marker);
        }
        assert_eq!(consume(&mut tls, &mut output), payload.len());
        assert!(tls.next().is_none());
    } else {
        assert_eq!(pressure(&mut tls, wire, &mut output, free), payload.len());
    }
    assert_eq!(output, payload);
    assert_eq!(read_sequence(&tls), Some(1));
}

#[divan::bench(types = [aead::Ring, aead::RustCrypto], args = SIZES)]
fn ours_receive_refused<A: Cipher>(bencher: Bencher<'_, '_>, size: usize) {
    let payload = plaintext(size);
    check_pressure::<A>(&payload, 0);
    let mut tls = endpoint::<Vec<u8>, A>();
    fill(&mut tls, 0);
    let original = sealed(&mut traffic(A::keyed()), &payload);
    let storage = original.clone();
    let owner = storage.as_ptr();
    let mut wire = Some(Piece::new(storage));
    let before = counters(&tls);
    Bench::new(bencher)
        .case(size)
        .items(1)
        .steady_state()
        .run(|| {
            let ContentStep::Blocked(returned) =
                black_box(&mut tls).receive_content(black_box(wire.take().unwrap()))
            else {
                panic!("the full output FIFO refuses the record");
            };
            let count = returned.len();
            wire = Some(returned);
            black_box(count)
        });
    let wire = wire.unwrap();
    assert_eq!(wire.as_ref(), original);
    assert_eq!(wire.buffer().as_ptr(), owner);
    assert_eq!(counters(&tls), before);
    assert!(!tls.output_room(1));
    for marker in 0..SLOTS {
        drain_marker(&mut tls, marker);
    }
    assert!(tls.next().is_none());
}

#[divan::bench(types = [aead::Ring, aead::RustCrypto], consts = [0, 1, 16], args = SIZES)]
fn ours_receive_pressure<A: Cipher, const FREE: usize>(bencher: Bencher<'_, '_>, size: usize) {
    let payload = plaintext(size);
    check_pressure::<A>(&payload, FREE);
    let mut sender = traffic(A::keyed());
    let mut tls = endpoint::<Vec<u8>, A>();
    fill(&mut tls, FREE);
    let mut output = vec![0; size];
    let mut delivered = 0u64;
    let calls = Bench::new(bencher)
        .case(size)
        .bytes(size)
        .steady_state()
        .run_with(
            || sealed(&mut sender, &payload),
            |wire| {
                delivered +=
                    pressure(black_box(&mut tls), black_box(wire), &mut output, FREE) as u64;
                black_box(delivered)
            },
        );
    assert_eq!(delivered, calls * size as u64);
    assert_eq!(output, payload);
}

fn rustls_pair() -> (ClientConnection, ServerConnection) {
    let identity = rcgen::generate_simple_self_signed(vec!["localhost".to_owned()]).unwrap();
    let certificate = identity.cert.der().clone();
    let key = PrivatePkcs8KeyDer::from(identity.signing_key.serialize_der());
    let mut provider = rustls::crypto::ring::default_provider();
    provider.cipher_suites = vec![TLS13_AES_128_GCM_SHA256];
    let provider = Arc::new(provider);
    let mut roots = RootCertStore::empty();
    roots.add(certificate.clone()).unwrap();
    let client = ClientConfig::builder_with_provider(provider.clone())
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap()
        .with_root_certificates(roots)
        .with_no_client_auth();
    let mut server = ServerConfig::builder_with_provider(provider)
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(vec![certificate], key.into())
        .unwrap();
    server.send_tls13_tickets = 0;
    let mut client =
        ClientConnection::new(Arc::new(client), ServerName::try_from("localhost").unwrap())
            .unwrap();
    let mut server = ServerConnection::new(Arc::new(server)).unwrap();
    let mut wire = Vec::new();
    loop {
        let mut moved = false;
        while client.wants_write() {
            client.write_tls(&mut wire).unwrap();
        }
        if !wire.is_empty() {
            moved = true;
            let mut input = wire.as_slice();
            while !input.is_empty() {
                assert!(server.read_tls(&mut input).unwrap() > 0);
                server.process_new_packets().unwrap();
            }
            wire.clear();
        }
        while server.wants_write() {
            server.write_tls(&mut wire).unwrap();
        }
        if !wire.is_empty() {
            moved = true;
            let mut input = wire.as_slice();
            while !input.is_empty() {
                assert!(client.read_tls(&mut input).unwrap() > 0);
                client.process_new_packets().unwrap();
            }
            wire.clear();
        }
        if !moved {
            break;
        }
    }
    assert!(!client.is_handshaking() && !server.is_handshaking());
    assert_eq!(
        client.negotiated_cipher_suite().unwrap().suite(),
        TLS13_AES_128_GCM_SHA256.suite()
    );
    (client, server)
}

fn rustls_send(client: &mut ClientConnection, payload: &[u8], wire: &mut Vec<u8>) -> usize {
    wire.clear();
    client.writer().write_all(payload).unwrap();
    while client.wants_write() {
        client.write_tls(wire).unwrap();
    }
    black_box(wire.as_slice());
    wire.len()
}

fn rustls_receive(server: &mut ServerConnection, wire: &[u8], output: &mut [u8]) -> usize {
    let mut input = wire;
    while !input.is_empty() {
        assert!(server.read_tls(&mut input).unwrap() > 0);
        server.process_new_packets().unwrap();
    }
    server.reader().read_exact(output).unwrap();
    black_box(&output);
    output.len()
}

fn check_rustls(payload: &[u8]) {
    let (mut client, mut server) = rustls_pair();
    let mut wire = Vec::new();
    assert_eq!(
        rustls_send(&mut client, payload, &mut wire),
        payload.len() + HEADER + 17
    );
    let mut output = vec![0; payload.len()];
    assert_eq!(
        rustls_receive(&mut server, &wire, &mut output),
        payload.len()
    );
    assert_eq!(output, payload);
    assert!(!client.wants_write() && !server.wants_write());
}

#[divan::bench(args = SIZES)]
fn rustls_receive_application(bencher: Bencher<'_, '_>, size: usize) {
    let payload = plaintext(size);
    check_rustls(&payload);
    let (mut client, mut server) = rustls_pair();
    let mut output = vec![0; size];
    let mut delivered = 0u64;
    let calls = Bench::new(bencher).case(size).bytes(size * BULK).run_with(
        || {
            std::array::from_fn::<_, BULK, _>(|_| {
                let mut wire = Vec::with_capacity(size + HEADER + 17);
                rustls_send(&mut client, &payload, &mut wire);
                wire
            })
        },
        |records| {
            for wire in records {
                delivered +=
                    rustls_receive(black_box(&mut server), black_box(&wire), &mut output) as u64;
            }
            black_box(delivered)
        },
    );
    assert_eq!(delivered, calls * (size * BULK) as u64);
    assert_eq!(output, payload);
}

#[divan::bench(args = SIZES)]
fn rustls_send_application(bencher: Bencher<'_, '_>, size: usize) {
    let payload = plaintext(size);
    check_rustls(&payload);
    let (mut client, _) = rustls_pair();
    let mut wire = Vec::with_capacity(size + HEADER + 17);
    let mut written = 0u64;
    let calls = Bench::new(bencher).case(size).bytes(size * BULK).run(|| {
        for _ in 0..BULK {
            written += rustls_send(black_box(&mut client), black_box(&payload), &mut wire) as u64;
        }
        black_box(written)
    });
    assert_eq!(written, calls * ((size + HEADER + 17) * BULK) as u64);
}
