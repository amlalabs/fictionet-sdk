//! Rows for record work the conformance suites drive (tlsfuzzer
//! test-tls13-record-padding, test-tls13-0rtt-garbage; `BoGo`'s padding and
//! early-data tests): opening a maximally padded record (RFC 8446 section
//! 5.4) and skipping a rejected early-data record by trial decryption
//! (section 4.2.10). Both sides open the same ciphertext with the same
//! ring AES-128-GCM key; checks run outside the timed region on both sides.

use super::aead::{self, KEY, peer_keys};
use super::{HEADER, incoming, traffic};
use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::{Piece, Source as _};
use fictionet_engine_tls::control::{Connection, HelloReply, Output, Progress, Side};
use fictionet_engine_tls::delivery::{ContentStep, Receive, Received};
use fictionet_engine_tls::exporter::Exporters;
use fictionet_engine_tls::handshake::{Epoch, Receiver};
use fictionet_engine_tls::read::{EarlyReception, Read, ReadKey};
use fictionet_engine_tls::record::{ProtectError, WriteKey};
use fictionet_engine_tls::send::SendState;
use fictionet_engine_tls::tickets::Tickets;
use fictionet_engine_tls::transport::{ReadState, Session, Transport};
use fictionet_engine_tls::write::{EarlyWrite, Write};
use rustls::ContentType;
use std::hint::black_box;

/// One content byte, its type byte and the most padding a record holds:
/// `TLSInnerPlaintext` is at most 2^14 + 1 bytes (section 5.4).
const PADDING: usize = 16_383;
/// The early-data record sizes skipped: a small write and a full record.
const SKIPPED: [usize; 2] = [64, 16_384];
/// A key other than the reader's, for the early data the reader rejected.
const EARLY_KEY: [u8; 16] = [0x5c; 16];

fn padded() -> Vec<u8> {
    let mut tx = traffic(aead::Ring::new(&KEY));
    let mut wire = vec![0; HEADER + 1 + 1 + PADDING + 16];
    wire[HEADER] = 0x61;
    let total = tx.seal(23, &mut wire, 1, PADDING).unwrap();
    wire.truncate(total);
    wire
}

#[divan::bench]
fn ours_padded_open(bencher: Bencher<'_, '_>) {
    let wire = padded();
    let mut checked = wire.clone();
    let opened = traffic(aead::Ring::new(&KEY)).open(&mut checked).unwrap();
    assert_eq!((opened.kind, opened.content), (23, 1));
    assert_eq!(checked[HEADER], 0x61);
    Bench::new(bencher).bytes(wire.len()).run_with(
        || (traffic(aead::Ring::new(&KEY)), wire.clone()),
        |(mut rx, mut wire)| {
            let opened = black_box(&mut rx).open(black_box(&mut wire)).unwrap();
            black_box(&wire[HEADER..HEADER + opened.content]);
            (wire, opened.content)
        },
    );
}

#[divan::bench]
fn rustls_padded_open(bencher: Bencher<'_, '_>) {
    let wire = padded();
    let (_, mut rx) = peer_keys();
    let mut checked = wire.clone();
    let opened = rx.decrypt(incoming(&mut checked), 0).unwrap();
    assert_eq!(opened.typ, ContentType::ApplicationData);
    assert_eq!(opened.payload, [0x61]);
    Bench::new(bencher).bytes(wire.len()).run_with(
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

/// An early-data record of `size` bytes sealed under the early key.
fn early_record(size: usize) -> Vec<u8> {
    let mut tx = traffic(aead::Ring::new(&EARLY_KEY));
    let mut wire = vec![0x17; HEADER + size + 1 + 16];
    let total = tx.seal(23, &mut wire, size, 0).unwrap();
    wire.truncate(total);
    wire
}

type Endpoint = Transport<
    Session<
        Connection<Vec<u8>, Write<aead::Ring, Read<aead::Ring, Receive<SendState<()>>>>>,
        (),
        0,
    >,
    Output<Received<Vec<u8>>>,
    8,
>;

/// A server that sent `ServerHello` and rejected the client's early data:
/// it reads with the client handshake key and skips what does not open
/// (section 4.2.10), within `limit` bytes.
fn rejecting(limit: u64) -> Endpoint {
    let mut progress = Progress::new(Side::Server);
    progress.first_hello = Some(fictionet_core::byte_stream::octets::Octets::new(vec![
        1, 0, 0, 0,
    ]));
    progress.server_finished = true;
    progress.hello_reply = HelloReply::Settled;
    let read = Read {
        key: ReadKey::Protected {
            epoch: Epoch::Handshake,
            traffic: traffic(aead::Ring::new(&KEY)),
        },
        early_key: None,
        early: EarlyReception::TrialAfterServerHello,
        early_skipped_bytes: 0,
        early_skip_limit_bytes: limit,
        state: Receive {
            receiver: Receiver::new(Vec::new()),
            read_canceled: false,
            auth_response_pending: false,
            early_skip_ended: false,
            early_received_bytes: 0,
            early_limit_bytes: 0,
            handshake: SendState {
                key_update_pending: false,
                early_sent_bytes: 0,
                handshake: (),
            },
        },
    };
    let write = Write {
        key: WriteKey::Protected(traffic(aead::Ring::new(&KEY))),
        canceled: false,
        early: EarlyWrite::Unavailable,
        state: read,
    };
    let session = Session {
        state: Connection {
            progress,
            exporters: Exporters::new(),
            state: write,
        },
        tickets: Tickets::new(),
    };
    Transport::new(session, 0).unwrap()
}

fn skipped(endpoint: &Endpoint) -> u64 {
    match endpoint.read_state() {
        ReadState::Open(session) => session.state.state.state.early_skipped_bytes,
        _ => panic!("the endpoint failed"),
    }
}

#[divan::bench(args = SKIPPED)]
fn ours_early_skip(bencher: Bencher<'_, '_>, size: usize) {
    let wire = early_record(size);
    let mut endpoint = rejecting(u64::MAX);
    assert!(matches!(
        endpoint.receive_content(Piece::new(wire.clone())),
        ContentStep::Taken
    ));
    assert_eq!(skipped(&endpoint), (wire.len() - HEADER) as u64);
    assert!(endpoint.next().is_none());
    let mut endpoint = rejecting(u64::MAX);
    let calls = Bench::new(bencher).case(size).bytes(wire.len()).run_with(
        || wire.clone(),
        |wire| {
            let step = black_box(&mut endpoint).receive_content(Piece::new(black_box(wire)));
            matches!(step, ContentStep::Taken)
        },
    );
    assert_eq!(skipped(&endpoint), calls * (wire.len() - HEADER) as u64);
    assert!(endpoint.next().is_none());
}

#[divan::bench(args = SKIPPED)]
fn ours_early_trial(bencher: Bencher<'_, '_>, size: usize) {
    let wire = early_record(size);
    let rx = traffic(aead::Ring::new(&KEY));
    let mut checked = wire.clone();
    let mut probe = traffic(aead::Ring::new(&KEY));
    assert!(matches!(
        probe.open(&mut checked),
        Err(ProtectError::BadMac)
    ));
    let mut rx = rx;
    Bench::new(bencher).case(size).bytes(wire.len()).run_with(
        || wire.clone(),
        |mut wire| {
            let refused = black_box(&mut rx).open(black_box(&mut wire));
            (wire, matches!(refused, Err(ProtectError::BadMac)))
        },
    );
    assert_eq!(rx.next_sequence(), Some(0));
}

#[divan::bench(args = SKIPPED)]
fn rustls_early_trial(bencher: Bencher<'_, '_>, size: usize) {
    let wire = early_record(size);
    let (_, mut rx) = peer_keys();
    let mut checked = wire.clone();
    assert!(rx.decrypt(incoming(&mut checked), 0).is_err());
    Bench::new(bencher).case(size).bytes(wire.len()).run_with(
        || wire.clone(),
        |mut wire| {
            let refused = black_box(&mut rx).decrypt(incoming(black_box(&mut wire)), 0);
            let failed = refused.is_err();
            (wire, failed)
        },
    );
}
