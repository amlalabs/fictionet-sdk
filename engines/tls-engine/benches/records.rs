//! TLS records, handshake parsing, application delivery and control operations.

use std::cell::RefCell;
use std::hint::black_box;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::{Piece, Source, Time, byte_stream::octets::Octets};
use fictionet_crypto::{Aead as CryptoAead, Aes128Gcm};
use fictionet_engine_tls::control::{CCS_RECORD, Connection, Output, Progress, Side};
use fictionet_engine_tls::delivery::{ContentStep, Receive, Received};
use fictionet_engine_tls::exporter::{Digest, ExportKey, Exporters, Hash};
use fictionet_engine_tls::handshake::{Epoch, MessageFragment, Reassembly, Receiver};
use fictionet_engine_tls::read::{
    EarlyReception, PreviewResult, Read, ReadKey, RecordDelivery, RecordScratch,
};
use fictionet_engine_tls::record::{
    Aead, HEADER, NONCE, SendBuffer, Traffic, UsageLimit, WriteKey,
};
use fictionet_engine_tls::send::SendState;
use fictionet_engine_tls::tickets::{Lifetime, Tickets};
use fictionet_engine_tls::transport::{Effect, Session, Transport};
use fictionet_engine_tls::write::{EarlyWrite, RecordIntake, Write};

mod support;

struct Aes(Aes128Gcm);

impl Aead for Aes {
    fn expansion(&self) -> usize {
        16
    }

    fn seal(&self, nonce: &[u8; NONCE], record: &mut [u8], inner: usize) {
        let (aad, body) = record.split_at_mut(HEADER);
        let (data, tag) = body.split_at_mut(inner);
        self.0
            .seal(nonce, aad, data, tag.as_mut_array().unwrap())
            .unwrap();
    }

    fn open(&self, nonce: &[u8; NONCE], record: &mut [u8], inner: usize) -> bool {
        let (aad, body) = record.split_at_mut(HEADER);
        let (data, tag) = body.split_at_mut(inner);
        self.0
            .open(nonce, aad, data, tag.as_array().unwrap())
            .is_ok()
    }
}

struct NoCipher;

impl Aead for NoCipher {
    fn expansion(&self) -> usize {
        16
    }

    fn seal(&self, _: &[u8; NONCE], _: &mut [u8], _: usize) {}

    fn open(&self, _: &[u8; NONCE], _: &mut [u8], _: usize) -> bool {
        true
    }
}

#[derive(Clone, Copy, Debug)]
enum Ownership {
    Borrowed,
    Owned,
}

#[derive(Clone, Copy, Debug)]
enum Fragmentation {
    Whole,
    Split,
}

#[derive(Clone, Copy, Debug)]
enum TicketAction {
    Expire,
    Replace,
}

#[derive(Clone, Copy, Debug)]
enum Reception {
    Delivery,
    Preview,
}

fn roundtrips<A: Aead>(
    bencher: Bencher<'_, '_>,
    cipher: A,
    peer: A,
    content: usize,
    ownership: Ownership,
) {
    let expansion = cipher.expansion();
    let mut send = Traffic::new(cipher, [9; NONCE], UsageLimit::Records(u64::MAX)).unwrap();
    let mut recv = Traffic::new(peer, [9; NONCE], UsageLimit::Records(u64::MAX)).unwrap();
    let mut record = vec![121; HEADER + content + 1 + expansion];
    Bench::new(bencher)
        .steady_state()
        .case(format_args!("{ownership:?} {content}"))
        .bytes(content)
        .run(|| {
            let wire = black_box(&mut record[..]);
            black_box(&mut send)
                .seal(23, wire, black_box(content), 0)
                .unwrap();
            if matches!(ownership, Ownership::Owned) {
                let (kind, plaintext) = black_box(&mut recv).open_owned(Piece::new(wire)).unwrap();
                black_box((kind, plaintext));
            } else {
                let opened = black_box(&mut recv).open(wire).unwrap();
                black_box(opened);
            }
        });
}

#[divan::bench]
fn reassemble(bencher: Bencher<'_, '_>) {
    const BODY: usize = 16384;
    const SEGMENT: usize = 1460;
    let mut frame = vec![0x7a; BODY + 4];
    frame[..4].copy_from_slice(&[11, 0, 64, 0]);
    let mut parser = Reassembly::new(Vec::with_capacity(frame.len()));
    Bench::new(bencher).steady_state().bytes(BODY).run(|| {
        for fragment in frame.chunks(SEGMENT) {
            black_box(&mut parser).next(black_box(fragment), 0).unwrap();
        }
        black_box(parser.pending());
        parser.clear();
    });
}

fn parse_hello(bencher: Bencher<'_, '_>, fragmentation: Fragmentation) {
    let mut hello = vec![1, 0, 0, 0, 3, 3];
    hello.extend_from_slice(&[0; 32]);
    hello.extend_from_slice(&[0, 0, 2, 0x13, 1, 1, 0]);
    hello.extend_from_slice(&[
        0, 65, 0, 43, 0, 3, 2, 3, 4, 0, 13, 0, 4, 0, 2, 8, 7, 0, 10, 0, 4, 0, 2, 0, 29, 0, 51, 0,
        38, 0, 36, 0, 29, 0, 32,
    ]);
    hello.extend_from_slice(&[7; 32]);
    hello[3] = u8::try_from(hello.len() - 4).unwrap();
    let mut rx = Receiver::new(Vec::with_capacity(hello.len()));
    Bench::new(bencher)
        .steady_state()
        .case(format_args!("{fragmentation:?}"))
        .bytes(hello.len())
        .run(|| {
            if matches!(fragmentation, Fragmentation::Split) {
                let (first, last) = black_box(&hello[..]).split_at(2);
                let a = black_box(&mut rx)
                    .next_message(first, 0, Epoch::Plaintext)
                    .unwrap();
                let b = black_box(&mut rx)
                    .next_message(last, 0, Epoch::Plaintext)
                    .unwrap();
                assert!(matches!(a, MessageFragment::Pending));
                assert!(matches!(black_box(b), MessageFragment::Assembled { .. }));
                rx.clear();
            } else {
                let message = black_box(&mut rx)
                    .next_message(black_box(&hello), 0, Epoch::Plaintext)
                    .unwrap();
                assert!(matches!(black_box(message), MessageFragment::Direct { .. }));
            }
        });
}

const fn ticket_lifetime(now: u64, material: u64) -> Lifetime {
    Lifetime {
        issued_at_ms: now,
        ticket_lifetime_s: 604_800,
        authenticated_at_ms: now,
        material_lifetime_ms: material,
    }
}

fn tickets(bencher: Bencher<'_, '_>, action: TicketAction) {
    const SLOTS: usize = 32;
    let material = match action {
        TicketAction::Replace => SLOTS as u64 - 1,
        TicketAction::Expire => u64::MAX,
    };
    let mut tickets = Tickets::<[u8; 64], SLOTS>::new();
    for at in 0..SLOTS {
        tickets
            .insert(
                [u8::try_from(at).unwrap(); 64],
                &ticket_lifetime(at as u64, material),
            )
            .unwrap();
    }
    let mut now = SLOTS as u64;
    Bench::new(bencher)
        .steady_state()
        .case(format_args!("{action:?}"))
        .run(|| {
            black_box(&mut tickets).expire(Time(black_box(now)));
            if matches!(action, TicketAction::Replace) {
                black_box(&mut tickets)
                    .insert([now.to_le_bytes()[0]; 64], &ticket_lifetime(now, material))
                    .unwrap();
                now += 1;
            }
        });
    assert!(tickets.get(SLOTS - 1).is_some());
}

#[divan::bench]
fn compatibility_ccs(bencher: Bencher<'_, '_>) {
    let hello = [1, 0, 0, 0];
    let mut progress = Progress::new(Side::Client);
    progress.first_hello = Some(Octets::new(&hello[..]));
    let mut tls = Transport::<_, Output<()>, 16>::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters::default(),
                state: (),
            },
            tickets: Tickets::<[u8; 64], 4>::new(),
        },
        0,
    )
    .unwrap();
    for _ in 0..15 {
        assert!(tls.change_cipher_spec());
    }
    Bench::new(bencher).steady_state().run(|| {
        assert!(black_box(&mut tls).change_cipher_spec());
        black_box(black_box(&mut tls).next());
    });
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::ChangeCipherSpec))
    ));
}

fn populated_tickets() -> Tickets<[u8; 64], 4> {
    let mut tickets = Tickets::<[u8; 64], 4>::new();
    for ticket in 0..4 {
        tickets
            .insert([ticket; 64], &ticket_lifetime(0, u64::MAX))
            .unwrap();
    }
    tickets
}

#[divan::bench]
fn receive_ccs(bencher: Bencher<'_, '_>) {
    let mut progress = Progress::new(Side::Client);
    progress.first_hello = Some(Octets::new(&[1, 0, 0, 0][..]));
    let mut tls = Transport::<_, Output<()>, 16>::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters::new(),
                state: Write {
                    early: EarlyWrite::Unavailable,
                    key: WriteKey::<NoCipher>::Plaintext,
                    canceled: false,
                    state: (),
                },
            },
            tickets: populated_tickets(),
        },
        0,
    )
    .unwrap();
    for _ in 0..16 {
        assert!(tls.change_cipher_spec());
    }
    Bench::new(bencher).steady_state().run(|| {
        let outcome =
            black_box(&mut tls).receive_record_prefix(Piece::new(black_box(&CCS_RECORD[..])));
        assert!(matches!(black_box(outcome), RecordIntake::Taken));
    });
    for _ in 0..16 {
        assert!(matches!(
            tls.next(),
            Some(Effect::Protocol(Output::ChangeCipherSpec))
        ));
    }
    assert!(tls.next().is_none());
}

#[divan::bench]
fn receive_header(bencher: Bencher<'_, '_>) {
    let mut tls =
        receive_fixture(Traffic::new(NoCipher, [7; NONCE], UsageLimit::SequenceSpace).unwrap());
    let mut ciphertext = [0; HEADER + 1460];
    ciphertext[..HEADER].copy_from_slice(&[23, 3, 3, 5, 180]);
    Bench::new(bencher).steady_state().bytes(1460).run(|| {
        let outcome =
            black_box(&mut tls).receive_record_header(Piece::new(black_box(&ciphertext[..])));
        assert!(matches!(black_box(outcome), RecordIntake::Body { .. }));
    });
}

type Receiving<B, A> =
    Transport<Session<Connection<B, Write<A, Read<A, ()>>>, [u8; 64], 4>, Output<()>, 16>;

fn receive_fixture<B, A>(traffic: Traffic<A>) -> Receiving<B, A> {
    let mut progress = Progress::new(Side::Server);
    progress.client_finished = true;
    progress.server_finished = true;
    let mut tls = Transport::<_, Output<()>, 16>::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters::new(),
                state: Write {
                    early: EarlyWrite::Unavailable,
                    key: WriteKey::<A>::Plaintext,
                    canceled: false,
                    state: Read {
                        key: ReadKey::Protected {
                            epoch: Epoch::Application(false),
                            traffic,
                        },
                        early_key: None,
                        early: EarlyReception::Regular,
                        early_skipped_bytes: 0,
                        early_skip_limit_bytes: 0,
                        state: (),
                    },
                },
            },
            tickets: populated_tickets(),
        },
        0,
    )
    .unwrap();
    for _ in 0..16 {
        assert!(tls.emit(Output::Protocol(())).is_ok());
    }
    tls
}

fn receive_body(bencher: Bencher<'_, '_>, content_bytes: usize, reception: Reception) {
    let nonce = [9; NONCE];
    let peer = cipher();
    let mut tls =
        receive_fixture(Traffic::new(cipher(), nonce, UsageLimit::SequenceSpace).unwrap());
    assert!(content_bytes <= 16384);
    let inner_bytes = content_bytes + 1;
    let fragment_bytes = inner_bytes + peer.expansion();
    let [high, low] = u16::try_from(fragment_bytes).unwrap().to_be_bytes();
    let mut record = vec![121; HEADER + fragment_bytes];
    record[..HEADER].copy_from_slice(&[23, 3, 3, high, low]);
    record[HEADER + content_bytes] = 23;
    let mut scratch = if matches!(reception, Reception::Preview) {
        peer.seal(&nonce, &mut record, inner_bytes);
        Some(RecordScratch::new())
    } else {
        None
    };
    let mut wire = Some(Piece::new(&mut record[..]));
    Bench::new(bencher)
        .steady_state()
        .case(format_args!("{reception:?} {content_bytes}"))
        .bytes(content_bytes)
        .run(|| {
            let mut next = wire.take().unwrap();
            if matches!(reception, Reception::Preview) {
                let PreviewResult::Ready(preview) =
                    black_box(&mut tls).preview_record(black_box(next), scratch.take().unwrap())
                else {
                    panic!("the fixture ciphertext must authenticate");
                };
                black_box(preview.payload());
                let (original, reusable) = preview.defer();
                wire = Some(original);
                scratch = Some(reusable);
                return;
            }
            // Restore the identical fixture ciphertext for the next uncommitted trial.
            peer.seal(&nonce, black_box(next.as_mut()), inner_bytes);
            let RecordDelivery::Ready(ready) =
                black_box(&mut tls).receive_record_for_delivery(black_box(next))
            else {
                panic!("the fixture ciphertext must authenticate");
            };
            black_box(ready.content());
            wire = Some(ready.into_opened_buffer());
        });
}

struct PooledRecord<'a> {
    pool: &'a RefCell<Vec<Vec<u8>>>,
    bytes: Vec<u8>,
}

impl AsRef<[u8]> for PooledRecord<'_> {
    fn as_ref(&self) -> &[u8] {
        &self.bytes
    }
}

impl AsMut<[u8]> for PooledRecord<'_> {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.bytes
    }
}

impl Drop for PooledRecord<'_> {
    fn drop(&mut self) {
        self.pool.borrow_mut().push(std::mem::take(&mut self.bytes));
    }
}

type ApplicationEndpoint<B, S, E> = Transport<
    Session<Connection<B, Write<Aes, Read<Aes, Receive<S>>>>, [u8; 64], 4>,
    Output<E>,
    16,
>;

fn application_endpoint<B, S, E>(
    write_key: WriteKey<Aes>,
    read_key: ReadKey<Aes>,
    handshake: S,
) -> ApplicationEndpoint<B, S, E> {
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
                    key: write_key,
                    canceled: false,
                    state: Read {
                        key: read_key,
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
                            handshake,
                        },
                    },
                },
            },
            tickets: populated_tickets(),
        },
        0,
    )
    .unwrap()
}

fn aes_key() -> Traffic<Aes> {
    Traffic::new(
        Aes(Aes128Gcm::new(&[7; 16]).unwrap()),
        [9; NONCE],
        UsageLimit::SequenceSpace,
    )
    .unwrap()
}

#[divan::bench(args = [0, 1460, 16384])]
fn receive_application(bencher: Bencher<'_, '_>, content_bytes: usize) {
    let mut sender = aes_key();
    let wire_bytes = HEADER + content_bytes + 1 + 16;
    let pool = RefCell::new((0..16).map(|_| vec![121; wire_bytes]).collect::<Vec<_>>());
    let borrow_record = || PooledRecord {
        pool: &pool,
        bytes: pool.borrow_mut().pop().unwrap(),
    };
    let mut tls = application_endpoint(
        WriteKey::Plaintext,
        ReadKey::Protected {
            epoch: Epoch::Application(false),
            traffic: aes_key(),
        },
        (),
    );
    for _ in 0..15 {
        let mut queued = Piece::new(borrow_record());
        Source::<u8>::skip(&mut queued, HEADER);
        queued.truncate(content_bytes);
        assert!(
            tls.emit(Output::Protocol(Received::Application(queued)))
                .is_ok()
        );
    }
    let mut scratch = Some(RecordScratch::new());
    Bench::new(bencher)
        .steady_state()
        .case(content_bytes)
        .bytes(content_bytes)
        .run(|| {
            let mut owned = borrow_record();
            sender.seal(23, owned.as_mut(), content_bytes, 0).unwrap();
            let ContentStep::Taken(reuse) = black_box(&mut tls)
                .receive_content(black_box(Piece::new(owned)), scratch.take().unwrap())
            else {
                panic!("the authenticated application record fits the queue");
            };
            scratch = Some(reuse);
            let Some(Effect::Protocol(Output::Protocol(Received::Application(payload)))) =
                tls.next()
            else {
                panic!("the next effect is application data");
            };
            black_box(payload.as_ref());
        });
}

#[divan::bench(args = [0, 1460, 16384])]
fn send_application(bencher: Bencher<'_, '_>, content_bytes: usize) {
    let mut tls: ApplicationEndpoint<&[u8], SendState<()>, ()> = application_endpoint(
        WriteKey::Protected(aes_key()),
        ReadKey::Plaintext,
        SendState {
            key_update_pending: false,
            early_sent_bytes: 0,
            handshake: (),
        },
    );
    let payload = vec![121; content_bytes];
    for _ in 0..15 {
        assert!(
            tls.application(Piece::new(&payload[..]), SendBuffer::new())
                .is_ok()
        );
    }
    let mut buffer = Some(SendBuffer::new());
    Bench::new(bencher)
        .steady_state()
        .case(content_bytes)
        .bytes(content_bytes)
        .run(|| {
            let data = Piece::new(black_box(&payload[..]));
            assert!(
                black_box(&mut tls)
                    .application(data, buffer.take().unwrap())
                    .is_ok()
            );
            let Some(Effect::Protocol(Output::Record(record))) = tls.next() else {
                panic!("the next effect is a sealed application record");
            };
            black_box(record.wire());
            buffer = Some(record.recycle());
        });
}

#[divan::bench]
fn exporter(bencher: Bencher<'_, '_>) {
    let mut progress = Progress::<&[u8]>::new(Side::Client);
    progress.client_finished = true;
    let mut session = Transport::<_, Output<()>, 16>::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters {
                    normal: ExportKey {
                        hash: Hash::Sha384,
                        secret: Some(Digest::Sha384([27; 48])),
                    },
                    ..Exporters::new()
                },
                state: (),
            },
            tickets: Tickets::<[u8; 64], 4>::new(),
        },
        0,
    )
    .unwrap();
    let label = b"my-protocol";
    let context = [0x75; 64];
    for _ in 0..15 {
        assert!(session.export_keying_material(&support::Crypto, false, label, Some(&context), 96));
    }
    Bench::new(bencher).run(|| {
        assert!(black_box(&mut session).export_keying_material(
            &support::Crypto,
            false,
            black_box(label),
            Some(black_box(&context)),
            96,
        ));
        black_box(black_box(&mut session).next());
    });
}

#[divan::bench(args = [0, 1460, 16384])]
fn aes(bencher: Bencher<'_, '_>, content_bytes: usize) {
    roundtrips(
        bencher,
        cipher(),
        cipher(),
        content_bytes,
        Ownership::Borrowed,
    );
}

#[divan::bench(args = [0, 1460, 16384])]
fn aes_owned(bencher: Bencher<'_, '_>, content_bytes: usize) {
    roundtrips(bencher, cipher(), cipher(), content_bytes, Ownership::Owned);
}

fn cipher() -> Aes {
    Aes(Aes128Gcm::new(&[7; 16]).unwrap())
}

#[divan::bench(args = [0, 1460, 16384])]
fn record(bencher: Bencher<'_, '_>, content_bytes: usize) {
    roundtrips(
        bencher,
        NoCipher,
        NoCipher,
        content_bytes,
        Ownership::Borrowed,
    );
}

#[divan::bench]
fn hello(bencher: Bencher<'_, '_>) {
    parse_hello(bencher, Fragmentation::Whole);
}

#[divan::bench]
fn hello_split(bencher: Bencher<'_, '_>) {
    parse_hello(bencher, Fragmentation::Split);
}

#[divan::bench]
fn expire_tickets(bencher: Bencher<'_, '_>) {
    tickets(bencher, TicketAction::Expire);
}

#[divan::bench]
fn replace_tickets(bencher: Bencher<'_, '_>) {
    tickets(bencher, TicketAction::Replace);
}

#[divan::bench(args = [0, 1460, 16384])]
fn receive_body_owned(bencher: Bencher<'_, '_>, content_bytes: usize) {
    receive_body(bencher, content_bytes, Reception::Delivery);
}

#[divan::bench(args = [0, 1460, 16384])]
fn receive_preview(bencher: Bencher<'_, '_>, content_bytes: usize) {
    receive_body(bencher, content_bytes, Reception::Preview);
}

#[divan::bench]
fn driver(bencher: Bencher<'_, '_>) {
    Bench::new(bencher)
        .steady_state()
        .run(|| black_box(black_box(1460)));
}

fn main() {
    fictionet_bench_support::main();
}
