//! The engine's record path on a TCP connection.
//!
//! Every incoming record goes through `Transport::receive_content`, and every
//! complete handshake record through the engine's `Receiver`. Transport has
//! no public key installation or handshake commitment yet, so the link keeps
//! a snapshot of what a dispatcher would hold and rebuilds the composed
//! transport from it at each handshake record and key change, as the live
//! rustls differential tests do.

use super::aead::Ring;
use super::keys::Suite;
use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::{Piece, Source as _};
use fictionet_engine_tls::control::{CCS_RECORD, Connection, HelloReply, Output, Progress, Side};
use fictionet_engine_tls::delivery::{ContentStep, Receive, Received};
use fictionet_engine_tls::exporter::Exporters;
use fictionet_engine_tls::handshake::{Epoch, MessageFragment, Receiver};
use fictionet_engine_tls::read::{EarlyReception, OpenedWith, Read, ReadKey};
use fictionet_engine_tls::record::{AlertRecord, PLAINTEXT_LIMIT, SendBuffer, WriteKey};
use fictionet_engine_tls::send::SendState;
use fictionet_engine_tls::tickets::Tickets;
use fictionet_engine_tls::transport::{Effect, ReadState, Session, Transport};
use fictionet_engine_tls::write::{EarlyWrite, Write as Directions};
use fictionet_proto_tls::body::Body;
use std::io::{ErrorKind, Read as _, Write as _};
use std::net::{Shutdown, TcpStream};
use std::time::Duration;

/// The composed engine endpoint the conformance server drives.
pub type Endpoint = Transport<
    Session<Connection<Vec<u8>, Directions<Ring, Read<Ring, Receive<SendState<()>>>>>, (), 0>,
    Output<Received<Vec<u8>>>,
    8,
>;

/// A traffic secret and the sequence number of its next record.
#[derive(Clone)]
pub struct Key {
    /// The negotiated suite.
    pub suite: Suite,
    /// The traffic secret.
    pub secret: Vec<u8>,
    /// The next record's sequence number.
    pub sequence: u64,
}

impl Key {
    /// A key at sequence zero.
    pub const fn new(suite: Suite, secret: Vec<u8>) -> Self {
        Self {
            suite,
            secret,
            sequence: 0,
        }
    }
}

/// What a dispatcher would hold between records.
#[expect(
    clippy::struct_excessive_bools,
    reason = "the snapshot mirrors the engine's own boolean fields (Progress, Receive, SendState)"
)]
pub struct Snapshot {
    /// The local role.
    pub side: Side,
    /// The first `ClientHello`, once received.
    pub first_hello: Option<Vec<u8>>,
    /// Whether the client Finished was accepted.
    pub client_finished: bool,
    /// Whether the server Finished was sent.
    pub server_finished: bool,
    /// The read key and its epoch, or plaintext.
    pub read: Option<(Key, Epoch)>,
    /// The write key, or plaintext.
    pub write: Option<Key>,
    /// How rejected early data is skipped.
    pub early: EarlyReception,
    /// The early data skip budget in bytes.
    pub skip_limit: u64,
    /// A received `KeyUpdate` asks for one before the next application data.
    pub key_update_pending: bool,
    skipped: u64,
    skip_ended: bool,
    pending: Vec<u8>,
    pending_epoch: Epoch,
}

/// One complete handshake message.
pub struct Message {
    /// The message with its four-byte header.
    pub wire: Vec<u8>,
    /// The decoded body; spans count from `wire[4]`.
    pub body: Body,
}

/// What one record did.
pub enum Fed {
    /// Consumed with no handshake message.
    Taken,
    /// Complete handshake messages, in order. The caller updates the
    /// snapshot and calls [`Link::rebuild`].
    Messages(Vec<Message>),
    /// The connection ended.
    Ended,
}

/// The engine endpoint, its snapshot and the socket.
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent connection states: ended, peer closed, failed, write closed"
)]
pub struct Link {
    stream: TcpStream,
    /// The dispatcher snapshot.
    pub snap: Snapshot,
    endpoint: Endpoint,
    /// Application data the engine delivered and the server has not used.
    pub received: Vec<u8>,
    /// Whether the connection has ended.
    pub ended: bool,
    /// The events of the connection, for classification.
    pub log: Vec<String>,
    /// The peer sent `close_notify`.
    pub peer_closed: bool,
    /// A fatal alert was sent or received.
    pub failed: bool,
    /// The first alert the peer sent.
    pub peer_alert: Option<u8>,
    /// The local write direction is closed.
    pub write_closed: bool,
    /// The transport ended without the peer's `close_notify` (RFC 8446
    /// section 6.1).
    pub truncated: bool,
}

fn build(snap: &Snapshot) -> Endpoint {
    let mut progress = Progress::new(snap.side);
    progress.first_hello = snap.first_hello.clone().map(Octets::new);
    progress.client_finished = snap.client_finished;
    progress.server_finished = snap.server_finished;
    progress.hello_reply = HelloReply::Settled;
    let mut receiver = Receiver::new(Vec::new());
    if !snap.pending.is_empty() {
        let held = receiver.next_message(&snap.pending, 0, snap.pending_epoch);
        assert!(matches!(held, Ok(MessageFragment::Pending)));
    }
    let read = Read {
        key: snap
            .read
            .as_ref()
            .map_or(ReadKey::Plaintext, |(key, epoch)| ReadKey::Protected {
                epoch: *epoch,
                traffic: key.suite.positioned(&key.secret, key.sequence),
            }),
        early_key: None,
        early: snap.early,
        early_skipped_bytes: snap.skipped,
        early_skip_limit_bytes: snap.skip_limit,
        state: Receive {
            receiver,
            read_canceled: false,
            auth_response_pending: false,
            early_skip_ended: snap.skip_ended,
            early_received_bytes: 0,
            early_limit_bytes: 0,
            handshake: SendState {
                key_update_pending: snap.key_update_pending,
                early_sent_bytes: 0,
                handshake: (),
            },
        },
    };
    let write = Directions {
        key: snap.write.as_ref().map_or(WriteKey::Plaintext, |key| {
            WriteKey::Protected(key.suite.positioned(&key.secret, key.sequence))
        }),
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

impl Link {
    /// A link on a fresh connection.
    pub fn new(stream: TcpStream, side: Side) -> Self {
        let snap = Snapshot {
            side,
            first_hello: None,
            client_finished: false,
            server_finished: false,
            read: None,
            write: None,
            early: EarlyReception::Regular,
            skip_limit: 0,
            key_update_pending: false,
            skipped: 0,
            skip_ended: false,
            pending: Vec::new(),
            pending_epoch: Epoch::Plaintext,
        };
        let endpoint = build(&snap);
        Self {
            stream,
            snap,
            endpoint,
            received: Vec::new(),
            ended: false,
            log: Vec::new(),
            peer_closed: false,
            failed: false,
            peer_alert: None,
            write_closed: false,
            truncated: false,
        }
    }

    /// Change the snapshot and rebuild the endpoint from it, so the two
    /// never disagree.
    pub fn update(&mut self, change: impl FnOnce(&mut Snapshot)) {
        self.sync();
        change(&mut self.snap);
        self.endpoint = build(&self.snap);
    }

    /// A record that only continues a handshake message is committed by the
    /// engine, which keeps the fragment in its receiver: the snapshot takes
    /// it, in the epoch it was read in, for the next rebuild.
    fn keep_fragment(&mut self) {
        let ReadState::Open(session) = self.endpoint.read_state() else {
            return;
        };
        let pending = session.state.state.state.state.receiver.pending();
        if pending.len() != self.snap.pending.len() {
            self.snap.pending = pending.to_vec();
            self.snap.pending_epoch = self
                .snap
                .read
                .as_ref()
                .map_or(Epoch::Plaintext, |(_, epoch)| *epoch);
        }
    }

    /// Copy the sequence numbers and early state the engine advanced.
    fn sync(&mut self) {
        let (ReadState::Open(session) | ReadState::Closed(session)) = self.endpoint.read_state()
        else {
            return;
        };
        let directions = &session.state.state;
        if let (WriteKey::Protected(traffic), Some(key)) = (&directions.key, &mut self.snap.write) {
            key.sequence = traffic.next_sequence().unwrap_or(u64::MAX);
        }
        let read = &directions.state;
        if let (ReadKey::Protected { traffic, .. }, Some((key, _))) =
            (&read.key, &mut self.snap.read)
        {
            key.sequence = traffic.next_sequence().unwrap_or(u64::MAX);
        }
        self.snap.early = read.early;
        self.snap.skipped = read.early_skipped_bytes;
        self.snap.skip_ended = read.state.early_skip_ended;
    }

    /// Read one record envelope and its fragment, or `None` at the end of
    /// the stream.
    pub fn read_record(&mut self) -> Option<Vec<u8>> {
        let mut wire = vec![0; 5];
        if self.stream.read_exact(&mut wire).is_err() {
            return None;
        }
        let length = usize::from(u16::from_be_bytes([wire[3], wire[4]]));
        wire.resize(5 + length, 0);
        if self.stream.read_exact(&mut wire[5..]).is_err() {
            return None;
        }
        Some(wire)
    }

    /// Feed one record to the engine.
    pub fn feed(&mut self, wire: Vec<u8>) -> Fed {
        let (kind, length) = (wire[0], wire.len() - 5);
        let sequence = self.snap.read.as_ref().map(|(key, _)| key.sequence);
        self.log
            .push(format!("rx type {kind} length {length} at {sequence:?}"));
        match self.endpoint.receive_content(Piece::new(wire)) {
            ContentStep::Blocked(_) => panic!("the harness blocked a record it should admit"),
            ContentStep::Taken => {
                self.keep_fragment();
                self.drain();
                if self.ended { Fed::Ended } else { Fed::Taken }
            }
            ContentStep::Handshake(ready) => {
                let content = ready.content();
                let epoch = content.epoch;
                let opened = matches!(content.opened_with, OpenedWith::Regular);
                let fed = self.messages(ready.payload(), epoch);
                // The engine returns the record uncommitted: the dispatcher
                // advances the read sequence and keeps the incomplete tail.
                let (pending, pending_epoch) = (self.snap.pending.clone(), epoch);
                self.update(|snap| {
                    if opened && let Some((key, _)) = &mut snap.read {
                        key.sequence += 1;
                    }
                    snap.pending = pending;
                    snap.pending_epoch = pending_epoch;
                });
                fed
            }
        }
    }

    fn messages(&mut self, payload: &[u8], epoch: Epoch) -> Fed {
        let mut receiver = Receiver::new(Vec::new());
        if !self.snap.pending.is_empty() {
            let held = receiver.next_message(&self.snap.pending, 0, self.snap.pending_epoch);
            assert!(matches!(held, Ok(MessageFragment::Pending)));
        }
        let mut found = Vec::new();
        let mut offset = 0;
        while offset < payload.len() {
            let (end, body, wire) = match receiver.next_message(payload, offset, epoch).unwrap() {
                MessageFragment::Direct { end, body } => (end, body, payload[offset..end].to_vec()),
                MessageFragment::Assembled { end, body } => {
                    (end, body, receiver.pending().to_vec())
                }
                MessageFragment::Pending => break,
                MessageFragment::Alert(alert) => {
                    self.fail(alert, "engine Receiver");
                    return Fed::Ended;
                }
            };
            self.log.push(format!("message {}", wire[0]));
            found.push(Message { wire, body });
            receiver.clear();
            offset = end;
        }
        self.snap.pending = receiver.pending().to_vec();
        self.snap.pending_epoch = epoch;
        Fed::Messages(found)
    }

    fn drain(&mut self) {
        while let Some(effect) = self.endpoint.next() {
            match effect {
                Effect::Protocol(Output::Record(record)) => self.write(record.wire()),
                Effect::Protocol(Output::Alert(AlertRecord::Plaintext(wire))) => self.write(&wire),
                Effect::Protocol(Output::Alert(AlertRecord::Protected(wire))) => self.write(&wire),
                Effect::Protocol(Output::ChangeCipherSpec) => self.write(&CCS_RECORD),
                Effect::Protocol(Output::Protocol(Received::Application(bytes))) => {
                    self.received.extend_from_slice(bytes.as_ref());
                }
                Effect::Protocol(Output::Protocol(Received::PeerAlert(alert))) => {
                    self.log.push(format!("peer alert {alert}"));
                    self.peer_alert.get_or_insert(alert);
                }
                Effect::Protocol(Output::Protocol(Received::CleanEnd)) => {
                    self.log.push("peer close_notify".into());
                    self.peer_closed = true;
                    if self.endpoint.close() {
                        self.drain();
                    }
                }
                Effect::Protocol(Output::Log(alert)) => {
                    self.log.push(format!("engine log {alert}"));
                }
                Effect::Failed(alert) => {
                    self.log.push(format!("engine failed {alert}"));
                    // A truncated end is reported as a failure that sends
                    // nothing; the caller judges it by `truncated`.
                    if !self.truncated {
                        self.failed = true;
                    }
                    self.ended = true;
                }
                Effect::CloseWrite => {
                    // After its own close_notify the endpoint still reads until
                    // the peer closes (RFC 8446 section 6.1); a failure or the
                    // peer's close ends both directions.
                    self.write_closed = true;
                    if self.failed || self.peer_closed {
                        self.ended = true;
                    }
                }
                Effect::TruncatedEnd => {
                    self.log.push("truncated end".into());
                    self.truncated = true;
                }
                Effect::Protocol(_) => self.log.push("other engine effect".into()),
            }
        }
    }

    fn write(&mut self, bytes: &[u8]) {
        if self.stream.write_all(bytes).is_err() {
            self.ended = true;
        }
    }

    /// The peer's transport ended.
    pub fn transport_end(&mut self) {
        self.endpoint.transport_end();
        self.drain();
        self.ended = true;
    }

    /// Send a fatal alert decided by `origin` under the current write key and end.
    pub fn fail(&mut self, alert: u8, origin: &str) {
        self.sync();
        self.log.push(format!("{origin} alert {alert}"));
        self.failed = true;
        let mut key = self.snap.write.as_ref().map_or(WriteKey::Plaintext, |key| {
            WriteKey::Protected(key.suite.positioned(&key.secret, key.sequence))
        });
        match key.alert(2, alert) {
            Some(AlertRecord::Plaintext(wire)) => self.write(&wire),
            Some(AlertRecord::Protected(wire)) => self.write(&wire),
            None => (),
        }
        self.ended = true;
    }

    /// Send handshake messages, protected under the write key if one is
    /// installed. The caller rebuilds afterwards.
    pub fn send_handshake(&mut self, messages: &[u8]) {
        if self.write_closed {
            return;
        }
        self.sync();
        for chunk in messages.chunks(PLAINTEXT_LIMIT) {
            let wire = if let Some(key) = &mut self.snap.write {
                let mut traffic = key.suite.positioned(&key.secret, key.sequence);
                let mut wire = vec![0; 5 + chunk.len() + 1 + 16];
                wire[5..5 + chunk.len()].copy_from_slice(chunk);
                let total = traffic.seal(22, &mut wire, chunk.len(), 0).unwrap();
                wire.truncate(total);
                key.sequence += 1;
                wire
            } else {
                let mut wire = vec![22, 3, 3];
                wire.extend_from_slice(&u16::try_from(chunk.len()).unwrap().to_be_bytes());
                wire.extend_from_slice(chunk);
                wire
            };
            self.write(&wire);
        }
        self.endpoint = build(&self.snap);
    }

    /// Send the middlebox compatibility `change_cipher_spec` record.
    pub fn send_ccs(&mut self) {
        self.write(&CCS_RECORD);
    }

    /// Send application data through the engine's write path.
    pub fn send_application(&mut self, bytes: &[u8]) {
        if self.write_closed {
            return;
        }
        for chunk in bytes.chunks(PLAINTEXT_LIMIT) {
            let sent = self
                .endpoint
                .application(Piece::new(chunk.to_vec()), SendBuffer::new());
            assert!(sent.is_ok(), "the engine refused application data");
            self.drain();
        }
    }

    /// Close the write direction with `close_notify`.
    pub fn close(&mut self) {
        if self.endpoint.close() {
            self.drain();
        }
    }

    /// End the connection without resetting it: shut the write side and
    /// read until the peer closes.
    pub fn finish(mut self) -> Vec<String> {
        let _ = self.stream.shutdown(Shutdown::Write);
        let _ = self.stream.set_read_timeout(Some(Duration::from_secs(2)));
        let mut sink = [0; 4096];
        loop {
            match self.stream.read(&mut sink) {
                Ok(0) => break,
                Ok(_) => (),
                Err(error) if error.kind() == ErrorKind::Interrupted => (),
                Err(_) => break,
            }
        }
        self.log
    }
}
