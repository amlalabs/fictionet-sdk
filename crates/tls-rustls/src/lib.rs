//! Byte-stream TLS client and server backed by rustls.
//!
//! [`TlsClient`] and [`TlsServer`] exchange TLS records with the lower
//! stream and plaintext with the upper stream. Each call takes or gives
//! one command, control or event.
//!
//! # Repeating a run
//!
//! You can repeat a run of the underlying network by giving it the same
//! calls, packets, times and secrets. Those inputs cannot reproduce a TLS
//! connection byte for byte with the `ring` provider used in this crate's tests.
//!
//! The rustls configuration you supply chooses the provider. In rustls
//! 0.23.48, `ring` draws directly from the system for ephemeral key exchange,
//! RSA and ECDSA signing, and session ticket keys and nonces. These operations
//! create their own `SystemRandom`, so replacing `CryptoProvider.secure_random`
//! alone still leaves the connection dependent on system randomness.

use std::collections::VecDeque;
use std::io::{self, Cursor, Read, Write};

use fictionet_core::byte_stream::octets::Octets;
use fictionet_interface_byte_stream::socket::MakeBuffer;
use fictionet_interface_byte_stream::{
    Command, Control, Event, Failure, ReceiveEnd, Refusal, Refused, Segment,
};
pub use rustls;

mod alerts;
mod builder;
use alerts::OutboundAlertTracker;
pub use builder::{BuildError, Builder};

/// The sizes of a stream, in bytes.
#[derive(Clone, Copy)]
struct Sizes {
    /// The decrypted bytes that wait for the upper consumer, at most.
    plaintext: usize,
    /// The encrypted bytes that wait for the lower transport, at most.
    record: usize,
    /// The bytes of one span, on both sides, at most.
    segment: usize,
    /// The buffer behind a span, at most.
    backing: usize,
}

impl Sizes {
    const fn fit(self) -> bool {
        self.segment > 0
            && self.segment <= self.plaintext
            && self.segment <= self.record
            && self.segment <= self.backing
    }
}

/// Negotiated TLS session facts available once the handshake completes.
pub struct Session<'a> {
    conn: &'a rustls::Connection,
}

impl<'a> Session<'a> {
    /// Application-layer protocol negotiated via ALPN, if any.
    #[must_use]
    pub fn alpn_protocol(&self) -> Option<&'a [u8]> {
        self.conn.alpn_protocol()
    }

    /// Server Name Indication hostname received by a server, if any.
    #[must_use]
    pub fn server_name(&self) -> Option<&'a str> {
        match self.conn {
            rustls::Connection::Server(conn) => conn.server_name(),
            rustls::Connection::Client(_) => None,
        }
    }

    /// Negotiated cipher suite.
    #[must_use]
    pub fn negotiated_cipher_suite(&self) -> Option<rustls::SupportedCipherSuite> {
        self.conn.negotiated_cipher_suite()
    }

    /// Negotiated key-exchange group.
    #[must_use]
    pub fn negotiated_key_exchange_group(
        &self,
    ) -> Option<&'static dyn rustls::crypto::SupportedKxGroup> {
        self.conn.negotiated_key_exchange_group()
    }

    /// Kind of handshake performed (full, resumed, etc.).
    #[must_use]
    pub fn handshake_kind(&self) -> Option<rustls::HandshakeKind> {
        self.conn.handshake_kind()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DownEnd {
    Finish,
    Close,
}

#[derive(Default)]
struct SendState {
    sealed: bool,
    close_notify_sent: bool,
    failed: bool,
}

#[derive(Default)]
struct StallState {
    writer_blocked: bool,
    alloc_stalled: bool,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum RecvStatus {
    #[default]
    Open,
    PeerClosed,
    Ended,
    Failed,
}

#[derive(Default)]
struct RecvState {
    status: RecvStatus,
    plaintext_pending: bool,
}

#[derive(Default)]
struct DownState {
    end_wanted: Option<DownEnd>,
    end_queued: bool,
    close_queued: bool,
}

#[derive(Default)]
struct LowerState {
    tx_failed: bool,
    rx_ended: bool,
    write_finished: bool,
}

#[derive(Default)]
struct Lifecycle {
    closing: bool,
    closed: bool,
    lower_closed: bool,
}

#[derive(Default)]
struct Reports {
    write_finished: bool,
    failure: bool,
}

/// A TLS stream in the server role.
pub type TlsServer<B, M> = TlsStream<B, M, true>;

/// A TLS stream in the client role.
pub type TlsClient<B, M> = TlsStream<B, M, false>;

/// The byte-stream engine shared by [`TlsServer`] and [`TlsClient`].
pub struct TlsStream<B, M, const SERVER: bool> {
    conn: rustls::Connection,
    alerts: OutboundAlertTracker,
    pending_tls_error: Option<rustls::Error>,
    sizes: Sizes,
    make: M,
    stall: StallState,
    pending_cipher: Option<Octets<B>>,
    pending_plain: Option<Octets<B>>,
    up_queue: VecDeque<Event<B>>,
    up_plaintext_bytes: usize,
    down_queue: VecDeque<Command<B>>,
    down_record_bytes: usize,
    send: SendState,
    recv: RecvState,
    down: DownState,
    lower: LowerState,
    lifecycle: Lifecycle,
    reports: Reports,
}

impl<B, M, const SERVER: bool> TlsStream<B, M, SERVER>
where
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    M: MakeBuffer<B>,
{
    fn new(conn: rustls::Connection, alerts: OutboundAlertTracker, sizes: Sizes, make: M) -> Self {
        Self {
            conn,
            alerts,
            pending_tls_error: None,
            sizes,
            make,
            stall: StallState::default(),
            pending_cipher: None,
            pending_plain: None,
            up_queue: VecDeque::new(),
            up_plaintext_bytes: 0,
            down_queue: VecDeque::new(),
            down_record_bytes: 0,
            send: SendState::default(),
            recv: RecvState::default(),
            down: DownState::default(),
            lower: LowerState::default(),
            lifecycle: Lifecycle::default(),
            reports: Reports::default(),
        }
    }

    /// Negotiated session facts once the handshake has completed, or `None`
    /// while handshaking. No `Event::Data` is emitted while this is `None`.
    #[must_use]
    pub fn session(&self) -> Option<Session<'_>> {
        if self.conn.is_handshaking() {
            None
        } else {
            Some(Session { conn: &self.conn })
        }
    }

    fn take_upper(&mut self, command: Command<B>) -> Result<(), Refused<B>> {
        match command {
            Command::Write { span } => self.take_upper_write(span),
            Command::FinishWrite => {
                self.handle_upper_finish();
                Ok(())
            }
            Command::Close => {
                self.handle_upper_close();
                Ok(())
            }
            Command::Abort => {
                self.handle_upper_abort();
                Ok(())
            }
        }
    }

    fn control_upper(&mut self, control: Control) {
        let command = match control {
            Control::FinishWrite => Command::FinishWrite,
            Control::Close => Command::Close,
            Control::Abort => Command::Abort,
        };
        let _ = self.take_upper(command);
    }

    fn take_lower(&mut self, event: Event<B>) -> Result<(), Event<B>> {
        if self.lifecycle.closed {
            return Ok(());
        }
        match event {
            Event::Data { span } => {
                if !self.has_lower_data_room() {
                    return Err(Event::Data { span });
                }
                if span.is_empty() || self.lower.rx_ended || self.recv.status != RecvStatus::Open {
                    return Ok(());
                }
                self.pending_cipher = Some(span);
                self.pump_internal();
            }
            Event::Ended(_) | Event::ReadFailed(_) => {
                self.lower.rx_ended = true;
                self.pump_internal();
            }
            Event::WriteFailed(f) | Event::Failed(f) => {
                self.fail_from_lower(f);
            }
            Event::WriteFinished => {
                self.lower.write_finished = true;
                self.pump_internal();
            }
            Event::Closed => {
                self.handle_lower_closed();
            }
        }
        Ok(())
    }

    const fn has_record_room(&self) -> bool {
        self.down_record_bytes + self.sizes.segment <= self.sizes.record
    }

    const fn has_plaintext_room(&self) -> bool {
        self.up_plaintext_bytes + self.sizes.segment <= self.sizes.plaintext
    }

    const fn has_upper_write_room(&self) -> bool {
        !self.write_ended() && self.pending_plain.is_none() && self.has_record_room()
    }

    const fn write_ended(&self) -> bool {
        self.lifecycle.closed || self.send.failed || self.send.sealed
    }

    const fn upper_command_room(&self) -> bool {
        self.write_ended() || self.has_upper_write_room()
    }

    /// Why a write of `span` is refused now, if it is.
    fn refusal(&self, span: &Octets<B>) -> Option<Refusal> {
        let bytes = span.len();
        let backing_bytes = span.backing_len();
        if self.write_ended() {
            Some(Refusal::Ended)
        } else if bytes == 0 {
            Some(Refusal::Empty)
        } else if bytes > self.sizes.segment {
            Some(Refusal::Segment {
                bytes,
                most: self.sizes.segment,
            })
        } else if backing_bytes > self.sizes.backing {
            Some(Refusal::Backing {
                bytes: backing_bytes,
                most: self.sizes.backing,
            })
        } else if !self.has_upper_write_room() {
            Some(Refusal::Full)
        } else {
            None
        }
    }

    const fn has_lower_data_room(&self) -> bool {
        self.lifecycle.closed
            || matches!(self.recv.status, RecvStatus::Ended | RecvStatus::Failed)
            || self.lower.rx_ended
            || (self.pending_cipher.is_none()
                && !self.recv.plaintext_pending
                && self.has_plaintext_room())
    }

    fn can_feed_cipher(&self) -> bool {
        self.recv.status == RecvStatus::Open
            && !self.recv.plaintext_pending
            && (self.conn.is_handshaking() || self.has_plaintext_room())
    }

    fn has_internal_work(&self) -> bool {
        if self.lifecycle.closed {
            return false;
        }
        let cipher_ready = self.pending_cipher.is_some() && self.can_feed_cipher();
        let plain_ready = !self.send.failed
            && !self.lower.tx_failed
            && !self.stall.writer_blocked
            && self.pending_plain.is_some()
            && self.has_record_room();
        let tls_write_ready = !self.lower.tx_failed
            && !self.lifecycle.lower_closed
            && !self.down.close_queued
            && !self.stall.alloc_stalled
            && self.conn.wants_write()
            && self.has_record_room();
        let up_plain_ready = matches!(self.recv.status, RecvStatus::Open | RecvStatus::PeerClosed)
            && !self.conn.is_handshaking()
            && !self.stall.alloc_stalled
            && self.recv.plaintext_pending
            && self.has_plaintext_room();
        cipher_ready || plain_ready || tls_write_ready || up_plain_ready
    }

    fn take_upper_write(&mut self, span: Octets<B>) -> Result<(), Refused<B>> {
        if let Some(why) = self.refusal(&span) {
            let command = Command::Write { span };
            return Err(Refused { command, why });
        }
        self.pending_plain = Some(span);
        self.pump_internal();
        Ok(())
    }

    fn handle_upper_finish(&mut self) {
        if self.lifecycle.closed || self.send.failed || self.send.sealed {
            return;
        }
        self.send.sealed = true;
        if self.down.end_wanted.is_none() {
            self.down.end_wanted = Some(DownEnd::Finish);
        }
        self.pump_internal();
    }

    fn handle_upper_close(&mut self) {
        if self.lifecycle.closed {
            return;
        }
        self.lifecycle.closing = true;
        if !self.send.failed {
            self.send.sealed = true;
        }
        self.down.end_wanted = Some(DownEnd::Close);
        self.pump_internal();
    }

    fn handle_upper_abort(&mut self) {
        if self.lifecycle.closed {
            return;
        }
        self.send.failed = true;
        self.recv.status = RecvStatus::Failed;
        self.recv.plaintext_pending = false;
        self.lifecycle.closing = true;
        self.pending_plain = None;
        self.pending_cipher = None;
        self.clear_down_queue();
        self.clear_up_queue();
        if self.lifecycle.lower_closed {
            self.emit_upper_closed();
        } else if !self.down.close_queued {
            self.down.close_queued = true;
            self.down.end_queued = true;
            self.down_queue.push_back(Command::Abort);
        }
    }

    fn handle_lower_closed(&mut self) {
        self.lifecycle.lower_closed = true;
        self.lower.tx_failed = true;
        self.pending_plain = None;
        self.pending_cipher = None;
        self.recv.plaintext_pending = false;
        self.clear_down_queue();
        if self.lifecycle.closing {
            self.emit_upper_closed();
        } else if !self.reports.failure {
            self.send.failed = true;
            self.recv.status = RecvStatus::Failed;
            self.clear_up_queue();
            self.emit_failure(Failure { code: 1 });
        }
    }

    fn fail_from_lower(&mut self, failure: Failure) {
        self.lower.tx_failed = true;
        self.send.failed = true;
        self.recv.status = RecvStatus::Failed;
        self.recv.plaintext_pending = false;
        self.pending_plain = None;
        self.pending_cipher = None;
        self.clear_down_queue();
        self.clear_up_queue();
        self.emit_failure(failure);
        self.pump_internal();
    }

    fn fail_from_tls(&mut self, err: rustls::Error) {
        self.send.failed = true;
        self.recv.status = RecvStatus::Failed;
        self.recv.plaintext_pending = false;
        self.pending_plain = None;
        self.pending_cipher = None;
        self.stall.alloc_stalled = false;
        self.drain_tls_to_down();
        if let Some(code) = self.alerts.take_fatal_alert() {
            self.pending_tls_error = None;
            self.emit_failure(Failure {
                code: u64::from(code),
            });
        } else if self.conn.wants_write()
            && !self.lower.tx_failed
            && !self.lifecycle.lower_closed
            && !self.down.close_queued
        {
            self.pending_tls_error = Some(err);
        } else {
            self.pending_tls_error = None;
            self.emit_failure(failure_when_no_alert_sent(&err));
        }
        self.maybe_queue_down_end();
    }

    fn maybe_finish_tls_failure(&mut self) -> bool {
        if self.pending_tls_error.is_none() || self.reports.failure {
            return false;
        }
        if let Some(code) = self.alerts.take_fatal_alert() {
            self.pending_tls_error = None;
            self.emit_failure(Failure {
                code: u64::from(code),
            });
            return true;
        }
        if (!self.conn.wants_write()
            || self.lower.tx_failed
            || self.lifecycle.lower_closed
            || self.down.close_queued)
            && let Some(err) = self.pending_tls_error.take()
        {
            self.emit_failure(failure_when_no_alert_sent(&err));
            return true;
        }
        false
    }

    fn emit_failure(&mut self, failure: Failure) {
        if !self.lifecycle.closed && !self.reports.failure {
            self.reports.failure = true;
            self.up_queue.push_back(Event::Failed(failure));
        }
    }

    fn emit_upper_closed(&mut self) {
        if !self.lifecycle.closed {
            self.recv.status = RecvStatus::Failed;
            self.recv.plaintext_pending = false;
            self.up_queue
                .retain(|item| matches!(item, Event::WriteFinished | Event::Failed(_)));
            self.up_plaintext_bytes = 0;
            self.up_queue.push_back(Event::Closed);
            self.lifecycle.closed = true;
        }
    }

    fn clear_down_queue(&mut self) {
        self.down_queue.clear();
        self.down_record_bytes = 0;
    }

    fn clear_up_queue(&mut self) {
        self.up_queue.clear();
        self.up_plaintext_bytes = 0;
    }

    fn pump_internal(&mut self) {
        if self.lifecycle.closed {
            return;
        }
        loop {
            let progress = self.drain_tls_to_up()
                | self.feed_pending_cipher()
                | self.feed_pending_plain()
                | self.maybe_send_close_notify()
                | self.drain_tls_to_down()
                | self.maybe_finish_tls_failure()
                | self.maybe_queue_down_end()
                | self.drain_tls_to_up()
                | self.maybe_report_lower_notices();
            if !progress || self.lifecycle.closed {
                break;
            }
        }
    }

    fn feed_pending_cipher(&mut self) -> bool {
        let Some(span) = self.pending_cipher.take() else {
            return false;
        };
        if self.recv.status != RecvStatus::Open || span.is_empty() {
            return true;
        }
        if !self.can_feed_cipher() {
            self.pending_cipher = Some(span);
            return false;
        }
        let mut cursor = Cursor::new(span.bytes());
        match self.conn.read_tls(&mut cursor) {
            Ok(0) => {
                // `read_tls` returns 0 on a non-empty cursor only after `close_notify`.
                self.recv.status = RecvStatus::PeerClosed;
                true
            }
            Ok(n) => {
                if !SERVER {
                    self.alerts.feed_peer(&span.bytes()[..n]);
                }
                if n < span.len() {
                    self.pending_cipher = Some(span.part(n, span.len()));
                }
                match self.conn.process_new_packets() {
                    Ok(state) => {
                        self.stall.writer_blocked = false;
                        self.recv.plaintext_pending = state.plaintext_bytes_to_read() > 0;
                        if state.peer_has_closed() {
                            self.recv.status = RecvStatus::PeerClosed;
                            self.pending_cipher = None;
                        }
                    }
                    Err(err) => self.fail_from_tls(err),
                }
                true
            }
            Err(_) => {
                self.pending_cipher = Some(span);
                false
            }
        }
    }

    fn feed_pending_plain(&mut self) -> bool {
        let Some(span) = self.pending_plain.take() else {
            return false;
        };
        if self.send.failed || self.lower.tx_failed {
            return true;
        }
        if !self.has_record_room() || self.stall.writer_blocked {
            self.pending_plain = Some(span);
            return false;
        }
        match self.conn.writer().write(span.bytes()) {
            Ok(0) | Err(_) => {
                self.stall.writer_blocked = true;
                self.pending_plain = Some(span);
                false
            }
            Ok(n) => {
                self.stall.writer_blocked = false;
                if n < span.len() {
                    self.pending_plain = Some(span.part(n, span.len()));
                }
                true
            }
        }
    }

    fn maybe_send_close_notify(&mut self) -> bool {
        if self.send.sealed
            && !self.send.close_notify_sent
            && !self.send.failed
            && !self.lower.tx_failed
            && !self.conn.is_handshaking()
            && self.pending_plain.is_none()
        {
            self.conn.send_close_notify();
            self.send.close_notify_sent = true;
            return true;
        }
        false
    }

    fn drain_tls_to_down(&mut self) -> bool {
        if self.lower.tx_failed
            || self.lifecycle.lower_closed
            || self.down.close_queued
            || self.stall.alloc_stalled
        {
            return false;
        }
        let mut moved = false;
        while self.conn.wants_write() && self.has_record_room() {
            let Some(mut buf) = self.make.alloc(self.sizes.segment) else {
                self.stall.alloc_stalled = true;
                break;
            };
            let backing_len = buf.as_ref().len();
            let cap = buf.as_mut().len().min(self.sizes.segment);
            if cap == 0 || backing_len > self.sizes.backing {
                self.stall.alloc_stalled = true;
                break;
            }
            let written = write_tls_chunk(&mut self.conn, &mut buf.as_mut()[..cap]);
            if written == 0 {
                break;
            }
            self.alerts.feed(
                &buf.as_ref()[..written],
                self.conn.negotiated_cipher_suite(),
            );
            self.stall.writer_blocked = false;
            let span = Octets::new(buf).part(0, written);
            self.down_record_bytes += span.len();
            self.down_queue.push_back(Command::Write { span });
            moved = true;
        }
        moved
    }

    fn maybe_queue_down_end(&mut self) -> bool {
        let Some(wanted) = self.down.end_wanted else {
            return false;
        };
        if self.down.close_queued {
            return false;
        }
        if self.lifecycle.lower_closed {
            if self.lifecycle.closing {
                self.emit_upper_closed();
                return true;
            }
            return false;
        }
        let peer_truncated_close =
            wanted == DownEnd::Close && self.lower.rx_ended && self.pending_cipher.is_none();
        let awaiting_close_notify = self.send.sealed
            && !self.send.failed
            && !self.send.close_notify_sent
            && !peer_truncated_close;
        if !self.lower.tx_failed
            && (self.pending_plain.is_some() || self.conn.wants_write() || awaiting_close_notify)
        {
            return false;
        }
        match wanted {
            DownEnd::Finish => {
                if self.down.end_queued || self.lower.tx_failed {
                    return false;
                }
                self.down.end_queued = true;
                self.down_queue.push_back(Command::FinishWrite);
            }
            DownEnd::Close => {
                self.down.end_queued = true;
                self.down.close_queued = true;
                self.down_queue.push_back(Command::Close);
            }
        }
        true
    }

    fn drain_tls_to_up(&mut self) -> bool {
        if matches!(self.recv.status, RecvStatus::Ended | RecvStatus::Failed)
            || self.lifecycle.closed
        {
            return false;
        }
        let mut moved = false;
        let mut reader_drained = self.conn.is_handshaking();
        if !self.conn.is_handshaking() && !self.stall.alloc_stalled {
            while self.has_plaintext_room() {
                let Some(mut buf) = self.make.alloc(self.sizes.segment) else {
                    self.stall.alloc_stalled = true;
                    break;
                };
                let backing_len = buf.as_ref().len();
                let cap = buf.as_mut().len().min(self.sizes.segment);
                if cap == 0 || backing_len > self.sizes.backing {
                    self.stall.alloc_stalled = true;
                    break;
                }
                match self.conn.reader().read(&mut buf.as_mut()[..cap]) {
                    Ok(0) => {
                        self.recv.status = RecvStatus::Ended;
                        self.recv.plaintext_pending = false;
                        self.pending_cipher = None;
                        self.up_queue.push_back(Event::Ended(ReceiveEnd::Normal));
                        return true;
                    }
                    Ok(n) => {
                        let taken = n.min(cap);
                        let span = Octets::new(buf).part(0, taken);
                        self.up_plaintext_bytes += span.len();
                        self.up_queue.push_back(Event::Data { span });
                        moved = true;
                    }
                    Err(err) if err.kind() == io::ErrorKind::WouldBlock => {
                        self.recv.plaintext_pending = false;
                        reader_drained = true;
                        break;
                    }
                    Err(_) => {
                        self.recv.status = RecvStatus::Ended;
                        self.recv.plaintext_pending = false;
                        self.up_queue.push_back(Event::Ended(ReceiveEnd::Truncated));
                        return true;
                    }
                }
            }
        }
        if reader_drained
            && matches!(self.recv.status, RecvStatus::Open | RecvStatus::PeerClosed)
            && self.lower.rx_ended
            && self.pending_cipher.is_none()
        {
            let end = if self.recv.status == RecvStatus::PeerClosed {
                ReceiveEnd::Normal
            } else {
                ReceiveEnd::Truncated
            };
            self.recv.status = RecvStatus::Ended;
            self.up_queue.push_back(Event::Ended(end));
            moved = true;
        }
        moved
    }

    fn maybe_report_lower_notices(&mut self) -> bool {
        let reported_wf = if self.lower.write_finished
            && !self.reports.write_finished
            && !self.send.failed
            && self.send.close_notify_sent
            && self.down.end_queued
            && self.down_queue.is_empty()
            && !self.conn.wants_write()
        {
            self.reports.write_finished = true;
            self.up_queue.push_back(Event::WriteFinished);
            true
        } else {
            false
        };
        let reported_closed =
            if self.lifecycle.lower_closed && self.lifecycle.closing && !self.lifecycle.closed {
                self.emit_upper_closed();
                true
            } else {
                false
            };
        reported_wf || reported_closed
    }
}

/// Writes at most `dst.len()` ciphertext bytes from `conn` into `dst`.
fn write_tls_chunk(conn: &mut rustls::Connection, dst: &mut [u8]) -> usize {
    struct SliceWriter<'a> {
        dst: &'a mut [u8],
        written: usize,
    }

    impl Write for SliceWriter<'_> {
        fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
            let remaining = self.dst.len().saturating_sub(self.written);
            if remaining == 0 {
                return Err(io::Error::from(io::ErrorKind::WouldBlock));
            }
            let take = buf.len().min(remaining);
            self.dst[self.written..self.written + take].copy_from_slice(&buf[..take]);
            self.written += take;
            Ok(take)
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    let mut writer = SliceWriter { dst, written: 0 };
    while conn.wants_write() && writer.written < writer.dst.len() {
        match conn.write_tls(&mut writer) {
            Ok(0) | Err(_) => break,
            Ok(_) => {}
        }
    }
    writer.written
}

fn failure_when_no_alert_sent(err: &rustls::Error) -> Failure {
    let alert = match err {
        rustls::Error::AlertReceived(alert) => *alert,
        _ => rustls::AlertDescription::InternalError,
    };
    Failure {
        code: u64::from(u8::from(alert)),
    }
}

impl<B, M, const SERVER: bool> TlsStream<B, M, SERVER>
where
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    M: MakeBuffer<B>,
{
    /// Whether the stream has work it does with no new input: a [`pump`]
    /// now does something.
    ///
    /// [`pump`]: Self::pump
    #[must_use]
    pub fn has_work(&self) -> bool {
        self.has_internal_work()
    }

    /// Does the work that needs no new input.
    pub fn pump(&mut self) {
        self.stall.alloc_stalled = false;
        self.pump_internal();
    }

    /// The largest segment this stream gives, above and below, and the largest write it takes.
    /// Make the stream below with it.
    #[must_use]
    pub const fn largest_segment(&self) -> Segment {
        Segment {
            bytes: self.sizes.segment,
            backing_bytes: self.sizes.backing,
        }
    }

    /// Whether to give [`take_command`](Self::take_command) the next command now: there is room
    /// for any segment, or the stream takes no more writes and says so.
    #[must_use]
    pub const fn command_room(&self) -> bool {
        self.upper_command_room()
    }

    /// The same for `command`: finishing, closing and aborting always; a write while
    /// [`command_room`](Self::command_room).
    #[must_use]
    pub const fn command_room_for(&self, command: &Command<B>) -> bool {
        match command {
            Command::Write { .. } => self.upper_command_room(),
            Command::FinishWrite | Command::Close | Command::Abort => true,
        }
    }

    /// One command from above, then the work it enables.
    ///
    /// # Errors
    ///
    /// A write that is not taken comes back in [`Refused`], with the reason, and the connection
    /// goes on. While [`command_room`](Self::command_room) is true the reason is never
    /// [`Refusal::Full`]. The other commands are always taken.
    pub fn take_command(&mut self, command: Command<B>) -> Result<(), Refused<B>> {
        self.stall.alloc_stalled = false;
        let result = self.take_upper(command);
        self.pump_internal();
        result
    }

    /// One control from above, always taken, then the work it enables.
    pub fn take_control(&mut self, control: Control) {
        self.stall.alloc_stalled = false;
        self.control_upper(control);
        self.pump_internal();
    }

    /// Whether [`give_event`](Self::give_event) gives an event now.
    #[must_use]
    pub fn holds_event(&self) -> bool {
        !self.up_queue.is_empty()
    }

    /// The next event for above, oldest first, then the work its freed room
    /// enables.
    pub fn give_event(&mut self) -> Option<Event<B>> {
        let item = self.up_queue.pop_front()?;
        if let Event::Data { ref span } = item {
            self.up_plaintext_bytes = self.up_plaintext_bytes.saturating_sub(span.len());
        }
        self.stall.alloc_stalled = false;
        self.pump_internal();
        Some(item)
    }

    /// Whether [`take_event`](Self::take_event) takes any event now.
    #[must_use]
    pub const fn event_room(&self) -> bool {
        self.has_lower_data_room()
    }

    /// Whether [`take_event`](Self::take_event) takes `event` now: every
    /// event but data always; data while [`event_room`](Self::event_room).
    #[must_use]
    pub const fn event_room_for(&self, event: &Event<B>) -> bool {
        match event {
            Event::Data { .. } => self.has_lower_data_room(),
            Event::Ended(_)
            | Event::ReadFailed(_)
            | Event::WriteFailed(_)
            | Event::Failed(_)
            | Event::WriteFinished
            | Event::Closed => true,
        }
    }

    /// One event from below, then the work it enables. The event comes
    /// back, and nothing is taken, when there is no room for it.
    ///
    /// # Errors
    ///
    /// `event` itself when [`event_room_for`](Self::event_room_for) is
    /// false.
    pub fn take_event(&mut self, event: Event<B>) -> Result<(), Event<B>> {
        self.stall.alloc_stalled = false;
        let result = if self.event_room_for(&event) {
            let _ = self.take_lower(event);
            Ok(())
        } else {
            Err(event)
        };
        self.pump_internal();
        result
    }

    /// Whether [`give_command`](Self::give_command) gives a command now.
    #[must_use]
    pub fn holds_command(&self) -> bool {
        !self.down_queue.is_empty()
    }

    /// The next command for below, oldest first, then the work its freed
    /// room enables.
    pub fn give_command(&mut self) -> Option<Command<B>> {
        let item = self.down_queue.pop_front()?;
        if let Command::Write { ref span } = item {
            self.down_record_bytes = self.down_record_bytes.saturating_sub(span.len());
        }
        self.stall.alloc_stalled = false;
        self.pump_internal();
        Some(item)
    }
}
