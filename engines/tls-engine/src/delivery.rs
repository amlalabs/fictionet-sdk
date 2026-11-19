//! Receive-side content checks and atomic delivery after authentication.

use fictionet_core::{Piece, Queue};

use crate::control::{Connection, Output, Progress, Side};
use crate::handshake::Receiver;
use crate::read::{EarlyReception, OpenedWith, Read, ReadKey, ReadyRecord, RecordDelivery};
use crate::record::Aead;
use crate::transport::{Effect, ReadState, SendCursor, Session, Transport, push_terminal};
use crate::write::Write;

/// The inbound TLS state shared by application, alert and handshake delivery.
pub struct Receive<S> {
    /// Fragmented handshake bytes and the epoch in which they arrived.
    pub receiver: Receiver,
    /// The peer sent `user_canceled`. Continue to process alerts.
    pub read_canceled: bool,
    /// The server is awaiting a response to post-handshake authentication.
    pub auth_response_pending: bool,
    /// The rejected early-data skip window has ended.
    pub early_skip_ended: bool,
    /// Accepted early application octets already delivered.
    pub early_received_bytes: u64,
    /// Maximum early application octets allowed by the selected PSK.
    pub early_limit_bytes: u64,
    /// Remaining handshake state.
    pub handshake: S,
}

/// Effects produced by incoming application and alert records.
pub enum Received<B> {
    /// An application payload owning its original backing range.
    Application(Piece<B>),
    /// A 0-RTT application payload owning its original backing range.
    EarlyApplication(Piece<B>),
    /// The peer sent an alert with this description.
    PeerAlert(u8),
    /// The peer authenticated the end of its write half.
    CleanEnd,
}

/// The result of accepting one record through content classification.
pub enum ContentStep<B> {
    /// The complete record was consumed.
    Taken,
    /// The exact original record is returned for retry.
    Blocked(Piece<B>),
    /// The record, opened in place, needs handshake message consumption
    /// before commitment.
    Handshake(ReadyRecord<B>),
}

enum Delivery {
    Handshake,
    Discard,
    Application,
    EarlyApplication { received_bytes: u64 },
    Close,
    Cancel,
    PeerFatal(u8),
    Reject(u8),
}

impl Delivery {
    const fn slots(&self) -> usize {
        match self {
            Self::Application | Self::EarlyApplication { .. } | Self::Cancel => 1,
            Self::Close => 2,
            _ => 0,
        }
    }
}

impl<S> Receive<S> {
    fn classify<B>(
        &self,
        progress: &Progress<B>,
        opened_with: &OpenedWith,
        kind: u8,
        payload: &[u8],
    ) -> Delivery {
        if self.read_canceled & (kind != 21) {
            return self.classify_canceled(kind, payload);
        }
        if kind == 22 {
            if payload.is_empty() {
                return Delivery::Reject(10);
            }
            return Delivery::Handshake;
        }
        if !self.receiver.pending().is_empty() {
            return Delivery::Reject(10);
        }
        match kind {
            21 => classify_alert(payload),
            23 => self.classify_application(progress, opened_with, payload.len()),
            _ => Delivery::Reject(10),
        }
    }

    /// Data after the peer's `user_canceled` is ignored (RFC 8446 section
    /// 6.1), once its record passes the record-layer rules: a defined content
    /// type, no empty Handshake content, and no other content inside a partly
    /// received handshake message (sections 5.1 and 5.4).
    fn classify_canceled(&self, kind: u8, payload: &[u8]) -> Delivery {
        if kind == 22 {
            if payload.is_empty() {
                return Delivery::Reject(10);
            }
            return Delivery::Discard;
        }
        if (kind != 23) | !self.receiver.pending().is_empty() {
            return Delivery::Reject(10);
        }
        Delivery::Discard
    }

    const fn classify_application<B>(
        &self,
        progress: &Progress<B>,
        opened_with: &OpenedWith,
        content_bytes: usize,
    ) -> Delivery {
        if matches!(opened_with, OpenedWith::Early) {
            let Some(received_bytes) = self.early_received_bytes.checked_add(content_bytes as u64)
            else {
                return Delivery::Reject(10);
            };
            if received_bytes > self.early_limit_bytes {
                return Delivery::Reject(10);
            }
            return Delivery::EarlyApplication { received_bytes };
        }
        if self.application_allowed(progress) {
            Delivery::Application
        } else {
            Delivery::Reject(10)
        }
    }

    const fn application_allowed<B>(&self, progress: &Progress<B>) -> bool {
        match progress.side {
            // Both Finished messages (RFC 8446 section 4.4.4): a client that
            // closed before its own Finished refuses 0.5-RTT data.
            Side::Client => progress.server_finished & progress.client_finished,
            Side::Server => {
                if self.auth_response_pending {
                    return false;
                }
                progress.client_finished
            }
        }
    }
}

const fn classify_alert(payload: &[u8]) -> Delivery {
    if payload.is_empty() {
        return Delivery::Reject(10);
    }
    if payload.len() != 2 {
        return Delivery::Reject(50);
    }
    match payload[1] {
        0 => Delivery::Close,
        90 => Delivery::Cancel,
        description => Delivery::PeerFatal(description),
    }
}

impl<A: Aead, S> Read<A, Receive<S>> {
    fn commit(&mut self, opened_with: &OpenedWith) {
        match opened_with {
            OpenedWith::Plaintext => (),
            OpenedWith::Regular => {
                self.advance_regular();
                self.end_skip();
            }
            OpenedWith::Early => {
                match &mut self.early_key {
                    Some(traffic) => traffic.advance(),
                    None => unreachable!("the record authenticated with the installed early key"),
                }
                self.end_skip();
            }
        }
    }

    fn advance_regular(&mut self) {
        match &mut self.key {
            ReadKey::Protected { traffic, .. } => traffic.advance(),
            ReadKey::Plaintext => unreachable!("the record authenticated with the regular key"),
        }
    }

    const fn end_skip(&mut self) {
        self.state.early_skip_ended = true;
        let reception = self.early;
        if matches!(
            reception,
            EarlyReception::TrialAfterServerHello | EarlyReception::SkipBeforeServerHello
        ) {
            self.early = EarlyReception::Regular;
        }
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, S, P, const T: usize, const N: usize>
    Transport<Session<Connection<B, Write<A, Read<A, Receive<S>>>>, P, T>, Output<Received<B>>, N>
{
    /// Authenticate and commit application, alert and incomplete handshake
    /// records after reserving their effects. The record is opened in place;
    /// one that must wait for output room is returned as received.
    /// Handshake content requiring further processing stays opened in place.
    pub fn receive_content(&mut self, wire: Piece<B>) -> ContentStep<B> {
        match self.receive_record_for_delivery(wire) {
            RecordDelivery::Taken => ContentStep::Taken,
            RecordDelivery::Blocked(original) => ContentStep::Blocked(original),
            RecordDelivery::Ready(ready) => self.deliver(ready),
        }
    }

    fn deliver(&mut self, ready: ReadyRecord<B>) -> ContentStep<B> {
        let plan = match self.read_state() {
            ReadState::Open(session) => {
                let content = ready.content();
                session.state.state.state.state.classify(
                    &session.state.progress,
                    &content.opened_with,
                    content.kind,
                    ready.payload(),
                )
            }
            _ => unreachable!("only an open read direction can admit a record"),
        };
        match plan {
            Delivery::Handshake => self.retain_handshake_fragment(ready),
            Delivery::Reject(description) => self.reject_content(ready, description),
            _ => self.deliver_with_room(ready, plan),
        }
    }

    fn deliver_with_room(&mut self, ready: ReadyRecord<B>, plan: Delivery) -> ContentStep<B> {
        if !self.output_room(plan.slots()) {
            return ContentStep::Blocked(Self::received(ready));
        }
        self.commit_delivery(ready, plan)
    }

    fn retain_handshake_fragment(&mut self, ready: ReadyRecord<B>) -> ContentStep<B> {
        let Some(session) = self.live_mut() else {
            unreachable!("the checked handshake record belongs to a live endpoint");
        };
        let rx = &mut session.state.state.state;
        let content = ready.content();
        if !rx
            .state
            .receiver
            .retain_pending(ready.payload(), content.epoch)
        {
            if rx.state.receiver.accepts_epoch(content.epoch) {
                return ContentStep::Handshake(ready);
            }
            return self.reject_content(ready, 10);
        }
        rx.commit(&content.opened_with);
        ContentStep::Taken
    }

    fn reject_content(&mut self, ready: ReadyRecord<B>, description: u8) -> ContentStep<B> {
        if self.abort(description) {
            ContentStep::Taken
        } else {
            ContentStep::Blocked(Self::received(ready))
        }
    }

    fn received(ready: ReadyRecord<B>) -> Piece<B> {
        let (wire, saved) = ready.into_saved();
        Self::restore(wire, saved)
    }

    fn commit_delivery(&mut self, ready: ReadyRecord<B>, plan: Delivery) -> ContentStep<B> {
        let Some(session) = self.live_mut() else {
            unreachable!("the checked record belongs to a live endpoint");
        };
        let rx = &mut session.state.state.state;
        rx.commit(&ready.content().opened_with);
        match plan {
            Delivery::Application => {
                let (_, payload) = ready.into_content();
                self.push_received(Received::Application(payload));
            }
            Delivery::EarlyApplication { received_bytes } => {
                rx.state.early_received_bytes = received_bytes;
                let (_, payload) = ready.into_content();
                self.push_received(Received::EarlyApplication(payload));
            }
            Delivery::Handshake => unreachable!("handshake delivery commits its own effects"),
            other => self.commit_alert_or_discard(&other),
        }
        ContentStep::Taken
    }

    fn commit_alert_or_discard(&mut self, plan: &Delivery) {
        match plan {
            Delivery::Discard => (),
            Delivery::Close => {
                // Classification checked that no handshake fragment is present.
                self.close_read();
                self.push_received(Received::PeerAlert(0));
                self.push_received(Received::CleanEnd);
            }
            Delivery::Cancel => {
                let Some(session) = self.live_mut() else {
                    unreachable!("the checked alert belongs to a live endpoint");
                };
                session.state.state.state.state.read_canceled = true;
                self.push_received(Received::PeerAlert(90));
            }
            Delivery::PeerFatal(description) => self.peer_failure(*description),
            _ => unreachable!("this delivery commits only alerts and discarded data"),
        }
    }

    fn push_received(&mut self, value: Received<B>) {
        match self.emit(Output::Protocol(value)) {
            Ok(()) => (),
            Err(_) => unreachable!("output room was checked before committing the record"),
        }
    }

    fn peer_failure(&mut self, description: u8) {
        let mut queue = Queue::new();
        let alert = Output::Protocol(Received::PeerAlert(description));
        push_terminal(&mut queue, Effect::Protocol(alert));
        push_terminal(&mut queue, Effect::Protocol(Output::Log(description)));
        push_terminal(&mut queue, Effect::Failed(description));
        push_terminal(&mut queue, Effect::CloseWrite);
        self.output = queue;
        self.outgoing = SendCursor::new();
        self.read = ReadState::Failed;
    }
}
