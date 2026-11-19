//! Directional TLS alerts and fatal erasure (RFC 8446, section 6).

use alloc::boxed::Box;
use fictionet_core::{Piece, Queue};

use crate::control::{Connection, FramedRecord, Output};
use crate::record::{Aead, AlertRecord, HEADER, Header, Traffic, WriteKey};
use crate::transport::{Effect, ReadState, SendCursor, Session, Transport, push_terminal};

/// Outbound traffic protection and directional cancellation.
pub struct Write<A, S> {
    /// Current regular write protection.
    pub key: WriteKey<A>,
    /// Whether the application canceled further writes.
    pub canceled: bool,
    /// State owned by the remaining endpoint paths.
    pub state: S,
    /// Early traffic key and the peer's early-data decision.
    pub early: EarlyWrite<A>,
}

/// Client early write direction. Only clients using early data allocate a key.
/// Acceptance lasts until `EndOfEarlyData`.
pub enum EarlyWrite<A> {
    /// There is no active early write direction.
    Unavailable,
    /// Early application records can use this key while awaiting the decision.
    Offered(Box<Traffic<A>>),
    /// The peer accepted early data and reads alerts under this key too.
    Accepted(Box<Traffic<A>>),
}

impl<A: Aead, S> Write<A, S> {
    fn cancel_alert(&self) -> WarningAlert {
        let closes = match &self.early {
            EarlyWrite::Accepted(traffic) => !traffic.write_available(22),
            _ => match &self.key {
                WriteKey::Plaintext => false,
                WriteKey::Protected(traffic) => !traffic.write_available(22),
            },
        };
        if closes {
            WarningAlert::CancelClose
        } else {
            WarningAlert::Cancel
        }
    }

    fn alert(&mut self, level: u8, description: u8) -> Option<AlertRecord> {
        match &mut self.early {
            EarlyWrite::Accepted(traffic) => traffic.protect_alert(level, description),
            _ => self.key.alert(level, description),
        }
    }

    const fn alert_available(&self) -> bool {
        match &self.early {
            EarlyWrite::Accepted(traffic) => traffic.write_available(21),
            _ => match &self.key {
                WriteKey::Plaintext => true,
                WriteKey::Protected(traffic) => traffic.write_available(21),
            },
        }
    }
}

enum FatalAlert {
    Closed,
    Held,
    Exhausted,
    Wire(AlertRecord),
}

#[derive(Clone, Copy)]
enum WarningAlert {
    Close,
    Cancel,
    CancelClose,
}

/// Result of processing the outer fields of one TLS record.
pub enum RecordIntake<B> {
    /// The record was ignored, consumed as compatibility CCS, or terminated
    /// the connection with an alert.
    Taken,
    /// The input is held at the transport until the caller sends its Finished.
    Blocked(Piece<B>),
    /// A framed record ready for key selection and content processing.
    Body {
        /// Outer type, version and content length.
        header: Header,
        /// The original owned wire range, including its header.
        wire: Piece<B>,
    },
}

impl<B, A: Aead, S> Connection<B, Write<A, S>> {
    fn warning_alert(&mut self, warning: WarningAlert) -> Option<AlertRecord> {
        if self.progress.write_closed {
            return None;
        }
        match warning {
            WarningAlert::Close => (),
            WarningAlert::Cancel | WarningAlert::CancelClose => {
                if self.state.canceled {
                    return None;
                }
            }
        }
        let description = match warning {
            WarningAlert::Cancel => 90,
            WarningAlert::Close | WarningAlert::CancelClose => 0,
        };
        let Some(alert) = self.state.alert(1, description) else {
            return None;
        };
        match warning {
            WarningAlert::Close => self.progress.write_closed = true,
            WarningAlert::Cancel => self.state.canceled = true,
            WarningAlert::CancelClose => {
                self.progress.write_closed = true;
                self.state.canceled = true;
            }
        }
        Some(alert)
    }

    /// The fatal alert of an abort, or none when its record would not fit
    /// behind the queued records (`room` false). A held record was never
    /// emitted, so the peer could not open an alert sealed after it.
    fn fatal_alert(&mut self, description: u8, held: bool, room: bool) -> Option<FatalAlert> {
        if self.progress.write_closed {
            return Some(FatalAlert::Closed);
        }
        if held {
            return Some(FatalAlert::Held);
        }
        if !room & self.state.alert_available() {
            return None;
        }
        match self.state.alert(2, description) {
            Some(alert) => Some(FatalAlert::Wire(alert)),
            None => Some(FatalAlert::Exhausted),
        }
    }
}

impl<B, A: Aead, S, P, E, const T: usize, const N: usize>
    Transport<Session<Connection<B, Write<A, S>>, P, T>, Output<E>, N>
{
    fn warning_alert(&mut self, warning: WarningAlert) -> bool {
        if !self.outgoing.is_empty() {
            return false;
        }
        let closes = !matches!(warning, WarningAlert::Cancel);
        let effects = if closes { 2 } else { 1 };
        if !self.output_room(effects) {
            return false;
        }
        let alert = match self.live_mut() {
            Some(session) => session.state.warning_alert(warning),
            None => return false,
        };
        let Some(alert) = alert else {
            return false;
        };
        self.push_warning(Effect::Protocol(Output::Alert(alert)));
        if closes {
            self.push_warning(Effect::CloseWrite);
        }
        true
    }

    fn push_warning(&mut self, effect: Effect<Output<E>>) {
        match self.output.push(effect) {
            Ok(()) => (),
            Err(_) => unreachable!("output room was checked before writing the alert"),
        }
    }

    /// Close the write half with `close_notify`. The queued marker follows
    /// every record already accepted for writing, including this alert.
    pub fn close(&mut self) -> bool {
        self.warning_alert(WarningAlert::Close)
    }

    /// Send `user_canceled`, retaining room for a later close. If only one
    /// protected record remains, send `close_notify` and close the write half.
    pub fn cancel(&mut self) -> bool {
        let warning = match self.live_mut() {
            Some(session) => session.state.state.cancel_alert(),
            None => return false,
        };
        self.warning_alert(warning)
    }

    /// Terminate. Queued records stay ahead of the fatal alert; every other
    /// undrained effect is dropped. Refused when the alert does not fit.
    pub fn internal_failure(&mut self) -> bool {
        self.abort(80)
    }

    /// Accept an incoming record envelope and terminate on an admitted
    /// framing error, using the current alert write direction for the fatal alert.
    pub fn receive_envelope(&mut self, wire: Piece<B>) -> RecordIntake<B>
    where
        B: AsRef<[u8]>,
    {
        match self.frame_record(wire) {
            FramedRecord::Ignored => RecordIntake::Taken,
            FramedRecord::Blocked(wire) => RecordIntake::Blocked(wire),
            FramedRecord::Malformed { description, wire } => {
                if self.abort(description) {
                    RecordIntake::Taken
                } else {
                    RecordIntake::Blocked(wire)
                }
            }
            FramedRecord::Complete { header, wire } => RecordIntake::Body { header, wire },
        }
    }

    /// Process framing and an unprotected compatibility CCS. Pass every
    /// other framed record on with its original range and owner.
    pub fn receive_record_prefix(&mut self, wire: Piece<B>) -> RecordIntake<B>
    where
        B: AsRef<[u8]>,
    {
        match self.receive_envelope(wire) {
            RecordIntake::Body { header, wire } => self.receive_compatibility(header, wire),
            other => other,
        }
    }

    fn receive_compatibility(&mut self, header: Header, wire: Piece<B>) -> RecordIntake<B>
    where
        B: AsRef<[u8]>,
    {
        if header.kind != 20 {
            return RecordIntake::Body { header, wire };
        }
        if self.valid_peer_ccs(wire.as_ref()) {
            return RecordIntake::Taken;
        }
        if self.abort(10) {
            RecordIntake::Taken
        } else {
            RecordIntake::Blocked(wire)
        }
    }

    const fn valid_peer_ccs(&self, wire: &[u8]) -> bool {
        if wire.len() != HEADER + 1 {
            return false;
        }
        if wire[HEADER] != 1 {
            return false;
        }
        match self.read_state() {
            ReadState::Open(session) => session.state.progress.peer_ccs_window(),
            ReadState::Closed(_) | ReadState::Failed => false,
        }
    }

    /// Fail the connection (RFC 8446 section 6.2). Returns false, changing
    /// nothing, on a failed endpoint or when the alert does not fit.
    pub(crate) fn abort(&mut self, description: u8) -> bool {
        let held = self.outgoing.holds_record();
        let room = self.alert_room();
        let alert = match self.live_mut() {
            Some(session) => session.state.fatal_alert(description, held, room),
            None => return false,
        };
        let Some(alert) = alert else {
            return false;
        };
        self.finish_abort(description, alert);
        true
    }

    fn finish_abort(&mut self, description: u8, alert: FatalAlert) {
        let (mut output, close) = match alert {
            FatalAlert::Closed => (Queue::new(), false),
            FatalAlert::Held | FatalAlert::Exhausted => (Queue::new(), true),
            FatalAlert::Wire(alert) => {
                let mut output = self.take_records();
                push_terminal(&mut output, Effect::Protocol(Output::Alert(alert)));
                (output, true)
            }
        };
        push_terminal(&mut output, Effect::Protocol(Output::Log(description)));
        push_terminal(&mut output, Effect::Failed(description));
        if close {
            push_terminal(&mut output, Effect::CloseWrite);
        }
        self.output = output;
        self.outgoing = SendCursor::new();
        self.read = ReadState::Failed;
    }
}
