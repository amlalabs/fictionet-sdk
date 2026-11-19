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
    fn alert(&mut self, level: u8, description: u8) -> Option<AlertRecord> {
        match &mut self.early {
            EarlyWrite::Accepted(traffic) => traffic.protect_alert(level, description),
            _ => self.key.alert(level, description),
        }
    }
}

enum FatalAlert {
    Closed,
    Exhausted,
    Wire(AlertRecord),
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
    fn warning_alert(&mut self, description: u8) -> Option<AlertRecord> {
        if self.progress.write_closed {
            return None;
        }
        let Some(alert) = self.state.alert(1, description) else {
            return None;
        };
        if description == 0 {
            self.progress.write_closed = true;
        } else {
            self.state.canceled = true;
        }
        Some(alert)
    }

    fn fatal_alert(&mut self, description: u8) -> FatalAlert {
        if self.progress.write_closed {
            return FatalAlert::Closed;
        }
        match self.state.alert(2, description) {
            Some(alert) => FatalAlert::Wire(alert),
            None => FatalAlert::Exhausted,
        }
    }
}

impl<B, A: Aead, S, P, E, const T: usize, const N: usize>
    Transport<Session<Connection<B, Write<A, S>>, P, T>, Output<E>, N>
{
    fn warning_alert(&mut self, description: u8, effects: usize) -> bool {
        if !self.outgoing.is_empty() {
            return false;
        }
        if !self.output_room(effects) {
            return false;
        }
        let alert = match self.live_mut() {
            Some(session) => session.state.warning_alert(description),
            None => return false,
        };
        let Some(alert) = alert else {
            return false;
        };
        self.push_warning(Effect::Protocol(Output::Alert(alert)));
        if description == 0 {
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
        self.warning_alert(0, 2)
    }

    /// Send `user_canceled`. Closing the write half is a separate input.
    pub fn cancel(&mut self) -> bool {
        self.warning_alert(90, 1)
    }

    /// Terminate and discard all undrained protocol effects.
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
            FramedRecord::Malformed(description) => {
                if self.abort(description) {
                    RecordIntake::Taken
                } else {
                    unreachable!("the decoder only admits live connections")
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
            unreachable!("only a live endpoint can admit a framed record")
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

    pub(crate) fn abort(&mut self, description: u8) -> bool {
        let alert = match self.live_mut() {
            Some(session) => session.state.fatal_alert(description),
            None => return false,
        };
        self.finish_abort(description, alert);
        true
    }

    fn finish_abort(&mut self, description: u8, alert: FatalAlert) {
        let mut output = Queue::new();
        let close = match alert {
            FatalAlert::Closed => false,
            FatalAlert::Exhausted => true,
            FatalAlert::Wire(alert) => {
                push_terminal(&mut output, Effect::Protocol(Output::Alert(alert)));
                true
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
