//! Directional TLS alerts and fatal erasure (RFC 8446, section 6).

use alloc::vec::Vec;
use fictionet_core::Queue;

use crate::control::{Connection, Output};
use crate::record::{Aead, AlertRecord, WriteKey};
use crate::transport::{Effect, ReadState, Session, Transport};

pub struct Write<A, S> {
    pub key: WriteKey<A>,
    pub canceled: bool,
    pub fragment: Vec<u8>,
    pub state: S,
}

enum FatalAlert {
    Closed,
    Exhausted,
    Wire(AlertRecord),
}

impl<B, A: Aead, S> Connection<B, Write<A, S>> {
    // Aeneas exposes the resulting list for Vec::resize.
    #[allow(clippy::vec_resize_to_zero)]
    fn warning_alert(&mut self, description: u8) -> Option<AlertRecord> {
        if self.progress.write_closed {
            return None;
        }
        let alert = match self.state.key.alert(1, description) {
            Some(alert) => alert,
            None => return None,
        };
        if description == 0 {
            self.state.fragment.resize(0, 0);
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
        match self.state.key.alert(2, description) {
            Some(alert) => FatalAlert::Wire(alert),
            None => FatalAlert::Exhausted,
        }
    }
}

impl<B, A: Aead, S, P, E, const T: usize, const N: usize>
    Transport<Session<Connection<B, Write<A, S>>, P, T>, Output<E>, N>
{
    fn warning_alert(&mut self, description: u8, effects: usize) -> bool {
        if !self.output_room(effects) {
            return false;
        }
        let alert = match self.live_mut() {
            Some(session) => session.state.warning_alert(description),
            None => return false,
        };
        let alert = match alert {
            Some(alert) => alert,
            None => return false,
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

    /// Close the write half with close_notify. The queued marker follows
    /// every record already accepted for writing, including this alert.
    pub fn close(&mut self) -> bool {
        self.warning_alert(0, 2)
    }

    /// Send user_canceled. Closing the write half is a separate input.
    pub fn cancel(&mut self) -> bool {
        self.warning_alert(90, 1)
    }

    /// Terminate and discard all undrained protocol effects.
    pub fn internal_failure(&mut self) -> bool {
        self.abort(80)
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
                self.push_terminal(&mut output, Effect::Protocol(Output::Alert(alert)));
                true
            }
        };
        self.push_terminal(&mut output, Effect::Protocol(Output::Log(description)));
        self.push_terminal(&mut output, Effect::Failed(description));
        if close {
            self.push_terminal(&mut output, Effect::CloseWrite);
        }
        self.output = output;
        self.read = ReadState::Failed;
    }
}
