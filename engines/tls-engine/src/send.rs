//! Sending one protected application record (RFC 8446 sections 4.2.10, 4.6.3 and 5).

use fictionet_core::Piece;

use crate::control::{Connection, Output, Side};
use crate::delivery::Receive;
use crate::read::Read;
use crate::record::{Aead, SendBuffer, Traffic, WireRecord, WriteKey};
use crate::transport::{Session, Transport};
use crate::write::{EarlyWrite, Write};

/// Handshake state and the write guards that are changed by handshake messages.
pub struct SendState<S> {
    /// A received `KeyUpdate` requires a response before sending application data.
    pub key_update_pending: bool,
    /// Application octets already sent under the early traffic key by early sends.
    pub early_sent_bytes: u64,
    /// Remaining handshake state.
    pub handshake: S,
}

enum Application {
    Regular,
    Early,
}

type Directions<A, S> = Write<A, Read<A, Receive<SendState<S>>>>;

impl<A: Aead, S> Directions<A, S> {
    fn application_key(&mut self) -> Option<&mut Traffic<A>> {
        match &mut self.early {
            EarlyWrite::Offered(key) | EarlyWrite::Accepted(key) => Some(key),
            EarlyWrite::Unavailable => match &mut self.key {
                WriteKey::Protected(key) => Some(key),
                WriteKey::Plaintext => None,
            },
        }
    }

    fn protect_application(
        &mut self,
        buffer: SendBuffer,
        payload: &[u8],
    ) -> Result<WireRecord, SendBuffer> {
        match self.application_key() {
            Some(key) => key.protect_application(buffer, payload),
            None => Err(buffer),
        }
    }
}

impl<B, A: Aead, S> Connection<B, Directions<A, S>> {
    const fn regular_application_allowed(&self) -> bool {
        if matches!(self.progress.side, Side::Client) & self.state.state.state.auth_response_pending
        {
            return false;
        }
        self.progress.local_finished()
    }

    const fn early_written(&self, bytes: usize) -> Option<u64> {
        if matches!(self.progress.side, Side::Server) {
            return None;
        }
        if matches!(self.state.early, EarlyWrite::Unavailable) {
            return None;
        }
        let receive = &self.state.state.state;
        let Some(sent_bytes) = receive.handshake.early_sent_bytes.checked_add(bytes as u64) else {
            return None;
        };
        if sent_bytes > receive.early_limit_bytes {
            return None;
        }
        Some(sent_bytes)
    }

    fn seal_early_application(
        &mut self,
        payload: &[u8],
        buffer: SendBuffer,
    ) -> Result<WireRecord, SendBuffer> {
        let Some(sent_bytes) = self.early_written(payload.len()) else {
            return Err(buffer);
        };
        match self.state.protect_application(buffer, payload) {
            Ok(record) => {
                self.state.state.state.handshake.early_sent_bytes = sent_bytes;
                Ok(record)
            }
            Err(buffer) => Err(buffer),
        }
    }

    fn seal_application(
        &mut self,
        payload: &[u8],
        buffer: SendBuffer,
        application: &Application,
    ) -> Result<WireRecord, SendBuffer> {
        if self.progress.write_closed
            | self.state.canceled
            | self.state.state.state.handshake.key_update_pending
        {
            return Err(buffer);
        }
        match application {
            Application::Regular => {
                if !self.regular_application_allowed() {
                    return Err(buffer);
                }
                self.state.protect_application(buffer, payload)
            }
            Application::Early => self.seal_early_application(payload, buffer),
        }
    }
}

impl<B: AsRef<[u8]>, A: Aead, S, P, E, const T: usize, const N: usize>
    Transport<Session<Connection<B, Directions<A, S>>, P, T>, Output<E>, N>
{
    /// Send one application record. A refusal returns both owners unchanged.
    ///
    /// # Errors
    ///
    /// Returns the payload and send buffer when writing is unavailable or the queue is full.
    pub fn application(
        &mut self,
        payload: Piece<B>,
        buffer: SendBuffer,
    ) -> Result<(), (Piece<B>, SendBuffer)> {
        self.send_application(payload, buffer, &Application::Regular)
    }

    /// Send one 0-RTT application record from the selected PSK's byte budget.
    /// A refusal returns both owners unchanged.
    ///
    /// # Errors
    ///
    /// Returns both owners when early writing is unavailable, its byte budget is exhausted,
    /// or the output queue is full.
    pub fn early_application(
        &mut self,
        payload: Piece<B>,
        buffer: SendBuffer,
    ) -> Result<(), (Piece<B>, SendBuffer)> {
        self.send_application(payload, buffer, &Application::Early)
    }

    fn send_application(
        &mut self,
        payload: Piece<B>,
        buffer: SendBuffer,
        application: &Application,
    ) -> Result<(), (Piece<B>, SendBuffer)> {
        if !self.outgoing.is_empty() {
            return Err((payload, buffer));
        }
        if !self.output_room(1) {
            return Err((payload, buffer));
        }
        let Some(session) = self.live_mut() else {
            return Err((payload, buffer));
        };
        let record = match session
            .state
            .seal_application(payload.as_ref(), buffer, application)
        {
            Ok(record) => record,
            Err(buffer) => return Err((payload, buffer)),
        };
        match self.emit(Output::Record(record)) {
            Ok(()) => Ok(()),
            Err(_) => unreachable!("output room was checked before sealing the record"),
        }
    }
}
