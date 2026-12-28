//! SEND and RECEIVE on a TCP socket: in place, where the octets lie in the
//! connection's buffers, or by copy.

use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpState};

use super::tcp::{RecvError, SendError};
use super::{TcpHandle, TcpMemory, TcpSockets};

impl<TM: TcpMemory> TcpSockets<TM> {
    /// The room `send_room` last gave the socket at `at`, and when.
    fn room_at(&self, at: usize) -> (usize, u64) {
        match self.entries.as_ref().get(at) {
            Some(e) => (e.room, e.room_epoch),
            None => (0, 0),
        }
    }

    /// How many ready octets `peek_slice` showed the socket at `at` that
    /// are not taken yet.
    fn shown_at(&self, at: usize) -> usize {
        match self.entries.as_ref().get(at) {
            Some(e) => e.shown,
            None => 0,
        }
    }

    /// `peek_slice` showed the socket at `at` its first `n` ready octets.
    fn set_shown(&mut self, at: usize, n: usize) {
        if let Some(e) = self.entries.as_mut().get_mut(at) {
            e.shown = n;
        }
    }

    /// The connection the socket at `at` names, for a receive.
    fn recv_name(&self, at: usize) -> Result<TcpName, RecvError> {
        match self.name_at(at) {
            Some(name) => Ok(name),
            None => Err(RecvError::InvalidState),
        }
    }

    /// Whether the socket at `at` listens: it has no connection to read,
    /// as Linux's `ENOTCONN` says.
    fn listens(&self, at: usize) -> bool {
        matches!(self.host.row_state(at), Some(TcpState::Listen))
    }

    /// Why nothing can be read now, when no octet is ready: `Ok` when more
    /// may come, also before the handshake is done.
    #[cold]
    #[inline(never)]
    fn recv_empty(&self, name: TcpName) -> Result<(), RecvError> {
        if self.listens(name.row) {
            return Err(RecvError::InvalidState);
        }
        match self.host.read_refusal(name) {
            None => Ok(()),
            Some(e) => Err(recv_error(e)),
        }
    }

    /// [`TcpCalls::send_room`](super::TcpCalls::send_room).
    pub(super) fn send_room(&mut self, h: TcpHandle) -> Result<&mut [u8], SendError> {
        let Ok(at) = self.row_of(h) else {
            return Err(SendError::InvalidHandle);
        };
        let name = match self.send_name(at) {
            Ok(name) => name,
            Err(e) => return Err(e),
        };
        if !self.host.row_takes_send(at) {
            return Err(SendError::InvalidState);
        }
        let epoch = self.epoch;
        let Some((first, _)) = self.host.send_room(name) else {
            return Err(SendError::WouldBlock);
        };
        if first.is_empty() {
            return Err(SendError::WouldBlock);
        }
        if let Some(e) = self.entries.as_mut().get_mut(at) {
            e.room = first.len();
            e.room_epoch = epoch;
        }
        self.room_given = true;
        self.touched = true;
        Ok(first)
    }

    /// [`TcpCalls::send_written`](super::TcpCalls::send_written).
    pub(super) fn send_written(&mut self, h: TcpHandle, n: usize) -> Result<(), SendError> {
        let Ok(at) = self.row_of(h) else {
            return Err(SendError::InvalidHandle);
        };
        let (room, room_epoch) = self.room_at(at);
        self.drop_room(at);
        if n == 0 {
            return Ok(());
        }
        if (room_epoch != self.epoch) | (n > room) {
            return Err(SendError::InvalidCount);
        }
        let name = self.send_name(at)?;
        self.mark_input();
        let call = TcpHostCall::SendWritten {
            name,
            count: n,
            urgent: false,
        };
        match self.host.host_call(self.now, call) {
            TcpHostAnswer::Taken => Ok(()),
            _ => Err(SendError::InvalidState),
        }
    }

    /// The first run of the octets ready to read, where they lie;
    /// [`TcpCalls::consume`](super::TcpCalls::consume) then says how many were read. Another run may
    /// follow it, given after this one is consumed.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none is ready, else as [`TcpCalls::recv_slice`](super::TcpCalls::recv_slice).
    pub fn readable(&self, h: TcpHandle) -> Result<&[u8], RecvError> {
        let Ok(at) = self.row_of(h) else {
            return Err(RecvError::InvalidHandle);
        };
        let name = self.recv_name(at)?;
        let (first, _) = self.host.readable(name);
        if !first.is_empty() {
            return Ok(first);
        }
        self.recv_empty(name)?;
        Err(RecvError::WouldBlock)
    }

    /// [`TcpCalls::consume`](super::TcpCalls::consume).
    pub(super) fn consume(&mut self, h: TcpHandle, n: usize) -> Result<(), RecvError> {
        let Ok(at) = self.row_of(h) else {
            return Err(RecvError::InvalidHandle);
        };
        let name = self.recv_name(at)?;
        if n == 0 {
            return Ok(());
        }
        let (first, second) = self.host.readable(name);
        let shown = self.shown_at(at);
        if (n > first.len()) & ((n > shown) | (n > first.len() + second.len())) {
            return Err(RecvError::InvalidCount);
        }
        self.set_shown(at, shown.saturating_sub(n));
        self.mark_input();
        let _ = self
            .host
            .host_call(self.now, TcpHostCall::ReceiveRead { name, count: n });
        Ok(())
    }

    /// [`TcpCalls::send_slice`](super::TcpCalls::send_slice).
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(super) fn send_slice(&mut self, h: TcpHandle, data: &[u8]) -> Result<usize, SendError> {
        let Ok(at) = self.row_of(h) else {
            return Err(SendError::InvalidHandle);
        };
        if self.room_given {
            self.drop_room(at);
        }
        match self.host.write_send_at(self.now, at, data) {
            Ok(count) => {
                if count > 0 {
                    self.mark_input();
                }
                Ok(count)
            }
            Err(_) => Err(SendError::InvalidState),
        }
    }

    /// [`TcpCalls::recv_slice`](super::TcpCalls::recv_slice).
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(super) fn recv_slice(&mut self, h: TcpHandle, out: &mut [u8]) -> Result<usize, RecvError> {
        let Ok(at) = self.row_of(h) else {
            return Err(RecvError::InvalidHandle);
        };
        // The row is this socket's alone, also once it is CLOSED.
        if !self.host.row_ready(at) {
            // Open to receive with nothing ready (ESTABLISHED, FIN-WAIT-1 or
            // FIN-WAIT-2, the peer's FIN not come): zero, as RECEIVE answers.
            if self.host.row_may_recv(at) {
                return Ok(0);
            }
            return self.recv_none(at, out);
        }
        self.read_into(at, out)
    }

    /// `recv_slice` with no octet ready: zero, or why none can be read.
    #[cold]
    #[inline(never)]
    fn recv_none(&mut self, at: usize, out: &mut [u8]) -> Result<usize, RecvError> {
        if self.listens(at) {
            return Err(RecvError::InvalidState);
        }
        self.read_into(at, out)
    }

    /// RECEIVE into `out` on the row at `at`.
    #[allow(
        clippy::inline_always,
        reason = "keeps the read fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn read_into(&mut self, at: usize, out: &mut [u8]) -> Result<usize, RecvError> {
        match self.host.read_recv_at(self.now, at, out) {
            Ok((count, owes)) => {
                let shown = self.shown_at(at);
                if shown > 0 {
                    self.set_shown(at, shown.saturating_sub(count));
                }
                if owes {
                    self.mark_input();
                }
                Ok(count)
            }
            Err(e) => Err(recv_error(e)),
        }
    }

    /// The first run of ready octets, `max` at most, left in the buffer;
    /// empty when none is ready.
    ///
    /// # Errors
    ///
    /// As [`TcpCalls::recv_slice`](super::TcpCalls::recv_slice).
    pub fn peek(&self, h: TcpHandle, max: usize) -> Result<&[u8], RecvError> {
        let Ok(at) = self.row_of(h) else {
            return Err(RecvError::InvalidHandle);
        };
        let name = self.recv_name(at)?;
        let (first, _) = self.host.readable(name);
        if first.is_empty() {
            self.recv_empty(name)?;
            return Ok(first);
        }
        if max < first.len() {
            Ok(&first[..max])
        } else {
            Ok(first)
        }
    }

    /// [`TcpCalls::peek_slice`](super::TcpCalls::peek_slice).
    pub(super) fn peek_slice(&mut self, h: TcpHandle, out: &mut [u8]) -> Result<usize, RecvError> {
        let Ok(at) = self.row_of(h) else {
            return Err(RecvError::InvalidHandle);
        };
        let name = self.recv_name(at)?;
        let (first, second) = self.host.readable(name);
        if first.is_empty() {
            self.recv_empty(name)?;
            return Ok(0);
        }
        let count = super::tcp_calls::copy_runs(first, second, out);
        if count > self.shown_at(at) {
            self.set_shown(at, count);
        }
        Ok(count)
    }
}

/// TCP's refusal of a read, as its user reads it.
const fn recv_error(e: TcpError) -> RecvError {
    match e {
        TcpError::ConnectionClosing => RecvError::Finished,
        TcpError::ConnectionReset => RecvError::Reset,
        TcpError::ConnectionRefused => RecvError::Refused,
        TcpError::ConnectionTimedOut => RecvError::TimedOut,
        _ => RecvError::InvalidState,
    }
}
