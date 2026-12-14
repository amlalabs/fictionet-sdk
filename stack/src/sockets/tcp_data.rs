//! SEND and RECEIVE on a TCP socket: in place, where the octets lie in the
//! connection's buffers, or by copy.

use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer, TcpHostCall, TcpName};

use super::tcp::{RecvError, SendError, State, state_of};
use super::{TcpHandle, TcpMemory, TcpSockets};

impl<TM: TcpMemory> TcpSockets<TM> {
    /// The room `send_room` last gave the socket at `at`, and when.
    fn room_at(&self, at: usize) -> (usize, u64) {
        match self.entries.as_ref().get(at) {
            Some(e) => (e.room, e.room_epoch),
            None => (0, 0),
        }
    }

    /// The connection the socket at `at` names, for a receive.
    fn recv_name(&self, at: usize) -> Result<TcpName, RecvError> {
        match self.name_at(at) {
            Some(name) => Ok(name),
            None => Err(RecvError::InvalidState),
        }
    }

    /// Why nothing can be read now, when no octet is ready: `Ok` when the
    /// connection is open to receive. Before it is open (LISTEN, SYN-SENT,
    /// SYN-RECEIVED) nothing can be read.
    #[cold]
    #[inline(never)]
    fn recv_empty(&self, name: TcpName) -> Result<(), RecvError> {
        let Some(st) = self.host.status(name) else {
            return Err(RecvError::InvalidState);
        };
        let state = state_of(Some(st.state));
        if st.closed_there | matches!(state, State::Closing | State::LastAck | State::TimeWait) {
            return Err(RecvError::Finished);
        }
        if matches!(
            state,
            State::Established | State::FinWait1 | State::FinWait2
        ) {
            Ok(())
        } else {
            Err(RecvError::InvalidState)
        }
    }

    /// The first run of the send buffer's free room, to write the octets
    /// to send at its start; [`Self::send_written`] then says how many.
    /// Writing in the room changes nothing TCP holds. Another run may
    /// follow it, given after the octets of this one are said written.
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection takes no data, `WouldBlock` when
    /// the buffer is full.
    pub fn send_room(&mut self, h: TcpHandle) -> Result<&mut [u8], SendError> {
        let Ok(at) = self.row_of(h) else {
            return Err(SendError::InvalidHandle);
        };
        let name = match self.send_name(at) {
            Ok(name) => name,
            Err(e) => return Err(e),
        };
        if !self.host.row_may_send(at) {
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

    /// SEND of the first `n` octets of the room [`Self::send_room`] last
    /// gave, which the caller wrote. Zero gives the room up.
    ///
    /// # Errors
    ///
    /// `InvalidCount` when `n` is more than that room held, or no room was
    /// given since the last poll, CLOSE, ABORT or OPEN of the socket;
    /// `InvalidState` when the connection takes no data now.
    pub fn send_written(&mut self, h: TcpHandle, n: usize) -> Result<(), SendError> {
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
    /// [`Self::consume`] then says how many were read. Another run may
    /// follow it, given after this one is consumed.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none is ready, `Finished` once the peer closed and
    /// every octet was read, `InvalidState` with no open connection.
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

    /// RECEIVE of the first `n` octets of the current readable run.
    ///
    /// # Errors
    ///
    /// `InvalidCount` when the run holds fewer than `n`, `InvalidState`
    /// with no connection.
    pub fn consume(&mut self, h: TcpHandle, n: usize) -> Result<(), RecvError> {
        let Ok(at) = self.row_of(h) else {
            return Err(RecvError::InvalidHandle);
        };
        let name = self.recv_name(at)?;
        if n == 0 {
            return Ok(());
        }
        let (first, _) = self.host.readable(name);
        if n > first.len() {
            return Err(RecvError::InvalidCount);
        }
        self.mark_input();
        let _ = self
            .host
            .host_call(self.now, TcpHostCall::ReceiveRead { name, count: n });
        Ok(())
    }

    /// Writes as much of `data` as fits the send buffer (SEND); how much,
    /// zero when it is full.
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection takes no data.
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn send_slice(&mut self, h: TcpHandle, data: &[u8]) -> Result<usize, SendError> {
        let Ok(at) = self.row_of(h) else {
            return Err(SendError::InvalidHandle);
        };
        if self.room_given {
            self.drop_room(at);
        }
        match self.host.write_send_at(at, data) {
            Ok(count) => {
                if count > 0 {
                    self.mark_input();
                }
                Ok(count)
            }
            Err(_) => Err(SendError::InvalidState),
        }
    }

    /// Copies ready octets into `out` and takes them (RECEIVE); how many,
    /// zero when none is ready.
    ///
    /// # Errors
    ///
    /// `Finished` once the peer closed and every octet was read,
    /// `InvalidState` with no connection open to receive.
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn recv_slice(&mut self, h: TcpHandle, out: &mut [u8]) -> Result<usize, RecvError> {
        let Ok(at) = self.row_of(h) else {
            return Err(RecvError::InvalidHandle);
        };
        // The row is this socket's alone: a CLOSED row answers InvalidState.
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
        self.read_into(at, out)
    }

    /// RECEIVE into `out` on the row at `at`.
    #[allow(
        clippy::inline_always,
        reason = "keeps the read fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn read_into(&mut self, at: usize, out: &mut [u8]) -> Result<usize, RecvError> {
        match self.host.read_recv_at(at, out) {
            Ok((count, owes)) => {
                if owes {
                    self.mark_input();
                }
                Ok(count)
            }
            Err(TcpError::ConnectionClosing) => Err(RecvError::Finished),
            Err(_) => Err(RecvError::InvalidState),
        }
    }

    /// The first run of ready octets, `max` at most, left in the buffer;
    /// empty when none is ready.
    ///
    /// # Errors
    ///
    /// As [`Self::recv_slice`].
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

    /// Copies ready octets into `out`, leaving them in the buffer; how
    /// many, zero when none is ready.
    ///
    /// # Errors
    ///
    /// As [`Self::recv_slice`].
    pub fn peek_slice(&self, h: TcpHandle, out: &mut [u8]) -> Result<usize, RecvError> {
        let Ok(at) = self.row_of(h) else {
            return Err(RecvError::InvalidHandle);
        };
        let name = self.recv_name(at)?;
        let (first, second) = self.host.readable(name);
        if first.is_empty() {
            self.recv_empty(name)?;
            return Ok(0);
        }
        Ok(super::tcp_calls::copy_runs(first, second, out))
    }
}
