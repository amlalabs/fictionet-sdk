//! The host's connections as their user reads them: the octets ready on a
//! connection it names and the room of its send buffer, where they lie, and
//! its STATUS. What the user does with them is a host call (`host_call`).
//!
//! A name is a local connection name ([`TcpName`], RFC 9293 3.9.1.1): the row
//! and the OPEN count it was named at. A name from an earlier OPEN of the
//! row, or a row that has returned to CLOSED (after peer RST, ABORT, R2
//! timeout, or 2 MSL), names no stream (MUST-41), so it shows nothing.

use fictionet_core::layer::Rows;
use fictionet_interface_streams::tcp::{TcpError, TcpName, TcpState, TcpStatus};

use crate::assemble::Run;
use crate::conn::{Conn, Fin, State};
use crate::memory::Memory;
use crate::{Tcp, tcp_error_of, tcp_status_of};

impl<M: Memory> Tcp<M> {
    /// The row `slot` names, if it still holds that live (non-CLOSED)
    /// connection.
    #[inline]
    fn named(&self, slot: &TcpName) -> Option<&Conn<M::Buffer, M::Runs>> {
        match self.rows.row(slot.row) {
            Some(row) => {
                let st = row.incarnation.state;
                if matches!(st, State::Closed) | (!row.matches_name(slot.generation)) {
                    None
                } else {
                    Some(row)
                }
            }
            None => None,
        }
    }

    /// The row `slot` names, to change, if it still holds that live
    /// (non-CLOSED) connection.
    #[inline]
    pub(crate) fn named_mut(&mut self, slot: &TcpName) -> Option<&mut Conn<M::Buffer, M::Runs>> {
        match self.rows.row_mut(slot.row) {
            Some(row) => {
                let st = row.incarnation.state;
                if matches!(st, State::Closed) | (!row.matches_name(slot.generation)) {
                    None
                } else {
                    Some(row)
                }
            }
            None => None,
        }
    }
}

impl<M: Memory> Tcp<M> {
    /// The octets ready to read on the connection `name` names, where
    /// they lie, in the one or two runs of the receive buffer; none when
    /// it names no live connection. RECEIVE (`ReceiveRead`) says how many
    /// of them the caller read. It changes nothing.
    #[inline]
    #[must_use]
    pub fn readable(&self, name: TcpName) -> (&[u8], &[u8]) {
        match self.named(&name) {
            Some(row) => ready_of(row),
            None => (&[], &[]),
        }
    }

    /// The free room of the send buffer of the connection `name` names,
    /// after the octets it holds, in the one or two runs it lies in; `None`
    /// when it names no live connection or the send buffer is full. The caller writes the octets it
    /// sends at the start of the room, the first run then the second, and
    /// SEND (`SendWritten`) says how many. Writing in the room changes
    /// nothing TCP holds.
    #[inline]
    pub fn send_room(&mut self, name: TcpName) -> Option<(&mut [u8], &mut [u8])> {
        match self.named_mut(&name) {
            Some(row) => row.send_buffer.free_runs_mut(),
            None => None,
        }
    }

    /// STATUS of the connection `name` names (RFC 9293 section 3.10.6),
    /// as the `Status` host call answers it; none when it names no live
    /// connection. It changes nothing.
    #[inline]
    #[must_use]
    pub fn status(&self, name: TcpName) -> Option<TcpStatus> {
        match self.rows.row(name.row) {
            Some(row) if row.matches_name(name.generation) => tcp_status_of(row),
            _ => None,
        }
    }

    /// Whether row `at` holds a live connection with unread octets.
    #[inline]
    #[must_use]
    pub fn row_ready(&self, at: usize) -> bool {
        match self.rows.row(at) {
            Some(row) => {
                (row.recv_buffer.len > 0) && !matches!(row.incarnation.state, State::Closed)
            }
            None => false,
        }
    }

    /// The state of row `at`, or `None` in CLOSED.
    #[inline]
    #[must_use]
    pub fn row_state(&self, at: usize) -> Option<TcpState> {
        match self.rows.row(at) {
            Some(row) => crate::tcp_state_of(row.incarnation.state),
            None => None,
        }
    }

    /// Whether row `at` holds a live connection that may queue outbound octets.
    #[inline]
    #[must_use]
    pub fn row_may_send(&self, at: usize) -> bool {
        match self.rows.row(at) {
            Some(row) => {
                matches!(row.incarnation.state, State::Established | State::CloseWait)
                    & matches!(row.incarnation.send.fin, Fin::None)
            }
            None => false,
        }
    }

    /// Whether row `at` holds a live connection that may receive or has unread
    /// octets.
    #[inline]
    #[must_use]
    pub fn row_may_recv(&self, at: usize) -> bool {
        match self.rows.row(at) {
            Some(row) => {
                !matches!(row.incarnation.state, State::Closed)
                    & (matches!(
                        row.incarnation.state,
                        State::Established | State::FinWait1 | State::FinWait2
                    ) | (row.recv_buffer.len > 0))
            }
            None => false,
        }
    }

    /// Whether row `at` holds a live connection that may queue outbound octets
    /// and has free send-buffer room.
    #[inline]
    #[must_use]
    pub fn row_can_send(&self, at: usize) -> bool {
        match self.rows.row(at) {
            Some(row) => {
                matches!(row.incarnation.state, State::Established | State::CloseWait)
                    & matches!(row.incarnation.send.fin, Fin::None)
                    & (row.send_buffer.room() > 0)
            }
            None => false,
        }
    }

    /// Writes as much of `data` as fits into row `at`'s send buffer and
    /// commits it (SEND, `SendWritten`) in one row lookup.
    ///
    /// # Errors
    ///
    /// `ConnectionDoesNotExist`, `ConnectionClosing`, or `InsufficientResources`
    /// per `SendWritten`.
    #[allow(
        clippy::inline_always,
        reason = "keeps send fast path inline in caller loops without call overhead"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn write_send_at(&mut self, at: usize, data: &[u8]) -> Result<usize, TcpError> {
        let Some(row) = self.rows.row_mut(at) else {
            return Err(TcpError::ConnectionDoesNotExist);
        };
        if let Some(e) = row.send_refusal() {
            return Err(tcp_error_of(e));
        }
        if row.send_past_limit() {
            return Err(TcpError::InsufficientResources);
        }
        let count = row.send_buffer.write(data);
        if count > 0 {
            row.owes = true;
        }
        Ok(count)
    }

    /// Reads ready octets from row `at` into `out` and consumes them (RECEIVE,
    /// `ReceiveRead`) in one row lookup, returning `(count, row.owes)`.
    ///
    /// # Errors
    ///
    /// `ConnectionClosing` once the peer closed and all octets were read,
    /// `ConnectionDoesNotExist` when the connection cannot receive yet or is
    /// closed.
    #[allow(
        clippy::inline_always,
        reason = "keeps receive fast path inline in caller loops without call overhead"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn read_recv_at(&mut self, at: usize, out: &mut [u8]) -> Result<(usize, bool), TcpError> {
        let Some(row) = self.rows.row_mut(at) else {
            return Err(TcpError::ConnectionDoesNotExist);
        };
        if matches!(row.incarnation.state, State::Closed) | row.orphaned {
            return Err(TcpError::ConnectionDoesNotExist);
        }
        if (row.recv_buffer.len > 0) & !out.is_empty() {
            let (first, second) = ready_of(row);
            let taken = copy_prefix(out, first);
            let mut count = taken;
            if (taken == first.len()) & (taken < out.len()) & !second.is_empty() {
                count += copy_prefix(&mut out[taken..], second);
            }
            row.consume_nonempty(count);
            return Ok((count, row.owes));
        }
        if row.recv_buffer.len > 0 {
            return Ok((0, false));
        }
        match read_empty_at(row) {
            None => Ok((0, false)),
            Some(e) => Err(e),
        }
    }

    /// Closes the live connection at row `at` (CLOSE); returns `None` when no
    /// row is seated at `at`.
    #[inline]
    pub fn close_at(&mut self, now: u64, at: usize) -> Option<Result<(), TcpError>> {
        let now = self.step_clock(now);
        let Some(row) = self.rows.row_mut(at) else {
            return None;
        };
        if matches!(row.incarnation.state, State::Closed) | row.orphaned {
            return Some(Err(TcpError::ConnectionDoesNotExist));
        }
        if now > row.now {
            row.now = now;
        }
        let res = row.close();
        if row.reports.pending {
            self.reports_owed = true;
        }
        Some(match res {
            Ok(()) => Ok(()),
            Err(e) => Err(tcp_error_of(e)),
        })
    }

    /// Aborts the live connection at row `at` (ABORT); returns `None` when no
    /// row is seated at `at`, `Some(false)` when already `CLOSED`, and
    /// `Some(true)` when aborted.
    #[inline]
    pub fn abort_at(&mut self, now: u64, at: usize) -> Option<bool> {
        let now = self.step_clock(now);
        let Some(row) = self.rows.row_mut(at) else {
            return None;
        };
        if matches!(row.incarnation.state, State::Closed) | row.orphaned {
            return Some(false);
        }
        if now > row.now {
            row.now = now;
        }
        if row.time_wait_due(now) {
            row.tick(now);
        }
        let res = row.abort();
        if row.reports.pending {
            self.reports_owed = true;
        }
        Some(res.is_ok())
    }
}

/// Empty-buffer result for `read_recv_at`: `None` when open to receive (`Ok(0)`),
/// `Some(ConnectionClosing)` after peer FIN or closing states, else
/// `Some(ConnectionDoesNotExist)`.
#[cold]
#[inline(never)]
const fn read_empty_at<B, E>(row: &Conn<B, E>) -> Option<TcpError> {
    if row.incarnation.recv.fin
        | matches!(
            row.incarnation.state,
            State::Closing | State::LastAck | State::TimeWait
        )
    {
        return Some(TcpError::ConnectionClosing);
    }
    if matches!(
        row.incarnation.state,
        State::Established | State::FinWait1 | State::FinWait2
    ) {
        None
    } else {
        Some(TcpError::ConnectionDoesNotExist)
    }
}

/// Copies `src.len().min(dst.len())` bytes from `src` into `dst`.
#[inline]
fn copy_prefix(dst: &mut [u8], src: &[u8]) -> usize {
    let n = if src.len() < dst.len() {
        src.len()
    } else {
        dst.len()
    };
    if n > 0 {
        dst[..n].copy_from_slice(&src[..n]);
    }
    n
}

/// The octets ready on `row`, where they lie.
#[inline]
fn ready_of<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
    row: &Conn<B, E>,
) -> (&[u8], &[u8]) {
    row.readable()
}
