//! The host's connections as their user reads them: the octets ready on a
//! connection it names and the room of its send buffer, where they lie, and
//! its STATUS. What the user does with them is a host call (`host_call`).
//!
//! A name is a local connection name ([`TcpName`], RFC 9293 3.9.1.1): the row
//! and the OPEN count it was named at. A name from an earlier OPEN of the
//! row names no stream (MUST-41), so it shows nothing. A row that has
//! returned to CLOSED (after peer RST, R2 timeout, or 2 MSL) still gives the
//! octets it received in order, until they are read, the name is released or
//! the row opens again; it shows nothing else.

use fictionet_core::layer::Rows;
use fictionet_interface_streams::tcp::{TcpError, TcpName, TcpState, TcpStatus};

use crate::assemble::Run;
use crate::conn::{Conn, Fin, State};
use crate::memory::Memory;
use crate::{Tcp, tcp_error_of, tcp_status_of};

impl<M: Memory> Tcp<M> {
    /// The row `slot` names, if it still holds that connection, CLOSED or
    /// not.
    #[inline]
    fn named(&self, slot: &TcpName) -> Option<&Conn<M::Buffer, M::Runs>> {
        match self.rows.row(slot.row) {
            Some(row) if row.matches_name(slot.generation) => Some(row),
            _ => None,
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
    /// they lie, in the one or two runs of the receive buffer, also once it
    /// is CLOSED; none when it names no connection. RECEIVE (`ReceiveRead`)
    /// says how many of them the caller read. It changes nothing.
    #[inline]
    #[must_use]
    pub fn readable(&self, name: TcpName) -> (&[u8], &[u8]) {
        match self.named(&name) {
            Some(row) => ready_of(row),
            None => (&[], &[]),
        }
    }

    /// Why a read of the connection `name` names is refused, as
    /// [`Self::read_recv_at`] answers it; `None` when octets are ready or may
    /// still come. It changes nothing.
    #[must_use]
    pub fn read_refusal(&self, name: TcpName) -> Option<TcpError> {
        match self.named(&name) {
            Some(row) if row.recv_buffer.len > 0 => None,
            Some(row) => read_empty_at(row),
            None => Some(TcpError::ConnectionDoesNotExist),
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

    /// The octets row `at` holds unread, CLOSED or not.
    #[inline]
    #[must_use]
    pub fn row_unread(&self, at: usize) -> usize {
        match self.rows.row(at) {
            Some(row) => row.recv_buffer.len,
            None => 0,
        }
    }

    /// Whether row `at` holds unread octets.
    #[inline]
    #[must_use]
    pub fn row_ready(&self, at: usize) -> bool {
        self.row_unread(at) > 0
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

    /// Whether the other end acknowledged the SYN of the connection on row
    /// `at`: its handshake is over (RFC 9293 section 3.10.7.4, "If SND.UNA <
    /// SEG.ACK =< SND.NXT, then enter ESTABLISHED state"). A row closed in
    /// SYN-RECEIVED is in FIN-WAIT-1 before that (section 3.10.4). False in
    /// CLOSED and LISTEN, where no SYN went.
    #[inline]
    #[must_use]
    pub fn row_syn_acknowledged(&self, at: usize) -> bool {
        match self.rows.row(at) {
            Some(row) => {
                !matches!(row.incarnation.state, State::Closed | State::Listen)
                    & (row.incarnation.send.una > row.incarnation.send.iss)
            }
            None => false,
        }
    }

    /// Whether a row is in use (`Conn::in_use`) or a reset is owed for a
    /// segment. It is false for a new host, its set up calls included, and
    /// for one whose rows all settled ([`Self::settle`]) and whose resets
    /// went. A report not yet pulled does not count: a CLOSED row with
    /// nothing to read, to tell or to send is not in use while it has one.
    #[must_use]
    pub fn in_use(&self) -> bool {
        if self.owed_len > 0 {
            return true;
        }
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at)
                && row.in_use()
            {
                return true;
            }
            at += 1;
        }
        false
    }

    /// Whether a name is left for another connection. A host that gave its
    /// last name refuses every OPEN.
    #[inline]
    #[must_use]
    pub const fn names_left(&self) -> bool {
        self.generation != u64::MAX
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

    /// Whether a SEND on row `at` is carried out now (RFC 9293 section
    /// 3.10.2): open or opening (SYN-SENT and SYN-RECEIVED queue the octets
    /// for the handshake's end), with no CLOSE before it.
    #[inline]
    #[must_use]
    pub fn row_takes_send(&self, at: usize) -> bool {
        match self.rows.row(at) {
            Some(row) => row.send_refusal().is_none() & !row.send_past_limit(),
            None => false,
        }
    }

    /// Whether row `at` holds a connection that may receive or has unread
    /// octets.
    #[inline]
    #[must_use]
    pub fn row_may_recv(&self, at: usize) -> bool {
        match self.rows.row(at) {
            Some(row) => {
                matches!(
                    row.incarnation.state,
                    State::Established | State::FinWait1 | State::FinWait2
                ) | (row.recv_buffer.len > 0)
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
    /// commits it (SEND, `SendWritten`) at `now` in one row lookup.
    ///
    /// # Errors
    ///
    /// The error of `SendWritten` on the row's name: `ConnectionDoesNotExist`
    /// (also on a released connection), `RemoteSocketUnspecified`,
    /// `ConnectionClosing` or `InsufficientResources`.
    #[allow(
        clippy::inline_always,
        reason = "keeps send fast path inline in caller loops without call overhead"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn write_send_at(&mut self, now: u64, at: usize, data: &[u8]) -> Result<usize, TcpError> {
        let Some(row) = self.rows.row_mut(at) else {
            return Err(TcpError::ConnectionDoesNotExist);
        };
        if row.orphaned {
            return Err(TcpError::ConnectionDoesNotExist);
        }
        if let Some(e) = row.send_refusal() {
            return Err(tcp_error_of(e));
        }
        if row.send_past_limit() {
            return Err(TcpError::InsufficientResources);
        }
        let count = row.send_buffer.write(data);
        if count > 0 {
            row.text_held();
            self.text_untimed |= row.text_untimed();
            self.step_clock(now);
        }
        Ok(count)
    }

    /// Reads ready octets from row `at` into `out` and consumes them (RECEIVE,
    /// `ReceiveRead`) at `now` in one row lookup, returning `(count, row.owes)`; zero
    /// octets while none is ready and more may come, also before the
    /// connection is open (section 3.10.3).
    ///
    /// # Errors
    ///
    /// Once all octets were read, `ConnectionClosing` after the peer closed
    /// and else why the connection ended (`ConnectionReset`,
    /// `ConnectionRefused`, `ConnectionTimedOut`); `ConnectionDoesNotExist`
    /// after CLOSE or ABORT deleted it.
    #[allow(
        clippy::inline_always,
        reason = "keeps receive fast path inline in caller loops without call overhead"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn read_recv_at(
        &mut self,
        now: u64,
        at: usize,
        out: &mut [u8],
    ) -> Result<(usize, bool), TcpError> {
        let Some(row) = self.rows.row_mut(at) else {
            return Err(TcpError::ConnectionDoesNotExist);
        };
        if row.orphaned {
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
            let owes = row.owes;
            self.step_clock(now);
            return Ok((count, owes));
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

/// Empty-buffer result for `read_recv_at`: the end (`Conn::receive_end`),
/// else `None` (`Ok(0)`).
#[cold]
#[inline(never)]
const fn read_empty_at<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
    row: &Conn<B, E>,
) -> Option<TcpError> {
    match row.receive_end() {
        Some(e) => Some(tcp_error_of(e)),
        None => None,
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
