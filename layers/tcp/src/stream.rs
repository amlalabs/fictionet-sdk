//! The host's connections as the streams interface's provider
//! (`fictionet-interface-streams`): what a user reads and writes in place on
//! a connection it names ([`InPlace`]), and RFC 9293 3.9.1's SEND, RECEIVE,
//! CLOSE, ABORT, STATUS, and settings made on it at once ([`Calls`]).
//!
//! A slot is a local connection name ([`Name`], RFC 9293 3.9.1.1): the row
//! and the OPEN count it was named at. A name from an earlier OPEN of the
//! row, or a row that has returned to CLOSED (after peer RST, ABORT, R2
//! timeout, or 2 MSL), names no stream (MUST-41), so it shows nothing and
//! its calls are answered "error: connection does not exist".

use fictionet_core::Time;
use fictionet_core::layer::Rows;
use fictionet_interface_streams::over::Ending;
use fictionet_interface_streams::tcp::TcpSetting;
use fictionet_interface_streams::{Call, Called, Calls, InPlace};

use crate::assemble::Run;
use crate::conn::{Conn, State};
use crate::memory::Memory;
use crate::user::CallError;
use crate::{Name, SendParams, Tcp};

/// STATUS's answer as this provider gives it (RFC 9293 3.9.1.5).
///
/// The connection state, the octets awaiting acceptance (RECEIVE's byte count,
/// "number of buffers pending receipt"), the octets in the send buffer,
/// and whether the peer's FIN came after the last of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Status {
    /// The connection state (RFC 9293 3.3.2).
    pub state: State,
    /// Octets ready to read.
    pub ready: u64,
    /// Octets in the send buffer, sent or not.
    pub queued: u64,
    /// The peer's FIN came: no octet follows the ready ones (RFC 9293
    /// 3.10.7.4, eighth check: "signal the user "connection closing"").
    pub ended: bool,
}

impl Ending for Status {
    #[inline]
    fn ended(&self) -> bool {
        self.ended
    }

    #[inline]
    fn queued(&self) -> u64 {
        self.queued
    }
}

impl<M: Memory> Tcp<M> {
    /// The row `slot` names, if it still holds that live (non-CLOSED)
    /// connection.
    fn named(&self, slot: &Name) -> Option<&Conn<M::Buffer, M::Runs>> {
        match self.rows.row(slot.row) {
            Some(row) => {
                let st = row.incarnation.state;
                if matches!(st, State::Closed) | (row.generation != slot.generation) {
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
    fn named_mut(&mut self, slot: &Name) -> Option<&mut Conn<M::Buffer, M::Runs>> {
        match self.rows.row_mut(slot.row) {
            Some(row) => {
                let st = row.incarnation.state;
                if matches!(st, State::Closed) | (row.generation != slot.generation) {
                    None
                } else {
                    Some(row)
                }
            }
            None => None,
        }
    }
}

/// The octets ready on `row`, where they lie.
fn ready_of<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>>(
    row: &Conn<B, E>,
) -> (&[u8], &[u8]) {
    row.readable()
}

/// STATUS of `row`.
const fn status_of<B, E>(row: &Conn<B, E>) -> Status {
    Status {
        state: row.incarnation.state,
        ready: row.recv_buffer.len as u64,
        queued: row.send_buffer.len as u64,
        ended: row.incarnation.recv.fin,
    }
}

impl<M: Memory> InPlace<Name> for Tcp<M> {
    type Info = Status;

    fn readable(&self, slot: &Name) -> (&[u8], &[u8]) {
        match self.named(slot) {
            Some(row) => ready_of(row),
            None => (&[], &[]),
        }
    }

    fn readable_front_mut(&mut self, _slot: &Name) -> Option<&mut [u8]> {
        // The ready octets are TCP's until RECEIVE: a reader reads them,
        // it does not change them.
        None
    }

    #[allow(
        clippy::redundant_pattern_matching,
        reason = "pattern match avoids Option::is_some in Aeneas translation"
    )]
    fn writable_front_mut(&mut self, slot: &Name) -> Option<&mut [u8]> {
        match self.named_mut(slot) {
            Some(row) => {
                if matches!(row.send_refusal(), Some(_)) {
                    return None;
                }
                if row.send_buffer.len == 0 {
                    row.send_buffer.start = 0;
                }
                let free = row.send_buffer.free_mut();
                if free.is_empty() { None } else { Some(free) }
            }
            None => None,
        }
    }

    fn room(&self, slot: &Name) -> usize {
        match self.named(slot) {
            Some(row) => row.send_buffer.room(),
            None => 0,
        }
    }

    fn ready(&self, slot: &Name) -> u64 {
        match self.named(slot) {
            Some(row) => row.recv_buffer.len as u64,
            None => 0,
        }
    }

    fn status(&self, slot: &Name) -> Option<Status> {
        match self.named(slot) {
            Some(row) => Some(status_of(row)),
            None => None,
        }
    }
}

impl<M: Memory> Calls<Name, (), TcpSetting, Status, CallError> for Tcp<M> {
    fn takes(&self, _slot: &Name, _call: &Call<()>) -> bool {
        // Every call is carried out or refused when it is made.
        true
    }

    fn call(&mut self, now: Time, slot: &Name, call: Call<()>) -> Called<Call<()>, CallError> {
        let now = self.step_clock(now.0);
        let Some(row) = self.named_mut(slot) else {
            return Called::Gone(CallError::ConnectionDoesNotExist);
        };
        if matches!(row.incarnation.state, State::Closed) {
            return Called::Refused(CallError::ConnectionDoesNotExist);
        }
        if now > row.now {
            row.now = now;
        }
        let done = match call {
            Call::Send { count, params: () } => {
                row.send_written_urgent(count as usize, SendParams::NONE.urgent)
            }
            Call::Receive { count } => {
                if count > row.recv_buffer.len as u64 {
                    Err(CallError::InsufficientResources)
                } else {
                    row.receive_read(count as usize)
                }
            }
            Call::Close => row.close(),
            Call::Abort => row.abort(),
        };
        let reported = row.reports.pending;
        if reported {
            self.reports_owed = true;
        }
        match done {
            Ok(()) => Called::Taken,
            Err(e) => Called::Refused(e),
        }
    }

    fn set(
        &mut self,
        now: Time,
        slot: &Name,
        settings: TcpSetting,
    ) -> Called<TcpSetting, CallError> {
        let now = self.step_clock(now.0);
        let Some(row) = self.named_mut(slot) else {
            return Called::Gone(CallError::ConnectionDoesNotExist);
        };
        if matches!(row.incarnation.state, State::Closed) {
            return Called::Refused(CallError::ConnectionDoesNotExist);
        }
        if now > row.now {
            row.now = now;
        }
        row.apply_setting(settings);
        Called::Taken
    }

    fn status(&mut self, _now: Time, slot: &Name) -> Result<Status, CallError> {
        match self.named(slot) {
            Some(row) => Ok(status_of(row)),
            None => Err(CallError::ConnectionDoesNotExist),
        }
    }
}
