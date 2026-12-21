//! A listener: a row in LISTEN on a port, and the connections made on it
//! handed over one at a time, each row replaced by a fresh one.

use super::tcp::{ListenError, OptionsError, RecvError, State, TcpOptions};
use super::{ListenEndpoint, SocketSet, TcpHandle, TcpMemory, UdpMemory};

/// A listener: the row listening now, where, and the settings each row it
/// listens on takes.
#[derive(Clone, Copy, Debug)]
pub struct Listening {
    /// The row listening now, `None` until a row is free again.
    pub row: Option<TcpHandle>,
    /// Where it listens.
    pub local: ListenEndpoint,
    /// The settings each row it listens on takes.
    pub options: TcpOptions,
}

/// Why `accept` refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AcceptError {
    /// The handle names no live socket of this set.
    InvalidHandle,
    /// The row has a connection.
    InvalidState,
    /// The port is zero.
    Unaddressable,
    /// A hop limit of zero (RFC 1122 section 3.2.1.7).
    InvalidOption,
}

/// `listen`'s refusal as `accept` gives it.
const fn listen_refusal(e: ListenError) -> AcceptError {
    match e {
        ListenError::InvalidHandle => AcceptError::InvalidHandle,
        ListenError::InvalidState => AcceptError::InvalidState,
        ListenError::Unaddressable => AcceptError::Unaddressable,
    }
}

/// `set_options`'s refusal as `accept` gives it.
const fn options_refusal(e: OptionsError) -> AcceptError {
    match e {
        OptionsError::InvalidHandle => AcceptError::InvalidHandle,
        OptionsError::InvalidOption => AcceptError::InvalidOption,
    }
}

impl<TM: TcpMemory, UM: UdpMemory> SocketSet<TM, UM> {
    /// The connection made on `listener`, if one is: its row is handed over
    /// and the listener goes on on a fresh row, or on none while no row is
    /// free. A row still in LISTEN or SYN-RECEIVED gives `None`. A CLOSED
    /// row with nothing to hand over (no octet, and no end that only a
    /// finished handshake has; a timeout may have ended one) listens again.
    /// A listener with no row takes a fresh one when one is free.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale row; the refusal of `listen` or of the
    /// listener's settings, the fresh row then free again.
    pub fn accept(&mut self, listener: &mut Listening) -> Result<Option<TcpHandle>, AcceptError> {
        let Some(h) = listener.row else {
            listener.row = self.listen_fresh(listener.local, &listener.options)?;
            return Ok(None);
        };
        let Ok(status) = self.tcp.status(h) else {
            return Err(AcceptError::InvalidHandle);
        };
        match status.state {
            State::Listen | State::SynReceived => Ok(None),
            State::Closed if self.nothing_to_hand_over(h) => {
                match self.tcp.listen(h, listener.local) {
                    Ok(()) => Ok(None),
                    Err(e) => Err(listen_refusal(e)),
                }
            }
            _ => {
                // The stream is handed over whatever the new row does.
                listener.row = match self.listen_fresh(listener.local, &listener.options) {
                    Ok(fresh) => fresh,
                    Err(_) => None,
                };
                Ok(Some(h))
            }
        }
    }

    /// Whether the CLOSED row `h` has no octet to read and no end of a
    /// connection to give.
    fn nothing_to_hand_over(&self, h: TcpHandle) -> bool {
        matches!(
            self.tcp.peek(h, 1),
            Err(RecvError::InvalidState | RecvError::Refused | RecvError::TimedOut)
        )
    }

    /// A fresh row listening on `local` with `options`, `None` when no row
    /// is free.
    ///
    /// # Errors
    ///
    /// The refusal of the settings or of `listen`, the row free again.
    fn listen_fresh(
        &mut self,
        local: ListenEndpoint,
        options: &TcpOptions,
    ) -> Result<Option<TcpHandle>, AcceptError> {
        let Ok(h) = self.add_tcp() else {
            return Ok(None);
        };
        let opened = match self.tcp.set_options(h, options) {
            Ok(()) => match self.tcp.listen(h, local) {
                Ok(()) => return Ok(Some(h)),
                Err(e) => listen_refusal(e),
            },
            Err(e) => options_refusal(e),
        };
        let _ = self.remove_tcp(h);
        Err(opened)
    }
}
