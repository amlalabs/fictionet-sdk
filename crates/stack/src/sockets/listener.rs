//! A listener: a row in LISTEN on a port, and the connections made on it
//! handed over one at a time, each row replaced by a fresh one.

use super::tcp::{ListenError, RecvError, State, TcpOptions};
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

/// Why a listener could not be asked for a client.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AcceptError {
    /// The handle's socket was closed. A clone of a handle can outlive its socket.
    InvalidHandle,
    /// The socket of the listener is used for a connection.
    InvalidState,
    /// The port of the listener is 0.
    Unaddressable,
    /// A hop limit of zero.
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

impl<TM: TcpMemory, UM: UdpMemory> SocketSet<TM, UM> {
    /// The connection made on `listener`, if one is: its row is handed over
    /// and the listener goes on on a fresh row, or on none while no row is
    /// free or TCP has no name left. A row still in LISTEN or SYN-RECEIVED
    /// gives `None`, and so does any row whose own SYN is not acknowledged:
    /// one closed in SYN-RECEIVED is in FIN-WAIT-1 before its handshake is
    /// over (RFC 9293 section 3.10.4). A CLOSED row with nothing to hand over (no octet, and
    /// no end that only a finished handshake has; a timeout may have ended
    /// one) listens again. A listener with no row asks for a fresh one.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for port zero and `InvalidOption` for a hop limit of
    /// zero, whatever the row holds; `InvalidHandle` for a stale row; the
    /// refusal of `listen` on a row that listens again. The listener keeps
    /// its row then, and no row is taken.
    pub fn accept(&mut self, listener: &mut Listening) -> Result<Option<TcpHandle>, AcceptError> {
        if listener.local.port == 0 {
            return Err(AcceptError::Unaddressable);
        }
        if matches!(listener.options.hop_limit, Some(0)) {
            return Err(AcceptError::InvalidOption);
        }
        let Some(h) = listener.row else {
            listener.row = self.listen_fresh(listener.local, &listener.options);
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
            state if !matches!(state, State::Closed) && !self.tcp.syn_acknowledged(h) => Ok(None),
            _ => {
                listener.row = self.listen_fresh(listener.local, &listener.options);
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

    /// A fresh row listening on `local` with `options`; `None`, with no row
    /// taken, when TCP has given its last name or no row is free. `accept`
    /// has looked at the port and the hop limit, so nothing refuses the
    /// settings or the OPEN of a fresh row.
    fn listen_fresh(&mut self, local: ListenEndpoint, options: &TcpOptions) -> Option<TcpHandle> {
        if !self.tcp.host.names_left() {
            return None;
        }
        let Ok(h) = self.add_tcp() else {
            return None;
        };
        let _ = self.tcp.set_options(h, options);
        let _ = self.tcp.listen(h, local);
        Some(h)
    }
}
