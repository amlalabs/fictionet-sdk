//! A listener: rows in LISTEN on a port, as many as its backlog, and the
//! connections made on them handed over one at a time, each row replaced by a
//! fresh one.

use super::layout::tcp_fits;
use super::tcp::{OptionsError, RecvError, State, TcpOptions, TcpStatus};
use super::{
    InvalidHandle, ListenEndpoint, SocketSet, TcpBuffers, TcpHandle, TcpMemory, TcpSockets,
    UdpMemory,
};

/// A listener: the rows it holds, how many it wants, where they listen, and the
/// buffers and settings of each.
///
/// The rows are a list, each naming the next in its entry. A new one goes to the
/// end, so a client that waits is handed over before those of rows taken later.
#[derive(Clone, Copy, Debug)]
pub struct Listening {
    first: Option<TcpHandle>,
    last: Option<TcpHandle>,
    /// How many rows it holds: `backlog`, or fewer until there is memory again.
    held: usize,
    backlog: usize,
    local: ListenEndpoint,
    buffers: TcpBuffers,
    options: TcpOptions,
}

/// Why a listener was not opened.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OpenError {
    /// No row is free for one of the backlog, or memory for it is refused.
    Full,
    /// The port is zero.
    Unaddressable,
    /// A backlog of zero, buffers no socket can have, or a hop limit of zero.
    InvalidOption,
}

/// Why a listener could not be asked for a client.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AcceptError {
    /// The handle's socket was closed. A clone of a handle can outlive its socket.
    InvalidHandle,
    /// A place of the listener whose client is gone cannot take another.
    InvalidState,
}

impl<TM: TcpMemory, UM: UdpMemory> SocketSet<TM, UM> {
    /// A listener on `local` with `backlog` rows, each with `buffers` and
    /// `options`.
    ///
    /// # Errors
    ///
    /// When one row of the backlog is refused, or an argument is: every socket is
    /// then as it was.
    pub fn listen(
        &mut self,
        local: ListenEndpoint,
        backlog: usize,
        buffers: &TcpBuffers,
        options: &TcpOptions,
    ) -> Result<Listening, OpenError> {
        if (backlog == 0) | !tcp_fits(buffers) | matches!(options.hop_limit, Some(0)) {
            return Err(OpenError::InvalidOption);
        }
        if local.port == 0 {
            return Err(OpenError::Unaddressable);
        }
        let mut listener = Listening {
            first: None,
            last: None,
            held: 0,
            backlog,
            local,
            buffers: *buffers,
            options: *options,
        };
        self.fill(&mut listener);
        if listener.held < backlog {
            let _ = self.abort_listener(&listener);
            return Err(OpenError::Full);
        }
        Ok(listener)
    }

    /// The connection made on `listener`, if one is: its row is handed over, and
    /// the listener takes fresh rows until it holds its backlog again, or as many
    /// as it is granted. A row still in LISTEN or SYN-RECEIVED gives no
    /// connection, and so does any row whose own SYN is not acknowledged: one
    /// closed in SYN-RECEIVED is in FIN-WAIT-1 before its handshake is over (RFC
    /// 9293 section 3.10.4). A CLOSED row with nothing to hand over (no octet,
    /// and no end that only a finished handshake has; a timeout may have ended
    /// one) listens again.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` for a stale row; `InvalidState` when there is no
    /// connection and a CLOSED row cannot listen again. The listener keeps its
    /// rows then, and no row is taken.
    pub fn accept(&mut self, listener: &mut Listening) -> Result<Option<TcpHandle>, AcceptError> {
        let made = match self.made(listener)? {
            Some((before, h)) => {
                self.unlink(listener, before, h);
                Some(h)
            }
            None => None,
        };
        self.fill(listener);
        Ok(made)
    }

    /// Closes `listener`: a connection it was taking (in SYN-RECEIVED) closes as
    /// a stream does, every other row is removed.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when one of its rows is gone, as they all are once it was
    /// closed. The rows before that one are closed then, and those after it stay.
    pub fn close_listener(&mut self, listener: &Listening) -> Result<(), InvalidHandle> {
        self.give_up(listener, true)
    }

    /// Closes `listener`, with a reset to each connection made on it.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when one of its rows is gone, as they all are once it was
    /// closed. The rows before that one are closed then, and those after it stay.
    pub fn abort_listener(&mut self, listener: &Listening) -> Result<(), InvalidHandle> {
        self.give_up(listener, false)
    }

    /// Gives up every row of `listener`; `gently`, those in SYN-RECEIVED are
    /// released.
    fn give_up(&mut self, listener: &Listening, gently: bool) -> Result<(), InvalidHandle> {
        let (mut here, mut left) = (listener.first, listener.held);
        while left > 0 {
            let Some(h) = here else {
                return Ok(());
            };
            let at = self.tcp.row_of(h)?;
            here = self.tcp.next_of(h);
            if gently && matches!(self.tcp.state_at(at), State::SynReceived) {
                self.tcp.release(at);
            } else {
                self.tcp.remove(at);
            }
            left -= 1;
        }
        Ok(())
    }

    /// The first row of `listener` with a connection to hand over, and the row
    /// before it.
    fn made(
        &mut self,
        listener: &Listening,
    ) -> Result<Option<(Option<TcpHandle>, TcpHandle)>, AcceptError> {
        let (mut before, mut here) = (None, listener.first);
        let (mut left, mut refused) = (listener.held, false);
        while left > 0 {
            let Some(h) = here else {
                break;
            };
            let Ok(at) = self.tcp.row_of(h) else {
                return Err(AcceptError::InvalidHandle);
            };
            match self.tcp.state_at(at) {
                State::Listen | State::SynReceived => {}
                State::Closed if self.nothing_to_hand_over(h) => {
                    refused |= !matches!(self.tcp.listen(h, listener.local), Ok(()));
                }
                state if !matches!(state, State::Closed) && !self.tcp.syn_acknowledged(h) => {}
                _ => return Ok(Some((before, h))),
            }
            before = here;
            here = self.tcp.next_of(h);
            left -= 1;
        }
        if refused {
            Err(AcceptError::InvalidState)
        } else {
            Ok(None)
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

    /// Takes `h` out of the rows of `listener`, where it is after `before`.
    fn unlink(&mut self, listener: &mut Listening, before: Option<TcpHandle>, h: TcpHandle) {
        let after = self.tcp.next_of(h);
        self.tcp.set_next(h, None);
        match before {
            Some(b) => self.tcp.set_next(b, after),
            None => listener.first = after,
        }
        if after.is_none() {
            listener.last = before;
        }
        listener.held -= 1;
    }

    /// Takes fresh rows for `listener` until it holds its backlog or one is
    /// refused.
    fn fill(&mut self, listener: &mut Listening) {
        while listener.held < listener.backlog {
            let Some(h) = self.listen_fresh(listener) else {
                return;
            };
            match listener.last {
                Some(last) => self.tcp.set_next(last, Some(h)),
                None => listener.first = Some(h),
            }
            listener.last = Some(h);
            listener.held += 1;
        }
    }

    /// A fresh row listening as `listener` does; `None`, with no row taken, when
    /// TCP has given its last name or there is no row. `listen` has looked at the
    /// port and the hop limit, so nothing refuses the settings or the OPEN of a
    /// fresh row.
    fn listen_fresh(&mut self, listener: &Listening) -> Option<TcpHandle> {
        if !self.tcp.host.names_left() {
            return None;
        }
        let Ok(h) = self.add_tcp(&listener.buffers) else {
            return None;
        };
        let _ = self.tcp.set_options(h, &listener.options);
        let _ = self.tcp.listen(h, listener.local);
        Some(h)
    }
}

impl<TM: TcpMemory> TcpSockets<TM> {
    /// The first row of `listener` that can take a client or is taking one, or
    /// else its first row; `None` when it holds none.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when the listener was closed.
    pub fn listener_status(
        &self,
        listener: &Listening,
    ) -> Result<Option<TcpStatus>, InvalidHandle> {
        let Some(first) = listener.first else {
            return Ok(None);
        };
        let (mut here, mut left) = (listener.first, listener.held);
        while left > 0 {
            let Some(h) = here else {
                break;
            };
            let at = self.row_of(h)?;
            if matches!(self.state_at(at), State::Listen | State::SynReceived) {
                return Ok(Some(self.status(h)?));
            }
            here = self.next_of(h);
            left -= 1;
        }
        Ok(Some(self.status(first)?))
    }

    /// The settings of `listener`.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when the listener was closed.
    pub fn listener_options(&self, listener: &Listening) -> Result<TcpOptions, InvalidHandle> {
        if let Some(h) = listener.first {
            self.row_of(h)?;
        }
        Ok(listener.options)
    }

    /// [`TcpCalls::set_listener_options`](super::TcpCalls::set_listener_options).
    pub(super) fn set_listener_options(
        &mut self,
        listener: &mut Listening,
        options: &TcpOptions,
    ) -> Result<(), OptionsError> {
        let (mut here, mut left) = (listener.first, listener.held);
        while left > 0 {
            let Some(h) = here else {
                break;
            };
            // Only the first can refuse: the rows of a listener are closed
            // together.
            self.set_options(h, options)?;
            here = self.next_of(h);
            left -= 1;
        }
        if matches!(options.hop_limit, Some(0)) {
            return Err(OptionsError::InvalidOption);
        }
        listener.options = *options;
        Ok(())
    }
}
