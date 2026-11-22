//! The user's calls on one row (RFC 9293 section 3.10.1 to 3.10.6): OPEN,
//! SEND, RECEIVE, CLOSE and ABORT, with the data read and written in place
//! in the row's buffers.

use fictionet_proto_tcp::segment::{Decoded, Network};

use crate::arrive::Seg;
use crate::conn::{
    Conn, DEFAULT_MSS_V4, DEFAULT_MSS_V6, Ends, Fin, MSS_V4, MSS_V6, Opened, Stamps, State, Timers,
};
use crate::output::shift_for;
use crate::seq::{CYCLE, min64};

/// Why a call was refused (section 3.10).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallError {
    /// "connection does not exist" or "connection illegal for this
    /// process": the row is not in a state the call is for.
    State,
    /// "connection closing": a SEND after CLOSE.
    Closing,
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> Conn<B> {
    /// The MSS this end offers, and the send MSS before the peer's option,
    /// on `network`.
    const fn mss_for(network: &Network) -> (u64, u64) {
        match network {
            Network::V4 { .. } => (MSS_V4, DEFAULT_MSS_V4),
            Network::V6 { .. } => (MSS_V6, DEFAULT_MSS_V6),
        }
    }

    /// The sending side, its ISS chosen when the first SYN is built
    /// (`seat_iss`).
    fn start_sending(&mut self) {
        self.seat_iss(0);
        self.send.window = 0;
        self.send.max_window = 0;
        self.send.fin = Fin::None;
        self.send.buffer.clear();
        self.recv.buffer.clear();
        self.recv.early.clear();
        self.recv.unacknowledged = 0;
        self.recv.fin = false;
        self.timers = Timers::NONE;
        self.ack_owed = false;
        self.agreed.stamps = Stamps::Off;
        self.agreed.send_shift = 0;
        self.agreed.receive_shift = shift_for(self.recv.buffer.capacity());
    }

    /// Whether the row's first SYN is still to go: SYN-SENT or
    /// SYN-RECEIVED with nothing sent (SND.NXT never past ISS).
    #[must_use]
    pub const fn syn_unsent(&self) -> bool {
        if !matches!(self.state, State::SynSent | State::SynReceived) {
            return false;
        }
        self.send.max == self.send.iss
    }

    /// Seats the ISS `iss` (wire value), lifted, while the first SYN has
    /// not gone (`syn_unsent`): the ISN is the clock's at the time that SYN
    /// is sent (RFC 9293 section 3.4.1).
    pub fn seat_iss(&mut self, iss: u32) {
        let start = CYCLE + u64::from(iss);
        self.send.iss = start;
        self.send.una = start;
        self.send.next = start;
        self.send.max = start;
        self.send.wl2 = start;
    }

    /// An active OPEN to `ends` at `now` (section 3.10.1): SYN-SENT; the
    /// SYN goes at the next pull, with the ISN chosen then.
    ///
    /// # Errors
    ///
    /// `State` when the row is not CLOSED.
    pub fn open_active(&mut self, ends: Ends, now: u64) -> Result<(), CallError> {
        self.owes = true;
        if !matches!(self.state, State::Closed) {
            return Err(CallError::State);
        }
        self.ends = ends;
        self.opened = Opened::Active;
        self.now = now;
        self.start_sending();
        let mss = Self::mss_for(&ends.network);
        self.agreed.receive_mss = mss.0;
        self.agreed.send_mss = mss.1;
        self.recv.edge = CYCLE;
        self.recv.next = CYCLE;
        self.state = State::SynSent;
        self.changed = true;
        Ok(())
    }

    /// A passive OPEN on the local port `port` (section 3.10.1): LISTEN.
    ///
    /// # Errors
    ///
    /// `State` when the row is not CLOSED.
    pub const fn open_passive(&mut self, port: u16) -> Result<(), CallError> {
        if !matches!(self.state, State::Closed) {
            return Err(CallError::State);
        }
        self.ends.local_port = port;
        self.ends.remote_port = 0;
        self.opened = Opened::Passive;
        self.listen_again();
        Ok(())
    }

    /// A SYN in LISTEN (section 3.10.7.2, fourth check), from the peer at
    /// `ends`: SYN-RECEIVED; the SYN,ACK goes at the next pull, with the
    /// ISN chosen then.
    pub fn accept_syn(&mut self, decoded: &Decoded, seg: &Seg, ends: Ends, now: u64) {
        self.owes = true;
        self.ends = ends;
        self.now = now;
        self.start_sending();
        let shift = self.agreed.receive_shift;
        self.recv.irs = CYCLE + u64::from(seg.seq);
        self.recv.next = self.recv.irs + 1;
        self.recv.urgent = self.recv.next;
        self.recv.edge = self.recv.next;
        self.last_ack_sent = self.recv.next;
        self.agree(decoded, shift);
        // RFC 7323 section 2.2: a SYN,ACK carries Window Scale only with a
        // shift of this end's (`options`); without it scaling is in effect
        // neither way.
        if shift == 0 {
            self.agreed.send_shift = 0;
        }
        self.send.window = u64::from(seg.window);
        self.send.max_window = self.send.window;
        self.send.wl1 = self.recv.irs;
        self.state = State::SynReceived;
        self.offer_window();
        self.changed = true;
    }

    /// SEND (section 3.10.2): as much of `data` as the send buffer has
    /// room for. Answers the octets taken.
    ///
    /// # Errors
    ///
    /// `Closing` after CLOSE; `State` in CLOSED, LISTEN and the states
    /// after this end's FIN.
    pub fn send(&mut self, data: &[u8]) -> Result<usize, CallError> {
        self.owes = true;
        if !matches!(self.send.fin, Fin::None) {
            return Err(CallError::Closing);
        }
        match self.state {
            State::SynSent | State::SynReceived | State::Established | State::CloseWait => {
                Ok(self.send.buffer.write(data))
            }
            _ => Err(CallError::State),
        }
    }

    /// The octets ready to read, in the one or two runs they lie in.
    #[must_use]
    pub fn readable(&self) -> (&[u8], &[u8]) {
        self.recv.buffer.front(self.recv.buffer.len)
    }

    /// RECEIVE (section 3.10.3): the reader took `count` of the ready
    /// octets where they lie. A window update is owed when the room beyond
    /// the window offered reaches the smaller of half the buffer and one
    /// segment (section 3.8.6.2.2). The row owes a segment only then: the
    /// room read changes nothing else a pull sends.
    pub fn consume(&mut self, count: usize) {
        self.recv.buffer.consume(count);
        let room = self.room();
        let offered = self.receive_window();
        let half = (self.recv.buffer.capacity() / 2) as u64;
        let step = min64(half, self.agreed.receive_mss);
        let synchronized = matches!(
            self.state,
            State::Established | State::FinWait1 | State::FinWait2
        );
        if synchronized & (room >= offered + step) {
            self.ack_owed = true;
            self.owes = true;
        }
    }

    /// CLOSE (section 3.10.4). Answers `Ok` when the call was taken.
    ///
    /// # Errors
    ///
    /// `State` in CLOSED, and `Closing` after an earlier CLOSE.
    pub const fn close(&mut self) -> Result<(), CallError> {
        self.owes = true;
        match self.state {
            State::Closed => Err(CallError::State),
            State::Listen | State::SynSent => {
                self.close_row();
                Ok(())
            }
            State::SynReceived | State::Established | State::CloseWait => {
                if !matches!(self.send.fin, Fin::None) {
                    return Err(CallError::Closing);
                }
                self.send.fin = Fin::Queued;
                self.changed = true;
                Ok(())
            }
            _ => Err(CallError::Closing),
        }
    }

    /// ABORT (section 3.10.5): the row CLOSED. Answers the sequence number
    /// of the reset to send, `<SEQ=SND.NXT><CTL=RST>`, in the states that
    /// send one.
    pub const fn abort(&mut self) -> Option<u32> {
        self.owes = true;
        let sends = matches!(
            self.state,
            State::SynReceived
                | State::Established
                | State::FinWait1
                | State::FinWait2
                | State::CloseWait
        );
        let seq = crate::seq::wire(self.send.next);
        self.close_row();
        self.send.buffer.clear();
        self.recv.buffer.clear();
        if sends { Some(seq) } else { None }
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> Conn<B> {
    /// Counts `count` octets the user wrote in place into the send
    /// buffer's free room (`Ring::free_mut`) as held (SEND in place).
    pub fn commit(&mut self, count: usize) {
        self.owes = true;
        self.send.buffer.commit(count);
    }

    /// The octets in the send buffer: sent and not acknowledged, and not
    /// yet sent.
    #[must_use]
    pub const fn send_queue(&self) -> usize {
        self.send.buffer.len
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> Conn<B> {
    /// Turns Nagle's algorithm off: small segments go at once.
    pub const fn set_nagle_off(&mut self) {
        self.nagle = crate::conn::Nagle::Off;
    }
}
