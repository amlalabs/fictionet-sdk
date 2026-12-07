//! Byte-stream adapter wiring for [`crate::socket::tcp::Member`].
//!
//! Implements [`TcpSocketFacade`] using only [`tcp::Member`]'s
//! public methods (`SocketSet::get_mut::<tcp::Socket>` hands one out), so [`SocketStream`] drives any byte-stream protocol engine
//! (such as HTTP/1) directly over a TCP socket in a [`crate::iface::SocketSet`].

use crate::socket::tcp::{self, RecvError, SendError, State};

pub use fictionet_interface_byte_stream::socket::{
    MakeBuffer, RecvOutcome, SendOutcome, SocketStream, TcpSocketFacade,
};

impl TcpSocketFacade for tcp::Member<'_> {
    #[inline]
    fn recv_ready(&self) -> usize {
        if self.can_recv() {
            self.recv_queue()
        } else {
            0
        }
    }

    fn recv_data(&mut self, buf: &mut [u8]) -> RecvOutcome {
        match self.recv_slice(buf) {
            Ok(0) => RecvOutcome::Empty,
            Ok(n) => RecvOutcome::Data(n),
            Err(RecvError::Finished) => RecvOutcome::Finished,
            Err(RecvError::InvalidState) => match self.state() {
                State::Closed => RecvOutcome::Reset,
                State::CloseWait | State::Closing | State::LastAck | State::TimeWait => {
                    RecvOutcome::Finished
                }
                State::Listen
                | State::SynSent
                | State::SynReceived
                | State::Established
                | State::FinWait1
                | State::FinWait2 => RecvOutcome::Empty,
            },
        }
    }

    fn send_data(&mut self, data: &[u8]) -> SendOutcome {
        match self.send_slice(data) {
            Ok(0) => SendOutcome::Full,
            Ok(n) => SendOutcome::Sent(n),
            Err(SendError::InvalidState) => match self.state() {
                State::Listen | State::SynSent | State::SynReceived => SendOutcome::Full,
                State::Established
                | State::FinWait1
                | State::FinWait2
                | State::CloseWait
                | State::Closing
                | State::LastAck
                | State::TimeWait
                | State::Closed => SendOutcome::Closed,
            },
        }
    }

    #[inline]
    fn close(&mut self) {
        Self::close(self);
    }

    #[inline]
    fn abort(&mut self) {
        Self::abort(self);
    }

    #[inline]
    fn is_closed(&self) -> bool {
        matches!(self.state(), State::Closed)
    }
}
