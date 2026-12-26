//! The other calls the direct benchmark makes on a connection: its room, CLOSE and ABORT.

use super::flow::Flow;
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
use fictionet_layer_tcp::Memory;

impl<M: Memory> Flow<'_, M> {
    /// The free room in the send buffer (STATUS).
    pub fn room(&self) -> usize {
        self.tcp.status(self.name).map_or(0, |status| status.room)
    }

    /// CLOSE.
    pub fn close(&mut self) -> TcpHostAnswer {
        self.tcp
            .host_call(self.now, TcpHostCall::Close { name: self.name })
    }

    /// ABORT.
    pub fn abort(&mut self) -> TcpHostAnswer {
        self.tcp
            .host_call(self.now, TcpHostCall::Abort { name: self.name })
    }
}
