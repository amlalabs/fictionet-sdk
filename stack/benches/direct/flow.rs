//! One TCP connection of a host, used only through the host's calls and
//! views (`Tcp::host_call`, `Tcp::status`, `Tcp::send_room`,
//! `Tcp::readable`): what the direct benchmark opens, sends, reads and
//! closes with.

use fictionet_core::Address;
use fictionet_core::layer::{Pulled, Takes};
use fictionet_interface_streams::tcp::{
    TcpBound, TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpState,
};
use fictionet_layer_tcp::{Memory, Tcp};

/// A name of row `row` that names no connection: a host names its first
/// OPEN generation 1.
pub const fn unnamed(row: usize) -> TcpName {
    TcpName { row, generation: 0 }
}

/// Pulls every report the host holds (`Takes::pull`); true if there was
/// one.
fn pull_reports<M: Memory>(tcp: &mut Tcp<M>) -> bool {
    let mut any = false;
    while let Pulled::Up(_) = Takes::pull(tcp, 0) {
        any = true;
    }
    any
}

/// The connection the OPEN `call` named. A row with a report not yet
/// pulled takes no OPEN: when the host refuses for want of resources and
/// a report was pending, the reports are pulled and the OPEN made again,
/// as `fictionet-net`'s sockets do.
fn open<M: Memory>(tcp: &mut Tcp<M>, now: u64, call: TcpHostCall) -> TcpName {
    let answer = match tcp.host_call(now, call) {
        TcpHostAnswer::Refused(TcpError::InsufficientResources) if pull_reports(tcp) => {
            tcp.host_call(now, call)
        }
        answer => answer,
    };
    match answer {
        TcpHostAnswer::Named(name) => name,
        other => panic!("OPEN refused: {other:?}"),
    }
}

/// A passive OPEN on row `row`, port `port`, every local address.
pub fn open_passive<M: Memory>(tcp: &mut Tcp<M>, now: u64, row: usize, port: u16) -> TcpName {
    open(
        tcp,
        now,
        TcpHostCall::OpenPassive {
            row,
            local_port: port,
            bound: TcpBound::Any,
        },
    )
}

/// An active OPEN on row `row` from `local` to `remote`.
pub fn open_active<M: Memory>(
    tcp: &mut Tcp<M>,
    now: u64,
    row: usize,
    local: (Address, u16),
    remote: (Address, u16),
) -> TcpName {
    open(
        tcp,
        now,
        TcpHostCall::OpenActive {
            row,
            local_address: local.0,
            local_port: local.1,
            remote_address: remote.0,
            remote_port: remote.1,
        },
    )
}

/// The state STATUS gives for `name`; none in CLOSED.
pub fn state<M: Memory>(tcp: &Tcp<M>, name: TcpName) -> Option<TcpState> {
    tcp.status(name).map(|status| status.state)
}

/// The connection `name` names on a host, at the moment `now`.
pub struct Flow<'t, M: Memory> {
    tcp: &'t mut Tcp<M>,
    name: TcpName,
    now: u64,
}

impl<'t, M: Memory> Flow<'t, M> {
    pub const fn new(tcp: &'t mut Tcp<M>, name: TcpName, now: u64) -> Self {
        Self { tcp, name, now }
    }

    /// The free room in the send buffer (STATUS).
    pub fn room(&self) -> usize {
        self.tcp.status(self.name).map_or(0, |status| status.room)
    }

    /// SEND of as much of `data` as the send buffer has room for, written
    /// in place into the room: how many octets were taken.
    pub fn send(&mut self, data: &[u8]) -> Result<usize, TcpError> {
        if self.tcp.status(self.name).is_none() {
            return Err(TcpError::ConnectionDoesNotExist);
        }
        let Some((first, second)) = self.tcp.send_room(self.name) else {
            return Ok(0);
        };
        let a = data.len().min(first.len());
        first[..a].copy_from_slice(&data[..a]);
        let b = (data.len() - a).min(second.len());
        second[..b].copy_from_slice(&data[a..a + b]);
        if a + b == 0 {
            return Ok(0);
        }
        let call = TcpHostCall::SendWritten {
            name: self.name,
            count: a + b,
            urgent: false,
        };
        match self.tcp.host_call(self.now, call) {
            TcpHostAnswer::Taken => Ok(a + b),
            TcpHostAnswer::Refused(e) => Err(e),
            other => panic!("SEND answered {other:?}"),
        }
    }

    /// RECEIVE of as many ready octets as fit in `dst`, read where they
    /// lie: how many.
    pub fn read(&mut self, dst: &mut [u8]) -> usize {
        let (first, second) = self.tcp.readable(self.name);
        let a = dst.len().min(first.len());
        dst[..a].copy_from_slice(&first[..a]);
        let b = (dst.len() - a).min(second.len());
        dst[a..a + b].copy_from_slice(&second[..b]);
        let n = a + b;
        if n > 0 {
            let call = TcpHostCall::ReceiveRead {
                name: self.name,
                count: n,
            };
            assert_eq!(
                self.tcp.host_call(self.now, call),
                TcpHostAnswer::Received(n)
            );
        }
        n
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
