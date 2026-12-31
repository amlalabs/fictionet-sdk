//! The calls a TCP socket's user makes: OPEN, CLOSE and ABORT, and SEND and
//! RECEIVE, in place (`send_room` and `send_written`, `readable` and
//! `consume`) or by copy.

use fictionet_interface_datagrams::IcmpMessage;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpState,
};
use fictionet_layer_ip::{LINK_LOCAL_BROADCAST, Memory as IpMemory};

use super::tcp::{
    CloseError, ConnectError, EPHEMERAL_COUNT, ListenError, SendError, State, bound_of,
    next_ephemeral,
};
use crate::iface::{Context, InterfaceOf};
use crate::{LinkMemory, Stack};
use fictionet_core::{Address, Endpoint};
use fictionet_layer_link::nd::MIN_LINK_MTU;

use super::{InvalidHandle, ListenEndpoint, TcpHandle, TcpMemory, TcpSockets};

/// Copies as much of `src` as fits into the front of `dst`.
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

/// Copies as much of `first` then `second` as fits into `out`.
pub(super) fn copy_runs(first: &[u8], second: &[u8], out: &mut [u8]) -> usize {
    let a = copy_prefix(out, first);
    if (a >= out.len()) | second.is_empty() {
        return a;
    }
    a + copy_prefix(&mut out[a..], second)
}

/// An active OPEN's ends.
#[derive(Clone, Copy)]
struct Active {
    local: Endpoint,
    remote: Endpoint,
}

impl<TM: TcpMemory> TcpSockets<TM> {
    /// Passive OPEN at `at`.
    #[inline]
    fn open_passive(&mut self, at: usize, port: u16, bound: TcpBound) -> Result<TcpName, TcpError> {
        let call = TcpHostCall::OpenPassive {
            row: at,
            local_port: port,
            bound,
        };
        match self.host.host_call(self.now, call) {
            TcpHostAnswer::Named(name) => Ok(name),
            TcpHostAnswer::Refused(e) => self.open_refused(call, e),
            _ => Err(TcpError::InsufficientResources),
        }
    }

    /// One active OPEN at `at`.
    #[inline]
    fn open_active_once(&mut self, at: usize, ends: Active) -> Result<TcpName, TcpError> {
        let call = TcpHostCall::OpenActive {
            row: at,
            local_address: ends.local.address,
            local_port: ends.local.port,
            remote_address: ends.remote.address,
            remote_port: ends.remote.port,
        };
        match self.host.host_call(self.now, call) {
            TcpHostAnswer::Named(name) => Ok(name),
            TcpHostAnswer::Refused(e) => self.open_refused(call, e),
            _ => Err(TcpError::InsufficientResources),
        }
    }

    /// Active OPEN at `at`, drawing the next ephemeral ports on a
    /// four-tuple collision when the local port was drawn (RFC 6056
    /// section 3.3.1).
    fn open_active(&mut self, at: usize, ends: Active, drawn: bool) -> Result<TcpName, TcpError> {
        match self.open_active_once(at, ends) {
            Err(TcpError::ConnectionAlreadyExists) if drawn => self.retry_ephemeral(at, ends),
            other => other,
        }
    }

    #[cold]
    #[inline(never)]
    fn retry_ephemeral(&mut self, at: usize, mut ends: Active) -> Result<TcpName, TcpError> {
        let mut tries = 0;
        while tries < EPHEMERAL_COUNT {
            ends.local.port = next_ephemeral(ends.local.port);
            tries += 1;
            let r = self.open_active_once(at, ends);
            if !matches!(r, Err(TcpError::ConnectionAlreadyExists)) {
                return r;
            }
        }
        Err(TcpError::ConnectionAlreadyExists)
    }

    /// An OPEN refused for want of resources is made again once the
    /// layer's reports are pulled, which may free a row.
    #[cold]
    #[inline(never)]
    fn open_refused(&mut self, call: TcpHostCall, error: TcpError) -> Result<TcpName, TcpError> {
        if matches!(error, TcpError::InsufficientResources) && self.pull_reports(self.now) {
            match self.host.host_call(self.now, call) {
                TcpHostAnswer::Named(name) => Ok(name),
                TcpHostAnswer::Refused(e) => Err(e),
                _ => Err(TcpError::InsufficientResources),
            }
        } else {
            Err(error)
        }
    }

    /// Aborts a connection in LISTEN or TIME-WAIT before a new OPEN.
    #[cold]
    #[inline(never)]
    fn abort_before_open(&mut self, at: usize) {
        if matches!(self.host.abort_at(self.now, at), Some(true)) {
            self.mark_input();
        }
    }

    /// [`TcpCalls::listen`](super::TcpCalls::listen).
    pub(super) fn listen(
        &mut self,
        h: TcpHandle,
        local: ListenEndpoint,
    ) -> Result<(), ListenError> {
        let Ok(at) = self.row_of(h) else {
            return Err(ListenError::InvalidHandle);
        };
        if local.port == 0 {
            return Err(ListenError::Unaddressable);
        }
        let bound = bound_of(local.address);
        let name = match self.open_passive(at, local.port, bound) {
            Ok(name) => name,
            Err(_) => self.listen_after_time_wait(at, local.port, bound)?,
        };
        self.finish_open(at, name, local);
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn listen_after_time_wait(
        &mut self,
        at: usize,
        port: u16,
        bound: TcpBound,
    ) -> Result<TcpName, ListenError> {
        if !matches!(self.host.row_state(at), Some(TcpState::TimeWait)) {
            return Err(ListenError::InvalidState);
        }
        self.abort_before_open(at);
        match self.open_passive(at, port, bound) {
            Ok(name) => Ok(name),
            Err(_) => Err(ListenError::InvalidState),
        }
    }

    /// [`TcpCalls::connect`](super::TcpCalls::connect).
    pub(super) fn connect<LM: LinkMemory, IM: IpMemory>(
        &mut self,
        h: TcpHandle,
        interface: &mut InterfaceOf<LM, IM>,
        remote: Endpoint,
        local: ListenEndpoint,
    ) -> Result<(), ConnectError> {
        let Ok(at) = self.row_of(h) else {
            return Err(ConnectError::InvalidHandle);
        };
        let state = self.state_at(at);
        if !matches!(state, State::Closed | State::Listen | State::TimeWait) {
            return Err(ConnectError::InvalidState);
        }
        let (source, drawn) = active_ends(&interface.cx, &interface.stack, remote, local)?;
        let ends = Active {
            local: Endpoint {
                address: source,
                port: if drawn {
                    interface.cx.draw_port()
                } else {
                    local.port
                },
            },
            remote,
        };
        if matches!(state, State::TimeWait | State::Listen) {
            self.abort_before_open(at);
        }
        self.host.set_device_mtu(interface.cx.device_ip_mtu());
        match self.open_active(at, ends, drawn) {
            Ok(name) => {
                self.finish_open(at, name, ListenEndpoint::default());
                Ok(())
            }
            Err(TcpError::ConnectionAlreadyExists | TcpError::InsufficientResources) => {
                Err(ConnectError::InvalidState)
            }
            Err(_) => Err(ConnectError::Unaddressable),
        }
    }

    /// [`TcpCalls::close`](super::TcpCalls::close).
    pub(super) fn close(&mut self, h: TcpHandle) -> Result<(), CloseError> {
        let Ok(at) = self.row_of(h) else {
            return Err(CloseError::InvalidHandle);
        };
        self.drop_room(at);
        match self.host.close_at(self.now, at) {
            None | Some(Err(TcpError::ConnectionDoesNotExist)) => Err(CloseError::InvalidState),
            Some(_) => {
                self.mark_input();
                self.called = true;
                Ok(())
            }
        }
    }

    /// [`TcpCalls::abort`](super::TcpCalls::abort).
    pub(super) fn abort(&mut self, h: TcpHandle) -> Result<(), InvalidHandle> {
        let at = self.row_of(h)?;
        self.drop_room(at);
        if matches!(self.host.abort_at(self.now, at), Some(true)) {
            self.mark_input();
            self.called = true;
        }
        Ok(())
    }

    /// The row after `h` in the list of its listener ([`Listening`](super::Listening)).
    pub(super) fn next_of(&self, h: TcpHandle) -> Option<TcpHandle> {
        match self.row_of(h) {
            Ok(at) => match self.entries.as_ref().get(at) {
                Some(e) => e.next,
                None => None,
            },
            Err(_) => None,
        }
    }

    /// Puts `next` after `h` in the list of its listener.
    pub(super) fn set_next(&mut self, h: TcpHandle, next: Option<TcpHandle>) {
        if let Ok(at) = self.row_of(h)
            && let Some(e) = self.entries.as_mut().get_mut(at)
        {
            e.next = next;
        }
    }

    /// [`TcpCalls::take_icmp_error`](super::TcpCalls::take_icmp_error).
    pub(super) fn take_icmp_error(
        &mut self,
        h: TcpHandle,
    ) -> Result<Option<IcmpMessage>, InvalidHandle> {
        let at = self.row_of(h)?;
        match self.entries.as_mut().get_mut(at) {
            Some(e) => Ok(e.icmp.take()),
            None => Ok(None),
        }
    }

    /// [`TcpCalls::take_abandoned`](super::TcpCalls::take_abandoned).
    pub(super) fn take_abandoned(&mut self, h: TcpHandle) -> Result<u64, InvalidHandle> {
        let at = self.row_of(h)?;
        match self.entries.as_mut().get_mut(at) {
            Some(e) => {
                let n = e.abandoned;
                e.abandoned = 0;
                Ok(n)
            }
            None => Ok(0),
        }
    }

    /// Forgets the room `send_room` gave the socket at `at`.
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(super) fn drop_room(&mut self, at: usize) {
        if let Some(e) = self.entries.as_mut().get_mut(at) {
            e.room = 0;
        }
    }

    /// The live connection the socket at `at` names, for a send.
    pub(super) fn send_name(&self, at: usize) -> Result<TcpName, SendError> {
        match self.name_at(at) {
            Some(name) if self.host.status(name).is_some() => Ok(name),
            _ => Err(SendError::InvalidState),
        }
    }
}

/// Whether `remote` is one no connection may be opened to (RFC 9293 MUST-46):
/// in 0.0.0.0/8 or 127.0.0.0/8, where no datagram may go over the network
/// (RFC 1122 3.2.1.3 (b) and (g)), IPv4 multicast, limited broadcast or the
/// broadcast address of the Link-Local prefix (RFC 3927 2.6.2), or the
/// unspecified, the loopback (RFC 4291 2.5.3) or a multicast address of IPv6.
const fn bad_remote(remote: Address) -> bool {
    match remote {
        Address::V4(o) => {
            let d = u32::from_be_bytes(o);
            (d < 0x0100_0000)
                | ((0x7f00_0000 <= d) & (d < 0x8000_0000))
                | ((0xe000_0000 <= d) & (d < 0xf000_0000))
                | (d == 0xffff_ffff)
                | (d == LINK_LOCAL_BROADCAST)
        }
        Address::V6(o) => {
            let d = u128::from_be_bytes(o);
            (d <= 1) | (0xff00_0000_0000_0000_0000_0000_0000_0000 <= d)
        }
    }
}

/// The source address of an active OPEN from `local` to `remote`, and
/// whether its local port is to be drawn.
fn active_ends<LM: LinkMemory, IM: IpMemory>(
    cx: &Context,
    stack: &Stack<LM, IM>,
    remote: Endpoint,
    local: ListenEndpoint,
) -> Result<(Address, bool), ConnectError> {
    if let Address::V4(o) = remote.address
        && cx.directed_broadcast(u32::from_be_bytes(o))
    {
        return Err(ConnectError::Unaddressable);
    }
    // No IPv6 on a link whose MTU is under 1280 (RFC 8200 section 5).
    if matches!(remote.address, Address::V6(_)) && cx.device_ip_mtu() < MIN_LINK_MTU {
        return Err(ConnectError::Unaddressable);
    }
    let source = match local.address {
        Some(a) => {
            if super::udp_calls::unspecified(a) {
                return Err(ConnectError::Unaddressable);
            }
            a
        }
        None => match stack.source_for(remote.address) {
            Some(a) => a,
            None => return Err(ConnectError::Unaddressable),
        },
    };
    if (remote.port == 0) | bad_remote(remote.address) || !stack.reaches(source, remote.address) {
        return Err(ConnectError::Unaddressable);
    }
    Ok((source, local.port == 0))
}
