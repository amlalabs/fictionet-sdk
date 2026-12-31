//! A stack's poll as `fictionet-net` drives it: the clock, the pull, then
//! the egress steps in the order core's `Chain<Chain<Link, Ip>, Pair<Tcp,
//! Udp>>` prepares its frames (the link's and IP's own output first, then
//! the transport whose turn it is, the other when it has nothing; after a
//! transport's `Retry` only the link's and IP's own output, then the end).

extern crate std;

use std::{vec, vec::Vec};

use fictionet_core::layer::Rows;
use fictionet_interface_datagrams_with_ports::{BindOutcome, BindRequest};
use fictionet_layer_tcp::{Memory as TcpRows, Tcp};
use fictionet_layer_udp::{Memory as UdpRows, Udp};
use fictionet_stack::sockets::{
    SocketSet, TcpBuffers, TcpEntry, TcpMemory, UdpBuffers, UdpEntry, UdpMemory,
};
use fictionet_stack::{HostStack, TcpEthStep, TcpIpStep, UdpEthStep, UdpIpStep};

/// The least a socket can ask for: each row has at least that.
const TCP: TcpBuffers = TcpBuffers::new()
    .receive_bytes(0)
    .send_bytes(0)
    .early_runs(0);
const UDP: UdpBuffers = UdpBuffers::new()
    .datagrams(1)
    .bytes(fictionet_layer_udp::MIN_RECEIVE_BUFFER);

/// Binds `udp`'s first row to `port` of every address.
pub fn bind<M: UdpRows>(udp: &mut Udp<M>, port: u16) {
    let request = BindRequest {
        address: None,
        port,
        remote: None,
    };
    let bound = udp.rows.row_mut(0).unwrap().bind(&request);
    assert!(matches!(bound, BindOutcome::Bound(_)));
}

/// The socket set on `tcp` and `udp`, for a device of `mtu`, with a socket in
/// each row, the first of UDP's bound to `port`: a test then calls the layers'
/// rows directly.
pub fn upper<TM, UM>(mut tcp: Tcp<TM>, udp: Udp<UM>, mtu: u32, port: u16) -> SocketSet<TM, UM>
where
    TM: TcpMemory<Entries = Vec<TcpEntry>>,
    UM: UdpMemory<Entries = Vec<UdpEntry>>,
{
    tcp.set_device_mtu(mtu);
    let entries = vec![TcpEntry::EMPTY; tcp.memory().count()];
    let places = vec![UdpEntry::EMPTY; udp.rows.count()];
    let tcp = (tcp, entries);
    let udp = (udp, places);
    let mut set = SocketSet::new(1, tcp, udp).unwrap();
    while set.add_tcp(&TCP).is_ok() {}
    while set.add_udp(&UDP).is_ok() {}
    bind(&mut set.udp.udp, port);
    set
}

/// What one egress step did.
pub enum Went {
    /// It wrote this frame.
    Frame(Vec<u8>),
    /// The unit it chose did not go: the turn passed.
    Retry,
    /// It had nothing.
    Nothing,
}

/// One frame of `len` octets, first filled with `fill`, written by `write`.
pub fn frame_of(len: usize, fill: u8, write: impl FnOnce(&mut [u8])) -> Vec<u8> {
    let mut frame = vec![fill; len];
    write(&mut frame);
    frame
}

/// The link's own output, else IP's own (`Stack::prepare_lower`).
pub fn lower(s: &mut HostStack, fill: u8) -> Option<Vec<u8>> {
    let step = s.prepare_lower()?;
    Some(frame_of(step.frame_len(), fill, |f| s.emit_lower(&step, f)))
}

/// TCP's next segment.
pub fn tcp_step<M: TcpRows>(s: &mut HostStack, tcp: &mut Tcp<M>, fill: u8) -> Went {
    if s.is_ip_medium() {
        match s.prepare_tcp_ip(tcp) {
            TcpIpStep::Local(_) => panic!("nothing here goes to the host itself"),
            TcpIpStep::Emit(plan) => {
                Went::Frame(frame_of(plan.total, fill, |f| s.emit_tcp_ip(tcp, &plan, f)))
            }
            TcpIpStep::Retry => Went::Retry,
            TcpIpStep::None => Went::Nothing,
        }
    } else {
        match s.prepare_tcp_eth(tcp) {
            TcpEthStep::Local(_) => panic!("nothing here goes to the host itself"),
            TcpEthStep::Emit(plan) => Went::Frame(frame_of(plan.frame_len, fill, |f| {
                s.emit_tcp_eth(tcp, &plan, f);
            })),
            TcpEthStep::Retry => Went::Retry,
            TcpEthStep::None => Went::Nothing,
        }
    }
}

/// UDP's next datagram.
pub fn udp_step<M: UdpRows>(s: &mut HostStack, udp: &mut Udp<M>, fill: u8) -> Went {
    if s.is_ip_medium() {
        match s.prepare_udp_ip(udp) {
            UdpIpStep::Local(_) => panic!("nothing here goes to the host itself"),
            UdpIpStep::Emit(plan) => {
                Went::Frame(frame_of(plan.total, fill, |f| s.emit_udp_ip(udp, &plan, f)))
            }
            UdpIpStep::Retry => Went::Retry,
            UdpIpStep::None => Went::Nothing,
        }
    } else {
        match s.prepare_udp_eth(udp) {
            UdpEthStep::Local(_) => panic!("nothing here goes to the host itself"),
            UdpEthStep::Emit(plan) => Went::Frame(frame_of(plan.frame_len, fill, |f| {
                s.emit_udp_eth(udp, &plan, f);
            })),
            UdpEthStep::Retry => Went::Retry,
            UdpEthStep::None => Went::Nothing,
        }
    }
}

/// The egress of one poll.
pub fn egress<TM: TcpMemory, UM: UdpMemory>(
    s: &mut HostStack,
    up: &mut SocketSet<TM, UM>,
    fill: u8,
) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for _ in 0..512 {
        if let Some(f) = lower(s, fill) {
            out.push(f);
            continue;
        }
        let went = if s.tcp_first() {
            match tcp_step(s, &mut up.tcp.host, fill) {
                Went::Nothing => udp_step(s, &mut up.udp.udp, fill),
                went => went,
            }
        } else {
            match udp_step(s, &mut up.udp.udp, fill) {
                Went::Nothing => tcp_step(s, &mut up.tcp.host, fill),
                went => went,
            }
        };
        match went {
            Went::Frame(f) => out.push(f),
            Went::Retry => match lower(s, fill) {
                Some(f) => out.push(f),
                None => return out,
            },
            Went::Nothing => return out,
        }
    }
    panic!("the egress never ended");
}

/// One poll at `now`: the clock, the pull, the egress.
pub fn poll<TM: TcpMemory, UM: UdpMemory>(
    s: &mut HostStack,
    up: &mut SocketSet<TM, UM>,
    now: u64,
    fill: u8,
) -> Vec<Vec<u8>> {
    s.advance_clock(now);
    let _ = s.poll_maintenance_now(up);
    egress(s, up, fill)
}
