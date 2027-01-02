//! What closing a UDP socket leaves: the datagrams it accepted go at the
//! following polls, in order, and its row is free once its queue is empty;
//! its handle and what it had received go at once. Each rule runs on owned
//! and on borrowed memory, over IPv4 and over IPv6, on an Ethernet link
//! whose peer is a second network.

use crate::memory::{IpMemory, LinkMemory};
use std::alloc::Global;
use std::collections::VecDeque;
use std::vec;
use std::vec::Vec;

use crate::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use crate::error::{BindError, ConnectError};
use crate::iface::{HeapOf, NoHeap};
use crate::phy::{Device, DeviceCapabilities, Medium};
use crate::socket::LocalPort;
use crate::socket::tcp::{TcpBuffers, TcpOptions};
use crate::socket::udp::{UdpBuffers, UdpOptions};
use crate::{Limits, Net, OwnedNet, Route, Secrets, UdpSocket};
use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_stack::sockets::{
    self, InvalidHandle, TcpMemory, UdpHandle, UdpMemory, UdpRecvError, UdpSendError, UdpTo,
};

const TCP: TcpBuffers = TcpBuffers::new();
pub(super) const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

/// Two UDP sockets of queues of four datagrams, and no TCP.
pub(super) const TWO: Limits<'_> = Limits::new().udp(&[(2, UDP)]);
/// One UDP socket of the same queues.
pub(super) const ONE: Limits<'_> = Limits::new().udp(&[(1, UDP)]);

/// The port the closed sockets were bound to, and the peer's.
pub(super) const PORT: u16 = 5000;
pub(super) const PEER_PORT: u16 = 9000;

/// One end of the link: the frames it received and the frames it sent.
#[derive(Default)]
pub(super) struct Port {
    rx: VecDeque<Vec<u8>>,
    tx: VecDeque<Vec<u8>>,
    frame: Vec<u8>,
}

impl Device for Port {
    fn receive(&mut self, _: Time) -> Option<&[u8]> {
        self.frame = self.rx.pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Time, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.tx.push_back(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Family {
    V4,
    V6,
}

pub(super) fn address(family: Family, last: u8) -> Address {
    match family {
        Family::V4 => Address::V4([10, 0, 0, last]),
        Family::V6 => Address::v6((0xfd00 << 112) | u128::from(last)),
    }
}

/// The hardware address of host `last`.
pub(super) const fn station(last: u8) -> HardwareAddress {
    HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]))
}

pub(super) const fn secrets(last: u8) -> Secrets {
    Secrets {
        tcp_sequence_numbers: [last; 32],
        tcp_ports: [last ^ 1; 32],
        udp_ports: [last ^ 4; 32],
        ipv4_identifications: [last ^ 5; 32],
        neighbor_times: [last ^ 2; 32],
        duplicate_address_nonces: [last ^ 3; 32],
    }
}

/// The source port and data of the UDP datagram in an Ethernet frame.
fn datagram(frame: &[u8]) -> Option<(u16, Vec<u8>)> {
    let udp = match (frame[12], frame[13]) {
        (8, 0) if frame[23] == 17 => &frame[34..],
        (0x86, 0xdd) if frame[20] == 17 => &frame[54..],
        _ => return None,
    };
    let length = usize::from(u16::from_be_bytes([udp[4], udp[5]]));
    Some((
        u16::from_be_bytes([udp[0], udp[1]]),
        udp[8..length].to_vec(),
    ))
}

/// A network under test and its peer, on one link.
pub(super) struct World<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory> {
    pub(super) net: Net<TM, UM, LM, IM>,
    pub(super) port: Port,
    pub(super) peer: OwnedNet,
    peer_port: Port,
    pub(super) peer_socket: UdpSocket,
    pub(super) family: Family,
    now: u64,
    /// Every datagram the network under test sent: its source port and data.
    pub(super) sent: Vec<(u16, Vec<u8>)>,
}

impl<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory> World<TM, UM, LM, IM> {
    /// Both hosts with their addresses checked for duplicates, neither
    /// knowing the other's hardware address.
    pub(super) fn new(mut net: Net<TM, UM, LM, IM>, port: Port, family: Family) -> Self {
        let mut peer_port = Port::default();
        let mut peer = Net::builder(station(2), secrets(2))
            .build(&mut peer_port, Time::ZERO)
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(address(family, 1), 24).unwrap()])
            .unwrap();
        peer.set_ip_addrs(&[Cidr::new(address(family, 2), 24).unwrap()])
            .unwrap();
        let peer_socket = peer.bind_udp(PEER_PORT, UDP, UdpOptions::new());
        let mut w = Self {
            net,
            port,
            peer_socket: peer_socket.unwrap_or_else(|e| panic!("{e}")),
            peer,
            peer_port,
            family,
            now: 0,
            sent: Vec::new(),
        };
        w.run(5000);
        assert!(w.sent.is_empty());
        w
    }

    /// Polls the network under test alone; its frames stay in its port.
    pub(super) fn poll(&mut self) {
        let before = self.port.tx.len();
        self.net.poll(Time::from_millis(self.now), &mut self.port);
        let sent = self.port.tx.iter().skip(before);
        let sent = sent.filter_map(|f| datagram(f));
        self.sent.extend(sent);
    }

    /// Polls both at the time it is until the link is quiet.
    pub(super) fn settle(&mut self) {
        for _ in 0..64 {
            self.poll();
            self.peer_port.rx.append(&mut self.port.tx);
            self.peer
                .poll(Time::from_millis(self.now), &mut self.peer_port);
            self.port.rx.append(&mut self.peer_port.tx);
            if self.port.rx.is_empty() {
                return;
            }
        }
        panic!("the link never went quiet");
    }

    /// Runs both for `ms` milliseconds.
    pub(super) fn run(&mut self, ms: u64) {
        let until = self.now + ms;
        while self.now < until {
            self.now += 10;
            self.settle();
        }
    }

    /// Runs the network under test alone for `ms` milliseconds: every frame
    /// it sends is lost.
    fn run_alone(&mut self, ms: u64) {
        let until = self.now + ms;
        while self.now < until {
            self.now += 10;
            self.poll();
            self.port.tx.clear();
        }
    }

    pub(super) fn to_peer(&self) -> Endpoint {
        Endpoint::new(address(self.family, 2), PEER_PORT)
    }

    pub(super) fn bind(&mut self, port: u16) -> UdpSocket {
        self.net
            .bind_udp(port, UDP, UdpOptions::new())
            .unwrap_or_else(|e| panic!("{e}"))
    }

    pub(super) fn send(&mut self, socket: &UdpSocket, data: &[u8]) {
        let to = self.to_peer();
        self.net.udp_mut(socket).send_to(data, to).unwrap();
    }

    /// The handle of the socket in row `at`.
    pub(super) fn handle(&mut self, at: usize) -> UdpHandle {
        self.net.split().1.udp_at(at).expect("a socket")
    }

    /// Both hosts learn each other's hardware address.
    pub(super) fn meet(&mut self) {
        let s = self.bind(1);
        self.send(&s, b"meet");
        self.settle();
        assert_eq!(self.sent, [(1, b"meet".to_vec())]);
        let got = self.peer.udp_mut(&self.peer_socket).recv_from(&mut [0; 8]);
        assert_eq!(got.unwrap().0, 4);
        self.net.close(s).unwrap();
        self.sent.clear();
    }
}

/// Runs `$rule` on a network of `$limits` in every memory and family. No heap
/// has memory for a table that grows, so none has more rows than its limits.
macro_rules! on_each {
    ($limits:expr, $rule:ident) => {
        for family in [
            crate::set_tests::udp_close::Family::V4,
            crate::set_tests::udp_close::Family::V6,
        ] {
            let mut port = crate::set_tests::udp_close::Port::default();
            let net = crate::Net::builder_in(
                crate::set_tests::udp_close::station(1),
                crate::set_tests::udp_close::secrets(1),
                $limits,
            )
            .build_on(
                &$limits,
                None,
                &mut crate::iface::HeapOf(std::alloc::Global),
                (
                    crate::iface::NoHeap,
                    (crate::iface::NoHeap, crate::iface::NoHeap),
                ),
                &mut port,
                fictionet_core::Time::ZERO,
            )
            .unwrap();
            $rule(crate::set_tests::udp_close::World::new(net, port, family));

            let mut memory = [const { core::mem::MaybeUninit::uninit() }; $limits.memory_bytes()];
            let mut port = crate::set_tests::udp_close::Port::default();
            let net = crate::Net::builder_in(
                crate::set_tests::udp_close::station(1),
                crate::set_tests::udp_close::secrets(1),
                $limits,
            )
            .build_in(&mut memory, &mut port, fictionet_core::Time::ZERO)
            .unwrap();
            $rule(crate::set_tests::udp_close::World::new(net, port, family));
        }
    };
}
pub(super) use on_each;

fn named(port: u16, data: &[&[u8]]) -> Vec<(u16, Vec<u8>)> {
    data.iter().map(|d| (port, d.to_vec())).collect()
}

/// `net.close` sends nothing itself; the next poll sends what was queued,
/// in order, and `poll_at` asks for it.
fn closed_datagrams_go_at_the_next_poll<
    TM: TcpMemory,
    UM: UdpMemory,
    LM: LinkMemory,
    IM: IpMemory,
>(
    mut w: World<TM, UM, LM, IM>,
) {
    w.meet();
    let s = w.bind(PORT);
    for data in [&b"one"[..], b"two", b"three"] {
        w.send(&s, data);
    }
    w.net.close(s).unwrap();
    assert!(w.port.tx.is_empty(), "close sends nothing");
    let now = Time::from_millis(w.now);
    assert_eq!(w.net.poll_at(now), Some(now), "a poll is due");
    w.poll();
    assert_eq!(w.sent, named(PORT, &[b"one", b"two", b"three"]));
    w.sent.clear();
    w.run(1000);
    assert!(w.sent.is_empty(), "each went once");
}

#[test]
fn net_close_leaves_accepted_datagrams_to_the_next_poll() {
    on_each!(TWO, closed_datagrams_go_at_the_next_poll);
    on_each!(ONE, closed_datagrams_go_at_the_next_poll);
}

/// Closes the socket of `h` by one of the set's own calls, sends by the
/// next poll.
fn set_calls_keep_them_too<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut w: World<TM, UM, LM, IM>,
) {
    w.meet();
    for remove in [false, true] {
        let s = w.bind(PORT);
        w.send(&s, b"one");
        w.send(&s, b"two");
        let h = w.handle(0);
        let set = w.net.split().1;
        if remove {
            set.remove_udp(h).unwrap();
        } else {
            set.udp_mut().close(h).unwrap();
        }
        assert_eq!(set.udp().status(h).err(), Some(InvalidHandle));
        w.poll();
        assert_eq!(w.sent, named(PORT, &[b"one", b"two"]));
        w.sent.clear();
        w.settle();
    }
}

#[test]
fn the_sets_calls_leave_accepted_datagrams_to_the_next_poll() {
    on_each!(ONE, set_calls_keep_them_too);
}

/// The datagrams of a closed socket wait for the neighbor's hardware
/// address as an open one's do.
fn closed_datagrams_wait_for_the_neighbor<
    TM: TcpMemory,
    UM: UdpMemory,
    LM: LinkMemory,
    IM: IpMemory,
>(
    mut w: World<TM, UM, LM, IM>,
) {
    let s = w.bind(PORT);
    w.send(&s, b"one");
    w.send(&s, b"two");
    w.poll();
    assert!(w.sent.is_empty(), "the neighbor is asked for first");
    assert!(!w.port.tx.is_empty());
    w.net.close(s).unwrap();
    w.settle();
    assert_eq!(w.sent, named(PORT, &[b"one", b"two"]));
}

#[test]
fn a_datagram_waiting_for_its_neighbor_at_close_goes_when_it_answers() {
    on_each!(ONE, closed_datagrams_wait_for_the_neighbor);
    on_each!(TWO, closed_datagrams_wait_for_the_neighbor);
}

/// With no answer from the neighbor the datagrams are dropped, and the row,
/// kept until then, takes a new socket, which hears nothing of it.
fn a_failed_lookup_frees_the_row<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut w: World<TM, UM, LM, IM>,
) {
    let s = w.bind(PORT);
    w.send(&s, b"one");
    w.send(&s, b"two");
    w.net.close(s).unwrap();
    w.poll();
    assert_eq!(
        w.net.bind_udp(PORT, UDP, UdpOptions::new()).err(),
        Some(BindError::Full),
        "it keeps its row"
    );
    w.port.tx.clear();
    w.run_alone(60_000);
    let s = w.bind(PORT);
    assert_eq!(w.net.udp_mut(&s).take_error(), Ok(None));
    assert_eq!(w.net.udp(&s).status().unwrap().send_queue, 0);
    w.run(1000);
    assert!(w.sent.is_empty(), "{:?}", w.sent);
}

#[test]
fn a_closed_sockets_row_is_free_after_a_failed_lookup() {
    on_each!(ONE, a_failed_lookup_frees_the_row);
}

/// A datagram refused after the close, its source no longer an address of
/// the host, is dropped with no report kept: the row is free.
fn a_later_refusal_frees_the_row<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut w: World<TM, UM, LM, IM>,
) {
    let from = address(w.family, 1);
    let s = w
        .net
        .bind_udp((from, PORT), UDP, UdpOptions::new())
        .unwrap();
    w.send(&s, b"one");
    w.send(&s, b"two");
    w.poll();
    w.net.close(s).unwrap();
    assert_eq!(
        w.net.bind_udp(PORT, UDP, UdpOptions::new()).err(),
        Some(BindError::Full)
    );
    let other = Cidr::new(address(w.family, 3), 24).unwrap();
    w.net.set_ip_addrs(&[other]).unwrap();
    w.run(100);
    let s = w.bind(PORT);
    assert_eq!(w.net.udp_mut(&s).take_error(), Ok(None));
    w.run(5000);
    assert!(w.sent.is_empty(), "{:?}", w.sent);
}

#[test]
fn a_closed_sockets_row_is_free_after_its_datagrams_are_refused() {
    on_each!(ONE, a_later_refusal_frees_the_row);
}

/// An ICMP error about a closed socket's datagram is dropped: it does not
/// keep the row, and the row's next socket does not read it.
fn a_later_icmp_error_is_dropped<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut w: World<TM, UM, LM, IM>,
) {
    w.meet();
    let s = w.bind(PORT);
    let closed = Endpoint::new(address(w.family, 2), 7);
    let no_one = Endpoint::new(address(w.family, 9), PEER_PORT);
    w.net.udp_mut(&s).send_to(b"refused", closed).unwrap();
    w.net.udp_mut(&s).send_to(b"held", no_one).unwrap();
    w.net.close(s).unwrap();
    w.settle();
    assert_eq!(w.sent, named(PORT, &[b"refused"]));
    assert_eq!(
        w.net.bind_udp(PORT, UDP, UdpOptions::new()).err(),
        Some(BindError::Full)
    );
    w.run_alone(60_000);
    let s = w.bind(PORT);
    assert_eq!(w.net.udp_mut(&s).take_error(), Ok(None));
}

#[test]
fn an_icmp_error_about_a_closed_sockets_datagram_is_dropped() {
    on_each!(ONE, a_later_icmp_error_is_dropped);
}

/// The handle is refused by every call from the close on, while the row
/// still has datagrams to send and after another socket has it.
fn the_old_handle_is_refused<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut w: World<TM, UM, LM, IM>,
) {
    w.meet();
    let to = UdpTo {
        remote: w.to_peer(),
        local: None,
    };
    let s = w.bind(PORT);
    w.send(&s, b"one");
    let h = w.handle(0);
    w.net.close(s).unwrap();
    let refused = |w: &mut World<TM, UM, LM, IM>| {
        let (iface, set) = w.net.split();
        assert_eq!(set.remove_udp(h), Err(InvalidHandle));
        assert_eq!(
            iface.core().bind_udp(set, h, 7.into()),
            Err(sockets::BindError::InvalidHandle)
        );
        let mut udp = set.udp_mut();
        assert_eq!(udp.status(h).err(), Some(InvalidHandle));
        assert_eq!(udp.by_ref().close(h), Err(InvalidHandle));
        assert_eq!(
            udp.by_ref().send_slice(iface.core(), h, b"late", &to),
            Err(UdpSendError::InvalidHandle)
        );
        assert_eq!(udp.recv(h), Err(UdpRecvError::InvalidHandle));
    };
    refused(&mut w);
    assert!(w.net.split().1.udp_at(0).is_none(), "no handle names it");
    w.poll();
    refused(&mut w);
    let s = w.bind(PORT);
    assert_ne!(w.handle(0), h);
    refused(&mut w);
    assert!(w.net.udp(&s).status().unwrap().is_open);
    w.settle();
    assert_eq!(w.sent, named(PORT, &[b"one"]));
}

#[test]
fn a_closed_sockets_handle_is_refused_at_once_and_after_reuse() {
    on_each!(ONE, the_old_handle_is_refused);
}

/// The port is free at close: a new socket takes it and its arrivals while
/// the closed one's datagram waits for its neighbor; what the closed one
/// had received is gone.
fn the_port_is_free_at_close<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut w: World<TM, UM, LM, IM>,
) {
    let arrival = Endpoint::new(address(w.family, 1), PORT);
    let old = w.bind(PORT);
    w.peer
        .udp_mut(&w.peer_socket)
        .send_to(b"old", arrival)
        .unwrap();
    w.settle();
    assert!(w.net.udp(&old).status().unwrap().can_recv);
    // A neighbor no one is at: its address is asked for and never comes.
    let no_one = Endpoint::new(address(w.family, 9), PEER_PORT);
    w.net.udp_mut(&old).send_to(b"held", no_one).unwrap();
    w.poll();
    w.net.close(old).unwrap();

    let new = w.bind(PORT);
    assert_eq!(
        w.net.udp_mut(&new).recv_from(&mut [0; 8]).err(),
        Some(UdpRecvError::WouldBlock)
    );
    w.peer
        .udp_mut(&w.peer_socket)
        .send_to(b"new", arrival)
        .unwrap();
    w.send(&new, b"from new");
    w.settle();
    let mut got = [0; 8];
    let (n, _) = w.net.udp_mut(&new).recv_from(&mut got).unwrap();
    assert_eq!(&got[..n], b"new");
    w.run(10);
    assert_eq!(w.sent, named(PORT, &[b"from new"]));
}

#[test]
fn a_port_closed_with_datagrams_waiting_can_be_bound_again_at_once() {
    on_each!(TWO, the_port_is_free_at_close);
}

/// The closed socket's datagram and the new one's on the same port both go.
fn both_sockets_datagrams_go<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut w: World<TM, UM, LM, IM>,
) {
    let old = w.bind(PORT);
    w.send(&old, b"old");
    w.poll();
    w.net.close(old).unwrap();
    let new = w.bind(PORT);
    w.send(&new, b"new");
    w.settle();
    w.run(10);
    assert_eq!(w.sent, named(PORT, &[b"old", b"new"]));
    w.net.close(new).unwrap();
}

#[test]
fn a_closed_sockets_datagram_goes_beside_the_ports_new_socket() {
    on_each!(TWO, both_sockets_datagrams_go);
}

/// With nothing queued to send, the row is free at close, with no poll.
fn an_empty_queue_frees_the_row_at_once<
    TM: TcpMemory,
    UM: UdpMemory,
    LM: LinkMemory,
    IM: IpMemory,
>(
    mut w: World<TM, UM, LM, IM>,
) {
    w.meet();
    for _ in 0..3 {
        let s = w.bind(PORT);
        // A place lent and not said written is no datagram.
        let to = w.to_peer();
        w.net.udp_mut(&s).reserve(4, to).unwrap().fill(1);
        w.net.close(s).unwrap();
        let s = w.bind(PORT);
        w.send(&s, b"sent");
        w.poll();
        w.net.close(s).unwrap();
    }
    assert_eq!(w.sent.len(), 3);
}

#[test]
fn a_closed_socket_with_nothing_to_send_frees_its_row_at_once() {
    on_each!(ONE, an_empty_queue_frees_the_row_at_once);
}

/// A datagram from 0.0.0.0 goes only under its socket's permission to
/// acquire IPv4, which ends at close (RFC 1122 section 3.2.1.3 (a)): the
/// next poll refuses it, and the row is free.
#[test]
fn a_closed_bootstrap_sockets_broadcast_is_refused_and_frees_its_row() {
    let mut port = Port::default();
    let mut net = Net::builder_in(station(1), secrets(1), ONE)
        .acquiring()
        .build_on(
            &ONE,
            None,
            &mut HeapOf(Global),
            (NoHeap, (NoHeap, NoHeap)),
            &mut port,
            Time::ZERO,
        )
        .unwrap();
    let s = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let s = net.start_bootstrap(s).unwrap();
    net.send_broadcast(&s, 67, b"discover").unwrap();
    net.close(s).unwrap();
    assert_eq!(
        net.bind_udp(68, UDP, UdpOptions::new()).err(),
        Some(BindError::Full)
    );
    net.poll(Time::ZERO, &mut port);
    assert!(port.tx.iter().all(|f| datagram(f).is_none()));
    let s = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    net.close(s).unwrap();
}

/// A refused connect puts the new routes in force and touches no socket: a
/// queued datagram whose permission has ended waits for the next poll, which
/// refuses it.
#[test]
fn a_refused_connect_leaves_the_datagrams_of_other_sockets() {
    let mut port = Port::default();
    let mut net = Net::builder(station(1), secrets(1))
        .acquiring()
        .build(&mut port, Time::ZERO)
        .unwrap();
    let s = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let s = net.start_bootstrap(s).unwrap();
    net.send_broadcast(&s, 67, b"discover").unwrap();
    let s = net.end_bootstrap(s).unwrap();
    let router = Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 2));
    net.set_routes(&[router]).unwrap();
    let remote = Endpoint::new(address(Family::V4, 9), 80);
    assert_eq!(
        net.connect(remote, LocalPort::Any, TCP, TcpOptions::new())
            .err(),
        Some(ConnectError::Unaddressable)
    );
    assert_eq!(net.udp_mut(&s).take_error(), Ok(None));
    net.poll(Time::ZERO, &mut port);
    assert!(net.udp_mut(&s).take_error().unwrap().is_some());
    net.close(s).unwrap();
}

/// The routes a refused connect puts in force are told to the sockets: a
/// datagram that waits for the old router may go to the new one now.
#[test]
fn a_refused_connect_tells_a_waiting_datagram_of_the_new_routes() {
    let mut port = Port::default();
    let mut net = Net::builder(station(1), secrets(1))
        .build(&mut port, Time::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(address(Family::V4, 1), 24).unwrap()])
        .unwrap();
    let by = |last| Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, last));
    net.set_routes(&[by(2)]).unwrap();
    let s = net.bind_udp(PORT, UDP, UdpOptions::new()).unwrap();
    let far = Endpoint::new(Address::V4([192, 0, 2, 9]), PEER_PORT);
    net.udp_mut(&s).send_to(b"data", far).unwrap();
    let now = Time::from_millis(50);
    net.poll(now, &mut port);
    assert!(net.poll_at(now).is_some_and(|due| due > now));
    net.set_routes(&[by(3)]).unwrap();
    let everyone = Endpoint::new(Address::V4([255; 4]), 80);
    assert_eq!(
        net.connect(everyone, LocalPort::Any, TCP, TcpOptions::new())
            .err(),
        Some(ConnectError::Unaddressable)
    );
    assert_eq!(net.poll_at(now), Some(now));
    port.tx.clear();
    net.poll(now, &mut port);
    // ARP asks for the new router.
    assert!(
        port.tx
            .iter()
            .any(|f| f[12..14] == [8, 6] && f[38..42] == [10, 0, 0, 3])
    );
    net.close(s).unwrap();
}
