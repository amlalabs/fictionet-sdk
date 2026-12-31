//! A refused OPEN leaves none behind: `listen`, `connect` or `accept` said
//! no, so no socket came to LISTEN or SYN-SENT, and the next poll sends no
//! SYN. One case for each reason a call has, but one: that TCP has given its
//! last name, which takes 2^64 - 1 OPENs.

use std::alloc::Global;
use std::vec::Vec;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_stack::sockets::{
    AcceptError, ConnectError, ListenEndpoint, ListenError, OpenError, TcpHandle,
};

use super::rows::{FixedNet, Port, TCP, net, settle};
use crate::address::HardwareAddress;
use crate::iface::{HeapOf, NoHeap};
use crate::phy::{Device, DeviceCapabilities};
use crate::socket::tcp::{State, TcpOptions};
use crate::time::Instant;
use crate::{Limits, Net, Secrets};

const PEER: Endpoint = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
const ANY: ListenEndpoint = ListenEndpoint {
    address: None,
    port: 0,
};

/// 10.0.0.1 with `rows` sockets and one place for a reset.
fn host(port: &mut impl Device, rows: usize, cookies: bool) -> FixedNet {
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [3; 32],
        ipv4_identifications: [4; 32],
        neighbor_times: [5; 32],
        duplicate_address_nonces: [6; 32],
    };
    let tcp = [(rows, TCP)];
    let limits = Limits::new().tcp(&tcp).tcp_resets(1);
    let mut made = Net::builder_in(HardwareAddress::Ip, secrets, limits);
    if cookies {
        made = made.syn_cookies([7; 32]);
    }
    let mut n = made
        .build_on(
            &limits,
            None,
            &mut HeapOf(Global),
            (NoHeap, NoHeap),
            port,
            Instant::ZERO,
        )
        .unwrap();
    let own = Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap();
    n.set_ip_addrs(&[own]).unwrap();
    n
}

fn add<const N: usize>(n: &mut FixedNet) -> [TcpHandle; N] {
    let (_, set) = n.split();
    [(); N].map(|()| set.add_tcp(&TCP).unwrap())
}

fn listen(n: &mut FixedNet, h: TcpHandle, local: ListenEndpoint) -> Result<(), ListenError> {
    n.split().1.tcp_mut().listen(h, local)
}

fn connect(
    n: &mut FixedNet,
    h: TcpHandle,
    remote: Endpoint,
    local: ListenEndpoint,
) -> Result<(), ConnectError> {
    let (iface, set) = n.split();
    set.tcp_mut().connect(h, iface.core_mut(), remote, local)
}

fn state(n: &mut FixedNet, h: TcpHandle) -> State {
    n.split().1.tcp().status(h).unwrap().state
}

/// How many sockets are in LISTEN and in SYN-SENT.
fn opened(n: &mut FixedNet) -> [usize; 2] {
    let (_, set) = n.split();
    let states: Vec<State> = (0..)
        .map_while(|row| set.tcp_at(row))
        .map(|h| set.tcp().status(h).unwrap().state)
        .collect();
    [State::Listen, State::SynSent].map(|of| states.iter().filter(|s| **s == of).count())
}

/// The SYNs without an ACK among the frames sent.
fn syns(port: &mut Port) -> usize {
    port.tx.drain(..).filter(|f| f[33] & 0x12 == 0x02).count()
}

/// `call` is refused, and no OPEN is there after it that was not before.
fn refused<E: core::fmt::Debug + PartialEq>(
    n: &mut FixedNet,
    port: &mut Port,
    call: impl FnOnce(&mut FixedNet) -> Result<(), E>,
    why: E,
) {
    let before = opened(n);
    assert_eq!(call(n), Err(why));
    let after = opened(n);
    assert!(
        after[0] <= before[0] && after[1] <= before[1],
        "{before:?} {after:?}"
    );
    n.poll(Instant::from_millis(1), port);
    assert!(syns(port) <= before[1]);
}

/// The host with `N` connections to the peer.
fn connected<const N: usize>(rows: usize) -> (FixedNet, Port, [TcpHandle; N]) {
    let (mut pa, mut pb) = (Port::default(), Port::default());
    let mut a = host(&mut pa, rows, false);
    let mut b = net(&mut pb, 2, [2; 32], N, 0);
    for h in add::<N>(&mut b) {
        listen(&mut b, h, 80.into()).unwrap();
    }
    let all = add::<N>(&mut a);
    for h in all {
        connect(&mut a, h, PEER, ANY).unwrap();
    }
    settle((&mut a, &mut pa), (&mut b, &mut pb), 1);
    for h in all {
        assert_eq!(state(&mut a, h), State::Established);
    }
    (a, pa, all)
}

/// The host whose one place for a reset is taken, and a socket with a reset
/// of its own that waits for that place.
fn no_place_for_a_reset() -> (FixedNet, Port, TcpHandle) {
    let (mut n, port, [first, second]) = connected::<2>(2);
    for h in [first, second] {
        n.split().1.tcp_mut().abort(h).unwrap();
    }
    listen(&mut n, first, 81.into()).unwrap();
    (n, port, second)
}

#[test]
fn a_refused_listen_opens_nothing() {
    let mut port = Port::default();
    let mut n = host(&mut port, 2, false);
    let [h, gone] = add(&mut n);
    n.split().1.remove_tcp(gone).unwrap();
    let no = ListenError::InvalidHandle;
    refused(&mut n, &mut port, |n| listen(n, gone, 80.into()), no);
    let no = ListenError::Unaddressable;
    refused(&mut n, &mut port, |n| listen(n, h, ANY), no);
    connect(&mut n, h, PEER, ANY).unwrap();
    let no = ListenError::InvalidState;
    refused(&mut n, &mut port, |n| listen(n, h, 80.into()), no);

    let (mut n, mut port, h) = no_place_for_a_reset();
    refused(&mut n, &mut port, |n| listen(n, h, 80.into()), no);
}

#[test]
fn a_refused_connect_opens_nothing() {
    let mut port = Port::default();
    let mut n = host(&mut port, 3, false);
    let [h, other, gone] = add(&mut n);
    n.split().1.remove_tcp(gone).unwrap();
    let no = ConnectError::InvalidHandle;
    refused(&mut n, &mut port, |n| connect(n, gone, PEER, ANY), no);

    let no = ConnectError::Unaddressable;
    let v4 = [
        ([0, 0, 0, 0], 80),
        ([127, 0, 0, 1], 80),
        ([224, 0, 0, 5], 80),
        ([255, 255, 255, 255], 80),
        ([10, 0, 0, 255], 80),
        ([10, 0, 0, 2], 0),
    ];
    for (address, to) in v4 {
        let remote = Endpoint::new(Address::V4(address), to);
        refused(&mut n, &mut port, |n| connect(n, h, remote, ANY), no);
    }
    let v6 = Address::V6([0x20, 1, 0xd, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]);
    // No address of the host in the family of the remote.
    let remote = Endpoint::new(v6, 80);
    refused(&mut n, &mut port, |n| connect(n, h, remote, ANY), no);
    for from in [Address::V4([0; 4]), v6] {
        let from = ListenEndpoint {
            address: Some(from),
            port: 0,
        };
        refused(&mut n, &mut port, |n| connect(n, h, PEER, from), no);
    }

    let no = ConnectError::InvalidState;
    connect(&mut n, h, PEER, 5000.into()).unwrap();
    refused(&mut n, &mut port, |n| connect(n, h, PEER, ANY), no);
    // The same ends as the first socket, and from a socket in LISTEN.
    listen(&mut n, other, 80.into()).unwrap();
    refused(
        &mut n,
        &mut port,
        |n| connect(n, other, PEER, 5000.into()),
        no,
    );

    let (mut n, mut port, h) = no_place_for_a_reset();
    refused(&mut n, &mut port, |n| connect(n, h, PEER, ANY), no);
}

#[test]
fn a_connect_with_every_drawn_port_in_use_opens_nothing() {
    let mut port = Port::default();
    let ports = 49152..=u16::MAX;
    let mut n = host(&mut port, ports.len() + 1, false);
    for from in ports {
        let [h] = add(&mut n);
        connect(&mut n, h, PEER, from.into()).unwrap();
    }
    let [h] = add(&mut n);
    let no = ConnectError::InvalidState;
    refused(&mut n, &mut port, |n| connect(n, h, PEER, ANY), no);
    assert_eq!(state(&mut n, h), State::Closed);
}

/// A bare-IP device that carries too little for IPv6, and one that takes no
/// frame.
struct Poor {
    port: Port,
    mtu: usize,
    full: bool,
}

impl Device for Poor {
    fn receive(&mut self, now: Instant) -> Option<&[u8]> {
        self.port.receive(now)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, now: Instant, len: usize) -> Option<&mut [u8]> {
        if self.full {
            return None;
        }
        self.port.transmit(now, len)
    }
    fn send(&mut self) {
        self.port.send();
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            max_transmission_unit: self.mtu,
            ..self.port.capabilities()
        }
    }
}

#[test]
fn a_connect_over_ipv6_on_a_narrow_link_opens_nothing() {
    let mut poor = Poor {
        port: Port::default(),
        mtu: 1279,
        full: false,
    };
    let mut n = host(&mut poor, 1, false);
    let [h] = add(&mut n);
    let v6 = |last| Address::V6([0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, last]);
    let from = ListenEndpoint {
        address: Some(v6(1)),
        port: 0,
    };
    let remote = Endpoint::new(v6(2), 80);
    let answer = connect(&mut n, h, remote, from);
    assert_eq!(answer, Err(ConnectError::Unaddressable));
    assert_eq!(opened(&mut n), [0, 0]);
    n.poll(Instant::from_millis(1), &mut poor);
    assert_eq!(poor.port.tx.len(), 0);
}

#[test]
fn a_connect_where_a_cookie_waits_opens_nothing() {
    let mut poor = Poor {
        port: Port::default(),
        mtu: 1500,
        full: true,
    };
    let mut n = host(&mut poor, 2, true);
    let [h, busy] = add(&mut n);
    // The one listener has a half-open connection, so the next SYN gets a
    // cookie. The device takes neither answer.
    listen(&mut n, busy, 80.into()).unwrap();
    for last in [2, 3] {
        let mut port = Port::default();
        let mut peer = net(&mut port, last, [last; 32], 1, 0);
        let [from] = add(&mut peer);
        let to = Endpoint::new(Address::V4([10, 0, 0, 1]), 80);
        connect(&mut peer, from, to, 5000.into()).unwrap();
        peer.poll(Instant::from_millis(1), &mut port);
        poor.port.rx.append(&mut port.tx);
    }
    n.poll(Instant::from_millis(1), &mut poor);
    assert_eq!(state(&mut n, busy), State::SynReceived);
    let to = Endpoint::new(Address::V4([10, 0, 0, 3]), 5000);
    let answer = connect(&mut n, h, to, 80.into());
    assert_eq!(answer, Err(ConnectError::InvalidState));
    assert_eq!(opened(&mut n), [0, 0]);
    poor.full = false;
    n.poll(Instant::from_millis(2), &mut poor);
    assert_eq!(syns(&mut poor.port), 0);
}

#[test]
fn a_refused_accept_opens_nothing() {
    let mut port = Port::default();
    let mut n = host(&mut port, 2, false);
    let (_, set) = n.split();
    let mut gone = set.listen(80.into(), 1, &TCP, &TcpOptions::new()).unwrap();
    set.close_listener(&gone).unwrap();
    refused(
        &mut n,
        &mut port,
        |n| n.split().1.accept(&mut gone).map(|_| ()),
        AcceptError::InvalidHandle,
    );

    // The listener's client was reset, and its reset waits for the one place,
    // which another socket's reset has.
    let (mut n, mut port, [first]) = connected::<1>(2);
    let (_, set) = n.split();
    let mut listener = set.listen(80.into(), 1, &TCP, &TcpOptions::new()).unwrap();
    let row = set.tcp_at(1).unwrap();
    let mut far = Port::default();
    let mut client = net(&mut far, 3, [3; 32], 1, 0);
    let [from] = add(&mut client);
    let to = Endpoint::new(Address::V4([10, 0, 0, 1]), 80);
    connect(&mut client, from, to, ANY).unwrap();
    settle((&mut n, &mut port), (&mut client, &mut far), 2);
    assert_eq!(state(&mut n, row), State::Established);
    for h in [first, row] {
        n.split().1.tcp_mut().abort(h).unwrap();
    }
    listen(&mut n, first, 81.into()).unwrap();
    refused(
        &mut n,
        &mut port,
        |n| n.split().1.accept(&mut listener).map(|_| ()),
        AcceptError::InvalidState,
    );
}

/// A listener of two where there is one place: the first socket listened, and
/// is given up again with the call.
#[test]
fn a_listener_that_is_refused_halfway_leaves_no_socket() {
    let mut port = Port::default();
    let mut n = host(&mut port, 1, false);
    let (_, set) = n.split();
    let no = set.listen(80.into(), 2, &TCP, &TcpOptions::new());
    assert_eq!(no.err(), Some(OpenError::Full));
    assert_eq!(opened(&mut n), [0, 0]);
    // The place is free again, and the port as well.
    let (_, set) = n.split();
    set.listen(80.into(), 1, &TCP, &TcpOptions::new()).unwrap();
    n.poll(Instant::from_millis(1), &mut port);
    assert_eq!(port.tx.len(), 0);
}

/// Both sockets of a listener wait to send a reset, and there is one place for
/// it. The first can listen again and the second can't: `accept` says so, and
/// the first goes on as a socket of the listener.
#[test]
fn a_refused_accept_keeps_what_listens_again() {
    let mut port = Port::default();
    let mut n = host(&mut port, 2, false);
    let (_, set) = n.split();
    let mut listener = set.listen(80.into(), 2, &TCP, &TcpOptions::new()).unwrap();
    let rows = [0, 1].map(|row| set.tcp_at(row).unwrap());
    let mut far = Port::default();
    let mut client = net(&mut far, 3, [3; 32], 2, 0);
    let to = Endpoint::new(Address::V4([10, 0, 0, 1]), 80);
    for from in add::<2>(&mut client) {
        connect(&mut client, from, to, ANY).unwrap();
    }
    settle((&mut n, &mut port), (&mut client, &mut far), 1);
    for h in rows {
        assert_eq!(state(&mut n, h), State::Established);
        n.split().1.tcp_mut().abort(h).unwrap();
    }
    let set = n.split().1;
    let no = set.accept(&mut listener);
    assert_eq!(no, Err(AcceptError::InvalidState));
    assert_eq!(opened(&mut n), [1, 0]);
    assert_eq!(syns(&mut port), 0);
    // It is the listener's: closing that leaves neither.
    n.split().1.close_listener(&listener).unwrap();
    assert!(n.split().1.tcp_at(0).is_none() && n.split().1.tcp_at(1).is_none());
}
