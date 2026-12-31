//! The native run beside `NetAccept.SocketCallsMeet`: what a program reads and sets of a
//! socket, each arm of each call, and after each that no other socket changed.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::allocator::{FullNet, build_full};
use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{HardwareAddress, Ipv6Address};
use fictionet_net::error::{
    BindError, BootstrapError, BootstrapRefusal, CloseError, InvalidHandle, ListenError,
    OptionsError, RecvError, UdpOptionsError,
};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, TcpListener, TcpStream, UdpMetadata, UdpSocket};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

/// A device of bare IP packets, with what waits to be read and what was sent.
#[derive(Default)]
pub(super) struct Wire {
    pub(super) rx: Vec<Vec<u8>>,
    pub(super) tx: Vec<Vec<u8>>,
    frame: Vec<u8>,
}

impl Device for Wire {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        if self.rx.is_empty() {
            return None;
        }
        self.frame = self.rx.remove(0);
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.tx.push(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

/// The Internet checksum of `octets`, an even number of them.
fn sum(octets: &[u8]) -> u16 {
    let mut total: u32 = octets
        .chunks(2)
        .map(|p| u32::from(p[0]) << 8 | u32::from(p[1]))
        .sum();
    while total > 0xffff {
        total = (total & 0xffff) + (total >> 16);
    }
    !(total as u16)
}

const RST: u8 = 4;
const FIN: u8 = 1;

pub(super) const fn v4(last: u8) -> Address {
    Address::V4([10, 0, 0, last])
}

pub(super) fn host(last: u8) -> (FullNet, Wire) {
    let mut wire = Wire::default();
    let mut net = build_full(
        Net::builder(
            HardwareAddress::Ip,
            super::secrets_of(u64::from(last), last),
        )
        .tcp_capacity(3)
        .udp_capacity(3),
        &mut wire,
    );
    net.set_ip_addrs(&[Cidr::new(v4(last), 24).unwrap()])
        .unwrap();
    (net, wire)
}

/// Host 1 dials host 2; both have a UDP socket nothing here touches.
pub(super) struct World {
    pub(super) a: FullNet,
    pub(super) wa: Wire,
    pub(super) b: FullNet,
    pub(super) wb: Wire,
    pub(super) client: TcpStream,
    pub(super) listener: TcpListener,
    pub(super) others: (UdpSocket, UdpSocket),
}

impl World {
    pub(super) fn new() -> Self {
        let ((mut a, wa), (mut b, wb)) = (host(1), host(2));
        let listener = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
        let client = a
            .connect(Endpoint::new(v4(2), 80), 4000, TCP, TcpOptions::new())
            .unwrap();
        let others = (
            a.bind_udp(9, UDP, UdpOptions::new()).unwrap(),
            b.bind_udp(9, UDP, UdpOptions::new()).unwrap(),
        );
        Self {
            a,
            wa,
            b,
            wb,
            client,
            listener,
            others,
        }
    }

    /// Polls both hosts until neither sends, and gives what host 1 and host 2 sent.
    pub(super) fn settle(&mut self, ms: i64) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
        let (mut from_a, mut from_b) = (Vec::new(), Vec::new());
        for _ in 0..64 {
            self.a.poll(Instant::from_millis(ms), &mut self.wa);
            self.b.poll(Instant::from_millis(ms), &mut self.wb);
            if self.wa.tx.is_empty() && self.wb.tx.is_empty() {
                return (from_a, from_b);
            }
            from_a.extend(self.wa.tx.clone());
            from_b.extend(self.wb.tx.clone());
            self.wb.rx.append(&mut self.wa.tx);
            self.wa.rx.append(&mut self.wb.tx);
        }
        panic!("the link never emptied");
    }
}

/// All a program can read of the two sockets beside the one a call is on.
fn rest(a: &FullNet, b: &FullNet, others: &(UdpSocket, UdpSocket)) -> String {
    format!(
        "{:?} {:?} {:?} {:?}",
        a.udp(&others.0).status(),
        a.udp(&others.0).options(),
        b.udp(&others.1).status(),
        b.udp(&others.1).options()
    )
}

/// A stream and a UDP socket of another network, in rows host 1 has no socket in.
pub(super) fn strangers() -> (TcpStream, UdpSocket) {
    let (mut other, _) = host(3);
    let mut streams = Vec::new();
    let mut sockets = Vec::new();
    for port in 1..=3 {
        streams.push(
            other
                .connect(Endpoint::new(v4(2), 80), port, TCP, TcpOptions::new())
                .unwrap(),
        );
        sockets.push(other.bind_udp(port, UDP, UdpOptions::new()).unwrap());
    }
    (streams.pop().unwrap(), sockets.pop().unwrap())
}

fn flags(frames: &[Vec<u8>]) -> Vec<u8> {
    frames
        .iter()
        .filter(|f| f[9] == 6)
        .map(|f| f[33] & 0x3f)
        .collect()
}

/// The ICMP message that says the network of the packet `about` cannot be reached.
fn unreachable(about: &[u8]) -> Vec<u8> {
    let mut icmp = vec![3, 0, 0, 0, 0, 0, 0, 0];
    icmp.extend(&about[..28]);
    let check = sum(&icmp);
    icmp[2..4].copy_from_slice(&check.to_be_bytes());
    let mut p = vec![0x45, 0, 0, 20 + icmp.len() as u8, 0, 0, 0, 0, 64, 1, 0, 0];
    p.extend([10, 0, 0, 2, 10, 0, 0, 1]);
    let check = sum(&p);
    p[10..12].copy_from_slice(&check.to_be_bytes());
    p.extend(icmp);
    p
}

#[test]
fn accept_socket_calls_of_a_stream() {
    let mut w = World::new();
    let before = rest(&w.a, &w.b, &w.others);
    assert_eq!(
        w.a.tcp(&w.client).status().unwrap().state,
        State::SynSent,
        "it asks"
    );
    w.settle(1);
    let status = w.a.tcp(&w.client).status().unwrap();
    assert_eq!(status.state, State::Established);
    assert_eq!(status.local.unwrap().port, 4000);
    assert_eq!(status.remote.unwrap().port, 80);

    let mut options = w.a.tcp(&w.client).options().unwrap();
    options = options.nagle(!options.get_nagle()).hop_limit(Some(7));
    w.a.tcp_mut(&w.client).set_options(options).unwrap();
    let kept = format!("{:?}", w.a.tcp(&w.client).options().unwrap());
    assert_eq!(kept, format!("{options:?}"));
    options = options.hop_limit(Some(0));
    assert_eq!(
        w.a.tcp_mut(&w.client).set_options(options),
        Err(OptionsError::InvalidOption)
    );
    assert_eq!(
        kept,
        format!("{:?}", w.a.tcp(&w.client).options().unwrap()),
        "a refusal changes nothing"
    );

    // Its data goes with that hop limit. An ICMP error about it is told once, and is no end.
    w.a.tcp_mut(&w.client).send(b"hello").unwrap();
    assert_eq!(w.a.tcp_mut(&w.client).take_error(), Ok(None));
    w.a.poll(Instant::from_millis(2), &mut w.wa);
    let sent = std::mem::take(&mut w.wa.tx);
    assert_eq!(sent[0][8], 7);
    w.wa.rx.push(unreachable(&sent[0]));
    w.a.poll(Instant::from_millis(3), &mut w.wa);
    assert!(w.a.tcp_mut(&w.client).take_error().unwrap().is_some());
    assert_eq!(w.a.tcp_mut(&w.client).take_error(), Ok(None));
    assert_eq!(
        w.a.tcp(&w.client).status().unwrap().state,
        State::Established
    );
    assert_eq!(w.a.tcp_mut(&w.client).take_abandoned(), Ok(0));
    w.wb.rx.extend(sent);

    // shutdown: the octets, the FIN, and what the peer says is still read.
    w.a.tcp_mut(&w.client).send(b" all").unwrap();
    w.a.tcp_mut(&w.client).shutdown().unwrap();
    let (from_a, _) = w.settle(4);
    assert_eq!(flags(&from_a).iter().filter(|f| **f & FIN != 0).count(), 1);
    let mut server = w.b.accept(&mut w.listener).unwrap().unwrap();
    let mut text = [0; 16];
    assert_eq!(w.b.tcp_mut(&server).recv(&mut text), Ok(9));
    assert_eq!(&text[..9], b"hello all");
    assert_eq!(
        w.b.tcp_mut(&server).recv(&mut text),
        Err(RecvError::Finished)
    );
    w.b.tcp_mut(&server).send(b"yes").unwrap();
    w.settle(5);
    assert_eq!(w.a.tcp_mut(&w.client).recv(&mut text), Ok(3));

    // abort: a reset goes, and the row is free.
    w.b.tcp_mut(&server).send(b"lost").unwrap();
    w.a.abort(w.client).unwrap();
    w.a.poll(Instant::from_millis(6), &mut w.wa);
    let sent = std::mem::take(&mut w.wa.tx);
    assert_eq!(flags(&sent).iter().filter(|f| **f & RST != 0).count(), 1);
    w.wb.rx.extend(sent);
    w.b.poll(Instant::from_millis(6), &mut w.wb);
    assert_eq!(w.b.tcp(&server).status().unwrap().state, State::Closed);
    for port in 1..=3 {
        let _ =
            w.a.connect(Endpoint::new(v4(2), 81), port, TCP, TcpOptions::new())
                .unwrap();
    }

    // A handle that names no socket, for every call.
    let (mut empty, _) = host(5);
    server = {
        let gone = Err(InvalidHandle);
        assert_eq!(empty.tcp(&server).status().map(|_| ()), gone);
        assert_eq!(empty.tcp(&server).options().map(|_| ()), gone);
        assert_eq!(
            empty.tcp_mut(&server).set_options(options),
            Err(OptionsError::InvalidHandle)
        );
        assert_eq!(
            empty.tcp_mut(&server).shutdown(),
            Err(CloseError::InvalidHandle)
        );
        assert_eq!(empty.tcp_mut(&server).take_error().map(|_| ()), gone);
        assert_eq!(empty.tcp_mut(&server).take_abandoned().map(|_| ()), gone);
        let refused = empty.abort(server).unwrap_err();
        assert_eq!(refused.error(), InvalidHandle);
        refused.into_socket()
    };
    w.b.abort(server).unwrap();
    assert_eq!(
        before,
        rest(&w.a, &w.b, &w.others),
        "no other socket changed"
    );
}

#[test]
fn accept_socket_calls_of_a_listener() {
    let mut w = World::new();
    let before = rest(&w.a, &w.b, &w.others);
    let listens = |w: &World| w.b.listener(&w.listener).is_listening();
    assert_eq!(listens(&w), Ok(true));
    let state = |w: &World| w.b.listener(&w.listener).status().unwrap().map(|s| s.state);
    assert_eq!(state(&w), Some(State::Listen));
    let mut options =
        w.b.listener(&w.listener)
            .options()
            .unwrap()
            .hop_limit(Some(9));
    w.b.listener_mut(&mut w.listener)
        .set_options(options)
        .unwrap();
    options = options.hop_limit(Some(0));
    assert_eq!(
        w.b.listener_mut(&mut w.listener).set_options(options),
        Err(OptionsError::InvalidOption)
    );
    assert_eq!(
        w.b.listener(&w.listener).options().unwrap().get_hop_limit(),
        Some(9)
    );

    // The SYN is in, and its answer goes with the options set.
    w.a.poll(Instant::from_millis(1), &mut w.wa);
    w.wb.rx.append(&mut w.wa.tx);
    w.b.poll(Instant::from_millis(1), &mut w.wb);
    assert_eq!(state(&w), Some(State::SynReceived));
    assert_eq!(listens(&w), Ok(true));
    assert_eq!(w.wb.tx[0][8], 9);
    options = options.hop_limit(Some(11));
    w.b.listener_mut(&mut w.listener)
        .set_options(options)
        .unwrap();
    w.wa.rx.append(&mut w.wb.tx);
    w.settle(2);
    assert_eq!(state(&w), Some(State::Established));
    assert_eq!(listens(&w), Ok(false), "a connection waits in its row");

    // With the other rows taken, the listener has none after an accept.
    let taken = [81, 82].map(|port| w.b.listen(port, 1, TCP, TcpOptions::new()).unwrap());
    let server = w.b.accept(&mut w.listener).unwrap().unwrap();
    assert_eq!(
        w.b.tcp(&server).options().unwrap().get_hop_limit(),
        Some(11),
        "it started with them"
    );
    assert_eq!(state(&w), None);
    assert_eq!(listens(&w), Ok(false));
    options = options.hop_limit(Some(0));
    assert_eq!(
        w.b.listener_mut(&mut w.listener).set_options(options),
        Err(OptionsError::InvalidOption)
    );
    assert_eq!(
        w.b.listener(&w.listener).options().unwrap().get_hop_limit(),
        Some(11)
    );
    options = options.hop_limit(Some(13));
    w.b.listener_mut(&mut w.listener)
        .set_options(options)
        .unwrap();
    assert_eq!(
        w.b.listener(&w.listener).options().unwrap().get_hop_limit(),
        Some(13)
    );
    assert_eq!(
        w.b.tcp(&server).options().unwrap().get_hop_limit(),
        Some(11),
        "the one it gave keeps its own"
    );
    let given = format!("{:?}", w.b.tcp(&server).status());
    let World { mut b, .. } = {
        let again = w.b.listen(83, 1, TCP, TcpOptions::new());
        assert_eq!(again.err(), Some(ListenError::Full));
        assert_eq!(
            before,
            rest(&w.a, &w.b, &w.others),
            "no other socket changed"
        );
        w
    };
    assert_eq!(given, format!("{:?}", b.tcp(&server).status()));

    // A listener whose row names no socket.
    let [first, mut second] = taken;
    let (mut empty, _) = host(5);
    let gone = Err(InvalidHandle);
    assert_eq!(empty.listener(&second).status().map(|_| ()), gone);
    assert_eq!(empty.listener(&second).is_listening().map(|_| ()), gone);
    assert_eq!(empty.listener(&second).options().map(|_| ()), gone);
    assert_eq!(
        empty.listener_mut(&mut second).set_options(options),
        Err(OptionsError::InvalidHandle)
    );
    let refused = empty.abort(second).unwrap_err();
    assert_eq!(refused.error(), InvalidHandle);
    b.abort(refused.into_socket()).unwrap();
    b.abort(first).unwrap();
    assert!(
        b.listen(84, 1, TCP, TcpOptions::new()).is_ok(),
        "the row is free"
    );
}

#[test]
fn accept_socket_calls_abort_of_a_listener() {
    // One that waits for a row: nothing is reset, and the row it waits for goes to no one.
    let mut w = World::new();
    w.settle(1);
    let taken = [81, 82].map(|port| w.b.listen(port, 1, TCP, TcpOptions::new()).unwrap());
    let server = w.b.accept(&mut w.listener).unwrap().unwrap();
    assert_eq!(
        w.b.listener(&w.listener).status().map(|s| s.is_none()),
        Ok(true)
    );
    w.b.abort(w.listener).unwrap();
    w.b.poll(Instant::from_millis(2), &mut w.wb);
    assert!(w.wb.tx.is_empty());
    assert_eq!(w.b.tcp(&server).status().unwrap().state, State::Established);
    drop(taken);

    // One that takes a connection: its peer gets a reset.
    let mut w = World::new();
    w.a.poll(Instant::from_millis(1), &mut w.wa);
    w.wb.rx.append(&mut w.wa.tx);
    w.b.poll(Instant::from_millis(1), &mut w.wb);
    w.wb.tx.clear();
    w.b.abort(w.listener).unwrap();
    w.b.poll(Instant::from_millis(2), &mut w.wb);
    assert_eq!(flags(&w.wb.tx).iter().filter(|f| **f & RST != 0).count(), 1);
}

#[test]
fn accept_socket_calls_of_udp() {
    let mut w = World::new();
    let socket = w.a.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    let before = rest(&w.a, &w.b, &w.others);
    assert_eq!(w.a.udp(&socket).status().unwrap().endpoint.port, 5000);
    let mut options = w.a.udp(&socket).options().unwrap().hop_limit(Some(3));
    w.a.udp_mut(&socket).set_options(options).unwrap();
    options = options.hop_limit(Some(0));
    assert_eq!(
        w.a.udp_mut(&socket).set_options(options),
        Err(UdpOptionsError::InvalidOption)
    );
    assert_eq!(w.a.udp(&socket).options().unwrap().get_hop_limit(), Some(3));
    assert_eq!(w.a.udp_mut(&socket).take_error(), Ok(None));
    w.a.udp_mut(&socket).send_to(b"x", (v4(2), 7)).unwrap();
    let (from_a, _) = w.settle(1);
    let sent = from_a.iter().find(|f| f[9] == 17).unwrap();
    assert_eq!(sent[8], 3);
    assert!(w.a.udp_mut(&socket).take_error().unwrap().is_some());
    assert_eq!(w.a.udp_mut(&socket).take_error(), Ok(None));
    assert_eq!(
        before,
        rest(&w.a, &w.b, &w.others),
        "no other socket changed"
    );

    let (_, stranger) = strangers();
    let gone = Err(InvalidHandle);
    assert_eq!(w.a.udp(&stranger).status().map(|_| ()), gone);
    assert_eq!(w.a.udp(&stranger).options().map(|_| ()), gone);
    assert_eq!(
        w.a.udp_mut(&stranger).set_options(options),
        Err(UdpOptionsError::InvalidHandle)
    );
    assert_eq!(w.a.udp_mut(&stranger).take_error().map(|_| ()), gone);

    // The addresses of a datagram read back as they were given.
    for local in [
        None,
        Some(v4(1)),
        Some(Address::from(Ipv6Address::new(1, 2, 3, 4, 5, 6, 7, 8))),
    ] {
        for remote in [
            v4(2),
            Address::from(Ipv6Address::new(8, 7, 6, 5, 4, 3, 2, 1)),
        ] {
            let to = UdpMetadata::new(Endpoint::new(remote, 513), local);
            assert_eq!(to.endpoint(), Endpoint::new(remote, 513));
            assert_eq!(to.local_address(), local);
        }
    }
}

#[test]
fn accept_socket_calls_bootstrap() {
    // A network not built for it.
    let (mut plain, _) = host(1);
    let socket = plain.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let refused = plain.start_bootstrap(socket).unwrap_err();
    assert_eq!(
        refused.error(),
        BootstrapError::Refused(BootstrapRefusal::NotAcquiring)
    );
    let socket = refused.into_socket();
    assert_eq!(plain.udp(&socket).status().unwrap().endpoint.port, 68);

    let mut wire = Wire::default();
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .acquiring()
        .build(&mut wire, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(v4(1), 24).unwrap()]).unwrap();

    // One bound to an address.
    let bound = net.bind_udp((v4(1), 68), UDP, UdpOptions::new()).unwrap();
    let refused = net.start_bootstrap(bound).unwrap_err();
    assert_eq!(
        refused.error(),
        BootstrapError::Refused(BootstrapRefusal::NotAnyIpv4)
    );
    let bound = refused.into_socket();

    // No second socket gets the port beside it, so no program is told `PortShared` or `NotBound`.
    assert_eq!(
        net.bind_udp(68, UDP, UdpOptions::new()).err(),
        Some(BindError::InUse)
    );
    net.close(bound).unwrap();
    let any = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    assert_eq!(
        net.bind_udp((v4(1), 68), UDP, UdpOptions::new()).err(),
        Some(BindError::InUse)
    );

    // It is given, sends from no address to every host, and is an ordinary socket after.
    let boot = net.start_bootstrap(any).unwrap();
    net.send_broadcast(&boot, 67, b"discover").unwrap();
    net.poll(Instant::from_millis(1), &mut wire);
    assert_eq!(wire.tx[0][12..20], [0, 0, 0, 0, 255, 255, 255, 255]);
    let socket = net.end_bootstrap(boot).unwrap();
    assert_eq!(net.udp(&socket).status().unwrap().endpoint.port, 68);

    // Handles that name no socket.
    let (_, stranger) = strangers();
    let refused = net.start_bootstrap(stranger).unwrap_err();
    assert_eq!(refused.error(), BootstrapError::InvalidHandle);
    let boot = net.start_bootstrap(socket).unwrap();
    let (mut empty, _) = host(5);
    let refused = empty.end_bootstrap(boot).unwrap_err();
    assert_eq!(refused.error(), InvalidHandle);
    let socket = net.end_bootstrap(refused.into_socket()).unwrap();
    net.close(socket).unwrap();
}

/// "error: connection does not exist" (RFC 9293 3.10.4, CLOSED).
#[test]
fn accept_socket_calls_shutdown_of_no_connection() {
    let mut w = World::new();
    let refused =
        w.a.connect(
            Endpoint::new(v4(2), 81),
            LocalPort::Any,
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    w.settle(1);
    let before = rest(&w.a, &w.b, &w.others);
    let none = Err(CloseError::InvalidState);
    assert_eq!(w.a.tcp_mut(&refused).shutdown(), none);
    assert_eq!(rest(&w.a, &w.b, &w.others), before);
}
