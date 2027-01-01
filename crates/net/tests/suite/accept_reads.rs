//! The native run beside `StackAccept.ReadsTrue`: what the calls that only
//! read answer, through every state of a connection.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{ACK, FIN, Host, ISS, RST, SYN, Wire, peer};
use core::time::Duration;
use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::Route;
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv6Address};
use fictionet_net::phy::Medium;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions, TcpStatus};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Net, TcpListener, TcpStream};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(8).bytes(8192);

const BUFFER: usize = 4096;

/// The status against the fields that `TcpStatusOf` gives for `state`: `closing` says that the user
/// closed, `unread` and `unacked` count octets.
#[track_caller]
fn check(status: &TcpStatus, state: State, closing: bool, unread: usize, unacked: usize) {
    println!("{status:?}");
    assert_eq!(status.state, state);
    let over = matches!(state, State::Closed);
    assert_eq!(status.is_open, !over && state != State::TimeWait);
    assert_eq!(status.is_listening, state == State::Listen);
    assert_eq!(status.is_active, status.is_open && state != State::Listen);
    let may_send = matches!(state, State::Established | State::CloseWait) && !closing;
    assert_eq!(status.may_send, may_send);
    assert_eq!(status.can_send, may_send && unacked < BUFFER);
    let takes = matches!(
        state,
        State::Established | State::FinWait1 | State::FinWait2
    );
    assert_eq!(status.may_recv, takes || unread > 0);
    assert_eq!((status.can_recv, status.recv_queue), (unread > 0, unread));
    assert_eq!(status.send_queue, if over { 0 } else { unacked });
    assert_eq!(
        (status.recv_capacity, status.send_capacity),
        (BUFFER, BUFFER)
    );
    let ends = !over && state != State::Listen;
    assert_eq!(
        (status.local.is_some(), status.remote.is_some()),
        (ends, ends)
    );
}

impl Host {
    #[track_caller]
    fn is(&self, stream: &TcpStream, state: State, closing: bool, unread: usize, unacked: usize) {
        check(
            &self.net.tcp(stream).status().unwrap(),
            state,
            closing,
            unread,
            unacked,
        );
    }

    fn comes(&mut self, at: u64, packet: Vec<u8>) -> usize {
        self.wire.rx.push(packet);
        self.poll(at).len()
    }
}

#[test]
fn accept_reads_a_connection_that_the_program_closes_first() {
    let mut host = Host::new();
    let stream = host.dial();
    host.is(&stream, State::SynSent, false, 0, 0);
    host.net.close(stream).unwrap();
    let (stream, port, nxt) = host.open(0, 60_000);
    host.is(&stream, State::Established, false, 0, 0);
    let status = host.net.tcp(&stream).status().unwrap();
    let (local, remote) = (status.local.unwrap(), status.remote.unwrap());
    assert_eq!(
        (local, remote),
        (
            Endpoint::new(Address::V4([10, 0, 0, 1]), port),
            Endpoint::new(Address::V4([10, 0, 0, 9]), 80)
        )
    );
    assert_eq!(status.listen.port, 0);

    host.comes(1, peer(port, ISS + 1, nxt, ACK, 60_000, b"hello"));
    host.is(&stream, State::Established, false, 5, 0);
    assert_eq!(host.net.tcp_mut(&stream).recv(&mut [0; 2]).unwrap(), 2);
    host.is(&stream, State::Established, false, 3, 0);
    assert_eq!(host.net.tcp_mut(&stream).recv(&mut [0; 9]).unwrap(), 3);

    assert_eq!(host.net.tcp_mut(&stream).send(b"abc").unwrap(), 3);
    host.is(&stream, State::Established, false, 0, 3);
    host.poll(2);
    host.is(&stream, State::Established, false, 0, 3);
    host.comes(3, peer(port, ISS + 6, nxt + 1, ACK, 60_000, b""));
    host.is(&stream, State::Established, false, 0, 2);
    host.comes(4, peer(port, ISS + 6, nxt + 3, ACK, 60_000, b""));
    assert_eq!(host.net.tcp_mut(&stream).send(&[7; 5000]).unwrap(), BUFFER);
    host.is(&stream, State::Established, false, 0, BUFFER);
    // The peer acknowledges what went.
    let mut end = nxt + 3;
    for t in 5..9 {
        for (_, segment) in host.poll(t) {
            end = end.max(segment.seq + segment.text.len() as u32);
        }
        host.wire
            .rx
            .push(peer(port, ISS + 6, end, ACK, 60_000, b""));
    }
    host.poll(9);
    assert_eq!(end, nxt + 3 + 4096);
    host.is(&stream, State::Established, false, 0, 0);

    host.net.tcp_mut(&stream).shutdown().unwrap();
    host.is(&stream, State::FinWait1, true, 0, 0);
    host.poll(10);
    host.is(&stream, State::FinWait1, true, 0, 0);
    let end = end + 1;
    host.comes(11, peer(port, ISS + 6, end, ACK, 60_000, b"late"));
    host.is(&stream, State::FinWait2, true, 4, 0);
    host.comes(12, peer(port, ISS + 10, end, FIN | ACK, 60_000, b""));
    host.is(&stream, State::TimeWait, true, 4, 0);
    host.poll(12 + 240_002);
    host.is(&stream, State::Closed, true, 4, 0);
    assert_eq!(host.net.tcp_mut(&stream).recv(&mut [0; 9]).unwrap(), 4);
    host.is(&stream, State::Closed, true, 0, 0);
}

/// The FINs cross, before and after ours went.
#[test]
fn accept_reads_a_simultaneous_close() {
    for sent in [true, false] {
        let mut host = Host::new();
        let (stream, port, nxt) = host.open(0, 60_000);
        host.net.tcp_mut(&stream).shutdown().unwrap();
        if sent {
            host.poll(1);
        }
        host.comes(2, peer(port, ISS + 1, nxt, FIN | ACK, 60_000, b""));
        host.is(&stream, State::Closing, true, 0, 0);
        host.comes(3, peer(port, ISS + 2, nxt + 1, ACK, 60_000, b""));
        host.is(&stream, State::TimeWait, true, 0, 0);
    }
}

#[test]
fn accept_reads_a_connection_that_the_peer_ends() {
    let mut host = Host::new();
    let (stream, port, nxt) = host.open(0, 60_000);
    host.comes(1, peer(port, ISS + 1, nxt, FIN | ACK, 60_000, b"bye"));
    host.is(&stream, State::CloseWait, false, 3, 0);
    host.net.tcp_mut(&stream).send(b"ok").unwrap();
    host.is(&stream, State::CloseWait, false, 3, 2);
    host.net.tcp_mut(&stream).shutdown().unwrap();
    host.is(&stream, State::CloseWait, true, 3, 2);
    host.poll(2);
    host.is(&stream, State::LastAck, true, 3, 2);
    host.comes(3, peer(port, ISS + 5, nxt + 3, ACK, 60_000, b""));
    host.is(&stream, State::Closed, true, 3, 0);

    let (stream, port, nxt) = host.open(4, 60_000);
    host.comes(5, peer(port, ISS + 1, nxt, ACK, 60_000, b"data"));
    host.comes(6, peer(port, ISS + 5, nxt, RST, 0, b""));
    let left = host.net.tcp(&stream).status().unwrap().recv_queue;
    println!("octets to read after a reset: {left}");
    host.is(&stream, State::Closed, false, left, 0);
    assert_eq!(
        host.net.tcp_mut(&stream).recv(&mut [0; 9]).unwrap_or(0),
        left
    );
}

fn listener_status(host: &Host, listener: &TcpListener) -> TcpStatus {
    host.net.listener(listener).status().unwrap().unwrap()
}

#[test]
fn accept_reads_a_listener() {
    let mut host = Host::new();
    let ours = Endpoint::new(Address::V4([10, 0, 0, 1]), 7000);
    let mut listener = host.net.listen(ours, 1, TCP, TcpOptions::new()).unwrap();

    check(
        &listener_status(&host, &listener),
        State::Listen,
        false,
        0,
        0,
    );
    assert_eq!(listener_status(&host, &listener).listen.port, 7000);
    host.wire.rx.push(peer(7000, ISS, 0, SYN, 60_000, b""));
    let nxt = host.poll(1)[0].1.seq.wrapping_add(1);
    check(
        &listener_status(&host, &listener),
        State::SynReceived,
        false,
        0,
        0,
    );
    host.comes(2, peer(7000, ISS + 1, nxt, ACK, 60_000, b""));
    check(
        &listener_status(&host, &listener),
        State::Established,
        false,
        0,
        0,
    );
    let stream = host.net.accept(&mut listener).unwrap().unwrap();
    host.is(&stream, State::Established, false, 0, 0);
    let listen = host.net.tcp(&stream).status().unwrap().listen;
    assert_eq!((listen.port, listen.address.is_some()), (7000, true));
    check(
        &listener_status(&host, &listener),
        State::Listen,
        false,
        0,
        0,
    );
}

#[test]
fn accept_reads_options() {
    let mut host = Host::new();
    let (stream, ..) = host.open(0, 60_000);
    let new = host.net.tcp(&stream).options().unwrap();
    assert_eq!(new.get_ack_delay(), Some(Duration::from_millis(10)));
    assert!(new.get_nagle() && !new.get_timestamps() && new.get_tos() == 0);
    assert!(
        new.get_timeout().is_none()
            && new.get_keep_alive().is_none()
            && new.get_hop_limit().is_none()
    );
    for micros in [
        None,
        Some(0),
        Some(999),
        Some(1000),
        Some(7_654_321),
        Some(u64::MAX),
    ] {
        let wait = micros.map(Duration::from_micros);
        let asked = new
            .timeout(wait)
            .keep_alive(wait)
            .ack_delay(wait)
            .nagle(false)
            .hop_limit(Some(9))
            .tos(4);
        host.net.tcp_mut(&stream).set_options(asked).unwrap();
        let read = host.net.tcp(&stream).options().unwrap();
        println!("{micros:?}: {read:?}");
        let whole =
            |d: Option<Duration>| d.map_or(u64::MAX, |d| d.as_micros().div_ceil(1000) as u64);
        assert_eq!(
            whole(read.get_timeout()),
            whole(wait),
            "timeout of {micros:?}"
        );
        assert_eq!(
            whole(read.get_keep_alive()),
            whole(wait),
            "keep-alive of {micros:?}"
        );
        let delay = |d: Option<Duration>| d.map_or(0, |d| d.as_micros().div_ceil(1000) as u64);
        assert_eq!(delay(read.get_ack_delay()), delay(wait).min(200));
        assert_eq!(
            (read.get_nagle(), read.get_hop_limit(), read.get_tos()),
            (false, Some(9), 4)
        );
    }
}

#[test]
fn accept_reads_a_udp_socket() {
    let mut host = Host::new();
    let to = Endpoint::new(Address::V4([10, 0, 0, 9]), 53);
    let socket = host.net.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    let status = |host: &Host| host.net.udp(&socket).status().unwrap();
    let new = status(&host);
    assert!(new.is_open && new.can_send && !new.can_recv);
    assert_eq!(
        (new.endpoint.port, new.endpoint.address.is_none()),
        (5000, true)
    );
    assert_eq!((new.packet_recv_capacity, new.packet_send_capacity), (8, 8));
    assert_eq!(
        (new.payload_recv_capacity, new.payload_send_capacity),
        (8192, 8192)
    );
    for n in 1..=8 {
        host.net.udp_mut(&socket).send_to(b"seven o", to).unwrap();
        let now = status(&host);
        assert_eq!((now.send_queue, now.can_send), (7 * n, n < 8));
    }
    host.poll(1);
    assert_eq!(
        (status(&host).send_queue, status(&host).can_send),
        (0, true)
    );
}

/// The source the host chooses is the one its packets leave from: of two
/// networks that hold the destination, the address on the longer prefix
/// (RFC 1122 section 3.3.4.3; Linux takes the source of the route it
/// selects).
#[test]
fn accept_reads_the_source_its_packets_leave_from() {
    let mut wire = Wire::new(Medium::Ip);
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .tcp_capacity(1)
        .udp_capacity(1)
        .build(&mut wire, Time::from_millis(0))
        .unwrap();
    let (wide, narrow) = (Address::V4([10, 0, 0, 1]), Address::V4([10, 1, 0, 1]));
    let given = [(wide, 8), (narrow, 16)].map(|(a, n)| Cidr::new(a, n).unwrap());
    net.set_ip_addrs(&given).unwrap();
    let peer = Address::V4([10, 1, 0, 5]);
    assert_eq!(net.source_address(peer), Some(narrow));
    let socket = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
    net.udp_mut(&socket)
        .send_to(b"data", Endpoint::new(peer, 9))
        .unwrap();
    let _stream = net
        .connect(
            Endpoint::new(peer, 80),
            LocalPort::Any,
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    net.poll(Time::from_millis(1), &mut wire);
    let sources: Vec<&[u8]> = wire.tx.iter().map(|packet| &packet[12..16]).collect();
    assert_eq!(sources, [[10, 1, 0, 1]; 2], "the datagram and the SYN");
}

#[test]
fn accept_reads_settings() {
    for medium in [Medium::Ethernet, Medium::Ip] {
        let mac = |n| HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, n]));
        let hardware = if medium == Medium::Ethernet {
            mac(1)
        } else {
            HardwareAddress::Ip
        };
        let mut wire = Wire::new(medium);
        let mut net = Net::builder(hardware, super::secrets_of(1, 1))
            .tcp_capacity(1)
            .udp_capacity(1)
            .build(&mut wire, Time::from_millis(0))
            .unwrap();
        assert_eq!(net.hardware_addr(), hardware);
        assert_eq!(
            net.set_hardware_addr(mac(2)).is_ok(),
            medium == Medium::Ethernet
        );
        assert_eq!(
            net.hardware_addr(),
            if medium == Medium::Ethernet {
                mac(2)
            } else {
                hardware
            }
        );

        assert!(!net.any_ip());
        net.set_any_ip(true);
        assert!(net.any_ip());
        net.set_any_ip(false);
        assert!(!net.any_ip());
        net.set_receive_limit(1234);
        assert_eq!(net.receive_limit(), 1234);
        assert_eq!(net.reassembly_timeout(), Duration::from_millis(60_000));
        for (asked, read) in [(5_999_999, 6000), (0, 6000), (1001, 2), (999, 1)] {
            let set = net.set_reassembly_timeout(Duration::from_micros(asked));
            assert_eq!(set.is_ok(), asked != 0);
            assert_eq!(net.reassembly_timeout(), Duration::from_millis(read));
        }

        let four = |n| Address::V4([10, 0, n, 1]);
        let six = |n| Address::from(Ipv6Address::new(0x2001, 0xdb8, n, 0, 0, 0, 0, 1));
        let given = [(four(2), 24), (six(1), 64), (four(1), 24), (six(2), 64)]
            .map(|(a, n)| Cidr::new(a, n).unwrap());
        assert!(net.ip_addrs().is_empty());
        assert_eq!(net.source_address(four(1)), None);
        net.set_ip_addrs(&given).unwrap();
        assert_eq!(net.ip_addrs(), given);
        assert!(
            net.set_ip_addrs(&[Cidr::new(Address::V4([224, 0, 0, 1]), 4).unwrap()])
                .is_err()
        );
        assert_eq!(net.ip_addrs(), given);
        let source = |last| net.source_address(Address::V4([10, 0, last, 77]));
        assert_eq!((source(1), source(2)), (Some(four(1)), Some(four(2))));
        assert!(source(3).is_some());

        let routes = [
            Route::new_ipv4_gateway([10, 0, 2, 254].into()),
            Route::new_ipv6_gateway(Ipv6Address::new(0x2001, 0xdb8, 1, 0, 0, 0, 0, 9)),
            Route::new_ipv4_gateway([10, 0, 1, 254].into()),
        ];
        net.set_routes(&routes).unwrap();
        assert_eq!(&net.routes()[..], &routes);
        assert!(net.set_routes(&[routes[0]; 9]).is_err());
        net.set_ip_addrs(&given[..2]).unwrap();
        assert_eq!(&net.routes()[..], &routes);

        let group = Address::V4([224, 1, 1, 1]);
        assert!(!net.has_multicast_group(group));
        assert!(net.join_multicast_group(group).is_ok() && net.has_multicast_group(group));
        assert!(!net.has_multicast_group(Address::V4([224, 1, 1, 2])));
        assert!(net.leave_multicast_group(group).is_ok() && !net.has_multicast_group(group));
    }
}
