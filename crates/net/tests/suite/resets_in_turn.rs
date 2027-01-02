//! The resets TCP owes and the segments of its connections go in turn, so
//! that neither holds the other back. The network can ask for a reset before
//! every poll (RFC 9293 section 3.5.2, group 1).

use super::accept_wire::{ACK, Host, ISS, RST, SYN, Wire, peer, read};
use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::Net;
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::Medium;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};

/// A SYN to a port nothing listens on.
fn stray() -> Vec<u8> {
    peer(9, 1, 0, SYN, 1000, b"")
}

/// The device takes one frame a poll, and one stray SYN comes before each.
#[test]
fn a_dial_goes_out_among_resets_on_a_slow_device() {
    let mut host = Host::new();
    let _stream = host.dial();
    let mut sent = Vec::new();
    for t in 0..20 {
        host.wire.rx.push(stray());
        host.wire.room = 1;
        sent.extend(host.poll(t).iter().map(|s| s.1.flags));
    }
    println!("{sent:?}");
    assert!(sent[..2].contains(&SYN), "{sent:?}");
}

/// The device refuses nothing. Before each poll come more stray SYNs than one
/// poll answers beside the datagrams the program sends to the host itself.
#[test]
fn a_dial_goes_out_among_resets_and_datagrams_inside() {
    const HOST: Address = Address::V4([10, 0, 0, 1]);
    let mut wire = Wire::new(Medium::Ip);
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .tcp_resets(200)
        .build(&mut wire, Time::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(HOST, 24).unwrap()]).unwrap();
    let sockets: Vec<_> = (0..10)
        .map(|i| {
            net.bind_udp(1000 + i, UdpBuffers::new(), UdpOptions::new())
                .unwrap()
        })
        .collect();
    let _stream = net
        .connect(
            Endpoint::new(Address::V4([10, 0, 0, 9]), 80),
            LocalPort::Any,
            TcpBuffers::new(),
            TcpOptions::new(),
        )
        .unwrap();
    let mut sent = Vec::new();
    for t in 0..20 {
        wire.rx.extend((0..100).map(|_| stray()));
        for i in 0..150 {
            // A socket whose queue is full has enough to send.
            let _ = net
                .udp_mut(&sockets[i % sockets.len()])
                .send_to(&[0; 5], (HOST, 2000));
        }
        net.poll(Time::from_millis(t), &mut wire);
        sent.extend(wire.tx.drain(..).filter_map(|p| read(&p)));
    }
    let resets = sent.iter().take_while(|s| s.1.flags != SYN).count();
    println!("{resets} resets before the SYN, of {} segments", sent.len());
    assert!(resets <= 1, "{resets} resets before the SYN");
}

/// Three connections always have text to send, and a reset is always owed: a
/// reset and a segment of a connection go in turn, and each connection has its
/// own.
#[test]
fn busy_connections_and_resets_go_in_turn() {
    let mut host = Host::new();
    let mut open: Vec<_> = (0..3).map(|_| host.open(0, 60_000)).collect();
    let mut sent = Vec::new();
    for t in 1..100 {
        for (stream, _, _) in &open {
            // A send buffer that is full has enough to send.
            let _ = host.net.tcp_mut(stream).send(&[7; 4096]);
        }
        host.wire.rx.push(stray());
        host.wire.room = 1;
        let segment = host.poll(t).pop().expect("one segment a poll");
        if segment.1.flags & RST != 0 {
            sent.push(None);
            continue;
        }
        let at = open.iter().position(|c| c.1 == segment.0).unwrap();
        open[at].2 = segment.1.seq + segment.1.text.len() as u32;
        let ack = peer(segment.0, ISS + 1, open[at].2, ACK, 60_000, b"");
        host.wire.rx.push(ack);
        sent.push(Some(at));
    }
    println!("{sent:?}");
    for two in sent.windows(2) {
        assert_ne!(two[0].is_none(), two[1].is_none(), "{sent:?}");
    }
    for six in sent.windows(6) {
        assert!((0..3).all(|at| six.contains(&Some(at))), "{sent:?}");
    }
}
