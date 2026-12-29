//! The native run beside `ControlFramesWrong.lean` and the clause of a refused CLOSE: the
//! answers to datagrams for closed ports, octet by octet, and what a close of no connection says.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{ACK, Host, ISS, RST, Wire, peer, sum};
use fictionet_core::{Address, Cidr};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::error::CloseError;
use fictionet_net::phy::Medium;
use fictionet_net::time::Instant;
use fictionet_net::{Limits, Net};

const HOST: [u8; 4] = [10, 0, 0, 1];
const HOST_MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];

/// A UDP datagram of 10.0.0.`last` for a port that is closed.
fn asks(last: u8, text: &[u8]) -> Vec<u8> {
    let from = [10, 0, 0, last];
    let len = 8 + text.len() as u16;
    let mut udp = vec![0x9c, last, 0, 9];
    udp.extend(len.to_be_bytes());
    udp.extend([0, 0]);
    udp.extend(text);
    let check = sum(&[&from, &HOST, &[0, 17], &len.to_be_bytes(), &udp]);
    udp[6..8].copy_from_slice(&check.to_be_bytes());
    let mut p = vec![0x45, 0];
    p.extend((20 + len).to_be_bytes());
    p.extend([0, last, 0, 0, 64, 17, 0, 0]);
    p.extend(from);
    p.extend(HOST);
    let check = sum(&[&p]);
    p[10..12].copy_from_slice(&check.to_be_bytes());
    p.extend(udp);
    p
}

/// `packet` is the Port Unreachable for `asked` (RFC 792, RFC 1122 3.2.2).
fn answers(packet: &[u8], asked: &[u8]) {
    assert_eq!(packet[0], 0x45);
    assert_eq!(
        usize::from(u16::from_be_bytes([packet[2], packet[3]])),
        packet.len()
    );
    assert_eq!(packet[9], 1);
    assert_eq!(sum(&[&packet[..20]]), 0);
    assert_eq!(packet[12..16], HOST);
    assert_eq!(packet[16..20], asked[12..16]);
    let icmp = &packet[20..];
    assert_eq!(sum(&[icmp]), 0);
    assert_eq!((icmp[0], icmp[1]), (3, 3));
    assert_eq!(icmp[4..8], [0; 4]);
    assert!(icmp.len() >= 8 + 28 && asked.starts_with(&icmp[8..]));
}

#[test]
fn accept_control_answers_in_the_order_they_were_owed() {
    let mut host = Host::new();
    let asked: Vec<_> = [9, 8, 7].map(|last| asks(last, &[last; 40])).into();
    host.wire.rx.extend(asked.clone());
    host.net.poll(Instant::from_millis(1), &mut host.wire);
    assert_eq!(host.wire.tx.len(), 3);
    for (packet, asked) in host.wire.tx.iter().zip(&asked) {
        answers(packet, asked);
    }
}

#[test]
fn accept_control_answers_go_to_their_sender() {
    let mut wire = Wire::new(Medium::Ethernet);
    let mut net = Net::builder(
        HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)),
        super::secrets_of(1, 1),
        Limits::new()
            .tcp_sockets(1)
            .tcp_receive_bytes(1024)
            .tcp_send_bytes(1024)
            .udp_sockets(1)
            .udp_datagrams(1)
            .udp_queue_bytes(1500),
    )
    .build(&mut wire, Instant::ZERO)
    .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
        .unwrap();
    let mac = |last| [2, 0, 0, 0, 0, last];
    let frame = |to: [u8; 6], from: [u8; 6], kind: [u8; 2], body: &[u8]| {
        [&to[..], &from, &kind, body].concat()
    };
    for last in [9, 8] {
        let asked = asks(last, b"anyone?");
        wire.rx.push(frame(HOST_MAC, mac(last), [8, 0], &asked));
    }
    let mut got = Vec::new();
    for t in 1..20 {
        net.poll(Instant::from_millis(t), &mut wire);
        for sent in wire.tx.split_off(0) {
            if sent[12..14] == [8, 0] {
                got.push(sent);
            } else if sent[12..14] == [8, 6] && sent[20..22] == [0, 1] && sent[38..41] == [10, 0, 0]
            {
                let last = sent[41];
                let mut body = vec![0, 1, 8, 0, 6, 4, 0, 2];
                body.extend(mac(last));
                body.extend([10, 0, 0, last]);
                body.extend(HOST_MAC);
                body.extend(HOST);
                if last != 1 {
                    wire.rx.push(frame(HOST_MAC, mac(last), [8, 6], &body));
                }
            }
        }
    }
    assert_eq!(got.len(), 2, "an answer for each");
    for sent in got {
        let last = sent[33];
        assert_eq!(sent[..6], mac(last), "to the sender itself");
        assert_eq!(sent[6..12], HOST_MAC);
        answers(&sent[14..], &asks(last, b"anyone?"));
    }
}

/// "If the user does not have access to this connection, return 'error: connection illegal for
/// this process'. Otherwise, return 'error: connection does not exist'" (RFC 9293 3.10.4).
#[test]
fn accept_control_close_of_no_connection() {
    let mut host = Host::new();
    let (stream, port, nxt) = host.open(0, 4000);
    let reset = peer(port, ISS + 1, nxt, RST | ACK, 0, b"");
    host.wire.rx.push(reset);
    host.poll(1);
    let none = Err(CloseError::InvalidState);
    assert_eq!(host.net.tcp_mut(&stream).shutdown(), none);
    host.net.close(stream.clone()).unwrap();
    let gone = Err(CloseError::InvalidHandle);
    assert_eq!(host.net.tcp_mut(&stream).shutdown(), gone);

    let (stream, ..) = host.open(2, 4000);
    assert_eq!(host.net.tcp_mut(&stream).shutdown(), Ok(()));
    host.poll(3);
    let again = host.net.tcp_mut(&stream).shutdown();
    println!("a second shutdown while the connection closes: {again:?}");
}
