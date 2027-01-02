//! A connection's segments wait only for the replies between its sockets that
//! were owed when it opened. A stranger who sends an ACK with a wrong number
//! to a connection that opens makes the host owe a reset (RFC 9293 section
//! 3.10.7.3 and 3.10.7.4): one before every poll must not hold the connection
//! back on a device that takes one frame a poll.

use fictionet_core::Time;
use fictionet_net::TcpStream;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};

use super::accept_wire::{ACK, FIN, RST, SYN};
use super::cookie_type_of_service::{Host, PORT};
use super::reset_type_of_service::{address, packet, read};

const PEER: u16 = 82;

fn from_peer(numbers: [u32; 2], flags: u8) -> Vec<u8> {
    packet(false, 0, [PEER, PORT], numbers, flags)
}

/// What leaves in the polls from 5 s to 25 s, one each 10 ms. The device takes
/// `room` frames a poll. The packets `before` come before each poll.
fn flooded(host: &mut Host, room: usize, before: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut sent = Vec::new();
    for ms in (5000..25_000).step_by(10) {
        host.wire.rx.extend_from_slice(before);
        host.wire.room = room;
        host.net.poll(Time::from_millis(ms), &mut host.wire);
        sent.append(&mut host.wire.tx);
    }
    sent
}

const fn flags(packet: &[u8]) -> u8 {
    read(false, packet).1
}

/// Whether one of the first two packets has the flags `wanted`.
fn soon(sent: &[Vec<u8>], wanted: u8) -> bool {
    sent[..2].iter().any(|packet| flags(packet) == wanted)
}

/// The number of the SYN,ACK that answers a SYN of the peer.
fn syn_ack_number(host: &mut Host) -> u32 {
    number(&host.answers(PEER, [1, 0], SYN)[0])
}

fn number(packet: &[u8]) -> u32 {
    u32::from_be_bytes(packet[24..28].try_into().unwrap())
}

/// The SYN,ACK has gone and is not answered. It goes again as often as on a
/// device that takes every frame. The SYN that comes again between the ACKs
/// opens nothing, so the wait doesn't start again.
#[test]
fn a_syn_ack_goes_again_among_resets_between_its_sockets() {
    for syn_too in [false, true] {
        let [slow, fast] = [1, usize::MAX].map(|room| {
            let mut host = Host::new(false);
            let _listener = host.listen(PORT, 0);
            let number = syn_ack_number(&mut host);
            let mut before = vec![from_peer([2, number], ACK)];
            before.extend(syn_too.then(|| from_peer([1, 0], SYN)));
            let sent = flooded(&mut host, room, &before);
            sent.iter().filter(|p| flags(p) == SYN | ACK).count()
        });
        assert!(fast > 0);
        assert_eq!(slow, fast, "the SYN too: {syn_too}");
    }
}

/// The first of the ACKs comes right after the SYN. At most one reset goes
/// before the SYN,ACK. Its number is that of an equal host's.
#[test]
fn a_first_syn_ack_goes_among_resets_between_its_sockets() {
    let [mut host, mut equal] = [(); 2].map(|()| Host::new(false));
    let _listeners = [&mut host, &mut equal].map(|host| host.listen(PORT, 0));
    let number = syn_ack_number(&mut equal);
    host.wire.rx.push(from_peer([1, 0], SYN));
    let sent = flooded(&mut host, 1, &[from_peer([2, number], ACK)]);
    assert!(soon(&sent, SYN | ACK));
}

#[test]
fn a_dial_goes_among_resets_between_its_sockets() {
    let mut host = Host::new(false);
    let _stream = host
        .net
        .connect(
            (address(false, 2), PEER),
            LocalPort::Number(PORT),
            TcpBuffers::new(),
            TcpOptions::new(),
        )
        .unwrap();
    let sent = flooded(&mut host, 1, &[from_peer([2, 7], ACK)]);
    assert!(soon(&sent, SYN));
}

/// Every place for a reply holds a reset between the sockets when a cookie
/// opens the connection. Another connection and a UDP socket always have
/// something to send. The connection waits for the resets, and for each at most
/// four frames go, as each kind of sender has its turn.
#[test]
fn a_connection_from_a_cookie_waits_for_the_resets_owed_when_it_opened() {
    const OTHER: u16 = 81;
    const RESETS: usize = 4;
    let mut host = Host::new(false);
    let mut listener = host.listen(PORT, 0);
    let mut acked = number(&host.answers(OTHER, [1, 0], SYN)[0]) + 1;
    let cookie = syn_ack_number(&mut host);
    host.answers(OTHER, [2, acked], ACK);
    let other = host.net.accept(&mut listener).unwrap().unwrap();
    let datagrams = host
        .net
        .bind_udp(9000, UdpBuffers::new(), UdpOptions::new())
        .unwrap();
    host.wire.room = 0;
    for _ in 0..RESETS {
        host.answers(PEER, [2, cookie], ACK);
    }
    host.answers(PEER, [2, cookie + 1], ACK);
    let opened = host.net.accept(&mut listener).unwrap().unwrap();
    host.net.tcp_mut(&opened).send(b"text").unwrap();
    let (mut resets, mut frames) = (0, 0);
    loop {
        // A send buffer that is full has enough to send.
        let _ = host.net.tcp_mut(&other).send(&[2; 4096]);
        let _ = host
            .net
            .udp_mut(&datagrams)
            .send_to(&[3; 20], (address(false, 2), 9001));
        host.wire.room = 1;
        let sent = host.answers(OTHER, [2, acked], ACK);
        let port = u16::from_be_bytes([sent[0][22], sent[0][23]]);
        if port == PEER && flags(&sent[0]) & RST == 0 {
            break;
        }
        if port == OTHER {
            acked = number(&sent[0]) + sent[0].len() as u32 - 40;
        }
        resets += usize::from(port == PEER);
        frames += 1;
        assert!(frames <= 4 * RESETS + 1, "{frames} frames");
    }
    assert_eq!(resets, RESETS);
}

/// A connection that opens while four resets to refused ACKs of its handshake
/// are owed, and the number of its SYN. The last packet that left was a reset.
fn opened_behind_resets(host: &mut Host) -> (TcpStream, u32) {
    let mut listener = host.listen(PORT, 0);
    let number = syn_ack_number(host);
    host.wire.room = 1;
    host.answers(PEER, [2, number], ACK);
    host.wire.room = 0;
    for _ in 0..4 {
        host.answers(PEER, [2, number], ACK);
    }
    host.answers(PEER, [2, number + 1], ACK);
    (host.net.accept(&mut listener).unwrap().unwrap(), number)
}

/// A SYN of the peer opens nothing in any state after the handshake and is
/// answered with an ACK (RFC 9293 section 3.10.7.4). The resets that came to
/// be owed after the opening don't go before it.
#[test]
fn an_ack_of_an_open_connection_goes_among_resets_between_its_sockets() {
    for (state, peer_first, closes, then) in [
        ("ESTABLISHED", false, false, None),
        ("CLOSE-WAIT", true, false, None),
        ("LAST-ACK", true, true, None),
        ("FIN-WAIT-1", false, true, None),
        ("FIN-WAIT-2", false, true, Some((2, ACK))),
        ("CLOSING", false, true, Some((1, FIN | ACK))),
        ("TIME-WAIT", false, true, Some((2, FIN | ACK))),
    ] {
        let mut host = Host::new(false);
        let (stream, number) = opened_behind_resets(&mut host);
        if peer_first {
            host.answers(PEER, [2, number + 1], FIN | ACK);
        }
        if closes {
            host.net.close(stream).unwrap();
            host.wire.room = 1;
            assert_eq!(flags(&host.sent()[0]), FIN | ACK, "{state}");
            host.wire.room = 0;
        }
        if let Some((acked, flags)) = then {
            host.answers(PEER, [2, number + acked], flags);
        }
        host.answers(PEER, [1, 0], SYN);
        assert!(soon(&flooded(&mut host, 1, &[]), ACK), "{state}");
    }
}

/// The peer's FIN came more than half a second ago, so its ACK is late (RFC
/// 9293 section 3.8.6.3), and a SYN that opens nothing came after it. Another
/// connection and a UDP socket always have something to send. With the
/// connection in TIME-WAIT they are three senders, and at most four packets
/// for each go before the ACK.
#[test]
fn a_late_ack_in_time_wait_goes_in_its_turn() {
    const OTHER: u16 = 81;
    let mut host = Host::new(false);
    let mut listener = host.listen(PORT, 0);
    let mut acked = number(&host.answers(OTHER, [1, 0], SYN)[0]) + 1;
    host.answers(OTHER, [2, acked], ACK);
    let other = host.net.accept(&mut listener).unwrap().unwrap();
    host.net.close(listener).unwrap();
    let datagrams = host
        .net
        .bind_udp(9000, UdpBuffers::new(), UdpOptions::new())
        .unwrap();
    let (stream, first) = opened_behind_resets(&mut host);
    host.net.close(stream).unwrap();
    host.wire.room = 1;
    assert_eq!(flags(&host.sent()[0]), FIN | ACK);
    host.wire.room = 0;
    host.answers(PEER, [2, first + 2], FIN | ACK);
    host.answers(PEER, [1, 0], SYN);
    let mut frames = 0;
    for ms in 5600.. {
        // A send buffer that is full has enough to send.
        let _ = host.net.tcp_mut(&other).send(&[2; 4096]);
        let _ = host
            .net
            .udp_mut(&datagrams)
            .send_to(&[3; 20], (address(false, 2), 9001));
        host.wire.room = usize::from(ms > 5600);
        host.wire
            .rx
            .push(packet(false, 0, [OTHER, PORT], [2, acked], ACK));
        host.net.poll(Time::from_millis(ms), &mut host.wire);
        let Some(sent) = host.wire.tx.pop() else {
            continue;
        };
        let port = u16::from_be_bytes([sent[22], sent[23]]);
        if port == PEER && flags(&sent) == ACK {
            break;
        }
        if port == OTHER {
            acked = number(&sent) + sent.len() as u32 - 40;
        }
        frames += 1;
        assert!(frames <= 4 * 3, "{frames} frames");
    }
}
