//! A connection waits for the resets between its sockets that were owed when
//! it opened. A stranger who sends an ACK with a wrong number to a connection
//! that opens makes the host owe a reset (RFC 9293 section 3.10.7.4): one
//! before every poll must not hold back the first SYN,ACK on a device that
//! takes one frame a poll.

use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;

use super::accept_wire::{ACK, RST, SYN};
use super::cookie_type_of_service::{Host, PORT};
use super::reset_type_of_service::{address, packet, read};

const PEER: u16 = 82;

fn from_peer(numbers: [u32; 2], flags: u8) -> Vec<u8> {
    packet(false, 0, [PEER, PORT], numbers, flags)
}

const fn flags(packet: &[u8]) -> u8 {
    read(false, packet).1
}

/// The number of the SYN,ACK that answers a SYN of the peer.
fn syn_ack_number(host: &mut Host) -> u32 {
    number(&host.answers(PEER, [1, 0], SYN)[0])
}

fn number(packet: &[u8]) -> u32 {
    u32::from_be_bytes(packet[24..28].try_into().unwrap())
}

/// The first of the ACKs comes right after the SYN. At most one reset goes
/// before the SYN,ACK. Its number is that of an equal host's.
#[test]
fn a_first_syn_ack_goes_among_resets_between_its_sockets() {
    let [mut host, mut equal] = [(); 2].map(|()| Host::new(false));
    let _listeners = [&mut host, &mut equal].map(|host| host.listen(PORT, 0));
    let number = syn_ack_number(&mut equal);
    host.wire.rx.push(from_peer([1, 0], SYN));
    let mut sent = Vec::new();
    for ms in [5000, 5010] {
        host.wire.rx.push(from_peer([2, number], ACK));
        host.wire.room = 1;
        host.net.poll(Instant::from_millis(ms), &mut host.wire);
        sent.append(&mut host.wire.tx);
    }
    assert!(sent.iter().any(|packet| flags(packet) == SYN | ACK));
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
