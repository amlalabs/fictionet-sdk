//! A reset that comes to be owed after a SYN,ACK with a cookie leaves after
//! it: the replies to one address with one type of service keep their order.
//! A reset owed before a cookie opens a connection of its pair leaves before
//! anything that the connection sends.

use fictionet_net::TcpListener;
use fictionet_net::time::Instant;

use super::accept_wire::{ACK, RST, SYN};
use super::cookie_type_of_service::{Host, PORT};
use super::reset_type_of_service::{packet_with, read};

/// The cookie for a SYN waits for the device. A new listener takes the SYN
/// when it comes again, and the program aborts that connection.
#[test]
fn a_reset_owed_after_a_waiting_cookie_follows_it() {
    for v6 in [false, true] {
        let mut host = Host::new(v6);
        let _taken = host.listen(PORT, 0);
        assert_eq!(host.answers(81, [1, 0], SYN).len(), 1);
        host.wire.room = 0;
        assert_eq!(host.answers(82, [1, 0], SYN), [[0u8; 0]; 0]);
        let second = host.listen(PORT, 0);
        assert_eq!(host.answers(82, [1, 0], SYN), [[0u8; 0]; 0]);
        host.net.abort(second).unwrap();
        host.wire.room = usize::MAX;
        let flags: Vec<u8> = host
            .sent()
            .iter()
            .map(|packet| read(v6, packet).1)
            .collect();
        assert_eq!(flags, [SYN | ACK, RST], "IPv6 {v6}");
    }
}

/// The connection that the reset ends may be one that an earlier cookie
/// opened, while another copy of the SYN waits for its answer. Both cookies
/// are the same number, so the reset has the number that the peer expects
/// next: it ends the connection that the program aborted, on both ends.
#[test]
fn a_connection_from_an_earlier_cookie_is_reset_after_the_waiting_one() {
    for v6 in [false, true] {
        let mut host = Host::new(v6);
        let _taken = host.listen(PORT, 0);
        assert_eq!(host.answers(81, [1, 0], SYN).len(), 1);
        let first = host.answers(82, [1, 0], SYN);
        let cookie = number(v6, &first[0]);
        host.wire.room = 0;
        assert_eq!(host.answers(82, [1, 0], SYN), [[0u8; 0]; 0]);
        let mut second = host.listen(PORT, 0);
        assert_eq!(host.answers(82, [2, cookie + 1], ACK), [[0u8; 0]; 0]);
        let stream = host.net.accept(&mut second).unwrap().unwrap();
        host.net.abort(stream).unwrap();
        host.wire.room = usize::MAX;
        let sent: Vec<(u8, u32)> = host
            .sent()
            .iter()
            .map(|packet| (read(v6, packet).1, number(v6, packet)))
            .collect();
        assert_eq!(sent, [(SYN | ACK, cookie), (RST, cookie + 1)], "IPv6 {v6}");
    }
}

/// The peer's connection from port 82 came from a cookie, and the program
/// aborted it while the device has no room. `others` resets of other pairs
/// are in the queue before its reset. Returned with the host: the number of
/// the cookie, and a free listener.
fn aborted(v6: bool, others: u16) -> (Host, u32, TcpListener) {
    let mut host = Host::new(v6);
    let taken = host.listen(PORT, 0);
    assert_eq!(host.answers(81, [1, 0], SYN).len(), 1);
    let cookie = number(v6, &host.answers(82, [1, 0], SYN)[0]);
    let mut second = host.listen(PORT, 0);
    host.answers(82, [2, cookie + 1], ACK);
    let stream = host.net.accept(&mut second).unwrap().unwrap();
    host.net.abort(taken).unwrap();
    host.sent();
    let free = host.listen(PORT, 0);
    host.wire.room = 0;
    for port in 0..others {
        host.answers(200 + port, [1, 1], ACK);
    }
    host.net.abort(stream).unwrap();
    (host, cookie, free)
}

/// The flags of the packets that leave once the device has room.
fn flags_with_room(host: &mut Host, v6: bool) -> Vec<u8> {
    host.wire.room = usize::MAX;
    host.sent()
        .iter()
        .map(|packet| read(v6, packet).1)
        .collect()
}

/// The peer sends `text` on the connection that its next ACK opens, and the
/// program reads it.
fn is_read(host: &mut Host, v6: bool, cookie: u32, listener: &mut TcpListener) {
    // The window of a cookie is zero, so the first segment only opens.
    for _ in 0..2 {
        host.wire.rx.push(packet_with(
            v6,
            0,
            [82, PORT],
            [2, cookie + 1],
            ACK,
            b"text",
        ));
        let sent = host.sent();
        assert!(sent.iter().all(|packet| read(v6, packet).1 == ACK));
    }
    let stream = host.net.accept(listener).unwrap().unwrap();
    let mut into = [0; 8];
    let len = host.net.tcp_mut(&stream).recv(&mut into).unwrap();
    assert_eq!(&into[..len], b"text", "IPv6 {v6}");
}

/// A window probe may bring the number of an earlier cookie (RFC 9293 section
/// 3.8.6.1). The connection that it opens is in SYN-RECEIVED and sends its
/// SYN,ACK when its timer ends. The reset of the connection that the program
/// aborted has the number that the peer expects next, so after the SYN,ACK it
/// would end the new connection. Without room for it the probe opens nothing.
#[test]
fn a_window_probe_opens_no_connection_before_the_reset_of_its_pair() {
    for v6 in [false, true] {
        for (others, opens) in [(0, true), (4, false)] {
            let (mut host, cookie, _free) = aborted(v6, others);
            host.answers(82, [1, cookie + 1], ACK);
            host.wire.room = usize::MAX;
            host.net.poll(Instant::from_millis(6000), &mut host.wire);
            let flags: Vec<u8> = host
                .wire
                .tx
                .iter()
                .map(|packet| read(v6, packet).1)
                .collect();
            let mut due = vec![RST; usize::from(others) + 1];
            due.extend(opens.then_some(SYN | ACK));
            assert_eq!(flags, due, "IPv6 {v6}, {others} others");
        }
    }
}

/// Without room for the reset the ACK is as if lost. The next segment of the
/// peer opens the connection.
#[test]
fn an_ack_of_a_cookie_waits_for_room_for_the_reset_of_its_pair() {
    for v6 in [false, true] {
        let (mut host, cookie, mut free) = aborted(v6, 4);
        host.answers(82, [2, cookie + 1], ACK);
        assert!(host.net.accept(&mut free).unwrap().is_none(), "IPv6 {v6}");
        assert_eq!(flags_with_room(&mut host, v6), [RST; 5], "IPv6 {v6}");
        is_read(&mut host, v6, cookie, &mut free);
    }
}

/// With room for the reset the ACK opens the connection, and the reset leaves
/// before anything that the connection sends.
#[test]
fn an_ack_of_a_cookie_opens_after_the_reset_of_its_pair() {
    for v6 in [false, true] {
        let (mut host, cookie, mut free) = aborted(v6, 3);
        host.answers(82, [2, cookie + 1], ACK);
        let flags = flags_with_room(&mut host, v6);
        assert_eq!(flags, [RST, RST, RST, RST, ACK], "IPv6 {v6}");
        is_read(&mut host, v6, cookie, &mut free);
    }
}

/// The sequence number of the segment in a packet.
fn number(v6: bool, packet: &[u8]) -> u32 {
    let at = if v6 { 44 } else { 24 };
    u32::from_be_bytes(packet[at..at + 4].try_into().unwrap())
}
