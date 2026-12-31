//! A UDP call that is refused changes nothing: a datagram longer than the
//! buffer it was to be read into stays queued (Linux's `recv` cuts it short
//! and loses the rest), and a refused `send_room` or `reserve` leaves an
//! earlier reservation and its octets as they were. Each rule runs on owned
//! and on borrowed memory, over IPv4 and over IPv6.

use crate::memory::{IpMemory, LinkMemory};
use std::vec::Vec;

use crate::{UdpMetadata, UdpSocket};
use fictionet_core::{Address, Endpoint};
use fictionet_stack::sockets::{
    InvalidHandle, TcpMemory, UdpMemory, UdpRecvError, UdpSendError, UdpTo,
};

use super::udp_close::{Family, ONE, PEER_PORT, PORT, TWO, UDP, World, address, on_each};

/// The socket on `PORT`, with the peer's `data` waiting to be read.
fn with_waiting<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    w: &mut World<TM, UM, LM, IM>,
    data: &[&[u8]],
) -> UdpSocket {
    w.meet();
    let s = w.bind(PORT);
    let to = Endpoint::new(address(w.family, 1), PORT);
    for d in data {
        w.peer.udp_mut(&w.peer_socket).send_to(d, to).unwrap();
    }
    w.run(20);
    s
}

/// A buffer too small gets nothing, every time; the length is learned by
/// `peek`, and a buffer that holds the datagram gets it whole.
fn a_short_buffer_leaves_the_datagram<
    TM: TcpMemory,
    UM: UdpMemory,
    LM: LinkMemory,
    IM: IpMemory,
>(
    mut w: World<TM, UM, LM, IM>,
) {
    let s = with_waiting(&mut w, &[b"abcdef", b"", b"next"]);
    let before = w.net.udp(&s).status().unwrap();
    assert_eq!(before.recv_queue, 10);
    for size in [0, 1, 5, 0] {
        let mut out = [7; 5];
        assert_eq!(
            w.net.udp_mut(&s).recv_from(&mut out[..size]),
            Err(UdpRecvError::Truncated)
        );
        assert_eq!(out, [7; 5], "nothing is copied");
        let after = w.net.udp(&s).status().unwrap();
        assert!(after.can_recv);
        assert_eq!(after.recv_queue, before.recv_queue);
        w.run(20);
    }
    assert_eq!(w.net.udp(&s).peek().unwrap().0.len(), 6, "its length");
    let mut out = [0; 6];
    let (n, from) = w.net.udp_mut(&s).recv_from(&mut out).unwrap();
    assert_eq!((n, &out), (6, b"abcdef"));
    assert_eq!(from.endpoint(), w.to_peer());
    // One of no octets fits every buffer.
    assert_eq!(w.net.udp_mut(&s).recv_from(&mut []).unwrap().0, 0);
    assert_eq!(w.net.udp_mut(&s).recv_from(&mut out).unwrap().0, 4);
    assert_eq!(
        w.net.udp_mut(&s).recv_from(&mut out),
        Err(UdpRecvError::WouldBlock),
        "each was read once"
    );
}

/// Read in place, or dropped without a look at it, the datagram goes and
/// the next one comes.
fn in_place_takes_what_a_buffer_did_not<
    TM: TcpMemory,
    UM: UdpMemory,
    LM: LinkMemory,
    IM: IpMemory,
>(
    mut w: World<TM, UM, LM, IM>,
) {
    let s = with_waiting(&mut w, &[b"abcdef", b"dropped", b"next"]);
    let mut u = w.net.udp_mut(&s);
    assert_eq!(u.recv_from(&mut [0; 2]), Err(UdpRecvError::Truncated));
    assert_eq!(
        u.recv_from_with(|d, _| d.to_vec()),
        Ok(b"abcdef".to_vec()),
        "read in place"
    );
    assert_eq!(u.recv_from(&mut [0; 4]), Err(UdpRecvError::Truncated));
    u.recv_from_with(|_, _| ()).unwrap();
    let mut out = [0; 4];
    assert_eq!(u.recv_from(&mut out).unwrap().0, 4);
    assert_eq!(&out, b"next");
}

/// The same on the socket set's own calls.
fn the_sets_calls_leave_it_too<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut w: World<TM, UM, LM, IM>,
) {
    let _s = with_waiting(&mut w, &[b"abcdef", b"next"]);
    let h = w.handle(0);
    let mut udp = w.net.split().1.udp_mut();
    for _ in 0..2 {
        assert_eq!(
            udp.by_ref().recv_slice(h, &mut [0; 5]),
            Err(UdpRecvError::Truncated)
        );
        assert_eq!(udp.peek_slice(h, &mut [0; 5]), Err(UdpRecvError::Truncated));
    }
    let mut out = [0; 8];
    assert_eq!(udp.by_ref().recv_slice(h, &mut out).unwrap().0, 6);
    assert_eq!(&out[..6], b"abcdef");
    assert_eq!(
        udp.by_ref().recv_slice(h, &mut [0; 3]),
        Err(UdpRecvError::Truncated)
    );
    assert_eq!(udp.by_ref().recv(h).unwrap().0, b"next", "dropped");
    assert_eq!(udp.by_ref().recv(h), Err(UdpRecvError::WouldBlock));
}

#[test]
fn a_datagram_longer_than_the_buffer_stays_queued() {
    on_each!(ONE, a_short_buffer_leaves_the_datagram);
    on_each!(ONE, in_place_takes_what_a_buffer_did_not);
    on_each!(ONE, the_sets_calls_leave_it_too);
}

/// A datagram longer than the interface sends.
const HUGE: usize = 1 << 20;

/// What a reservation may not name: no port, no address, and a local
/// address of the other family.
fn bad_ends(family: Family, good: Endpoint) -> [UdpMetadata; 3] {
    let (none, other) = match family {
        Family::V4 => (Address::V4([0; 4]), address(Family::V6, 1)),
        Family::V6 => (Address::V6([0; 16]), address(Family::V4, 1)),
    };
    [
        Endpoint::new(good.address, 0).into(),
        Endpoint::new(none, PEER_PORT).into(),
        UdpMetadata::new(good, Some(other)),
    ]
}

/// A closed socket's handle has no place to give, and leaves the place of
/// the socket now in its row to `send_written`.
fn a_stale_handle_keeps_the_one_before<
    TM: TcpMemory,
    UM: UdpMemory,
    LM: LinkMemory,
    IM: IpMemory,
>(
    mut w: World<TM, UM, LM, IM>,
) {
    w.meet();
    let gone = w.bind(PORT);
    let stale = w.handle(0);
    w.net.close(gone).unwrap();
    let _s = w.bind(PORT);
    let h = w.handle(0);
    let good = UdpTo {
        remote: w.to_peer(),
        local: None,
    };
    let (iface, set) = w.net.split();
    let (iface, mut udp) = (iface.core(), set.udp_mut());
    udp.by_ref()
        .send_room(iface, h, 4, &good)
        .unwrap()
        .copy_from_slice(b"kept");
    for _ in 0..2 {
        assert_eq!(
            udp.by_ref().send_room(iface, stale, 4, &good).map(|_| ()),
            Err(UdpSendError::InvalidHandle)
        );
    }
    assert_eq!(udp.by_ref().send_written(iface, h), Ok(()));
    assert_eq!(
        udp.by_ref().send_written(iface, h),
        Err(UdpSendError::InvalidCount)
    );
    w.run(20);
    assert_eq!(w.sent, [(PORT, b"kept".to_vec())]);
}

/// A queue with no entry free refuses the second place, and the first is
/// still there when the queue has room again.
fn a_full_queue_keeps_it<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut w: World<TM, UM, LM, IM>,
) {
    w.meet();
    let s = w.bind(PORT);
    let to = w.to_peer();
    w.net
        .udp_mut(&s)
        .reserve(4, to)
        .unwrap()
        .copy_from_slice(b"kept");
    let mut u = w.net.udp_mut(&s);
    assert_eq!(
        u.reserve(2049, (to.address, to.port)).map(|_| ()),
        Err(UdpSendError::TooLarge)
    );
    u.commit().unwrap();
    for _ in 0..3 {
        u.reserve(4, to).unwrap().copy_from_slice(b"more");
        u.commit().unwrap();
    }
    assert_eq!(u.reserve(4, to).map(|_| ()), Err(UdpSendError::WouldBlock));
    assert_eq!(
        u.commit(),
        Err(UdpSendError::InvalidCount),
        "none was reserved"
    );
    w.run(20);
    let data: Vec<_> = w.sent.iter().map(|(_, d)| &d[..]).collect();
    assert_eq!(data, [&b"kept"[..], b"more", b"more", b"more"]);
}

/// Every refusal of a second place leaves the first one's, with what was
/// written there, to `commit`; a place that is given again replaces the one
/// before.
fn a_refused_reserve_keeps_the_one_before<
    TM: TcpMemory,
    UM: UdpMemory,
    LM: LinkMemory,
    IM: IpMemory,
>(
    mut w: World<TM, UM, LM, IM>,
) {
    w.meet();
    let s = w.bind(PORT);
    // 1500 of the queue's 2048 octets, so a place of 1000 is refused.
    for _ in 0..2 {
        w.send(&s, &[1; 750]);
    }
    let to = w.to_peer();
    let bad = bad_ends(w.family, to);
    let mut u = w.net.udp_mut(&s);
    u.reserve(4, to).unwrap().copy_from_slice(b"kept");
    for _ in 0..2 {
        for to in bad {
            assert_eq!(
                u.reserve(4, to).map(|_| ()),
                Err(UdpSendError::Unaddressable)
            );
        }
        assert_eq!(u.reserve(HUGE, to).map(|_| ()), Err(UdpSendError::TooLarge));
        assert_eq!(
            u.reserve(1000, to).map(|_| ()),
            Err(UdpSendError::WouldBlock)
        );
        let filled = u.send_to_with(HUGE, to, |_| Some(()));
        assert_eq!(filled, Err(UdpSendError::TooLarge));
    }
    u.commit().unwrap();
    u.reserve(5, to).unwrap().copy_from_slice(b"first");
    u.reserve(6, to).unwrap().copy_from_slice(b"second");
    u.commit().unwrap();
    assert_eq!(u.commit(), Err(UdpSendError::InvalidCount));
    w.run(20);
    let sent = w.sent.split_off(2);
    let data: Vec<_> = sent.iter().map(|(_, d)| &d[..]).collect();
    assert_eq!(data, [&b"kept"[..], b"second"]);
}

/// A socket not bound has no place to give; once bound it has.
fn an_unbound_socket_has_no_room<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut w: World<TM, UM, LM, IM>,
) {
    w.meet();
    let to = UdpTo {
        remote: w.to_peer(),
        local: None,
    };
    let (iface, set) = w.net.split();
    let iface = iface.core();
    let h = set.add_udp(&UDP).unwrap();
    let mut udp = set.udp_mut();
    assert_eq!(
        udp.by_ref().send_room(iface, h, 4, &to).map(|_| ()),
        Err(UdpSendError::Unaddressable)
    );
    assert_eq!(
        udp.by_ref().send_written(iface, h),
        Err(UdpSendError::InvalidCount)
    );
    iface.bind_udp(set, h, PORT.into()).unwrap();
    let mut udp = set.udp_mut();
    udp.by_ref()
        .send_room(iface, h, 4, &to)
        .unwrap()
        .copy_from_slice(b"kept");
    assert_eq!(udp.by_ref().send_written(iface, h), Ok(()));
    w.run(20);
    assert_eq!(w.sent, [(PORT, b"kept".to_vec())]);
    assert_ne!(w.net.split().1.remove_udp(h), Err(InvalidHandle));
}

#[test]
fn a_refused_reservation_leaves_the_one_before() {
    on_each!(ONE, a_stale_handle_keeps_the_one_before);
    on_each!(ONE, a_full_queue_keeps_it);
    on_each!(TWO, a_refused_reserve_keeps_the_one_before);
    on_each!(TWO, an_unbound_socket_has_no_room);
}

fn cancel_reservation<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut w: World<TM, UM, LM, IM>,
) {
    w.meet();
    let s = w.bind(PORT);
    let to = w.to_peer();
    let mut u = w.net.udp_mut(&s);
    u.reserve(4, to).unwrap().copy_from_slice(b"sent");
    u.commit().unwrap();
    u.reserve(4, to).unwrap().copy_from_slice(b"lost");
    u.cancel().unwrap();
    assert_eq!(u.commit(), Err(UdpSendError::InvalidCount));
    u.reserve(4, to).unwrap().copy_from_slice(b"next");
    u.commit().unwrap();
    w.run(20);
    assert_eq!(w.sent, [(PORT, b"sent".to_vec()), (PORT, b"next".to_vec())]);
}

#[test]
fn cancel_discards_only_the_pending_datagram() {
    on_each!(ONE, cancel_reservation);
}
