//! A network on memory from the program's allocator: it works as one on
//! memory the program hands in, and every block goes back.

use std::ptr;

use super::allocator::Ledger;
use super::common::{Host, OK, any, c, config, endpoint, ipv4, limits, loopback};
use super::tcp::{connected, until};
use fictionet_c::types::{Limits, UdpSocket};
use fictionet_c::*;

#[test]
fn sockets_work_and_every_block_goes_back() {
    let ledger = Ledger::new(usize::MAX);
    let (wire, _q) = loopback();
    let mut h = Host::create(wire, 1, &limits(), &ledger.functions()).expect("a network");
    let taken = ledger.granted.get();

    let (_, client, conn, at) = connected(&mut h);
    let mut socket = UdpSocket::default();
    let (mut n, mut buf) = (0, [0; 8]);
    let to = endpoint(ipv4(10, 0, 0, 1), 9);
    // SAFETY (each call in this file): the pointers are to live locals,
    // and `h.net` is live.
    unsafe {
        assert_eq!(
            fnet_tcp_send(h.net, client, b"tcp".as_ptr(), 3, &raw mut n),
            OK
        );
        assert_eq!(fnet_bind_udp(h.net, &any(9), &raw mut socket), OK);
        assert_eq!(
            fnet_udp_send_to(h.net, socket, b"udp".as_ptr(), 3, &raw const to),
            OK
        );
    }
    until(&mut h, at, |h| {
        let r = unsafe { fnet_tcp_recv(h.net, conn, buf.as_mut_ptr(), 8, &raw mut n) };
        assert!(r == OK || r == c(Code::WouldBlock));
        r == OK
    });
    assert_eq!(&buf[..n], b"tcp");
    let from = ptr::null_mut();
    until(&mut h, at, |h| {
        OK == unsafe { fnet_udp_recv_from(h.net, socket, buf.as_mut_ptr(), 8, &raw mut n, from) }
    });
    assert_eq!(&buf[..n], b"udp");

    assert_eq!(
        ledger.granted.get(),
        taken,
        "a network at work asks for nothing"
    );
    assert_eq!(ledger.moved.get(), 0);
    assert_eq!(unsafe { fnet_destroy(&raw mut h.net) }, OK);
    assert!(h.net.is_null());
    assert_eq!(ledger.live(), 0);
}

#[test]
fn each_refused_request_is_an_error_and_everything_goes_back() {
    let ledger = Ledger::new(usize::MAX);
    let (wire, _q) = loopback();
    drop(Host::create(wire, 1, &limits(), &ledger.functions()));
    let requests = ledger.granted.get();
    assert!(requests > 0);
    for room in 0..requests {
        let ledger = Ledger::new(room);
        let (wire, _q) = loopback();
        let made = Host::create(wire, 1, &limits(), &ledger.functions());
        assert_eq!(
            made.err(),
            Some(c(Code::Allocation)),
            "after {room} requests"
        );
        assert_eq!((ledger.granted.get(), ledger.live()), (room, 0));
    }
}

#[test]
fn udp_sockets_past_the_limit_open_until_the_allocator_refuses() {
    let ledger = Ledger::new(usize::MAX);
    let (wire, _q) = loopback();
    let h = Host::create(wire, 1, &limits(), &ledger.functions()).expect("a network");
    let mut sockets = [UdpSocket::default(); 9];
    let mut bind =
        |k: usize| unsafe { fnet_bind_udp(h.net, &any(7000 + k as u16), &raw mut sockets[k]) };
    for k in 0..limits().udp_sockets {
        assert_eq!(bind(k), OK);
    }
    // The next one needs more memory. However much of it is granted, a
    // refusal is an error, and the same call works later.
    let mut granted = 0;
    ledger.room.set(ledger.granted.get());
    while bind(limits().udp_sockets) != OK {
        granted += 1;
        assert!(granted < 20, "a call asks for a few blocks only");
        ledger.room.set(ledger.granted.get() + granted);
    }
    assert!(granted > 0);
    ledger.room.set(usize::MAX);
    for k in limits().udp_sockets + 1..9 {
        assert_eq!(bind(k), OK);
    }
    // Every handle names its own socket.
    for socket in &mut sockets {
        assert_eq!(unsafe { fnet_udp_close(h.net, socket) }, OK);
    }
    drop(h);
    assert_eq!(ledger.live(), 0);
}

#[test]
fn a_table_that_can_not_double_grows_by_one() {
    // One more socket needs room in the table of its records and in two of the
    // network. Each asks for twice as much first, and then for one place.
    for granted in 0..3 {
        let ledger = Ledger::new(usize::MAX);
        let (wire, _q) = loopback();
        let h = Host::create(wire, 1, &limits(), &ledger.functions()).expect("a network");
        let mut socket = UdpSocket::default();
        let mut bind =
            |k: usize| unsafe { fnet_bind_udp(h.net, &any(7000 + k as u16), &raw mut socket) };
        for k in 0..limits().udp_sockets {
            assert_eq!(bind(k), OK);
        }
        ledger.before_refusal.set(Some(granted));
        assert_eq!(bind(limits().udp_sockets), OK, "{granted}");
    }
}

#[test]
fn a_network_without_sockets_and_bad_limits() {
    let ledger = Ledger::new(usize::MAX);
    let functions = ledger.functions();
    let (wire, _q) = loopback();
    drop(Host::create(wire, 1, &Limits::default(), &functions).expect("a network"));
    assert_eq!(ledger.live(), 0);

    let asked = ledger.granted.get();
    for bad in [
        Limits {
            udp_queue_bytes: 10,
            ..limits()
        },
        Limits {
            tcp_sockets: usize::MAX,
            ..limits()
        },
    ] {
        let (wire, _q) = loopback();
        let made = Host::create(wire, 1, &bad, &functions);
        assert_eq!(made.err(), Some(c(Code::Layout)));
    }
    assert_eq!(ledger.granted.get(), asked);
}

#[test]
fn null_pointers_and_missing_functions_are_refused() {
    let ledger = Ledger::new(0);
    let functions = ledger.functions();
    let (wire, _q) = loopback();
    let (config, limits, device) = (config(1), limits(), wire.device());
    let mut net = ptr::null_mut();
    let mut missing = functions;
    missing.realloc = None;
    let (null, argument) = (c(Code::Null), c(Code::Argument));
    let (f, cfg) = (&raw const functions, &raw const config);
    let (l, d, n) = (&raw const limits, &raw const device, &raw mut net);
    unsafe {
        assert_eq!(fnet_create(ptr::null(), cfg, l, d, 0, n), null);
        assert_eq!(fnet_create(f, ptr::null(), l, d, 0, n), null);
        assert_eq!(fnet_create(f, cfg, ptr::null(), d, 0, n), null);
        assert_eq!(fnet_create(f, cfg, l, ptr::null(), 0, n), null);
        assert_eq!(fnet_create(f, cfg, l, d, 0, ptr::null_mut()), null);
        assert_eq!(fnet_create(&raw const missing, cfg, l, d, 0, n), argument);
    }
    assert!(net.is_null());
}

#[test]
fn a_wrong_device_is_told_before_wrong_limits() {
    let ledger = Ledger::new(0);
    let (wire, _q) = loopback();
    let mut device = wire.device();
    device.mtu = 20;
    let limits = Limits {
        tcp_sockets: usize::MAX,
        ..limits()
    };
    let mut net = ptr::null_mut();
    let made = unsafe {
        fnet_create(
            &ledger.functions(),
            &config(1),
            &raw const limits,
            &raw const device,
            0,
            &raw mut net,
        )
    };
    assert_eq!(made, c(Code::Device));
}
