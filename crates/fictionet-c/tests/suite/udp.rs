//! UDP and IPv4 bootstrap through the C calls, between two networks.

use std::ptr;

use super::common::{Host, OK, Queue, Shared, UDP, any, c, endpoint, ipv4, limits, loopback, pair};
use fictionet_c::types::{
    BootstrapSocket, DF_DONT, Endpoint, FAMILY_IPV4, FAMILY_IPV6, Ip, Limits, UdpError, UdpOptions,
    UdpSocket, UdpStatus,
};
use fictionet_c::*;

/// Polls both hosts until `done` holds.
fn until(one: &mut Host, two: &mut Host, mut done: impl FnMut(&Host, &Host) -> bool) {
    for ms in 0..200 {
        assert_eq!(one.poll(ms), OK);
        assert_eq!(two.poll(ms), OK);
        if done(one, two) {
            return;
        }
    }
    panic!("not done in 200 polls");
}

/// Whether `u` has a datagram waiting.
fn waiting(h: &Host, u: UdpSocket) -> bool {
    let mut st = UdpStatus::default();
    // SAFETY: live network and local.
    assert_eq!(unsafe { fnet_udp_status(h.net, u, &raw mut st) }, OK);
    st.can_recv == 1
}

/// Binds `socket` to `local`, with small queues.
fn bind(net: *mut Net, local: &Endpoint, socket: &mut UdpSocket) -> i32 {
    // SAFETY: the pointers are to live values, the network is live.
    unsafe { fnet_bind_udp(net, local, &UDP.buffers, ptr::null(), &raw mut *socket) }
}

/// Two hosts with a UDP socket each: 10.0.0.1 port 4000 and 10.0.0.2
/// port 7.
struct Two {
    a: Host,
    b: Host,
    ua: UdpSocket,
    ub: UdpSocket,
    queues: (Shared<Queue>, Shared<Queue>),
}

fn two() -> Two {
    let (a, b, ab, ba) = pair(&limits());
    let (mut ua, mut ub) = (UdpSocket::default(), UdpSocket::default());
    assert_eq!(bind(a.net, &any(4000), &mut ua), OK);
    assert_eq!(bind(b.net, &any(7), &mut ub), OK);
    Two {
        a,
        b,
        ua,
        ub,
        queues: (ab, ba),
    }
}

/// The news of why a datagram of `u` did not arrive.
fn error(h: &Host, u: UdpSocket) -> UdpError {
    let mut error = UdpError::default();
    // SAFETY: live network and local.
    let r = unsafe { fnet_udp_take_error(h.net, u, &raw mut error) };
    assert_eq!(r, OK);
    error
}

/// No route, no send: `sendto` fails with `ENETUNREACH`. A route that goes away
/// after the send is told by `fnet_udp_take_error`, once.
#[test]
fn a_send_without_a_route_is_refused() {
    let mut t = two();
    let far = endpoint(ipv4(192, 0, 2, 1), 9);
    let router = ipv4(10, 0, 0, 2);
    let mut room: *mut u8 = ptr::null_mut();
    unsafe {
        let refused = c(Code::Unaddressable);
        let send = |net| fnet_udp_send_to(net, t.ua, b"x".as_ptr(), 1, &raw const far);
        assert_eq!(send(t.a.net), refused);
        let r = fnet_udp_reserve(t.a.net, t.ua, 1, &raw const far, &raw mut room);
        assert_eq!(r, refused);
        assert_eq!(fnet_set_default_route(t.a.net, &raw const router), OK);
        assert_eq!(send(t.a.net), OK);
        assert_eq!(fnet_remove_default_route(t.a.net, FAMILY_IPV4), OK);
    }
    assert_eq!(error(&t.a, t.ua), UdpError::default());
    assert_eq!(t.a.poll(0), OK);
    let gone = UdpError {
        kind: UDP_ERROR_NO_ROUTE,
        ..UdpError::default()
    };
    assert_eq!(error(&t.a, t.ua), gone);
    assert_eq!(error(&t.a, t.ua), UdpError::default());
}

/// The other side has no socket on the port, and says so.
#[test]
fn a_closed_port_is_told_with_its_icmp_message() {
    let mut t = two();
    let closed = endpoint(ipv4(10, 0, 0, 2), 9);
    let r = unsafe { fnet_udp_send_to(t.a.net, t.ua, b"x".as_ptr(), 1, &raw const closed) };
    assert_eq!(r, OK);
    let mut told = UdpError::default();
    until(&mut t.a, &mut t.b, |a, _| {
        told = error(a, t.ua);
        told.kind != UDP_ERROR_NONE
    });
    let port_unreachable = UdpError {
        kind: UDP_ERROR_ICMP,
        icmp_type: 3,
        icmp_code: 3,
        ..UdpError::default()
    };
    assert_eq!(told, port_unreachable);
}

/// B's end.
const TO_B: Endpoint = endpoint(ipv4(10, 0, 0, 2), 7);

#[test]
fn send_and_receive() {
    let mut t = two();
    // SAFETY (each call in this file): pointers to live locals, live
    // networks.
    unsafe {
        let mut ephemeral = UdpSocket::default();
        assert_eq!(bind(t.b.net, &any(0), &mut ephemeral), OK);
        let mut status = UdpStatus::default();
        assert_eq!(fnet_udp_status(t.b.net, ephemeral, &raw mut status), OK);
        assert!(status.endpoint.port >= 1024);
        assert_eq!(fnet_udp_close(t.b.net, &raw mut ephemeral), OK);
        assert_eq!(
            fnet_udp_send_to(t.a.net, t.ua, b"ping".as_ptr(), 4, &TO_B),
            OK
        );
        let r = fnet_udp_send_to(t.a.net, t.ua, b"x".as_ptr(), 1, &any(7));
        assert_eq!(r, c(Code::Unaddressable));
    }
    until(&mut t.a, &mut t.b, |_, b| waiting(b, t.ub));
    let mut buf = [0u8; 64];
    let (mut n, mut from) = (0, Endpoint::default());
    unsafe {
        let r = fnet_udp_recv_from(
            t.b.net,
            t.ub,
            buf.as_mut_ptr(),
            64,
            &raw mut n,
            &raw mut from,
        );
        assert_eq!(r, OK);
        assert_eq!(&buf[..n], b"ping");
        assert_eq!(from, endpoint(ipv4(10, 0, 0, 1), 4000));
        let r = fnet_udp_recv_from(
            t.b.net,
            t.ub,
            buf.as_mut_ptr(),
            64,
            &raw mut n,
            ptr::null_mut(),
        );
        assert_eq!(r, c(Code::WouldBlock));
        assert_eq!(fnet_udp_close(t.a.net, &raw mut t.ua), OK);
        assert_eq!(t.ua, UdpSocket::default());
        assert_eq!(
            fnet_udp_close(t.a.net, &raw mut t.ua),
            c(Code::InvalidHandle)
        );
    }
}

#[test]
fn reply_written_and_read_in_place() {
    let mut t = two();
    let from = endpoint(ipv4(10, 0, 0, 1), 4000);
    let mut room: *mut u8 = ptr::null_mut();
    unsafe {
        assert_eq!(
            fnet_udp_reserve(t.b.net, t.ub, 4, &raw const from, &raw mut room),
            OK
        );
        assert_eq!(t.b.poll(0), c(Code::Busy));
        let other = UdpSocket {
            serial: t.ub.serial + 99,
            ..t.ub
        };
        assert_eq!(fnet_udp_commit(t.b.net, other), c(Code::Busy));
        room.copy_from_nonoverlapping(b"pong".as_ptr(), 4);
        assert_eq!(fnet_udp_commit(t.b.net, t.ub), OK);
        assert_eq!(
            fnet_udp_commit(t.b.net, t.ub),
            c(Code::InvalidCount),
            "nothing placed"
        );
    }
    until(&mut t.a, &mut t.b, |a, _| waiting(a, t.ua));
    let mut data: *const u8 = ptr::null();
    let (mut n, mut sender) = (0, Endpoint::default());
    unsafe {
        let r = fnet_udp_peek(t.a.net, t.ua, &raw mut data, &raw mut n, &raw mut sender);
        assert_eq!(r, OK);
        assert_eq!(std::slice::from_raw_parts(data, n), b"pong");
        assert_eq!(sender, TO_B);
        let r = fnet_udp_send_to(t.a.net, t.ua, b"x".as_ptr(), 1, &TO_B);
        assert_eq!(r, c(Code::Busy));
        assert_eq!(fnet_udp_consume(t.a.net, t.ua), OK);
        assert_eq!(fnet_udp_consume(t.a.net, t.ua), c(Code::WouldBlock));
    }
}

#[test]
fn a_truncated_receive_keeps_the_datagram_and_metadata() {
    let mut t = two();
    let payload = b"0123456789";
    unsafe {
        let r = fnet_udp_send_to(t.a.net, t.ua, payload.as_ptr(), payload.len(), &TO_B);
        assert_eq!(r, OK);
    }
    until(&mut t.a, &mut t.b, |_, b| waiting(b, t.ub));
    let mut short = [0xa5; 4];
    let mut n = 23;
    let mut from = TO_B;
    unsafe {
        assert_eq!(
            fnet_udp_recv_from(
                t.b.net,
                t.ub,
                short.as_mut_ptr(),
                short.len(),
                &raw mut n,
                &raw mut from,
            ),
            c(Code::Truncated)
        );
    }
    assert_eq!(short, [0xa5; 4]);
    assert_eq!(n, 23);
    assert_eq!(from, TO_B);
    assert!(waiting(&t.b, t.ub));
    let mut out = [0x5a; 12];
    unsafe {
        assert_eq!(
            fnet_udp_recv_from(
                t.b.net,
                t.ub,
                out.as_mut_ptr(),
                out.len(),
                &raw mut n,
                &raw mut from,
            ),
            OK
        );
    }
    assert_eq!(n, payload.len());
    assert_eq!(from, endpoint(ipv4(10, 0, 0, 1), 4000));
    assert_eq!(&out[..n], payload);
    assert_eq!(&out[n..], &[0; 2]);
    assert!(!waiting(&t.b, t.ub));
}

#[test]
fn bootstrap_needs_a_port_alone() {
    let (a, _b, _ab, _ba) = pair(&limits());
    let mut u = UdpSocket::default();
    let mut boot = BootstrapSocket::default();
    let mut st = UdpStatus::default();
    unsafe {
        let on_address = endpoint(ipv4(10, 0, 0, 1), 68);
        assert_eq!(bind(a.net, &on_address, &mut u), OK);
        let kept = u;
        let r = fnet_start_bootstrap(a.net, &raw mut u, &raw mut boot);
        assert_eq!(r, c(Code::NotAnyIpv4));
        assert_eq!(u, kept, "a refusal leaves the socket");
        assert_eq!(fnet_udp_close(a.net, &raw mut u), OK);

        assert_eq!(bind(a.net, &any(68), &mut u), OK);
        let old = u;
        assert_eq!(fnet_start_bootstrap(a.net, &raw mut u, &raw mut boot), OK);
        assert_eq!(u, UdpSocket::default(), "start clears the socket");
        assert_eq!(
            fnet_udp_status(a.net, old, &raw mut st),
            c(Code::InvalidHandle)
        );
        let as_udp = UdpSocket {
            index: boot.index,
            serial: boot.serial,
        };
        assert_eq!(
            fnet_udp_status(a.net, as_udp, &raw mut st),
            c(Code::InvalidHandle)
        );
        let mut kept = boot;
        assert_eq!(fnet_bootstrap_close(a.net, &raw mut boot), OK);
        assert_eq!(
            fnet_bootstrap_close(a.net, &raw mut boot),
            c(Code::InvalidHandle)
        );
        assert_eq!(
            fnet_bootstrap_close(a.net, &raw mut kept),
            c(Code::InvalidHandle)
        );
    }
}

#[test]
fn bootstrap_broadcast_and_reply() {
    let (mut client, mut server_host, _ab, _ba) = pair(&limits());
    let mut socket = UdpSocket::default();
    let mut boot = BootstrapSocket::default();
    let mut server = UdpSocket::default();
    unsafe {
        assert_eq!(bind(client.net, &any(68), &mut socket), OK);
        assert_eq!(
            fnet_start_bootstrap(client.net, &raw mut socket, &raw mut boot),
            OK
        );
        assert_eq!(bind(server_host.net, &any(67), &mut server), OK);
        let r = fnet_bootstrap_send_broadcast(client.net, boot, 67, b"discover".as_ptr(), 8);
        assert_eq!(r, OK);
    }
    until(&mut client, &mut server_host, |_, b| waiting(b, server));
    let mut buf = [0u8; 64];
    let (mut len, mut from) = (0, Endpoint::default());
    unsafe {
        let r = fnet_udp_recv_from(
            server_host.net,
            server,
            buf.as_mut_ptr(),
            64,
            &raw mut len,
            &raw mut from,
        );
        assert_eq!(r, OK);
        assert_eq!(&buf[..len], b"discover");
        assert_eq!(from, endpoint(ipv4(0, 0, 0, 0), 68), "sent from 0.0.0.0");
        let to_a = endpoint(ipv4(10, 0, 0, 1), 68);
        assert_eq!(
            fnet_udp_send_to(
                server_host.net,
                server,
                b"reply!".as_ptr(),
                6,
                &raw const to_a
            ),
            OK
        );
    }
    until(&mut client, &mut server_host, |host, _| unsafe {
        fnet_bootstrap_recv_from(
            host.net,
            boot,
            buf.as_mut_ptr(),
            64,
            &raw mut len,
            ptr::null_mut(),
        ) == OK
    });
    assert_eq!(&buf[..len], b"reply!");
    unsafe {
        let to_b = endpoint(ipv4(10, 0, 0, 2), 67);
        assert_eq!(
            fnet_bootstrap_send_to(client.net, boot, b"req".as_ptr(), 3, &raw const to_b),
            OK
        );
    }
}

#[test]
fn bootstrap_ends() {
    let (host, _q) = Host::looped(1, &limits());
    let mut socket = UdpSocket::default();
    let mut boot = BootstrapSocket::default();
    let mut st = UdpStatus::default();
    unsafe {
        assert_eq!(bind(host.net, &any(68), &mut socket), OK);
        assert_eq!(
            fnet_start_bootstrap(host.net, &raw mut socket, &raw mut boot),
            OK
        );
        let kept = boot;
        assert_eq!(
            fnet_end_bootstrap(host.net, &raw mut boot, &raw mut socket),
            OK
        );
        assert_eq!(boot, BootstrapSocket::default());
        let r = fnet_bootstrap_send_broadcast(host.net, kept, 67, b"x".as_ptr(), 1);
        assert_eq!(r, c(Code::InvalidHandle));
        assert_eq!(fnet_udp_status(host.net, socket, &raw mut st), OK);
        assert_eq!(st.endpoint.port, 68, "the binding is kept");
    }
}

/// More octets than the socket's send queue has never fit. As many wait their turn.
#[test]
fn a_datagram_longer_than_the_send_queue_is_too_large() {
    let (mut wire, _queue) = loopback();
    wire.mtu = 9000;
    let long = Limits {
        packet_bytes: 9000,
        ..limits()
    };
    let host = Host::new(wire, 1, &long);
    let mut u = UdpSocket::default();
    assert_eq!(bind(host.net, &any(7), &mut u), OK);
    let most = UDP.buffers.bytes;
    let data = vec![7; most + 1];
    let mut room = ptr::null_mut();
    // SAFETY: as in the first test.
    unsafe {
        for taken in [OK, c(Code::WouldBlock)] {
            let sent = fnet_udp_send_to(host.net, u, data.as_ptr(), most + 1, &TO_B);
            assert_eq!(sent, c(Code::TooLarge));
            let placed = fnet_udp_reserve(host.net, u, most + 1, &TO_B, &raw mut room);
            assert_eq!(placed, c(Code::TooLarge));
            let sent = fnet_udp_send_to(host.net, u, data.as_ptr(), most, &TO_B);
            assert_eq!(sent, taken);
        }
    }
}

/// A length of -1 is the longest `size_t`. On a link too small for IPv6 an
/// IPv6 reserve is refused as unaddressable; on a link that carries IPv6 the
/// datagram size refuses it as too large.
#[test]
fn a_length_of_minus_one_is_refused() {
    let six = Ip {
        family: FAMILY_IPV6,
        bytes: [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    };
    for (mtu, expected) in [(1279, Code::Unaddressable), (1280, Code::TooLarge)] {
        let (mut wire, _queue) = loopback();
        wire.mtu = mtu;
        let mut host = Host::new(wire, 1, &limits());
        let mut u = UdpSocket::default();
        unsafe {
            assert_eq!(bind(host.net, &any(7), &mut u), OK);
            assert_eq!(host.poll(0), OK);
            let here = endpoint(ipv4(10, 0, 0, 1), 7);
            assert_eq!(
                fnet_udp_send_to(host.net, u, b"one".as_ptr(), 3, &raw const here),
                OK
            );
            for len in [-1_isize, -2, -4] {
                let mut room = ptr::null_mut();
                let refused = fnet_udp_reserve(
                    host.net,
                    u,
                    len.cast_unsigned(),
                    &endpoint(six, 80),
                    &raw mut room,
                );
                assert_eq!(refused, c(expected));
                assert!(room.is_null());
                assert_eq!(
                    fnet_udp_commit(host.net, u),
                    c(Code::InvalidCount),
                    "no room out"
                );
            }
        }
        for ms in 1..4 {
            assert_eq!(host.poll(ms), OK);
        }
        assert!(waiting(&host, u), "the datagram queued before still goes");
    }
}

#[test]
fn null_pointers_are_refused() {
    let t = two();
    let (net, u) = (t.a.net, t.ua);
    let null = c(Code::Null);
    let mut n = 0;
    let none = BootstrapSocket::default();
    unsafe {
        assert_eq!(
            fnet_bind_udp(
                net,
                ptr::null(),
                &UDP.buffers,
                ptr::null(),
                &mut UdpSocket::default()
            ),
            null
        );
        assert_eq!(
            fnet_bind_udp(net, &any(10), &UDP.buffers, ptr::null(), ptr::null_mut()),
            null
        );
        assert_eq!(
            fnet_udp_send_to(net, u, b"x".as_ptr(), 1, ptr::null()),
            null
        );
        assert_eq!(fnet_udp_send_to(net, u, ptr::null(), 1, &TO_B), null);
        let r = fnet_udp_recv_from(net, u, ptr::null_mut(), 0, ptr::null_mut(), ptr::null_mut());
        assert_eq!(r, null);
        assert_eq!(fnet_udp_status(net, u, ptr::null_mut()), null);
        assert_eq!(fnet_udp_close(net, ptr::null_mut()), null);
        assert_eq!(
            fnet_udp_reserve(net, u, 1, ptr::null(), &mut ptr::null_mut()),
            null
        );
        assert_eq!(fnet_udp_reserve(net, u, 1, &TO_B, ptr::null_mut()), null);
        let r = fnet_udp_peek(net, u, ptr::null_mut(), &raw mut n, ptr::null_mut());
        assert_eq!(r, null);
        let r = fnet_start_bootstrap(net, ptr::null_mut(), &mut BootstrapSocket::default());
        assert_eq!(r, null);
        assert_eq!(fnet_start_bootstrap(net, &mut { u }, ptr::null_mut()), null);
        assert_eq!(
            fnet_end_bootstrap(net, ptr::null_mut(), &mut UdpSocket::default()),
            null
        );
        assert_eq!(
            fnet_bootstrap_send_broadcast(net, none, 1, ptr::null(), 1),
            null
        );
        let r =
            fnet_bootstrap_recv_from(net, none, ptr::null_mut(), 1, &raw mut n, ptr::null_mut());
        assert_eq!(r, null);
        assert_eq!(fnet_bootstrap_close(net, ptr::null_mut()), null);
        assert_eq!(fnet_udp_commit(ptr::null_mut(), u), null);
        assert_eq!(fnet_udp_consume(ptr::null_mut(), u), null);
        let mut st = UdpStatus::default();
        assert_eq!(fnet_udp_status(net, u, &raw mut st), OK, "untouched");
    }
}

#[test]
fn commit_checks_handle_when_idle() {
    let mut t = two();
    let mut boot = BootstrapSocket::default();
    let mut b_sock = UdpSocket::default();
    unsafe {
        assert_eq!(
            fnet_udp_commit(t.a.net, UdpSocket::default()),
            c(Code::InvalidHandle)
        );
        assert_eq!(
            fnet_udp_consume(t.a.net, UdpSocket::default()),
            c(Code::InvalidHandle)
        );

        assert_eq!(bind(t.a.net, &any(68), &mut b_sock), OK);
        assert_eq!(
            fnet_start_bootstrap(t.a.net, &raw mut b_sock, &raw mut boot),
            OK
        );
        let wrong_kind = UdpSocket {
            index: boot.index,
            serial: boot.serial,
        };
        assert_eq!(fnet_udp_commit(t.a.net, wrong_kind), c(Code::InvalidHandle));
        assert_eq!(
            fnet_udp_consume(t.a.net, wrong_kind),
            c(Code::InvalidHandle)
        );

        let stale = t.ua;
        assert_eq!(fnet_udp_close(t.a.net, &raw mut t.ua), OK);
        assert_eq!(fnet_udp_commit(t.a.net, stale), c(Code::InvalidHandle));
        assert_eq!(fnet_udp_consume(t.a.net, stale), c(Code::InvalidHandle));
        assert_eq!(
            fnet_udp_commit(t.b.net, t.ub),
            c(Code::InvalidCount),
            "live socket with no room out"
        );
    }
}

/// Whatever a receive is refused for, the buffer, the length and the sender
/// keep what they held.
#[test]
fn a_refused_receive_leaves_the_buffer() {
    let mut t = two();
    let (net, socket) = (t.b.net, t.ub);
    let mut boot = BootstrapSocket::default();
    let (mut buf, mut len, mut from) = ([0xa5_u8; 4], 23, TO_B);
    let (to, count, sender) = (buf.as_mut_ptr(), &raw mut len, &raw mut from);
    let mut room: *mut u8 = ptr::null_mut();
    unsafe {
        let r = fnet_udp_recv_from(net, socket, to, 4, count, sender);
        assert_eq!(r, c(Code::WouldBlock), "no datagram waits");
        let r = fnet_udp_recv_from(net, UdpSocket::default(), to, 4, count, sender);
        assert_eq!(r, c(Code::InvalidHandle));
        let r = fnet_udp_recv_from(net, socket, to, 4, ptr::null_mut(), sender);
        assert_eq!(r, c(Code::Null));
        assert_eq!(fnet_udp_reserve(net, socket, 1, &TO_B, &raw mut room), OK);
        let r = fnet_udp_recv_from(net, socket, to, 4, count, sender);
        assert_eq!(r, c(Code::Busy), "a room is out");
        assert_eq!(fnet_cancel(net), OK);

        // The same on a bootstrap socket, and a datagram too long for it.
        assert_eq!(fnet_start_bootstrap(net, &raw mut t.ub, &raw mut boot), OK);
        let r = fnet_bootstrap_recv_from(net, boot, to, 4, count, sender);
        assert_eq!(r, c(Code::WouldBlock));
        let r = fnet_udp_send_to(t.a.net, t.ua, b"0123456789".as_ptr(), 10, &TO_B);
        assert_eq!(r, OK);
    }
    until(&mut t.a, &mut t.b, |_, b| unsafe {
        fnet_bootstrap_recv_from(b.net, boot, to, 4, count, sender) == c(Code::Truncated)
    });
    assert_eq!((buf, len, from), ([0xa5; 4], 23, TO_B));
}

/// The settings of a socket: read as they were set, sent with its datagrams, and unchanged when
/// no datagram may carry the IP options given.
#[test]
fn options_of_a_socket_go_with_its_datagrams() {
    let mut t = two();
    let mut o = UdpOptions::default();
    let mut back = UdpOptions::default();
    o.hop_limit = 9;
    o.df_mode = DF_DONT;
    o.ip_options_len = 4;
    o.ip_options[..4].copy_from_slice(&[148, 4, 0, 0]); // Router Alert (RFC 2113)
    let to = endpoint(ipv4(10, 0, 0, 2), 7);
    unsafe {
        assert_eq!(fnet_udp_options(t.a.net, t.ua, &raw mut back), OK);
        assert_eq!(back, UdpOptions::default());
        assert_eq!(fnet_udp_set_options(t.a.net, t.ua, &raw const o), OK);
        let mut bad = o;
        bad.ip_options[1] = 5; // past the options' end
        for (ip_options_len, df_mode, why) in [
            (4, DF_DONT, Code::InvalidOption),
            (41, DF_DONT, Code::InvalidOption),
            (0, 3, Code::Argument),
        ] {
            bad.ip_options_len = ip_options_len;
            bad.df_mode = df_mode;
            assert_eq!(fnet_udp_set_options(t.a.net, t.ua, &raw const bad), c(why));
        }
        assert_eq!(fnet_udp_options(t.a.net, t.ua, &raw mut back), OK);
        assert_eq!(back, o);
        assert_eq!(
            fnet_udp_send_to(t.a.net, t.ua, b"ping".as_ptr(), 4, &raw const to),
            OK
        );
    }
    // The options, and the UDP header's ports right behind them.
    let sent = [148, 4, 0, 0, 0x0f, 0xa0, 0, 7];
    let on_the_wire = (0..200).any(|ms| {
        assert_eq!(t.a.poll(ms), OK);
        let mut frames = t.queues.0.frames.iter();
        let seen = frames.any(|f| f.windows(sent.len()).any(|w| w == sent));
        assert_eq!(t.b.poll(ms), OK);
        seen
    });
    assert!(on_the_wire);
    assert!(waiting(&t.b, t.ub));
    received_options(&t, &[148, 4, 0, 0]);
}

/// The oldest datagram at port 7 has the IP options `options`: a read shows them, a buffer too
/// short for them stays as it was, and they go with the datagram.
fn received_options(t: &Two, options: &[u8]) {
    let (net, socket) = (t.b.net, t.ub);
    let (mut buf, mut len) = ([0xa5_u8; 40], 23);
    unsafe {
        let r = fnet_udp_peek_options(
            net,
            socket,
            buf.as_mut_ptr(),
            options.len() - 1,
            &raw mut len,
        );
        assert_eq!((r, len, buf), (c(Code::Truncated), 23, [0xa5; 40]));
        for _ in 0..2 {
            let r = fnet_udp_peek_options(net, socket, buf.as_mut_ptr(), 40, &raw mut len);
            assert_eq!((r, &buf[..len]), (OK, options));
            assert_eq!(buf[len..], [0; 40][len..], "the rest of the buffer");
        }
        assert_eq!(fnet_udp_consume(net, socket), OK);
        let r = fnet_udp_peek_options(net, socket, buf.as_mut_ptr(), 40, &raw mut len);
        assert_eq!(r, c(Code::WouldBlock));
    }
}

/// Most datagrams have no IP options: there are none to read, and that takes no buffer.
#[test]
fn a_datagram_without_options_has_none_to_read() {
    let mut t = two();
    let to = endpoint(ipv4(10, 0, 0, 2), 7);
    let r = unsafe { fnet_udp_send_to(t.a.net, t.ua, b"ping".as_ptr(), 4, &raw const to) };
    assert_eq!(r, OK);
    let ub = t.ub;
    until(&mut t.a, &mut t.b, |_, b| waiting(b, ub));
    let mut len = 23;
    let r = unsafe { fnet_udp_peek_options(t.b.net, ub, ptr::null_mut(), 0, &raw mut len) };
    assert_eq!((r, len), (OK, 0));
}

#[test]
fn a_reservation_refuses_input_before_borrowing_it() {
    let t = two();
    let net = t.a.net;
    let mut room = ptr::null_mut();
    let mut sent = 0;
    let len = size_of::<types::Cidr>();
    // SAFETY: the reservation stays out across all refused calls.
    unsafe {
        assert_eq!(fnet_udp_reserve(net, t.ua, len, &TO_B, &raw mut room), OK);
        room.write_bytes(0, len);
        let busy = c(Code::Busy);
        assert_eq!(fnet_udp_send_to(net, t.ua, room, len, &TO_B), busy);
        assert_eq!(
            fnet_tcp_send(net, types::TcpStream::default(), room, len, &raw mut sent),
            busy
        );
        assert_eq!(fnet_set_addresses(net, room.cast(), 1), busy);
        room.write(42);
        assert_eq!(fnet_cancel(net), OK);
        assert_eq!(fnet_udp_commit(net, t.ua), c(Code::InvalidCount));
    }
}
