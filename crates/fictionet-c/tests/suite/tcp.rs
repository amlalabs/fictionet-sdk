//! TCP through the C calls: an echo over a loopback, handles that are
//! stale, cleared, invented or of another kind, and the buffer rule.

use std::ptr;

use super::common::{OK, TCP, any, c, endpoint, groups, ipv4, limits};
use fictionet_c::types::{TcpGroup, TcpListener, TcpOptions, TcpStatus, TcpStream};
use fictionet_c::*;

use super::common::Host;

/// Polls `h` from `from` ms until `done` holds, at most 300 polls.
pub fn until(h: &mut Host, from: i64, mut done: impl FnMut(&mut Host) -> bool) -> i64 {
    for ms in from..from + 300 {
        assert_eq!(h.poll(ms), OK);
        if done(h) {
            return ms + 1;
        }
    }
    panic!("not done in 300 polls");
}

/// A listener on port 7, a client connected to it, and the accepted
/// connection.
pub fn connected(h: &mut Host) -> (TcpListener, TcpStream, TcpStream, i64) {
    let mut listener = TcpListener::default();
    let mut client = TcpStream::default();
    let server = endpoint(ipv4(10, 0, 0, 1), 7);
    // SAFETY (each call in this file): the pointers are to live locals,
    // and `h.net` is live.
    unsafe {
        assert_eq!(
            fnet_listen(
                h.net,
                &any(7),
                1,
                &TCP.buffers,
                ptr::null(),
                &raw mut listener
            ),
            OK
        );
        let mut s = TcpStream::default();
        assert_eq!(
            fnet_accept(h.net, listener, &raw mut s),
            c(Code::WouldBlock)
        );
        assert_eq!(
            fnet_connect(
                h.net,
                &raw const server,
                ptr::null(),
                &TCP.buffers,
                ptr::null(),
                &raw mut client
            ),
            OK
        );
    }
    let mut conn = TcpStream::default();
    let at = until(
        h,
        0,
        |h| unsafe { fnet_accept(h.net, listener, &raw mut conn) } == OK,
    );
    (listener, client, conn, at)
}

/// The status of `s`.
fn status(h: &Host, s: TcpStream) -> TcpStatus {
    let mut st = TcpStatus::default();
    assert_eq!(unsafe { fnet_tcp_status(h.net, s, &raw mut st) }, OK);
    st
}

#[test]
fn echo_over_loopback() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (mut listener, mut client, mut conn, mut at) = connected(&mut h);
    let mut listening = 0;
    unsafe {
        assert_eq!(fnet_is_listening(h.net, listener, &raw mut listening), OK);
    }
    assert_eq!(listening, 1, "the listener takes a new socket");
    assert_eq!(status(&h, client).may_send, 1);
    assert_eq!(status(&h, client).state, 4, "ESTABLISHED");

    let mut sent = 0;
    unsafe {
        assert_eq!(
            fnet_tcp_send(h.net, client, b"hello\n".as_ptr(), 6, &raw mut sent),
            OK
        );
    }
    assert_eq!(sent, 6);
    at = until(&mut h, at, |h| status(h, conn).recv_queue == 6);

    // Peek leaves the octets, recv takes them.
    let mut buf = [0u8; 16];
    let mut n = 0;
    unsafe {
        assert_eq!(
            fnet_tcp_peek_slice(h.net, conn, buf.as_mut_ptr(), buf.len(), &raw mut n),
            OK
        );
        assert_eq!(&buf[..n], b"hello\n");
        assert_eq!(
            fnet_tcp_recv(h.net, conn, buf.as_mut_ptr(), 3, &raw mut n),
            OK
        );
        assert_eq!(&buf[..n], b"hel");
        assert_eq!(
            fnet_tcp_recv(h.net, conn, buf.as_mut_ptr(), buf.len(), &raw mut n),
            OK
        );
        assert_eq!(&buf[..n], b"lo\n");
        assert_eq!(
            fnet_tcp_recv(h.net, conn, buf.as_mut_ptr(), buf.len(), &raw mut n),
            c(Code::WouldBlock),
            "nothing ready on an open connection"
        );
        assert_eq!(
            fnet_tcp_send(h.net, conn, b"hello\n".as_ptr(), 6, &raw mut sent),
            OK
        );
    }
    at = until(&mut h, at, |h| status(h, client).recv_queue == 6);
    unsafe {
        assert_eq!(
            fnet_tcp_recv(h.net, client, buf.as_mut_ptr(), buf.len(), &raw mut n),
            OK
        );
        assert_eq!(&buf[..n], b"hello\n");
        // The client finishes; the server reads to the end.
        assert_eq!(fnet_tcp_shutdown(h.net, client), OK);
    }
    at = until(&mut h, at, |h| {
        let mut n = 0;
        unsafe { fnet_tcp_recv(h.net, conn, ptr::null_mut(), 0, &raw mut n) == c(Code::Finished) }
    });
    unsafe {
        assert_eq!(fnet_tcp_close(h.net, &raw mut conn), OK);
        assert_eq!(conn, TcpStream::default(), "close clears the handle");
        assert_eq!(fnet_tcp_close(h.net, &raw mut client), OK);
        assert_eq!(fnet_listener_close(h.net, &raw mut listener), OK);
        assert_eq!(listener, TcpListener::default());
    }
    let _ = until(&mut h, at, |_| true);
}

#[test]
fn options_round_trip() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (_, client, _, _) = connected(&mut h);
    let mut o = TcpOptions::default();
    unsafe {
        assert_eq!(fnet_tcp_options(h.net, client, &raw mut o), OK);
    }
    o.nagle = 0;
    o.keep_alive_us = 5_000_000;
    o.timeout_us = -1;
    o.hop_limit = 9;
    o.congestion = CUBIC;
    unsafe {
        assert_eq!(fnet_tcp_set_options(h.net, client, &raw const o), OK);
        let mut back = TcpOptions::default();
        assert_eq!(fnet_tcp_options(h.net, client, &raw mut back), OK);
        assert_eq!(back, o);
        o.congestion = 7;
        assert_eq!(
            fnet_tcp_set_options(h.net, client, &raw const o),
            c(Code::Argument)
        );
    }
}

#[test]
fn listen_and_connect_take_options() {
    let (h, _q) = Host::looped(1, &limits());
    let o = TcpOptions {
        timeout_us: -1,
        keep_alive_us: -1,
        ack_delay_us: -1,
        nagle: 0,
        hop_limit: 3,
        tos: 0,
        congestion: RENO,
        timestamps: 1,
    };
    let mut l = TcpListener::default();
    let mut s = TcpStream::default();
    let mut back = TcpOptions::default();
    unsafe {
        assert_eq!(
            fnet_listen(h.net, &any(80), 1, &TCP.buffers, &raw const o, &raw mut l),
            OK
        );
        let to = endpoint(ipv4(10, 0, 0, 1), 80);
        assert_eq!(
            fnet_connect(
                h.net,
                &raw const to,
                &any(4000),
                &TCP.buffers,
                &raw const o,
                &raw mut s
            ),
            OK
        );
        assert_eq!(fnet_tcp_options(h.net, s, &raw mut back), OK);
        assert_eq!(
            fnet_listen(h.net, &any(0), 1, &TCP.buffers, ptr::null(), &raw mut l),
            c(Code::Unaddressable)
        );
    }
    assert_eq!(back, o);
}

#[test]
fn stale_cleared_and_double_close() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (_, client, mut conn, _) = connected(&mut h);
    let copy = conn;
    let mut st = TcpStatus::default();
    unsafe {
        assert_eq!(fnet_tcp_abort(h.net, &raw mut conn), OK);
        assert_eq!(conn, TcpStream::default());
        // The cleared handle, and the copy kept, are refused.
        assert_eq!(fnet_tcp_close(h.net, &raw mut conn), c(Code::InvalidHandle));
        let mut kept = copy;
        assert_eq!(fnet_tcp_close(h.net, &raw mut kept), c(Code::InvalidHandle));
        assert_eq!(kept, copy, "a refused close leaves the handle");
        assert_eq!(
            fnet_tcp_status(h.net, copy, &raw mut st),
            c(Code::InvalidHandle)
        );
        assert_eq!(fnet_tcp_shutdown(h.net, copy), c(Code::InvalidHandle));
        // A new socket in the same record does not answer to the old copy.
        let mut again = TcpStream::default();
        let to = endpoint(ipv4(10, 0, 0, 1), 9);
        assert_eq!(
            fnet_connect(
                h.net,
                &raw const to,
                ptr::null(),
                &TCP.buffers,
                ptr::null(),
                &raw mut again
            ),
            OK
        );
        assert_eq!(
            fnet_tcp_status(h.net, copy, &raw mut st),
            c(Code::InvalidHandle)
        );
        assert_eq!(fnet_tcp_status(h.net, again, &raw mut st), OK);
        assert_eq!(fnet_tcp_status(h.net, client, &raw mut st), OK);
    }
}

#[test]
fn a_shutdown_after_the_peers_reset_is_refused() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (_, client, mut conn, at) = connected(&mut h);
    assert_eq!(unsafe { fnet_tcp_abort(h.net, &raw mut conn) }, OK);
    let _ = until(&mut h, at, |h| status(h, client).state == 0);
    let r = unsafe { fnet_tcp_shutdown(h.net, client) };
    assert_eq!(r, c(Code::InvalidState));
}

#[test]
fn another_kind_is_refused() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (mut listener, client, _, _) = connected(&mut h);
    // The same fields under another type: a C program would need a cast.
    let as_stream = TcpStream {
        index: listener.index,
        serial: listener.serial,
    };
    let mut as_listener = TcpListener {
        index: client.index,
        serial: client.serial,
    };
    let mut st = TcpStatus::default();
    let mut s = TcpStream::default();
    unsafe {
        assert_eq!(
            fnet_tcp_status(h.net, as_stream, &raw mut st),
            c(Code::InvalidHandle)
        );
        assert_eq!(
            fnet_accept(h.net, as_listener, &raw mut s),
            c(Code::InvalidHandle)
        );
        assert_eq!(
            fnet_listener_close(h.net, &raw mut as_listener),
            c(Code::InvalidHandle)
        );
        assert_eq!(
            fnet_tcp_status(h.net, client, &raw mut st),
            OK,
            "the stream is untouched"
        );
        assert_eq!(fnet_listener_close(h.net, &raw mut listener), OK);
    }
}

/// Nothing checks which network a handle is of. Used on another, it names
/// the record of its place there, when the serials are the same.
#[test]
fn a_handle_used_on_another_network_acts_on_the_record_of_its_place() {
    let (a, _qa) = Host::looped(1, &limits());
    let (b, _qb) = Host::looped(2, &limits());
    let to = endpoint(ipv4(10, 0, 0, 9), 9);
    let connect = |h: &Host, out: &mut TcpStream| {
        // SAFETY: the network is live, the pointers to live locals.
        let r = unsafe {
            fnet_connect(
                h.net,
                &raw const to,
                ptr::null(),
                &TCP.buffers,
                ptr::null(),
                &raw mut *out,
            )
        };
        assert_eq!(r, OK);
    };
    let (mut of_a, mut of_b) = (TcpStream::default(), TcpStream::default());
    let mut st = TcpStatus::default();
    connect(&a, &mut of_a);
    unsafe {
        assert_eq!(
            fnet_tcp_status(b.net, of_a, &raw mut st),
            c(Code::InvalidHandle),
            "b has no socket in that record"
        );
        connect(&b, &mut of_b);
        let mut moved = of_a;
        assert_eq!(fnet_tcp_abort(b.net, &raw mut moved), OK);
        assert_eq!(
            fnet_tcp_status(b.net, of_b, &raw mut st),
            c(Code::InvalidHandle),
            "b's socket was reset"
        );
        assert_eq!(fnet_tcp_status(a.net, of_a, &raw mut st), OK, "a's was not");
        // The record's next socket has another serial.
        connect(&b, &mut of_b);
        assert_eq!(
            fnet_tcp_status(b.net, of_a, &raw mut st),
            c(Code::InvalidHandle)
        );
    }
}

/// Fields a program made up name no socket: a record past the table, a
/// free record, another serial, and all zero.
#[test]
fn invented_handles_are_refused() {
    let (h, _q) = Host::looped(1, &limits());
    let to = endpoint(ipv4(10, 0, 0, 9), 9);
    let mut real = TcpStream::default();
    let mut st = TcpStatus::default();
    unsafe {
        let r = fnet_connect(
            h.net,
            &raw const to,
            ptr::null(),
            &TCP.buffers,
            ptr::null(),
            &raw mut real,
        );
        assert_eq!(r, OK);
        let made = |index, serial| TcpStream { index, serial };
        for mut handle in [
            made(0, 0),
            made(real.index, 0),
            made(real.index, real.serial + 1),
            made(real.index, u64::MAX),
            made(real.index + 1, real.serial),
            made(u32::MAX, real.serial),
        ] {
            let r = fnet_tcp_status(h.net, handle, &raw mut st);
            assert_eq!(r, c(Code::InvalidHandle), "{handle:?}");
            let r = fnet_tcp_abort(h.net, &raw mut handle);
            assert_eq!(r, c(Code::InvalidHandle), "{handle:?}");
        }
        assert_eq!(fnet_tcp_status(h.net, real, &raw mut st), OK, "untouched");
    }
}

#[test]
fn a_room_out_holds_the_network() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (listener, client, conn, at) = connected(&mut h);
    let mut room: *mut u8 = ptr::null_mut();
    let mut len = 0;
    let mut st = TcpStatus::default();
    let mut sent = 0;
    unsafe {
        assert_eq!(
            fnet_tcp_commit(h.net, client, 0),
            c(Code::InvalidCount),
            "no room out"
        );
        assert_eq!(
            fnet_tcp_reserve(h.net, client, &raw mut room, &raw mut len),
            OK
        );
        assert!(len > 0 && !room.is_null());
        // Everything else on the network waits: the poll, other sockets,
        // another buffer, and destroying it.
        assert_eq!(h.poll(at), c(Code::Busy));
        assert_eq!(fnet_tcp_status(h.net, conn, &raw mut st), c(Code::Busy));
        assert_eq!(
            fnet_tcp_send(h.net, client, b"x".as_ptr(), 1, &raw mut sent),
            c(Code::Busy)
        );
        assert_eq!(
            fnet_tcp_reserve(h.net, conn, &raw mut room, &raw mut len),
            c(Code::Busy)
        );
        assert_eq!(
            fnet_tcp_commit(h.net, conn, 0),
            c(Code::Busy),
            "another stream's commit"
        );
        assert_eq!(fnet_tcp_consume(h.net, client, 0), c(Code::Busy));
        let mut net = h.net;
        assert_eq!(fnet_destroy(&raw mut net), c(Code::Busy));
        assert_eq!(net, h.net);
        let mut s = TcpStream::default();
        assert_eq!(fnet_accept(h.net, listener, &raw mut s), c(Code::Busy));
        // Past the room: refused, nothing sent, and the room is back.
        assert_eq!(
            fnet_tcp_commit(h.net, client, len + 1),
            c(Code::InvalidCount)
        );
        assert_eq!(fnet_tcp_status(h.net, conn, &raw mut st), OK);
        assert_eq!(
            fnet_tcp_reserve(h.net, client, &raw mut room, &raw mut len),
            OK
        );
        // The room is the program's until the commit, refused calls or not.
        assert_eq!(h.poll(at), c(Code::Busy));
        room.copy_from_nonoverlapping(b"ping".as_ptr(), 4);
        assert_eq!(fnet_tcp_commit(h.net, client, 4), OK);
    }
    let _ = until(&mut h, at, |h| status(h, conn).recv_queue == 4);
}

#[test]
fn data_out_holds_the_network() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (_, client, conn, at) = connected(&mut h);
    let mut sent = 0;
    unsafe {
        assert_eq!(
            fnet_tcp_send(h.net, client, b"ping".as_ptr(), 4, &raw mut sent),
            OK
        );
    }
    let at = until(&mut h, at, |h| status(h, conn).recv_queue == 4);
    let mut data: *const u8 = ptr::null();
    let (mut room, mut len): (*mut u8, usize) = (ptr::null_mut(), 0);
    let mut st = TcpStatus::default();
    unsafe {
        assert_eq!(
            fnet_tcp_peek(h.net, conn, usize::MAX, &raw mut data, &raw mut len),
            OK
        );
        assert_eq!(std::slice::from_raw_parts(data, len), b"ping");
        assert_eq!(h.poll(at), c(Code::Busy));
        assert_eq!(
            fnet_tcp_consume(h.net, client, 1),
            c(Code::Busy),
            "not the stream with data out"
        );
        assert_eq!(std::slice::from_raw_parts(data, len), b"ping");
        assert_eq!(fnet_tcp_consume(h.net, conn, 2), OK);
        assert_eq!(h.poll(at), OK);
        // A room given back by fnet_cancel sends nothing.
        assert_eq!(
            fnet_tcp_reserve(h.net, client, &raw mut room, &raw mut len),
            OK
        );
        assert_eq!(fnet_cancel(h.net), OK);
        assert_eq!(fnet_tcp_commit(h.net, client, 1), c(Code::InvalidCount));
        assert_eq!(fnet_cancel(h.net), OK, "nothing out is fine");
        // Data given back by fnet_cancel stays ready.
        assert_eq!(
            fnet_tcp_peek(h.net, conn, usize::MAX, &raw mut data, &raw mut len),
            OK
        );
        assert_eq!(fnet_cancel(h.net), OK);
        assert_eq!(fnet_tcp_status(h.net, conn, &raw mut st), OK);
        assert_eq!(st.recv_queue, 2);
        // Consume needs no buffer out, after a peek.
        assert_eq!(fnet_tcp_consume(h.net, conn, 2), OK);
        assert_eq!(
            fnet_tcp_peek(h.net, conn, usize::MAX, &raw mut data, &raw mut len),
            c(Code::WouldBlock)
        );
        assert_eq!(
            fnet_tcp_status(h.net, conn, &raw mut st),
            OK,
            "a refused peek leaves nothing out"
        );
    }
}

#[test]
fn a_device_calling_back_in_is_refused() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (_, client, _, at) = connected(&mut h);
    h.wire.reenter = true;
    let mut sent = 0;
    unsafe {
        assert_eq!(
            fnet_tcp_send(h.net, client, b"x".as_ptr(), 1, &raw mut sent),
            OK
        );
    }
    assert_eq!(h.poll(at), OK);
    assert!(!h.wire.reentered.is_empty(), "the callbacks ran");
    assert!(h.wire.reentered.iter().all(|r| *r == c(Code::Busy)));
    h.wire.reenter = false;
    let mut delay = 0;
    unsafe {
        assert_eq!(
            fnet_poll_delay(h.net, 0, &raw mut delay),
            OK,
            "after the poll calls work again"
        );
    }
}

#[test]
fn rows_and_records_run_out() {
    const ONE: TcpGroup = TcpGroup { count: 1, ..TCP };
    let small = groups(&[ONE], &[]);
    let (h, _q) = Host::looped(1, &small);
    let mut l = TcpListener::default();
    let mut s = TcpStream::default();
    let to = endpoint(ipv4(10, 0, 0, 1), 7);
    unsafe {
        assert_eq!(
            fnet_listen(h.net, &any(7), 1, &TCP.buffers, ptr::null(), &raw mut l),
            OK
        );
        assert_eq!(
            fnet_connect(
                h.net,
                &raw const to,
                ptr::null(),
                &TCP.buffers,
                ptr::null(),
                &raw mut s
            ),
            c(Code::Full)
        );
        assert_eq!(s, TcpStream::default(), "nothing written on a refusal");
    }
}

#[test]
fn null_pointers_are_refused_for_listeners() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (listener, _, _, _) = connected(&mut h);
    let null_code = c(Code::Null);
    unsafe {
        assert_eq!(
            fnet_listen(
                h.net,
                ptr::null(),
                1,
                &TCP.buffers,
                ptr::null(),
                &mut TcpListener::default()
            ),
            null_code
        );
        assert_eq!(
            fnet_listen(
                h.net,
                &any(9),
                1,
                &TCP.buffers,
                ptr::null(),
                ptr::null_mut()
            ),
            null_code
        );
        assert_eq!(fnet_accept(h.net, listener, ptr::null_mut()), null_code);
        assert_eq!(
            fnet_is_listening(h.net, listener, ptr::null_mut()),
            null_code
        );
        assert_eq!(fnet_listener_close(h.net, ptr::null_mut()), null_code);
    }
}

#[test]
fn null_pointers_are_refused_for_streams() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (_, client, _, _) = connected(&mut h);
    let mut st = TcpStatus::default();
    let mut n = 0;
    let null_code = c(Code::Null);
    unsafe {
        assert_eq!(
            fnet_connect(
                h.net,
                ptr::null(),
                ptr::null(),
                &TCP.buffers,
                ptr::null(),
                &mut TcpStream::default()
            ),
            null_code
        );
        assert_eq!(
            fnet_tcp_send(h.net, client, ptr::null(), 1, &raw mut n),
            null_code
        );
        assert_eq!(
            fnet_tcp_send(h.net, client, ptr::null(), 0, ptr::null_mut()),
            null_code
        );
        assert_eq!(
            fnet_tcp_send(h.net, client, ptr::null(), 0, &raw mut n),
            OK,
            "no octets need no pointer"
        );
        assert_eq!(
            fnet_tcp_recv(h.net, client, ptr::null_mut(), 1, &raw mut n),
            null_code
        );
        assert_eq!(
            fnet_tcp_peek_slice(h.net, client, ptr::null_mut(), 0, ptr::null_mut()),
            null_code
        );
        assert_eq!(fnet_tcp_status(h.net, client, ptr::null_mut()), null_code);
        assert_eq!(fnet_tcp_options(h.net, client, ptr::null_mut()), null_code);
        assert_eq!(fnet_tcp_set_options(h.net, client, ptr::null()), null_code);
        assert_eq!(fnet_tcp_close(h.net, ptr::null_mut()), null_code);
        assert_eq!(fnet_tcp_abort(h.net, ptr::null_mut()), null_code);
        assert_eq!(
            fnet_tcp_reserve(h.net, client, ptr::null_mut(), &raw mut n),
            null_code
        );
        assert_eq!(
            fnet_tcp_peek(h.net, client, usize::MAX, ptr::null_mut(), &raw mut n),
            null_code
        );
        assert_eq!(fnet_tcp_status(h.net, client, &raw mut st), OK);
    }
}

#[test]
fn null_networks_are_refused() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (listener, client, _, _) = connected(&mut h);
    let null = ptr::null_mut::<Net>();
    let mut st = TcpStatus::default();
    let null_code = c(Code::Null);
    unsafe {
        assert_eq!(fnet_tcp_status(null, client, &raw mut st), null_code);
        assert_eq!(fnet_tcp_shutdown(null, client), null_code);
        assert_eq!(fnet_tcp_commit(null, client, 0), null_code);
        assert_eq!(fnet_tcp_consume(null, client, 0), null_code);
        assert_eq!(fnet_cancel(null), null_code);
        assert_eq!(
            fnet_accept(null, listener, &mut TcpStream::default()),
            null_code
        );
        // Still usable after all of it.
        assert_eq!(fnet_tcp_status(h.net, client, &raw mut st), OK);
    }
}

#[test]
fn commit_checks_handle_when_idle_and_consume_clears_on_invalid_count() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (listener, mut client, conn, at) = connected(&mut h);
    let mut sent = 0;
    unsafe {
        assert_eq!(
            fnet_tcp_send(h.net, client, b"ping".as_ptr(), 4, &raw mut sent),
            OK
        );
    }
    let _ = until(&mut h, at, |h| status(h, conn).recv_queue == 4);

    let wrong_kind = TcpStream {
        index: listener.index,
        serial: listener.serial,
    };
    let mut data: *const u8 = ptr::null();
    let mut len = 0;
    let mut st = TcpStatus::default();
    unsafe {
        // Past the first run of ready octets: refused, nothing taken, and the
        // data buffer is given back, matching fnet_tcp_commit.
        assert_eq!(
            fnet_tcp_peek(h.net, conn, usize::MAX, &raw mut data, &raw mut len),
            OK
        );
        assert_eq!(len, 4);
        assert_eq!(
            fnet_tcp_consume(h.net, conn, len + 1),
            c(Code::InvalidCount)
        );
        assert_eq!(
            fnet_tcp_status(h.net, conn, &raw mut st),
            OK,
            "failed consume gives the buffer back"
        );
        assert_eq!(st.recv_queue, 4, "nothing was taken");
        assert_eq!(fnet_tcp_consume(h.net, conn, 4), OK);
        assert_eq!(fnet_tcp_status(h.net, conn, &raw mut st), OK);
        assert_eq!(st.recv_queue, 0);

        // With nothing out, invalid handles are refused as invalid before
        // reporting that no room is reserved.
        assert_eq!(
            fnet_tcp_commit(h.net, TcpStream::default(), 0),
            c(Code::InvalidHandle)
        );
        assert_eq!(
            fnet_tcp_commit(h.net, wrong_kind, 0),
            c(Code::InvalidHandle)
        );
        assert_eq!(
            fnet_tcp_consume(h.net, TcpStream::default(), 0),
            c(Code::InvalidHandle)
        );
        assert_eq!(
            fnet_tcp_consume(h.net, wrong_kind, 0),
            c(Code::InvalidHandle)
        );

        let stale = client;
        assert_eq!(fnet_tcp_close(h.net, &raw mut client), OK);
        assert_eq!(fnet_tcp_commit(h.net, stale, 0), c(Code::InvalidHandle));
        assert_eq!(fnet_tcp_consume(h.net, stale, 0), c(Code::InvalidHandle));
    }
}

#[test]
fn a_room_reserved_before_the_handshake_is_sent_after_it() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (mut listener, mut client) = (TcpListener::default(), TcpStream::default());
    let server = endpoint(ipv4(10, 0, 0, 1), 7);
    unsafe {
        let r = fnet_listen(
            h.net,
            &any(7),
            1,
            &TCP.buffers,
            ptr::null(),
            &raw mut listener,
        );
        assert_eq!(r, OK);
        let r = fnet_connect(
            h.net,
            &raw const server,
            ptr::null(),
            &TCP.buffers,
            ptr::null(),
            &raw mut client,
        );
        assert_eq!(r, OK);
        // SYN-SENT: the SYN has not even left.
        assert_eq!(status(&h, client).may_send, 0);
        let (mut room, mut len) = (ptr::null_mut(), 0);
        assert_eq!(
            fnet_tcp_reserve(h.net, client, &raw mut room, &raw mut len),
            OK
        );
        assert!(len >= 5);
        ptr::copy_nonoverlapping(b"early".as_ptr(), room, 5);
        assert_eq!(fnet_tcp_commit(h.net, client, 5), OK);
    }
    let mut conn = TcpStream::default();
    let at = until(
        &mut h,
        0,
        |h| unsafe { fnet_accept(h.net, listener, &raw mut conn) } == OK,
    );
    let mut got = Vec::new();
    until(&mut h, at, |h| {
        let (mut data, mut len) = (ptr::null(), 0);
        let r = unsafe { fnet_tcp_peek(h.net, conn, usize::MAX, &raw mut data, &raw mut len) };
        if r == OK {
            got.extend_from_slice(unsafe { std::slice::from_raw_parts(data, len) });
            assert_eq!(unsafe { fnet_tcp_consume(h.net, conn, len) }, OK);
        } else {
            assert_eq!(r, c(Code::WouldBlock));
        }
        got.len() >= 5
    });
    assert_eq!(got, b"early");
}

/// 1,400 octets ready, 948 of them before the end of the receive buffer:
/// `fnet_tcp_peek_slice` gives them all and `fnet_tcp_consume` takes them, but not
/// one more than were given.
#[test]
fn consume_takes_what_peek_gave_across_the_buffer_end() {
    let (mut h, _q) = Host::looped(1, &limits());
    let (_, client, conn, at) = connected(&mut h);
    let data: Vec<u8> = (0..2500_u32).map(|i| i as u8).collect();
    let mut buf = [0; 2048];
    let (mut n, mut run) = (0, ptr::null());
    unsafe {
        let r = fnet_tcp_send(h.net, client, data.as_ptr(), 1500, &raw mut n);
        assert_eq!((r, n), (OK, 1500));
    }
    let at = until(&mut h, at, |h| status(h, conn).recv_queue == 1500);
    unsafe {
        let r = fnet_tcp_recv(h.net, conn, buf.as_mut_ptr(), 1100, &raw mut n);
        assert_eq!((r, n), (OK, 1100));
    }
    let at = until(&mut h, at, |h| status(h, client).send_queue == 0);
    unsafe {
        let r = fnet_tcp_send(h.net, client, data[1500..].as_ptr(), 1000, &raw mut n);
        assert_eq!((r, n), (OK, 1000));
    }
    until(&mut h, at, |h| status(h, conn).recv_queue == 1400);
    unsafe {
        assert_eq!(
            fnet_tcp_peek(h.net, conn, usize::MAX, &raw mut run, &raw mut n),
            OK
        );
        assert_eq!(n, 948, "up to the end of the buffer");
        let r = fnet_tcp_consume(h.net, conn, 949);
        assert_eq!(r, c(Code::InvalidCount), "one octet not given");

        let r = fnet_tcp_peek_slice(h.net, conn, buf.as_mut_ptr(), 1300, &raw mut n);
        assert_eq!((r, n), (OK, 1300));
        assert_eq!(buf[..n], data[1100..2400]);
        let r = fnet_tcp_consume(h.net, conn, 1301);
        assert_eq!(r, c(Code::InvalidCount), "one octet not given");
        assert_eq!(fnet_tcp_consume(h.net, conn, 1300), OK);

        let r = fnet_tcp_recv(h.net, conn, buf.as_mut_ptr(), 2048, &raw mut n);
        assert_eq!((r, n), (OK, 100));
        assert_eq!(buf[..n], data[2400..]);
    }
}
