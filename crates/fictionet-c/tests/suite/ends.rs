//! The codes that tell refusals apart: how a connection ended, read after
//! the octets it left, and why a UDP bind was refused.

use std::ffi::CStr;
use std::ptr;

use super::common::{Host, OK, Queue, Shared, TCP, UDP, any, c, endpoint, ipv4, limits, pair};
use fictionet_c::types::{Endpoint, TcpListener, TcpOptions, TcpStatus, TcpStream, UdpSocket};
use fictionet_c::*;

/// What the peer sent before the connection ended.
const DATA: &[u8] = b"unread";

/// Our network, 10.0.0.1, and its peer, 10.0.0.2.
struct World {
    ours: Host,
    peer: Host,
    now: u64,
    _queues: (Shared<Queue>, Shared<Queue>),
}

impl World {
    fn new() -> Self {
        let (ours, peer, ab, ba) = pair(&limits());
        Self {
            ours,
            peer,
            now: 0,
            _queues: (ab, ba),
        }
    }

    /// Polls both hosts for `ms` milliseconds.
    fn run(&mut self, ms: u64) {
        for _ in 0..ms {
            self.now += 1;
            assert_eq!(self.ours.poll(self.now), OK);
            assert_eq!(self.peer.poll(self.now), OK);
        }
    }

    /// A connection from our network to port 7 of the peer, over which the
    /// peer sent [`DATA`]: our end, its octets unread, and the peer's.
    fn with_unread(&mut self) -> (TcpStream, TcpStream) {
        let mut listener = TcpListener::default();
        let (mut stream, mut theirs) = (TcpStream::default(), TcpStream::default());
        let to = endpoint(ipv4(10, 0, 0, 2), 7);
        let mut sent = 0;
        // SAFETY (each call in this file): the pointers are to live locals,
        // and the networks are live.
        unsafe {
            let r = fnet_listen(
                self.peer.net,
                &any(7),
                1,
                &TCP.buffers,
                ptr::null(),
                &raw mut listener,
            );
            assert_eq!(r, OK);
        }
        assert_eq!(connect(&self.ours, to, &mut stream), OK);
        self.run(10);
        unsafe {
            let r = fnet_accept(self.peer.net, listener, &raw mut theirs);
            assert_eq!(r, OK);
            let len = DATA.len();
            let r = fnet_tcp_send(self.peer.net, theirs, DATA.as_ptr(), len, &raw mut sent);
            assert_eq!((r, sent), (OK, len));
        }
        self.run(300);
        (stream, theirs)
    }

    /// Our `stream` is closed. It gives `data`, then `code` from every read,
    /// the same each time.
    fn reads(&self, stream: TcpStream, data: &[u8], code: Code) {
        let net = self.ours.net;
        let mut st = TcpStatus::default();
        assert_eq!(unsafe { fnet_tcp_status(net, stream, &raw mut st) }, OK);
        assert_eq!((st.state, st.recv_queue), (0, data.len()), "CLOSED");
        let mut buf = [0; 16];
        let mut n = 0;
        // In two reads, with a look at the whole before each.
        for part in data.chunks(4) {
            unsafe {
                let r = fnet_tcp_peek_slice(net, stream, buf.as_mut_ptr(), 16, &raw mut n);
                assert_eq!(r, OK);
                assert!(data.ends_with(&buf[..n]) && n >= part.len());
                let r = fnet_tcp_recv(net, stream, buf.as_mut_ptr(), part.len(), &raw mut n);
                assert_eq!((r, &buf[..n]), (OK, part));
            }
        }
        // A refused read leaves the buffer and the count as they were.
        buf = [0xa5; 16];
        n = 23;
        for _ in 0..3 {
            let mut run = ptr::null();
            unsafe {
                let r = fnet_tcp_recv(net, stream, buf.as_mut_ptr(), 16, &raw mut n);
                assert_eq!(r, c(code));
                let r = fnet_tcp_peek_slice(net, stream, buf.as_mut_ptr(), 16, &raw mut n);
                assert_eq!(r, c(code));
                let r = fnet_tcp_peek(net, stream, usize::MAX, &raw mut run, &raw mut n);
                assert_eq!(r, c(code));
            }
            assert_eq!((buf, n), ([0xa5; 16], 23), "{code:?}");
        }
    }
}

/// What the peer has acknowledged, counted as the porting guide says.
#[derive(Default)]
struct Count {
    acknowledged: usize,
    /// What was accepted, and not acknowledged when we looked last.
    queued: usize,
}

impl Count {
    /// Sends all of `data`.
    fn send(&mut self, w: &World, stream: TcpStream, data: &[u8]) {
        let mut sent = 0;
        let r =
            unsafe { fnet_tcp_send(w.ours.net, stream, data.as_ptr(), data.len(), &raw mut sent) };
        assert_eq!((r, sent), (OK, data.len()));
        self.queued += sent;
    }

    /// Looks after a poll. Says whether the count goes on.
    fn look(&mut self, w: &World, stream: TcpStream) -> bool {
        let mut st = TcpStatus::default();
        assert_eq!(
            unsafe { fnet_tcp_status(w.ours.net, stream, &raw mut st) },
            OK
        );
        // CLOSED
        if st.state == 0 {
            return false;
        }
        self.acknowledged += self.queued - st.send_queue;
        self.queued = st.send_queue;
        true
    }
}

fn connect(h: &Host, to: Endpoint, stream: &mut TcpStream) -> i32 {
    unsafe {
        fnet_connect(
            h.net,
            &raw const to,
            ptr::null(),
            &TCP.buffers,
            ptr::null(),
            &raw mut *stream,
        )
    }
}

fn says(code: Code, text: &CStr) {
    let m = unsafe { CStr::from_ptr(fnet_error_message(c(code))) };
    assert_eq!(m, text);
}

#[test]
fn a_reset_connection_gives_its_octets_then_reset() {
    let mut w = World::new();
    let (stream, mut theirs) = w.with_unread();
    assert_eq!(unsafe { fnet_tcp_abort(w.peer.net, &raw mut theirs) }, OK);
    w.run(10);
    w.reads(stream, DATA, Code::Reset);
    says(Code::Reset, c"the peer reset the connection");
}

/// A timeout empties the send queue, and acknowledges nothing.
#[test]
fn the_acknowledged_octets_can_be_counted_until_the_connection_ends() {
    let mut w = World::new();
    let (stream, _) = w.with_unread();
    let mut options = TcpOptions::default();
    unsafe {
        assert_eq!(fnet_tcp_options(w.ours.net, stream, &raw mut options), OK);
        options.timeout_us = 2_000_000;
        assert_eq!(
            fnet_tcp_set_options(w.ours.net, stream, &raw const options),
            OK
        );
    }
    let mut count = Count::default();
    count.send(&w, stream, b"first");
    assert!(count.look(&w, stream));
    assert_eq!(count.acknowledged, 0);
    // More is sent between two looks.
    count.send(&w, stream, b" second");
    w.run(300);
    assert!(count.look(&w, stream));
    assert_eq!((count.acknowledged, count.queued), (12, 0));
    // The peer is gone.
    count.send(&w, stream, b"lost");
    while count.look(&w, stream) {
        assert_eq!((count.acknowledged, count.queued), (12, 4));
        w.now += 1;
        assert_eq!(w.ours.poll(w.now), OK);
        assert!(w.now < 10_000);
    }
    assert_eq!((count.acknowledged, count.queued), (12, 4));
    w.reads(stream, DATA, Code::TimedOut);
}

#[test]
fn a_timed_out_connection_gives_its_octets_then_timed_out() {
    let mut w = World::new();
    let (stream, _) = w.with_unread();
    let net = w.ours.net;
    let mut options = TcpOptions::default();
    let mut sent = 0;
    unsafe {
        assert_eq!(fnet_tcp_options(net, stream, &raw mut options), OK);
        options.timeout_us = 2_000_000;
        assert_eq!(fnet_tcp_set_options(net, stream, &raw const options), OK);
        let r = fnet_tcp_send(net, stream, b"lost".as_ptr(), 4, &raw mut sent);
        assert_eq!((r, sent), (OK, 4));
    }
    // The peer is gone: it is polled no more, so nothing is answered.
    for _ in 0..5000 {
        w.now += 1;
        assert_eq!(w.ours.poll(w.now), OK);
    }
    w.reads(stream, DATA, Code::TimedOut);
    says(Code::TimedOut, c"the connection timed out");
}

/// A refused connection never finished its handshake, so it has no octets
/// to give first.
#[test]
fn a_refused_connection_gives_refused() {
    let mut w = World::new();
    let mut stream = TcpStream::default();
    // No socket of the peer listens on port 81.
    let to = endpoint(ipv4(10, 0, 0, 2), 81);
    assert_eq!(connect(&w.ours, to, &mut stream), OK);
    for read in [fnet_tcp_recv, fnet_tcp_peek_slice] {
        let (mut buf, mut n) = ([0xa5; 4], 23);
        let r = unsafe { read(w.ours.net, stream, buf.as_mut_ptr(), 4, &raw mut n) };
        // RFC 9293 section 3.10.3, SYN-SENT: "Queue for processing after
        // entering ESTABLISHED state."
        assert_eq!(r, c(Code::WouldBlock), "before the handshake is done");
        assert_eq!((buf, n), ([0xa5; 4], 23));
    }
    w.run(10);
    w.reads(stream, b"", Code::Refused);
    says(Code::Refused, c"the connection was refused");
}

#[test]
fn a_bind_to_a_port_in_use_and_to_an_address_not_held() {
    let (h, _q) = Host::looped(1, &limits());
    let (mut held, mut other) = (UdpSocket::default(), UdpSocket::default());
    let elsewhere = endpoint(ipv4(10, 0, 0, 9), 53);
    unsafe {
        assert_eq!(
            fnet_bind_udp(h.net, &any(53), &UDP.buffers, ptr::null(), &raw mut held),
            OK
        );
        for _ in 0..2 {
            let r = fnet_bind_udp(h.net, &any(53), &UDP.buffers, ptr::null(), &raw mut other);
            assert_eq!(r, c(Code::InUse));
            let r = fnet_bind_udp(
                h.net,
                &raw const elsewhere,
                &UDP.buffers,
                ptr::null(),
                &raw mut other,
            );
            assert_eq!(r, c(Code::NotLocal));
        }
        assert_eq!(other, UdpSocket::default(), "no socket was made");
        // Closed, the port is free.
        assert_eq!(fnet_udp_close(h.net, &raw mut held), OK);
        assert_eq!(
            fnet_bind_udp(h.net, &any(53), &UDP.buffers, ptr::null(), &raw mut other),
            OK
        );
    }
    says(Code::InUse, c"the port is in use");
    says(Code::NotLocal, c"the interface does not hold the address");
}
