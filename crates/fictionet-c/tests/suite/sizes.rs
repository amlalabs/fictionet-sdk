//! Sizes given where a socket is opened, and the backlog of a listener.

use std::ptr;

use super::allocator::Ledger;
use super::common::{Host, OK, Queue, Shared, any, c, capacity, endpoint, ipv4, loopback};
use fictionet_c::types::{
    Capacity, DF_DO, DF_DONT, Limits, TcpBuffers, TcpGroup, TcpListener, TcpStatus, TcpStream,
    UdpBuffers, UdpGroup, UdpOptions, UdpSocket, UdpStatus,
};
use fictionet_c::*;

const fn tcp(receive_bytes: usize, send_bytes: usize) -> TcpBuffers {
    TcpBuffers {
        receive_bytes,
        send_bytes,
    }
}

const fn udp(datagrams: usize, bytes: usize) -> UdpBuffers {
    UdpBuffers { datagrams, bytes }
}

/// Opens a listener on `port`.
fn listen(h: &Host, port: u16, backlog: usize, buffers: &TcpBuffers) -> (i32, TcpListener) {
    let mut listener = TcpListener::default();
    // SAFETY (each call in this file): the pointers are to live values or
    // null, and `h.net` is live.
    let code = unsafe {
        fnet_listen(
            h.net,
            &any(port),
            backlog,
            buffers,
            ptr::null(),
            &raw mut listener,
        )
    };
    (code, listener)
}

/// Opens a connection to 10.0.0.1, port 80.
fn connect(h: &Host, buffers: *const TcpBuffers) -> (i32, TcpStream) {
    let mut stream = TcpStream::default();
    let to = endpoint(ipv4(10, 0, 0, 1), 80);
    let code = unsafe {
        fnet_connect(
            h.net,
            &raw const to,
            ptr::null(),
            buffers,
            ptr::null(),
            &raw mut stream,
        )
    };
    (code, stream)
}

fn bind(h: &Host, port: u16, buffers: *const UdpBuffers) -> (i32, UdpSocket) {
    let mut socket = UdpSocket::default();
    let code = unsafe { fnet_bind_udp(h.net, &any(port), buffers, ptr::null(), &raw mut socket) };
    (code, socket)
}

/// The two sizes of a connection.
fn tcp_sizes(h: &Host, stream: TcpStream) -> (usize, usize) {
    let mut status = TcpStatus::default();
    assert_eq!(
        unsafe { fnet_tcp_status(h.net, stream, &raw mut status) },
        OK
    );
    (status.recv_capacity, status.send_capacity)
}

/// The datagrams and the octets of a socket's queues.
fn udp_sizes(h: &Host, socket: UdpSocket) -> (usize, usize) {
    let mut status = UdpStatus::default();
    assert_eq!(
        unsafe { fnet_udp_status(h.net, socket, &raw mut status) },
        OK
    );
    (status.packet_recv_capacity, status.payload_recv_capacity)
}

/// How many clients `fnet_accept` gives now.
fn accept_all(h: &Host, listener: TcpListener) -> usize {
    let mut taken = 0;
    loop {
        let mut stream = TcpStream::default();
        let code = unsafe { fnet_accept(h.net, listener, &raw mut stream) };
        if code == c(Code::WouldBlock) {
            return taken;
        }
        assert_eq!(code, OK);
        taken += 1;
    }
}

/// A network on `ledger` that starts without a socket.
fn empty(ledger: &Ledger) -> (Host, Shared<Queue>) {
    let (wire, q) = loopback();
    let made = Host::create(wire, 1, ptr::null(), &ledger.functions());
    (made.expect("a network"), q)
}

#[test]
fn sockets_of_one_network_differ_in_size() {
    let ledger = Ledger::new(usize::MAX);
    let (h, _q) = empty(&ledger);
    let (code, small) = connect(&h, &tcp(1000, 2000));
    assert_eq!((code, tcp_sizes(&h, small)), (OK, (1000, 2000)));
    let (code, standard) = connect(&h, ptr::null());
    assert_eq!((code, tcp_sizes(&h, standard)), (OK, (65_536, 65_536)));
    let (code, small) = bind(&h, 1, &udp(2, 1500));
    assert_eq!((code, udp_sizes(&h, small)), (OK, (2, 1500)));
    let (code, standard) = bind(&h, 2, ptr::null());
    assert_eq!((code, udp_sizes(&h, standard)), (OK, (16, 65_536)));
}

#[test]
fn a_backlog_of_clients_waits_and_a_poll_asks_for_nothing() {
    let ledger = Ledger::new(usize::MAX);
    let (mut h, _q) = empty(&ledger);
    let (code, listener) = listen(&h, 80, 3, &tcp(100, 100));
    assert_eq!(code, OK);
    for _ in 0..4 {
        assert_eq!(connect(&h, &tcp(100, 100)).0, OK);
    }
    let taken = ledger.granted.get();
    for ms in 0..8 {
        assert_eq!(h.poll(ms), OK);
    }
    assert_eq!(ledger.granted.get(), taken);
    assert_eq!(accept_all(&h, listener), 3, "the fourth was refused");
}

#[test]
fn a_capacity_is_of_places() {
    let ledger = Ledger::new(usize::MAX);
    let (wire, _q) = loopback();
    let capacity = Capacity {
        tcp_sockets: 9,
        udp_sockets: 9,
        ..Capacity::default()
    };
    let h = Host::create(wire, 1, &raw const capacity, &ledger.functions()).expect("a network");
    for port in 1..10 {
        let before = ledger.live();
        assert_eq!(listen(&h, port, 1, &tcp(10, 10)).0, OK);
        assert_eq!(ledger.live(), before + 5, "two buffers and three tables");
        assert_eq!(bind(&h, port, &udp(1, 1500)).0, OK);
        assert_eq!(ledger.live(), before + 9, "two queues of two blocks");
    }
}

#[test]
fn bad_arguments_open_nothing() {
    let ledger = Ledger::new(usize::MAX);
    let (wire, _q) = loopback();
    let h = Host::create(wire, 1, &capacity(), &ledger.functions()).expect("a network");
    let before = ledger.live();
    let bad = c(Code::InvalidOption);
    assert_eq!(listen(&h, 80, 0, &tcp(100, 100)).0, bad);
    assert_eq!(listen(&h, 80, 1, &tcp(usize::MAX, 100)).0, bad);
    assert_eq!(connect(&h, &tcp(usize::MAX, 100)).0, bad);
    assert_eq!(bind(&h, 1, &udp(0, 1500)).0, bad);
    assert_eq!(bind(&h, 1, &udp(1, 1451)).0, bad);
    assert_eq!(ledger.live(), before);
}

/// The hop limit and the flags of the first IPv4 packet a socket opened with
/// `options` sends.
fn sent_with(options: *const UdpOptions) -> (u8, u8) {
    let ledger = Ledger::new(usize::MAX);
    let (mut h, _q) = empty(&ledger);
    let mut socket = UdpSocket::default();
    let to = endpoint(ipv4(10, 0, 0, 2), 9);
    let (rx, tx) = (Shared::new(Queue::default()), Shared::new(Queue::default()));
    (h.wire.rx, h.wire.tx) = (rx.raw(), tx.raw());
    unsafe {
        let r = fnet_bind_udp(h.net, &any(1), ptr::null(), options, &raw mut socket);
        assert_eq!(r, OK);
        let r = fnet_udp_send_to(h.net, socket, b"hi".as_ptr(), 2, &raw const to);
        assert_eq!(r, OK);
    }
    assert_eq!(h.poll(0), OK);
    let packet = tx.frames.back().expect("a packet");
    (packet[8], packet[6] >> 5)
}

#[test]
fn a_udp_socket_opens_with_its_settings() {
    const DONT_FRAGMENT: u8 = 0b010;
    let options = |hop_limit, df_mode| UdpOptions {
        hop_limit,
        df_mode,
        ..UdpOptions::default()
    };
    assert_eq!(sent_with(ptr::null()), (64, DONT_FRAGMENT));
    assert_eq!(sent_with(&UdpOptions::default()), (64, DONT_FRAGMENT));
    assert_eq!(sent_with(&options(9, DF_DO)), (9, DONT_FRAGMENT));
    assert_eq!(sent_with(&options(0, DF_DONT)), (64, 0));

    let ledger = Ledger::new(usize::MAX);
    let (h, _q) = empty(&ledger);
    let before = ledger.live();
    let mut socket = UdpSocket::default();
    let unknown = options(0, 3);
    let r = unsafe {
        fnet_bind_udp(
            h.net,
            &any(1),
            ptr::null(),
            &raw const unknown,
            &raw mut socket,
        )
    };
    assert_eq!(r, c(Code::Argument));
    assert_eq!(ledger.live(), before);
}

#[test]
fn a_network_in_the_programs_memory_has_groups_of_sizes() {
    let tcp_groups = [
        TcpGroup {
            count: 1,
            buffers: tcp(9000, 9000),
        },
        TcpGroup {
            count: 2,
            buffers: tcp(100, 100),
        },
    ];
    let udp_groups = [UdpGroup {
        count: 1,
        buffers: udp(4, 2000),
    }];
    let limits = Limits {
        tcp: tcp_groups.as_ptr(),
        tcp_len: tcp_groups.len(),
        udp: udp_groups.as_ptr(),
        udp_len: udp_groups.len(),
        ..Limits::default()
    };
    let (h, _q) = Host::looped(1, &limits);
    let mut sizes = Vec::new();
    for _ in 0..3 {
        let (code, stream) = connect(&h, &tcp(50, 50));
        assert_eq!(code, OK);
        sizes.push(tcp_sizes(&h, stream));
    }
    assert_eq!(sizes, [(100, 100), (100, 100), (9000, 9000)]);
    assert_eq!(connect(&h, &tcp(1, 1)).0, c(Code::Full));
    let (code, socket) = bind(&h, 1, &udp(1, 1500));
    assert_eq!((code, udp_sizes(&h, socket)), (OK, (4, 2000)));
    assert_eq!(bind(&h, 2, &udp(1, 1500)).0, c(Code::Full));
}
