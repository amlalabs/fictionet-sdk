//! The typed socket set behind a `Net`: handles, removal, the in-place
//! calls and their counts, the UDP place, the layout, and a device that
//! lends too little.

use fictionet_core::{Address, Cidr};
use fictionet_net::error::{BuildError, RecvError, SendError, UdpRecvError, UdpSendError};
use fictionet_net::memory::{Arena, LayoutError};
use fictionet_net::phy::Device;
use fictionet_net::socket::tcp::State;
use fictionet_net::socket::{Endpoint, LocalPort};
use fictionet_net::time::Instant;
use fictionet_net::wire::HardwareAddress;
use fictionet_net::{BorrowedNet, Limits, Net, TcpListener, TcpStream};

use super::memory::{Link, Memory, links, net_limits};

/// A network at 10.0.0.`host` on `device` holding `limits`, on `memory`,
/// its UDP ports drawn from `[host; 32]`.
fn net_in<'a>(
    memory: &'a mut Memory<'a>,
    device: &mut Link,
    host: u8,
    limits: Limits,
) -> BorrowedNet<'a> {
    let mut net = Net::builder(
        HardwareAddress::Ip,
        super::secrets_of(u64::from(host), host),
        limits,
    )
    .build_in(memory.arenas(), device, Instant::from_millis(0))
    .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, host]), 24).unwrap()])
        .unwrap();
    net
}

/// Memory of exactly the layout of `limits`.
fn memory<'a>(limits: &Limits) -> Memory<'a> {
    Memory::new(&limits.layout().expect("a layout"))
}

/// Polls both ends from `from` ms until `done` or 2000 ms; the time reached.
fn run<'a, 'b>(
    (na, da): (&mut BorrowedNet<'a>, &mut Link),
    (nb, db): (&mut BorrowedNet<'b>, &mut Link),
    from: i64,
    mut done: impl FnMut(&mut BorrowedNet<'a>, &mut BorrowedNet<'b>) -> bool,
) -> i64 {
    for ms in from..from + 2000 {
        let now = Instant::from_millis(ms);
        na.poll(now, da);
        nb.poll(now, db);
        if done(na, nb) {
            return ms;
        }
    }
    panic!("not done by {}", from + 2000);
}

fn established(net: &BorrowedNet<'_>, s: &TcpStream) -> bool {
    net.tcp(s)
        .status()
        .is_ok_and(|st| st.state == State::Established)
}

/// Takes the listener's connection into `server` once it is established.
fn accepted(
    net: &mut BorrowedNet<'_>,
    listener: &mut TcpListener,
    server: &mut Option<TcpStream>,
) -> bool {
    if server.is_none() {
        *server = net.accept(listener).unwrap();
    }
    server.as_ref().is_some_and(|s| established(net, s))
}

#[test]
fn send_written_takes_no_more_than_the_room_and_no_room_past_a_poll() {
    let (mut a, mut b) = links();
    let (la, lb) = (net_limits(1, 0), net_limits(1, 0));
    let (mut ma, mut mb) = (memory(&la), memory(&lb));
    let mut na = net_in(&mut ma, &mut a, 1, la);
    let mut nb = net_in(&mut mb, &mut b, 2, lb);
    let mut listener = nb.listen(80).unwrap();
    let remote = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
    let client = na.connect(remote, LocalPort::Any).unwrap();
    assert!(
        !na.tcp_mut(&client).reserve().unwrap().is_empty(),
        "SYN-SENT queues data (RFC 9293 section 3.10.2)"
    );
    let mut server = None;
    let t = run((&mut na, &mut a), (&mut nb, &mut b), 0, |na, nb| {
        established(na, &client) && accepted(nb, &mut listener, &mut server)
    });
    let server = server.unwrap();
    let mut sender = na.tcp_mut(&client);
    let room = sender.reserve().unwrap();
    let len = room.len();
    room[..5].copy_from_slice(b"hello");
    assert_eq!(sender.commit(len + 1), Err(SendError::InvalidCount));
    let _ = sender.reserve().unwrap();
    na.poll(Instant::from_millis(t + 1), &mut a);
    let mut sender = na.tcp_mut(&client);
    assert_eq!(
        sender.commit(5),
        Err(SendError::InvalidCount),
        "a poll gives the room up"
    );
    let room = sender.reserve().unwrap();
    room[..5].copy_from_slice(b"hello");
    sender.commit(5).unwrap();
    assert_eq!(
        nb.tcp(&server).fill_buf().err(),
        Some(RecvError::WouldBlock),
        "nothing yet"
    );
    run((&mut na, &mut a), (&mut nb, &mut b), t + 2, |_, nb| {
        nb.tcp(&server).fill_buf().is_ok()
    });
    let mut reader = nb.tcp_mut(&server);
    assert_eq!(reader.fill_buf().unwrap(), b"hello");
    assert_eq!(reader.consume(6), Err(RecvError::InvalidCount));
    reader.consume(2).unwrap();
    assert_eq!(reader.fill_buf().unwrap(), b"llo");
}

#[test]
fn a_placed_datagram_goes_only_once_written() {
    let (mut a, mut b) = links();
    let (la, lb) = (net_limits(0, 1), net_limits(0, 1));
    let (mut ma, mut mb) = (memory(&la), memory(&lb));
    let mut na = net_in(&mut ma, &mut a, 1, la);
    let mut nb = net_in(&mut mb, &mut b, 2, lb);
    let ua = na.bind_udp(1000).unwrap();
    let ub = nb.bind_udp(2000).unwrap();
    let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 2000);
    let mut u = na.udp_mut(&ua);
    let place = u.reserve(4, to).unwrap();
    place.copy_from_slice(b"ping");
    for ms in 0..50 {
        na.poll(Instant::from_millis(ms), &mut a);
        nb.poll(Instant::from_millis(ms), &mut b);
    }
    assert_eq!(a.sent, 0, "nothing queued, nothing sent");
    let mut u = na.udp_mut(&ua);
    u.commit().unwrap();
    assert_eq!(
        u.commit(),
        Err(UdpSendError::InvalidCount),
        "one placed datagram is written once"
    );
    for ms in 50..100 {
        na.poll(Instant::from_millis(ms), &mut a);
        nb.poll(Instant::from_millis(ms), &mut b);
    }
    let (got, from) = nb
        .udp_mut(&ub)
        .recv_from_with(|data, meta| (data.to_vec(), meta))
        .unwrap();
    assert_eq!(got, b"ping");
    assert_eq!(from.endpoint().port, 1000);
    assert_eq!(
        nb.udp_mut(&ub).recv_from_with(|_, _| ()),
        Err(UdpRecvError::WouldBlock)
    );
}

#[test]
fn a_refused_place_keeps_the_one_before() {
    let (mut a, mut b) = links();
    let (la, lb) = (net_limits(0, 1), net_limits(0, 1));
    let (mut ma, mut mb) = (memory(&la), memory(&lb));
    let mut na = net_in(&mut ma, &mut a, 1, la);
    let mut nb = net_in(&mut mb, &mut b, 2, lb);
    let ua = na.bind_udp(1000).unwrap();
    let ub = nb.bind_udp(2000).unwrap();
    let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 2000);
    let mut u = na.udp_mut(&ua);
    let place = u.reserve(4, to).unwrap();
    place.copy_from_slice(b"old!");
    assert!(u.reserve(1 << 20, to).is_err());
    assert_eq!(
        u.commit(),
        Ok(()),
        "the refused call left the earlier place"
    );
    for ms in 0..50 {
        na.poll(Instant::from_millis(ms), &mut a);
        nb.poll(Instant::from_millis(ms), &mut b);
    }
    assert_eq!(
        nb.udp_mut(&ub).recv_from_with(|d, _| d.to_vec()).unwrap(),
        b"old!"
    );
}

#[test]
fn a_device_that_lends_too_little_sends_nothing() {
    let (mut a, mut b) = links();
    let (la, lb) = (net_limits(0, 1), net_limits(0, 1));
    let (mut ma, mut mb) = (memory(&la), memory(&lb));
    let mut na = net_in(&mut ma, &mut a, 1, la);
    let mut nb = net_in(&mut mb, &mut b, 2, lb);
    let ua = na.bind_udp(1000).unwrap();
    let to = Endpoint::new(Address::V4([10, 0, 0, 2]), 2000);
    na.udp_mut(&ua).send_to(b"ping", to).unwrap();
    a.short = true;
    for ms in 0..20 {
        na.poll(Instant::from_millis(ms), &mut a);
        nb.poll(Instant::from_millis(ms), &mut b);
    }
    assert_eq!(a.sent, 0);
    assert_eq!(na.udp(&ua).status().unwrap().send_queue, 4, "still queued");
    a.short = false;
    na.poll(Instant::from_millis(21), &mut a);
    assert_eq!(a.sent, 1);
    let _ = a.capabilities();
}

#[test]
fn the_layout_counts_every_run_table_and_refuses_bad_limits() {
    let limits = net_limits(3, 2);
    let need = limits.layout().unwrap();
    let per_row =
        8 + fictionet_layer_tcp::runs_for(4096) + fictionet_layer_tcp::flight_runs_for(4096);
    assert_eq!(need.tcp_runs, 3 * per_row);
    assert_eq!(need.tcp_bytes, 3 * (4096 + 4096));
    assert_eq!(need.udp_meta, 2 * 2 * 8);
    assert_eq!(need.udp_bytes, 2 * 2 * 4096);
    let bad = limits.tcp_resets(0);
    assert_eq!(bad.layout(), Err(LayoutError::InvalidConfig));
    let big = limits.tcp_sockets(usize::MAX);
    assert_eq!(big.layout(), Err(LayoutError::Overflow));
}

#[test]
fn a_short_arena_is_refused_before_anything_is_written() {
    let (mut a, _) = links();
    let limits = net_limits(2, 0);
    let mut short = limits.layout().unwrap();
    short.tcp_bytes -= 1;
    let mut m = Memory::new(&short);
    let got = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1), limits).build_in(
        m.arenas(),
        &mut a,
        Instant::from_millis(0),
    );
    assert_eq!(got.err(), Some(BuildError::TooSmall(Arena::TcpBytes)));
}

#[test]
fn a_warm_poll_allocates_nothing() {
    use fictionet_net::phy::{FixedLoopback, Medium};
    let mut dev = FixedLoopback::<8, 1500>::new(Medium::Ip);
    let limits = net_limits(2, 0);
    let mut m = memory(&limits);
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(9, 1), limits)
        .build_in(m.arenas(), &mut dev, Instant::from_millis(0))
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
        .unwrap();
    let mut listener = net.listen(80).unwrap();
    let remote = Endpoint::new(Address::V4([10, 0, 0, 1]), 80);
    let client = net.connect(remote, LocalPort::Any).unwrap();
    let mut server = None;
    let mut buf = [0u8; 64];
    let mut round = |ms: i64, net: &mut BorrowedNet<'_>| {
        net.poll(Instant::from_millis(ms), &mut dev);
        if server.is_none() {
            server = net.accept(&mut listener).unwrap();
        }
        let _ = net.tcp_mut(&client).send(b"data");
        if let Some(server) = &server {
            let _ = net.tcp_mut(server).recv(&mut buf);
        }
    };
    for ms in 0..50 {
        round(ms, &mut net);
    }
    assert!(established(&net, &client));
    let before = crate::allocated_bytes();
    for ms in 50..150 {
        round(ms, &mut net);
    }
    assert_eq!(crate::allocated_bytes(), before);
}
