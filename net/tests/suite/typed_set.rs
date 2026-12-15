//! The typed socket set behind a `Net`: handles, removal, the in-place
//! calls and their counts, the UDP place, the layout, and a device that
//! lends too little.

use fictionet_net::iface::{Arena, InvalidHandle, LayoutError, SocketSet};
use fictionet_net::phy::Device;
use fictionet_net::socket::tcp::State;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{BorrowedNet, Error, Limits, Net, TcpListener, TcpStream};

use super::memory::{Link, Memory, links, net_limits};

/// A network at 10.0.0.`host` on `device` holding `limits`, on `memory`,
/// its UDP ports drawn from `[host; 32]`.
fn net_in<'a>(
    memory: &'a mut Memory<'a>,
    device: &mut Link,
    host: u8,
    limits: Limits,
) -> BorrowedNet<'a> {
    let mut net = Net::builder(super::net_config_of(
        HardwareAddress::Ip,
        u64::from(host),
        host,
    ))
    .limits(limits)
    .build_in(memory.arenas(), device, Instant::from_millis(0))
    .unwrap();
    net.iface_mut()
        .update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::v4(10, 0, 0, host), 24).unwrap())
                .expect("room");
        })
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

/// The removal rules are the set's own (a handle names its row's
/// generation), so this test reaches the set through `Net::split`.
#[test]
fn a_removed_socket_frees_its_only_row_and_its_handle_names_nothing() {
    let (mut a, mut b) = links();
    let (la, lb) = (net_limits(1, 0), net_limits(1, 0));
    let (mut ma, mut mb) = (memory(&la), memory(&lb));
    let mut na = net_in(&mut ma, &mut a, 1, la);
    let mut nb = net_in(&mut mb, &mut b, 2, lb);
    let server = {
        let (_, sb) = nb.split();
        let server = sb.add_tcp().unwrap();
        assert!(sb.add_tcp().is_err(), "one row only");
        sb.tcp_mut().listen(server, 80.into()).unwrap();
        server
    };
    let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
    let client = na.connect(remote, 0).unwrap();
    let in_set = |s: &mut SocketSet<'_>| {
        s.tcp()
            .status(server)
            .is_ok_and(|st| st.state == State::Established)
    };
    let t = run((&mut na, &mut a), (&mut nb, &mut b), 0, |na, nb| {
        established(na, &client) && in_set(nb.split().1)
    });
    let (_, sb) = nb.split();
    sb.remove_tcp(server).unwrap();
    assert!(matches!(sb.tcp().status(server), Err(InvalidHandle)));
    assert_eq!(sb.remove_tcp(server), Err(InvalidHandle));
    let reused = sb.add_tcp();
    assert!(
        reused.is_ok(),
        "the reset went to the ring: the row is free at once"
    );
    run((&mut na, &mut a), (&mut nb, &mut b), t + 1, |na, _| {
        na.tcp(&client)
            .status()
            .is_ok_and(|st| st.state == State::Closed)
    });
    let (_, sb) = nb.split();
    let reused = sb.tcp_at(0).expect("the row is named again");
    assert_ne!(reused, server, "a new generation");
    assert!(matches!(sb.tcp().status(server), Err(InvalidHandle)));
    assert!(sb.tcp().status(reused).is_ok());
}

#[test]
fn a_handle_of_another_set_names_nothing() {
    let (mut a, mut b) = links();
    let (la, lb) = (net_limits(1, 1), net_limits(1, 1));
    let (mut ma, mut mb) = (memory(&la), memory(&lb));
    let mut na = net_in(&mut ma, &mut a, 1, la);
    let mut nb = net_in(&mut mb, &mut b, 2, lb);
    let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 3), 80);
    let ta = na.connect(remote, 0).unwrap();
    let tb = nb.connect(remote, 0).unwrap();
    assert_eq!(nb.tcp(&ta).status().err(), Some(Error::InvalidHandle));
    assert!(nb.tcp(&tb).status().is_ok());
    let ua = na.bind_udp(1000).unwrap();
    assert_eq!(nb.udp(&ua).status().err(), Some(Error::InvalidHandle));
}

#[test]
fn send_written_takes_no_more_than_the_room_and_no_room_past_a_poll() {
    let (mut a, mut b) = links();
    let (la, lb) = (net_limits(1, 0), net_limits(1, 0));
    let (mut ma, mut mb) = (memory(&la), memory(&lb));
    let mut na = net_in(&mut ma, &mut a, 1, la);
    let mut nb = net_in(&mut mb, &mut b, 2, lb);
    let mut listener = nb.listen(80).unwrap();
    let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
    let client = na.connect(remote, 0).unwrap();
    assert_eq!(
        na.tcp_mut(&client).reserve().err(),
        Some(Error::InvalidState),
        "SYN-SENT takes no data"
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
    assert_eq!(sender.commit(len + 1), Err(Error::InvalidCount));
    let _ = sender.reserve().unwrap();
    na.poll(Instant::from_millis(t + 1), &mut a);
    let mut sender = na.tcp_mut(&client);
    assert_eq!(
        sender.commit(5),
        Err(Error::InvalidCount),
        "a poll gives the room up"
    );
    let room = sender.reserve().unwrap();
    room[..5].copy_from_slice(b"hello");
    sender.commit(5).unwrap();
    assert_eq!(
        nb.tcp(&server).fill_buf().err(),
        Some(Error::WouldBlock),
        "nothing yet"
    );
    run((&mut na, &mut a), (&mut nb, &mut b), t + 2, |_, nb| {
        nb.tcp(&server).fill_buf().is_ok()
    });
    let mut reader = nb.tcp_mut(&server);
    assert_eq!(reader.fill_buf().unwrap(), b"hello");
    assert_eq!(reader.consume(6), Err(Error::InvalidCount));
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
    let to = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 2000);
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
        Err(Error::InvalidCount),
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
        Err(Error::WouldBlock)
    );
}

#[test]
fn a_refused_place_gives_up_the_one_before() {
    let (mut a, mut b) = links();
    let (la, lb) = (net_limits(0, 1), net_limits(0, 1));
    let (mut ma, mut mb) = (memory(&la), memory(&lb));
    let mut na = net_in(&mut ma, &mut a, 1, la);
    let mut nb = net_in(&mut mb, &mut b, 2, lb);
    let ua = na.bind_udp(1000).unwrap();
    let ub = nb.bind_udp(2000).unwrap();
    let to = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 2000);
    let mut u = na.udp_mut(&ua);
    let place = u.reserve(4, to).unwrap();
    place.copy_from_slice(b"old!");
    assert!(u.reserve(1 << 20, to).is_err());
    assert_eq!(
        u.commit(),
        Err(Error::InvalidCount),
        "the refused send gave the earlier place up"
    );
    for ms in 0..50 {
        na.poll(Instant::from_millis(ms), &mut a);
        nb.poll(Instant::from_millis(ms), &mut b);
    }
    assert_eq!(a.sent, 0);
    assert_eq!(
        nb.udp_mut(&ub).recv_from_with(|_, _| ()),
        Err(Error::WouldBlock)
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
    let to = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 2000);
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
    let t = &limits.tcp;
    let per_row = t.early_runs + t.runs + fictionet_layer_tcp::flight_runs_for(t.send_bytes);
    assert_eq!(need.tcp_runs, 3 * per_row);
    assert_eq!(need.tcp_bytes, 3 * (t.receive_bytes + t.send_bytes));
    assert_eq!(need.udp_meta, 2 * 2 * limits.udp.entries);
    assert_eq!(need.udp_bytes, 2 * 2 * limits.udp.payload_bytes);
    let mut bad = limits;
    bad.tcp.resets = 0;
    assert_eq!(bad.layout(), Err(LayoutError::InvalidConfig));
    let mut big = limits;
    big.tcp.connections = usize::MAX;
    assert_eq!(big.layout(), Err(LayoutError::Overflow));
}

#[test]
fn a_short_arena_is_refused_before_anything_is_written() {
    let (mut a, _) = links();
    let limits = net_limits(2, 0);
    let mut short = limits.layout().unwrap();
    short.tcp_bytes -= 1;
    let mut m = Memory::new(&short);
    let got = Net::builder(super::net_config_of(HardwareAddress::Ip, 1, 1))
        .limits(limits)
        .build_in(m.arenas(), &mut a, Instant::from_millis(0));
    assert_eq!(got.err(), Some(Error::TooSmall(Arena::TcpBytes)));
}

#[test]
fn a_warm_poll_allocates_nothing() {
    use fictionet_net::phy::{FixedLoopback, Medium};
    let mut dev = FixedLoopback::<8, 1500>::new(Medium::Ip);
    let limits = net_limits(2, 0);
    let mut m = memory(&limits);
    let mut net = Net::builder(super::net_config_of(HardwareAddress::Ip, 9, 1))
        .limits(limits)
        .build_in(m.arenas(), &mut dev, Instant::from_millis(0))
        .unwrap();
    net.iface_mut()
        .update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24).unwrap())
                .unwrap();
        })
        .unwrap();
    let mut listener = net.listen(80).unwrap();
    let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 1), 80);
    let client = net.connect(remote, 0).unwrap();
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
    let before = crate::allocations_made();
    for ms in 50..150 {
        round(ms, &mut net);
    }
    assert_eq!(crate::allocations_made(), before);
}
