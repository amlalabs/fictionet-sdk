//! The typed socket set: handles, removal, the in-place calls and their
//! counts, the UDP place, the layout, and a device that lends too little.

use fictionet_net::iface::TcpHandle;
use fictionet_net::iface::{InitError, InvalidHandle, LayoutError, SocketSet, socket_layout};
use fictionet_net::phy::Device;
use fictionet_net::socket::tcp::{RecvError, SendError, State};
use fictionet_net::socket::udp::UdpTo;
use fictionet_net::socket::udp::{UdpRecvError, UdpSendError};
use fictionet_net::time::Instant;
use fictionet_net::wire::{IpAddress, IpEndpoint};

use super::memory::{Link, Memory, interface, layout, limits, links, set};

/// Polls both ends from `from` ms until `done` or 2000 ms; the time reached.
fn run(
    ends: (
        &mut fictionet_net::iface::Interface,
        &mut Link,
        &mut SocketSet<'_>,
    ),
    other: (
        &mut fictionet_net::iface::Interface,
        &mut Link,
        &mut SocketSet<'_>,
    ),
    from: i64,
    mut done: impl FnMut(&mut SocketSet<'_>, &mut SocketSet<'_>) -> bool,
) -> i64 {
    let (ia, da, sa) = ends;
    let (ib, db, sb) = other;
    for ms in from..from + 2000 {
        let now = Instant::from_millis(ms);
        ia.poll(now, da, sa);
        ib.poll(now, db, sb);
        if done(sa, sb) {
            return ms;
        }
    }
    panic!("not done by {}", from + 2000);
}

fn established(s: &SocketSet<'_>, h: TcpHandle) -> bool {
    s.tcp()
        .status(h)
        .is_ok_and(|st| st.state == State::Established)
}

#[test]
fn a_removed_socket_frees_its_only_row_and_its_handle_names_nothing() {
    let (mut a, mut b) = links();
    let (mut ia, mut ib) = (interface(&mut a, 1), interface(&mut b, 2));
    let (ca, cb) = (limits(1, 1, 0), limits(2, 1, 0));
    let (mut ma, mut mb) = (Memory::new(&layout(&ca)), Memory::new(&layout(&cb)));
    let (mut sa, mut sb) = (set(&ca, &mut ma, &ia), set(&cb, &mut mb, &ib));
    let server = sb.add_tcp().unwrap();
    assert!(sb.add_tcp().is_err(), "one row only");
    sb.tcp_mut().listen(server, 80.into()).unwrap();
    let client = sa.add_tcp().unwrap();
    let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
    sa.tcp_mut()
        .connect(client, ia.context(), remote.into(), 0.into())
        .unwrap();
    let t = run(
        (&mut ia, &mut a, &mut sa),
        (&mut ib, &mut b, &mut sb),
        0,
        |sa, sb| established(sa, client) && established(sb, server),
    );
    sb.remove_tcp(server).unwrap();
    assert!(matches!(sb.tcp().status(server), Err(InvalidHandle)));
    assert_eq!(sb.remove_tcp(server), Err(InvalidHandle));
    let reused = sb.add_tcp();
    assert!(
        reused.is_ok(),
        "the reset went to the ring: the row is free at once"
    );
    run(
        (&mut ia, &mut a, &mut sa),
        (&mut ib, &mut b, &mut sb),
        t + 1,
        |sa, _| {
            sa.tcp()
                .status(client)
                .is_ok_and(|st| st.state == State::Closed)
        },
    );
    let reused = sb.tcp_at(0).expect("the row is named again");
    assert_ne!(reused, server, "a new generation");
    assert!(matches!(sb.tcp().status(server), Err(InvalidHandle)));
    assert!(sb.tcp().status(reused).is_ok());
}

#[test]
fn a_handle_of_another_set_names_nothing() {
    let (mut a, mut b) = links();
    let (ia, ib) = (interface(&mut a, 1), interface(&mut b, 2));
    let (ca, cb) = (limits(1, 1, 1), limits(2, 1, 1));
    let (mut ma, mut mb) = (Memory::new(&layout(&ca)), Memory::new(&layout(&cb)));
    let (mut sa, mut sb) = (set(&ca, &mut ma, &ia), set(&cb, &mut mb, &ib));
    let ta = sa.add_tcp().unwrap();
    let tb = sb.add_tcp().unwrap();
    assert!(matches!(sb.tcp().status(ta), Err(InvalidHandle)));
    assert!(sb.tcp().status(tb).is_ok());
    let ua = sa.add_udp().unwrap();
    assert!(matches!(sb.udp().status(ua), Err(InvalidHandle)));
}

#[test]
fn send_written_takes_no_more_than_the_room_and_no_room_past_a_poll() {
    let (mut a, mut b) = links();
    let (mut ia, mut ib) = (interface(&mut a, 1), interface(&mut b, 2));
    let (ca, cb) = (limits(1, 1, 0), limits(2, 1, 0));
    let (mut ma, mut mb) = (Memory::new(&layout(&ca)), Memory::new(&layout(&cb)));
    let (mut sa, mut sb) = (set(&ca, &mut ma, &ia), set(&cb, &mut mb, &ib));
    let server = sb.add_tcp().unwrap();
    sb.tcp_mut().listen(server, 80.into()).unwrap();
    let client = sa.add_tcp().unwrap();
    let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
    sa.tcp_mut()
        .connect(client, ia.context(), remote.into(), 0.into())
        .unwrap();
    assert_eq!(
        sa.tcp_mut().send_room(client),
        Err(SendError::InvalidState),
        "SYN-SENT takes no data"
    );
    let t = run(
        (&mut ia, &mut a, &mut sa),
        (&mut ib, &mut b, &mut sb),
        0,
        |sa, sb| established(sa, client) && established(sb, server),
    );
    let room = sa.tcp_mut().send_room(client).unwrap();
    let len = room.len();
    room[..5].copy_from_slice(b"hello");
    assert_eq!(
        sa.tcp_mut().send_written(client, len + 1),
        Err(SendError::InvalidCount)
    );
    let _ = sa.tcp_mut().send_room(client).unwrap();
    ia.poll(Instant::from_millis(t + 1), &mut a, &mut sa);
    assert_eq!(
        sa.tcp_mut().send_written(client, 5),
        Err(SendError::InvalidCount),
        "a poll gives the room up"
    );
    let room = sa.tcp_mut().send_room(client).unwrap();
    room[..5].copy_from_slice(b"hello");
    sa.tcp_mut().send_written(client, 5).unwrap();
    assert_eq!(
        sb.tcp().readable(server),
        Err(RecvError::WouldBlock),
        "nothing yet"
    );
    run(
        (&mut ia, &mut a, &mut sa),
        (&mut ib, &mut b, &mut sb),
        t + 2,
        |_, sb| sb.tcp().readable(server).is_ok(),
    );
    assert_eq!(sb.tcp().readable(server).unwrap(), b"hello");
    assert_eq!(
        sb.tcp_mut().consume(server, 6),
        Err(RecvError::InvalidCount)
    );
    sb.tcp_mut().consume(server, 2).unwrap();
    assert_eq!(sb.tcp().readable(server).unwrap(), b"llo");
}

#[test]
fn a_placed_datagram_goes_only_once_written() {
    let (mut a, mut b) = links();
    let (mut ia, mut ib) = (interface(&mut a, 1), interface(&mut b, 2));
    let (ca, cb) = (limits(1, 0, 1), limits(2, 0, 1));
    let (mut ma, mut mb) = (Memory::new(&layout(&ca)), Memory::new(&layout(&cb)));
    let (mut sa, mut sb) = (set(&ca, &mut ma, &ia), set(&cb, &mut mb, &ib));
    let ua = sa.add_udp().unwrap();
    let ub = sb.add_udp().unwrap();
    sa.udp_mut().bind(ua, 1000.into()).unwrap();
    sb.udp_mut().bind(ub, 2000.into()).unwrap();
    let to = UdpTo::from(IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 2000));
    let place = sa.udp_mut().send_room(ua, 4, &to).unwrap();
    place.copy_from_slice(b"ping");
    for ms in 0..50 {
        ia.poll(Instant::from_millis(ms), &mut a, &mut sa);
        ib.poll(Instant::from_millis(ms), &mut b, &mut sb);
    }
    assert_eq!(a.sent, 0, "nothing queued, nothing sent");
    sa.udp_mut().send_written(ua).unwrap();
    assert_eq!(
        sa.udp_mut().send_written(ua),
        Err(UdpSendError::InvalidCount),
        "one placed datagram is written once"
    );
    for ms in 50..100 {
        ia.poll(Instant::from_millis(ms), &mut a, &mut sa);
        ib.poll(Instant::from_millis(ms), &mut b, &mut sb);
    }
    let (got, from) = sb.udp_mut().recv(ub).unwrap();
    assert_eq!(got, b"ping");
    assert_eq!(from.remote.port, 1000);
    assert_eq!(
        sb.udp_mut().recv(ub).map(|_| ()),
        Err(UdpRecvError::WouldBlock)
    );
}

#[test]
fn a_refused_place_gives_up_the_one_before() {
    let (mut a, mut b) = links();
    let (mut ia, mut ib) = (interface(&mut a, 1), interface(&mut b, 2));
    let (ca, cb) = (limits(1, 0, 1), limits(2, 0, 1));
    let (mut ma, mut mb) = (Memory::new(&layout(&ca)), Memory::new(&layout(&cb)));
    let (mut sa, mut sb) = (set(&ca, &mut ma, &ia), set(&cb, &mut mb, &ib));
    let ua = sa.add_udp().unwrap();
    let ub = sb.add_udp().unwrap();
    sa.udp_mut().bind(ua, 1000.into()).unwrap();
    sb.udp_mut().bind(ub, 2000.into()).unwrap();
    let to = UdpTo::from(IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 2000));
    let place = sa.udp_mut().send_room(ua, 4, &to).unwrap();
    place.copy_from_slice(b"old!");
    assert!(sa.udp_mut().send_room(ua, 1 << 20, &to).is_err());
    assert_eq!(
        sa.udp_mut().send_written(ua),
        Err(UdpSendError::InvalidCount),
        "the refused send gave the earlier place up"
    );
    for ms in 0..50 {
        ia.poll(Instant::from_millis(ms), &mut a, &mut sa);
        ib.poll(Instant::from_millis(ms), &mut b, &mut sb);
    }
    assert_eq!(a.sent, 0);
    assert_eq!(
        sb.udp_mut().recv(ub).map(|_| ()),
        Err(UdpRecvError::WouldBlock)
    );
}

#[test]
fn a_device_that_lends_too_little_sends_nothing() {
    let (mut a, mut b) = links();
    let (mut ia, mut ib) = (interface(&mut a, 1), interface(&mut b, 2));
    let (ca, cb) = (limits(1, 0, 1), limits(2, 0, 1));
    let (mut ma, mut mb) = (Memory::new(&layout(&ca)), Memory::new(&layout(&cb)));
    let (mut sa, mut sb) = (set(&ca, &mut ma, &ia), set(&cb, &mut mb, &ib));
    let ua = sa.add_udp().unwrap();
    sa.udp_mut().bind(ua, 1000.into()).unwrap();
    let to = UdpTo::from(IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 2000));
    sa.udp_mut().send_slice(ua, b"ping", &to).unwrap();
    a.short = true;
    for ms in 0..20 {
        ia.poll(Instant::from_millis(ms), &mut a, &mut sa);
        ib.poll(Instant::from_millis(ms), &mut b, &mut sb);
    }
    assert_eq!(a.sent, 0);
    assert_eq!(sa.udp().status(ua).unwrap().send_queue, 4, "still queued");
    a.short = false;
    ia.poll(Instant::from_millis(21), &mut a, &mut sa);
    assert_eq!(a.sent, 1);
    let _ = a.capabilities();
}

#[test]
fn the_layout_counts_every_run_table_and_refuses_bad_limits() {
    let cfg = limits(1, 3, 2);
    let need = layout(&cfg);
    let t = &cfg.tcp;
    let per_row = t.early_runs + t.runs + fictionet_layer_tcp::flight_runs_for(t.send_bytes);
    assert_eq!(need.tcp_runs, 3 * per_row);
    assert_eq!(need.tcp_bytes, 3 * (t.receive_bytes + t.send_bytes));
    assert_eq!(need.udp_meta, 2 * 2 * cfg.udp.entries);
    assert_eq!(need.udp_bytes, 2 * 2 * cfg.udp.payload_bytes);
    let mut bad = cfg;
    bad.tcp.resets = 0;
    assert_eq!(socket_layout(&bad), Err(LayoutError::InvalidConfig));
    let mut big = cfg;
    big.tcp.connections = usize::MAX;
    assert_eq!(socket_layout(&big), Err(LayoutError::Overflow));
}

#[test]
fn a_short_arena_is_refused_before_anything_is_written() {
    let (mut a, _) = links();
    let ia = interface(&mut a, 1);
    let cfg = limits(1, 2, 0);
    let mut short = layout(&cfg);
    short.tcp_bytes -= 1;
    let mut m = Memory::new(&short);
    let got = fictionet_net::iface::socket_set(
        &cfg,
        m.arenas(),
        &ia,
        fictionet_net::iface::UdpPortSource::new([1; 32]),
    );
    assert!(matches!(
        got.err(),
        Some(InitError::TooSmall {
            arena: fictionet_net::iface::Arena::TcpBytes,
            ..
        })
    ));
}

#[test]
fn a_warm_poll_allocates_nothing() {
    use fictionet_net::iface::Interface;
    use fictionet_net::phy::{FixedLoopback, Medium};
    use fictionet_net::wire::{HardwareAddress, IpCidr};
    let mut dev = FixedLoopback::<8, 1500>::new(Medium::Ip);
    let mut iface = Interface::new(
        super::config_of(HardwareAddress::Ip, 9),
        &mut dev,
        Instant::from_millis(0),
    )
    .unwrap();
    iface
        .update_ip_addrs(|a| {
            a.push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24).unwrap())
                .unwrap();
        })
        .unwrap();
    let cfg = limits(1, 2, 0);
    let mut m = Memory::new(&layout(&cfg));
    let mut s = set(&cfg, &mut m, &iface);
    let server = s.add_tcp().unwrap();
    s.tcp_mut().listen(server, 80.into()).unwrap();
    let client = s.add_tcp().unwrap();
    let remote = IpEndpoint::new(IpAddress::v4(10, 0, 0, 1), 80);
    s.tcp_mut()
        .connect(client, iface.context(), remote.into(), 0.into())
        .unwrap();
    let mut buf = [0u8; 64];
    let mut round = |ms: i64, s: &mut SocketSet<'_>, iface: &mut Interface| {
        iface.poll(Instant::from_millis(ms), &mut dev, s);
        let _ = s.tcp_mut().send_slice(client, b"data");
        let _ = s.tcp_mut().recv_slice(server, &mut buf);
    };
    for ms in 0..50 {
        round(ms, &mut s, &mut iface);
    }
    assert!(established(&s, client));
    let before = crate::allocations_made();
    for ms in 50..150 {
        round(ms, &mut s, &mut iface);
    }
    assert_eq!(crate::allocations_made(), before);
}
