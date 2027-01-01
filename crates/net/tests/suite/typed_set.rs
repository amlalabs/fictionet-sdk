//! The typed socket set behind a `Net`: handles, removal, the in-place
//! calls and their counts, the UDP place, and a device that
//! lends too little.

use std::mem::MaybeUninit;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::{RecvError, SendError, UdpRecvError, UdpSendError};
use fictionet_net::phy::{Device, FixedLoopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{BorrowedNet, Limits, Net, TcpListener, TcpStream};

use super::memory::{Link, links, octets_for};

const TCP: TcpBuffers = super::memory::tcp_of(4096);
const UDP: UdpBuffers = super::memory::udp_of(8, 4096);

/// A network at 10.0.0.`host` on `device` holding `limits`, on `memory`,
/// its UDP ports drawn from `[host; 32]`.
fn net_in<'a>(
    memory: &'a mut [MaybeUninit<u8>],
    device: &mut Link,
    host: u8,
    limits: Limits<'_>,
) -> BorrowedNet<'a> {
    let mut net = Net::builder_in(
        HardwareAddress::Ip,
        super::secrets_of(u64::from(host), host),
        limits,
    )
    .build_in(memory, device, Instant::from_millis(0))
    .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, host]), 24).unwrap()])
        .unwrap();
    net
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
    let limits = Limits::new().tcp(&[(1, TCP)]);
    let (mut ma, mut mb) = (octets_for(&limits), octets_for(&limits));
    let mut na = net_in(&mut ma, &mut a, 1, limits);
    let mut nb = net_in(&mut mb, &mut b, 2, limits);
    let mut listener = nb.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let remote = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
    let client = na
        .connect(remote, LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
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
        nb.tcp(&server).peek(usize::MAX).err(),
        Some(RecvError::WouldBlock),
        "nothing yet"
    );
    run((&mut na, &mut a), (&mut nb, &mut b), t + 2, |_, nb| {
        nb.tcp(&server).peek(usize::MAX).is_ok()
    });
    let mut reader = nb.tcp_mut(&server);
    assert_eq!(reader.peek(usize::MAX).unwrap(), b"hello");
    assert_eq!(reader.consume(6), Err(RecvError::InvalidCount));
    reader.consume(2).unwrap();
    assert_eq!(reader.peek(usize::MAX).unwrap(), b"llo");
}

#[test]
fn a_placed_datagram_goes_only_once_written() {
    let (mut a, mut b) = links();
    let limits = Limits::new().udp(&[(1, UDP)]);
    let (mut ma, mut mb) = (octets_for(&limits), octets_for(&limits));
    let mut na = net_in(&mut ma, &mut a, 1, limits);
    let mut nb = net_in(&mut mb, &mut b, 2, limits);
    let ua = na.bind_udp(1000, UDP, UdpOptions::new()).unwrap();
    let ub = nb.bind_udp(2000, UDP, UdpOptions::new()).unwrap();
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
    let limits = Limits::new().udp(&[(1, UDP)]);
    let (mut ma, mut mb) = (octets_for(&limits), octets_for(&limits));
    let mut na = net_in(&mut ma, &mut a, 1, limits);
    let mut nb = net_in(&mut mb, &mut b, 2, limits);
    let ua = na.bind_udp(1000, UDP, UdpOptions::new()).unwrap();
    let ub = nb.bind_udp(2000, UDP, UdpOptions::new()).unwrap();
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
    let limits = Limits::new().udp(&[(1, UDP)]);
    let (mut ma, mut mb) = (octets_for(&limits), octets_for(&limits));
    let mut na = net_in(&mut ma, &mut a, 1, limits);
    let mut nb = net_in(&mut mb, &mut b, 2, limits);
    let ua = na.bind_udp(1000, UDP, UdpOptions::new()).unwrap();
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
fn fixed_loopback_uses_every_slot_and_reuses_the_first_one_released() {
    let mut dev = FixedLoopback::<2, 4>::new(Medium::Ip);
    let now = Instant::ZERO;
    for packet in [b"a".as_slice(), b"bc"] {
        dev.transmit(now, packet.len())
            .unwrap()
            .copy_from_slice(packet);
        dev.send();
    }
    assert_eq!(dev.queued(), 2);
    assert!(dev.transmit(now, 1).is_none());
    assert_eq!(dev.receive(now), Some(b"a".as_slice()));
    dev.release();
    dev.transmit(now, 4).unwrap().copy_from_slice(b"defg");
    dev.send();
    for packet in [b"bc".as_slice(), b"defg"] {
        assert_eq!(dev.receive(now), Some(packet));
        dev.release();
    }
    assert!(dev.receive(now).is_none());
}

#[test]
fn a_warm_poll_allocates_nothing() {
    let mut dev = FixedLoopback::<8, 1500>::new(Medium::Ip);
    let limits = Limits::new().tcp(&[(2, TCP)]);
    let mut m = octets_for(&limits);
    let mut net = Net::builder_in(HardwareAddress::Ip, super::secrets_of(9, 1), limits)
        .build_in(&mut m, &mut dev, Instant::from_millis(0))
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
        .unwrap();
    let mut listener = net.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let remote = Endpoint::new(Address::V4([10, 0, 0, 1]), 80);
    let client = net
        .connect(remote, LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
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
