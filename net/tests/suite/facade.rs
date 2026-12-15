//! `Net` and its handles, on two networks joined by an in-memory IP link:
//! every call, rollback of a refused open, the accept rules, consuming
//! close and abort, stale and foreign handles, the bootstrap round trip,
//! identities, and refusals as errors.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_core::{DadSource, IsnKey, NdSource, PortSource, UdpPortSource};
use fictionet_net::iface::{InitError, LinkSources, socket_layout};
use fictionet_net::net::DRAWN_IDS;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::State;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{
    Error, Limits, Moved, Net, NetConfig, OwnedNet, TcpListener, TcpStream, UdpMetadata,
    socket_storage,
};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// One end of an in-memory IP link.
struct Pipe {
    rx: Shared,
    tx: Shared,
    frame: Vec<u8>,
    mtu: usize,
}

impl Device for Pipe {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let frame = core::mem::take(&mut self.frame);
        self.tx.borrow_mut().push_back(frame);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: self.mtu,
            ..DeviceCapabilities::default()
        }
    }
}

fn pipes() -> (Pipe, Pipe) {
    let (ab, ba): (Shared, Shared) = Default::default();
    let a = Pipe {
        rx: ba.clone(),
        tx: ab.clone(),
        frame: Vec::new(),
        mtu: 1500,
    };
    let b = Pipe {
        rx: ab,
        tx: ba,
        frame: Vec::new(),
        mtu: 1500,
    };
    (a, b)
}

/// Settings with every source seeded from `seed`, so a run repeats.
fn config(seed: u8) -> NetConfig {
    NetConfig::new(
        HardwareAddress::Ip,
        IsnKey::new([seed; 32]),
        PortSource::new([seed ^ 1; 32]),
        LinkSources {
            nd: NdSource::new([seed ^ 2; 32]),
            dad: DadSource::new([seed ^ 3; 32]),
        },
    )
    .udp_ports(UdpPortSource::new([seed ^ 4; 32]))
}

const LIMITS: Limits = Limits::new().tcp(3, 4096, 4096).udp(3, 4, 2048);

fn address(last: u8) -> IpCidr {
    IpCidr::new(IpAddress::v4(10, 0, 0, last), 24).unwrap()
}

fn net_with(device: &mut Pipe, last: u8, limits: Limits) -> OwnedNet {
    let mut net = Net::owned(config(last), limits, device, Instant::ZERO).unwrap();
    net.iface_mut()
        .update_ip_addrs(|a| a.push(address(last)).unwrap())
        .unwrap();
    net
}

/// Two networks on one link, 10.0.0.1 and 10.0.0.2.
fn world() -> (OwnedNet, Pipe, OwnedNet, Pipe) {
    let (mut da, mut db) = pipes();
    let a = net_with(&mut da, 1, LIMITS);
    let b = net_with(&mut db, 2, LIMITS);
    (a, da, b, db)
}

/// Polls both at `ms` until the link is empty.
fn settle(a: &mut OwnedNet, da: &mut Pipe, b: &mut OwnedNet, db: &mut Pipe, ms: i64) {
    let now = Instant::from_millis(ms);
    for _ in 0..64 {
        a.poll(now, da);
        b.poll(now, db);
        if da.rx.borrow().is_empty() && db.rx.borrow().is_empty() {
            return;
        }
    }
    panic!("the link never emptied");
}

fn server_end(port: u16) -> IpEndpoint {
    IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), port)
}

/// TCP rows of `net` a new socket can take now.
fn tcp_free(net: &mut OwnedNet, rows: usize) -> usize {
    let (_, set) = net.split();
    (0..rows).filter(|&at| set.tcp_at(at).is_none()).count()
}

/// A connection from `a` to a listener on `b`'s `port`, accepted.
fn connect(
    a: &mut OwnedNet,
    da: &mut Pipe,
    b: &mut OwnedNet,
    db: &mut Pipe,
    listener: &mut TcpListener,
    to: IpEndpoint,
) -> (TcpStream, TcpStream) {
    let client = a.tcp_connect(to, 0).unwrap();
    settle(a, da, b, db, 1);
    let server = b.accept(listener).unwrap().expect("accepted");
    (client, server)
}

#[test]
fn limits_default_to_the_layers_values() {
    let l = Limits::new();
    assert_eq!(l, Limits::default());
    assert_eq!((l.tcp.connections, l.udp.sockets), (0, 0));
    assert_eq!(l.tcp.early_runs, fictionet_layer_tcp::EARLY_RUNS);
    assert_eq!(l.tcp.resets, fictionet_layer_tcp::RESETS);
    assert_eq!(l.udp.payload_bytes, fictionet_layer_udp::MIN_RECEIVE_BUFFER);
    let t = Limits::new().tcp(2, 1000, 3000);
    assert_eq!(t.tcp.runs, fictionet_layer_tcp::runs_for(3000));
    assert_eq!(t.layout(), socket_layout(&t.config(9)), "one sizing");
    assert!(Limits::new().udp(1, 0, 2048).layout().is_err());
}

#[test]
fn a_connection_through_every_tcp_call() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut listener = b.tcp_listen_with(80, |o| o.ack_delay = None).unwrap();
    assert!(b.is_listening(&listener).unwrap());
    let client = a
        .tcp_connect_with(server_end(80), 0, |o| o.nagle_enabled = false)
        .unwrap();
    assert!(a.poll_at(Instant::ZERO).is_some(), "the SYN is owed");
    assert_eq!(
        a.poll_delay(Instant::ZERO),
        Some(fictionet_net::time::Duration::ZERO)
    );
    // Before the handshake: no data, and the state says so.
    assert_eq!(a.tcp(&client).status().unwrap().state, State::SynSent);
    assert_eq!(
        a.tcp(&client).recv_slice(&mut [0; 4]),
        Err(Error::InvalidState)
    );
    settle(&mut a, &mut da, &mut b, &mut db, 1);
    let server = b.accept(&mut listener).unwrap().expect("accepted");
    assert_eq!(
        b.tcp(&server).options().unwrap().ack_delay,
        None,
        "settings kept"
    );
    assert!(!a.tcp(&client).options().unwrap().nagle_enabled);
    assert!(a.tcp(&client).status().unwrap().may_send);

    // An open connection with nothing ready.
    assert_eq!(b.tcp(&server).recv_slice(&mut [0; 4]), Ok(0));
    assert_eq!(b.tcp(&server).peek(4), Ok(&[][..]));
    assert_eq!(
        b.tcp(&server).recv(|d| (d.len(), ())),
        Err(Error::WouldBlock)
    );

    let mut o = a.tcp(&client).options().unwrap();
    o.hop_limit = Some(0);
    assert_eq!(a.tcp(&client).set_options(&o), Err(Error::InvalidOption));

    assert_eq!(a.tcp(&client).send_slice(b"hello ").unwrap(), 6);
    assert_eq!(a.tcp(&client).send(|_| (0, 7)).unwrap(), 7);
    assert_eq!(
        a.tcp(&client).send(|room| (room.len() + 1, ())),
        Err(Error::InvalidCount)
    );
    let r = a.tcp(&client).send(|room| {
        room[..5].copy_from_slice(b"world");
        (5, "sent")
    });
    assert_eq!(r, Ok("sent"));
    let room = a.tcp(&client).send_room().unwrap().len();
    assert!(room > 0);
    {
        let mut c = a.tcp(&client);
        c.send_room().unwrap()[..1].copy_from_slice(b"!");
        c.send_written(1).unwrap();
    }
    settle(&mut a, &mut da, &mut b, &mut db, 2);

    let mut s = b.tcp(&server);
    assert_eq!(s.peek(3).unwrap(), b"hel");
    let mut first = [0; 2];
    assert_eq!(s.peek_slice(&mut first).unwrap(), 2);
    s.consume(2).unwrap();
    assert_eq!(s.recv(|d| (d.len() + 1, ())), Err(Error::InvalidCount));
    assert_eq!(s.recv(|d| (4, d[..4].to_vec())).unwrap(), b"llo ");
    assert_eq!(s.readable().unwrap(), b"world!");
    let mut rest = [0; 16];
    assert_eq!(s.recv_slice(&mut rest).unwrap(), 6);
    assert_eq!(s.take_icmp_error().unwrap(), None);
    assert_eq!(s.take_abandoned().unwrap(), 0);

    // shutdown keeps the handle; the peer reads the end.
    a.tcp(&client).shutdown().unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 3);
    assert_eq!(b.tcp(&server).status().unwrap().state, State::CloseWait);
    assert_eq!(b.tcp(&server).recv_slice(&mut rest), Err(Error::Finished));
    b.close(server).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 4);
    a.close(client).unwrap();
    b.close(listener).unwrap();
}

#[test]
fn a_udp_exchange_through_every_call() {
    let (mut a, mut da, mut b, mut db) = world();
    let ua = a.udp_bind_with(5000, |o| o.hop_limit = Some(9)).unwrap();
    let ub = b.udp_bind(5001).unwrap();
    assert_eq!(a.udp(&ua).options().unwrap().hop_limit, Some(9));
    assert_eq!(a.udp(&ua).status().unwrap().endpoint.port, 5000);
    let mut o = a.udp(&ua).options().unwrap();
    o.hop_limit = Some(0);
    assert_eq!(a.udp(&ua).set_options(&o), Err(Error::InvalidOption));
    assert_eq!(b.udp(&ub).recv(), Err(Error::WouldBlock), "none waits");

    let to = (IpAddress::v4(10, 0, 0, 2), 5001);
    a.udp(&ua).send_slice(b"one", to).unwrap();
    assert_eq!(a.udp(&ua).send_with(5, to, |_| None::<()>), Ok(None));
    let r = a.udp(&ua).send_with(3, to, |room| {
        room.copy_from_slice(b"two");
        Some(2)
    });
    assert_eq!(r, Ok(Some(2)));
    {
        let mut u = a.udp(&ua);
        u.send_room(5, to).unwrap().copy_from_slice(b"three");
        u.send_written().unwrap();
    }
    a.udp(&ua)
        .send_slice(b"four", UdpMetadata::from(server_end(5001)))
        .unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 1);

    let mut u = b.udp(&ub);
    let (data, from) = u.peek().unwrap();
    assert_eq!(data, b"one");
    assert_eq!(
        from.endpoint(),
        IpEndpoint::new(IpAddress::v4(10, 0, 0, 1), 5000)
    );
    assert_eq!(format!("{from}"), "10.0.0.1:5000");
    let mut out = [0; 8];
    assert_eq!(u.peek_slice(&mut out).unwrap().0, 3);
    assert_eq!(u.recv_slice(&mut out).unwrap().0, 3);
    let (d, _) = u.recv().unwrap();
    assert_eq!(d, b"two", "the datagram `None` gave up never went");
    assert_eq!(u.recv().unwrap().0, b"three");
    assert_eq!(u.recv_slice(&mut [0; 2]), Err(Error::Truncated));
    assert_eq!(u.recv(), Err(Error::WouldBlock));
    assert_eq!(u.take_icmp_error().unwrap(), None);
    b.close(ub).unwrap();
    a.close(ua).unwrap();
}

#[test]
fn a_refused_open_frees_its_row() {
    let (mut a, _da, _b, _db) = world();
    assert_eq!(a.tcp_listen(0).err(), Some(Error::Unaddressable));
    assert_eq!(
        a.tcp_connect(IpEndpoint::new(IpAddress::v4(0, 0, 0, 0), 80), 0)
            .err(),
        Some(Error::Unaddressable)
    );
    assert_eq!(a.udp_bind(0).err(), Some(Error::Unaddressable));
    assert_eq!(
        a.tcp_listen_with(80, |o| o.hop_limit = Some(0)).err(),
        Some(Error::InvalidOption)
    );
    assert_eq!(tcp_free(&mut a, 3), 3);
    let held: Vec<_> = (0..3).map(|i| a.tcp_listen(80 + i).unwrap()).collect();
    assert_eq!(a.tcp_listen(99).err(), Some(Error::Full));
    assert_eq!(a.tcp_connect(server_end(1), 0).err(), Some(Error::Full));
    for l in held {
        a.close(l).unwrap();
    }
    assert_eq!(tcp_free(&mut a, 3), 3);
    let u: Vec<_> = (0..3).map(|i| a.udp_bind(53 + i).unwrap()).collect();
    assert_eq!(a.udp_bind(99).err(), Some(Error::Full));
    for s in u {
        a.close(s).unwrap();
    }
}

#[test]
fn accept_waits_through_the_handshake_and_rearms_on_a_fresh_row() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut listener = b.tcp_listen(80).unwrap();
    // LISTEN: nothing yet.
    assert_eq!(b.accept(&mut listener), Ok(None));
    let client = a.tcp_connect(server_end(80), 0).unwrap();
    let now = Instant::from_millis(1);
    a.poll(now, &mut da); // SYN out
    b.poll(now, &mut db); // SYN in, SYN-ACK out: SYN-RECEIVED
    assert_eq!(b.accept(&mut listener), Ok(None), "SYN-RECEIVED");
    assert!(b.is_listening(&listener).unwrap());
    settle(&mut a, &mut da, &mut b, &mut db, 1);
    let server = b.accept(&mut listener).unwrap().expect("handed over");
    // The listener listens again, on another row.
    assert!(b.is_listening(&listener).unwrap());
    assert_eq!(tcp_free(&mut b, 3), 1);
    let second = a.tcp_connect(server_end(80), 0).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 2);
    let server2 = b.accept(&mut listener).unwrap().expect("second");
    // The listener holds the third row; a third connection takes it, and
    // with every row taken the listener waits for one.
    assert!(b.is_listening(&listener).unwrap());
    let third = a.tcp_connect(server_end(80), 0).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 3);
    let server3 = b.accept(&mut listener).unwrap().expect("third");
    assert_eq!(tcp_free(&mut b, 3), 0);
    assert!(!b.is_listening(&listener).unwrap());
    assert_eq!(b.accept(&mut listener), Ok(None));
    b.abort(server2).unwrap();
    // A row is free again: the next accept listens on it.
    assert_eq!(b.accept(&mut listener), Ok(None));
    assert!(b.is_listening(&listener).unwrap());
    b.close(server).unwrap();
    b.abort(server3).unwrap();
    a.abort(third).unwrap();
    a.abort(second).unwrap();
    a.abort(client).unwrap();
    b.close(listener).unwrap();
}

#[test]
fn a_reset_handshake_listens_again_on_the_same_row() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut listener = b.tcp_listen(80).unwrap();
    let client = a.tcp_connect(server_end(80), 0).unwrap();
    let now = Instant::from_millis(1);
    a.poll(now, &mut da);
    b.poll(now, &mut db); // SYN-RECEIVED
    let free_before = tcp_free(&mut b, 3);
    // The client goes away; its network resets the SYN-ACK that finds no
    // socket.
    a.abort(client).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 2);
    assert_eq!(b.accept(&mut listener), Ok(None));
    assert!(b.is_listening(&listener).unwrap());
    assert_eq!(tcp_free(&mut b, 3), free_before, "the same row");
    // And it still takes the next client.
    let client = a.tcp_connect(server_end(80), 0).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 3);
    let server = b.accept(&mut listener).unwrap().expect("the next client");
    b.close(server).unwrap();
    a.close(client).unwrap();
    b.close(listener).unwrap();
}

#[test]
fn close_is_graceful_and_needs_polls_abort_resets() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut listener = b.tcp_listen(80).unwrap();
    let (client, server) = connect(
        &mut a,
        &mut da,
        &mut b,
        &mut db,
        &mut listener,
        server_end(80),
    );
    a.tcp(&client).send_slice(b"bye").unwrap();
    a.close(client).unwrap();
    // Nothing left yet: the data and FIN go at the next poll.
    assert!(da.tx.borrow().is_empty());
    settle(&mut a, &mut da, &mut b, &mut db, 2);
    let mut out = [0; 8];
    assert_eq!(b.tcp(&server).recv_slice(&mut out).unwrap(), 3);
    assert_eq!(b.tcp(&server).status().unwrap().state, State::CloseWait);
    b.close(server).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 3);

    let (client, server) = connect(
        &mut a,
        &mut da,
        &mut b,
        &mut db,
        &mut listener,
        server_end(80),
    );
    a.abort(client).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 4);
    assert_eq!(
        b.tcp(&server).status().unwrap().state,
        State::Closed,
        "reset"
    );
    b.close(server).unwrap();
    b.close(listener).unwrap();
}

#[test]
fn a_refused_connect_shows_as_closed() {
    let (mut a, mut da, mut b, mut db) = world();
    // Nothing listens on port 9: the peer resets the SYN.
    let client = a.tcp_connect(server_end(9), 0).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 1);
    let status = a.tcp(&client).status().unwrap();
    assert_eq!(status.state, State::Closed);
    assert!(!status.may_send);
    a.close(client).unwrap();
}

#[test]
fn stale_and_foreign_handles_are_refused_and_come_back() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut la = a.tcp_listen(80).unwrap();
    let ua = a.udp_bind(53).unwrap();
    let lb = b.tcp_listen(80).unwrap();
    // Each network's call on the other's handle: refused, the socket kept.
    let Err(Moved { socket: ua, error }) = b.close(ua) else {
        panic!("closed another network's socket")
    };
    assert_eq!(error, Error::InvalidHandle);
    assert_eq!(b.udp(&ua).status().err(), Some(Error::InvalidHandle));
    assert_eq!(b.accept(&mut la).err(), Some(Error::InvalidHandle));
    assert_eq!(b.is_listening(&la).err(), Some(Error::InvalidHandle));
    assert!(a.udp(&ua).status().is_ok(), "still a's");

    // Streams of a, aimed at b.
    let a_end = IpEndpoint::new(IpAddress::v4(10, 0, 0, 1), 80);
    let (client, server) = connect(&mut b, &mut db, &mut a, &mut da, &mut la, a_end);
    let Err(Moved {
        socket: server,
        error,
    }) = b.abort(server)
    else {
        panic!("aborted another network's stream")
    };
    assert_eq!(error, Error::InvalidHandle);
    assert_eq!(b.tcp(&server).send_slice(b"x"), Err(Error::InvalidHandle));
    assert!(a.tcp(&server).status().is_ok());

    b.close(client).unwrap();
    a.close(server).unwrap();
    a.close(la).unwrap();
    b.close(lb).unwrap();
    a.close(ua).unwrap();
}

#[test]
fn a_waiting_listener_of_another_network_is_refused() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut l = b.tcp_listen(80).unwrap();
    // Take every row of b, so the listener waits with no row.
    let (c1, s1) = connect(&mut a, &mut da, &mut b, &mut db, &mut l, server_end(80));
    let (c2, s2) = connect(&mut a, &mut da, &mut b, &mut db, &mut l, server_end(80));
    let c3 = a.tcp_connect(server_end(80), 0).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 2);
    let s3 = b.accept(&mut l).unwrap().expect("third");
    assert!(!b.is_listening(&l).unwrap(), "no row free");
    assert_eq!(a.accept(&mut l).err(), Some(Error::InvalidHandle));
    let Err(Moved { socket: l, error }) = a.close(l) else {
        panic!("closed another network's listener")
    };
    assert_eq!(error, Error::InvalidHandle);
    b.close(l).unwrap();
    for s in [s1, s2, s3] {
        b.abort(s).unwrap();
    }
    for c in [c1, c2, c3] {
        a.abort(c).unwrap();
    }
}

#[test]
fn a_rows_next_socket_is_not_named_by_the_old_handle() {
    let (mut d, _) = pipes();
    let mut one = net_with(&mut d, 7, Limits::new().udp(1, 2, 2048));
    let old = one.udp_bind(53).unwrap();
    // Remove it through the set, keeping the handle.
    let (_, set) = one.split();
    let raw = set.udp_at(0).unwrap();
    set.remove_udp(raw).unwrap();
    let new = one.udp_bind(54).unwrap();
    assert_ne!(old, new);
    assert_eq!(one.udp(&old).status().err(), Some(Error::InvalidHandle));
    assert!(one.close(old).is_err());
    assert_eq!(one.udp(&new).status().unwrap().endpoint.port, 54, "kept");
    one.close(new).unwrap();
}

#[test]
fn two_networks_draw_distinct_identities() {
    let (mut d1, mut d2) = pipes();
    let limits = Limits::new().udp(1, 2, 2048);
    let mut x = Net::owned(config(1), limits, &mut d1, Instant::ZERO).unwrap();
    let mut y = Net::owned(config(2), limits, &mut d2, Instant::ZERO).unwrap();
    let hx = x.udp_bind(53).unwrap();
    let hy = y.udp_bind(53).unwrap();
    assert_ne!(hx, hy, "same row, same generation: the identity differs");
    assert!(x.udp(&hy).status().is_err());
    assert!(y.udp(&hx).status().is_err());
    let mut p = Net::owned(config(3).id(5), limits, &mut d1, Instant::ZERO).unwrap();
    let mut q = Net::owned(config(4).id(6), limits, &mut d2, Instant::ZERO).unwrap();
    let hp = p.udp_bind(53).unwrap();
    assert!(q.udp(&hp).status().is_err());
    assert_eq!(
        Net::owned(config(5).id(DRAWN_IDS), limits, &mut d1, Instant::ZERO).err(),
        Some(Error::InvalidId)
    );
    for (n, h) in [(&mut x, hx), (&mut y, hy), (&mut p, hp)] {
        n.close(h).unwrap();
    }
}

#[test]
fn ipv4_bootstrap_round_trip() {
    let (mut d, _) = pipes();
    let limits = Limits::new().udp(2, 2, 2048);
    // An ordinary network refuses, and gives the socket back.
    let mut plain = Net::owned(config(1), limits, &mut d, Instant::ZERO).unwrap();
    let u = plain.udp_bind(68).unwrap();
    let Err(Moved { socket: u, error }) = plain.begin_ipv4_bootstrap(u) else {
        panic!("an ordinary network acquired")
    };
    assert_eq!(error, Error::NotAcquiring);
    plain.close(u).unwrap();

    let (mut d, mut peer) = pipes();
    let mut net = Net::owned_acquiring(config(2), limits, &mut d, Instant::ZERO).unwrap();
    let shared = net.udp_bind(68).unwrap();
    let other = net.udp_bind(68).unwrap();
    let Err(Moved {
        socket: shared,
        error,
    }) = net.begin_ipv4_bootstrap(shared)
    else {
        panic!("a shared port acquired")
    };
    assert_eq!(error, Error::PortShared);
    net.close(other).unwrap();
    let boot = net.begin_ipv4_bootstrap(shared).unwrap();
    net.send_broadcast(&boot, 67, b"discover").unwrap();
    let r = net.send_broadcast_with(&boot, 67, 3, |room| {
        room.copy_from_slice(b"two");
        Some(())
    });
    assert_eq!(r, Ok(Some(())));
    net.poll(Instant::ZERO, &mut d);
    let frames: Vec<Vec<u8>> = d.tx.borrow_mut().drain(..).collect();
    assert_eq!(frames.len(), 2);
    for f in &frames {
        assert_eq!(&f[12..16], &[0, 0, 0, 0], "from 0.0.0.0");
        assert_eq!(&f[16..20], &[255; 4], "to the limited broadcast");
    }
    assert_eq!(&frames[0][28..], b"discover");
    // The ordinary view works on it too.
    assert!(net.udp(&boot).status().is_ok());
    let udp = net.end_ipv4_bootstrap(boot).unwrap();
    assert_eq!(net.udp(&udp).status().unwrap().endpoint.port, 68, "kept");
    net.close(udp).unwrap();
    let _ = peer.receive(Instant::ZERO);
}

#[test]
fn refusals_are_errors_that_print() {
    let (mut d, _) = pipes();
    let bare = NetConfig::new(
        HardwareAddress::Ip,
        IsnKey::new([1; 32]),
        PortSource::new([2; 32]),
        LinkSources {
            nd: NdSource::new([3; 32]),
            dad: DadSource::new([4; 32]),
        },
    );
    let e = Net::owned(bare, Limits::new().udp(1, 1, 2048), &mut d, Instant::ZERO).err();
    assert_eq!(e, Some(Error::NoUdpPorts));
    let mut small = pipes().0;
    small.mtu = 60;
    assert_eq!(
        Net::owned(config(1), LIMITS, &mut small, Instant::ZERO).err(),
        Some(Error::Device)
    );
    let mut bad = LIMITS;
    bad.tcp.resets = 0;
    assert!(matches!(
        Net::owned(config(1), bad, &mut d, Instant::ZERO),
        Err(Error::Init(InitError::Layout(_)))
    ));
    let mut n = net_with(&mut d, 1, LIMITS);
    let refused: Result<(), Error> = n
        .iface_mut()
        .update_ip_addrs(|x| {
            x.clear();
            let _ = x.push(IpCidr::new(IpAddress::v4(127, 0, 0, 1), 8).unwrap());
        })
        .map_err(Error::from);
    assert_eq!(refused, Err(Error::Address));
    assert_eq!(n.iface().ip_addrs(), &[address(1)]);
    // Every error prints a sentence; `?` takes each into `Box<dyn Error>`.
    assert_eq!(
        Error::InvalidHandle.to_string(),
        "the handle names no live socket of this network"
    );
    fn boxed() -> Result<(), Box<dyn std::error::Error>> {
        Err(Error::Full)?
    }
    assert_eq!(boxed().unwrap_err().to_string(), "no free socket row");
}

const MAX: Limits = LIMITS;
socket_storage!(ram, MAX);

#[test]
fn borrowed_networks_on_declared_storage_reuse_the_buffers() {
    assert_eq!(ram::LAYOUT, LIMITS.layout().unwrap());
    let mut buffers = ram::Buffers::new();
    let (mut d, _) = pipes();
    for run in 0..3 {
        let mut rows = ram::Rows::new();
        let limits = Limits::new().tcp(1 + run, 4096, 4096).udp(run, 4, 2048);
        let mut n = Net::borrowed(
            config(1),
            limits,
            rows.storage(&mut buffers),
            &mut d,
            Instant::ZERO,
        )
        .unwrap();
        let l = n.tcp_listen(80).unwrap();
        assert!(n.is_listening(&l).unwrap());
        n.close(l).unwrap();
    }
    let mut rows = ram::Rows::new();
    let more = Limits::new().tcp(LIMITS.tcp.connections + 1, 4096, 4096);
    match Net::borrowed(
        config(1),
        more,
        rows.storage(&mut buffers),
        &mut d,
        Instant::ZERO,
    ) {
        Err(Error::Init(InitError::TooSmall { needed, .. })) => assert_eq!(needed, 4),
        other => panic!("{:?}", other.err()),
    }
    let mut rows = ram::Rows::new();
    let mut n = Net::borrowed_acquiring(
        config(2),
        Limits::new().udp(1, 4, 2048),
        rows.storage(&mut buffers),
        &mut d,
        Instant::ZERO,
    )
    .unwrap();
    let u = n.udp_bind(68).unwrap();
    let boot = n.begin_ipv4_bootstrap(u).unwrap();
    n.close(boot).unwrap();
}

#[test]
fn the_partial_polls_through_split() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut listener = b.tcp_listen(80).unwrap();
    let client = a.tcp_connect(server_end(80), 0).unwrap();
    let (iface, sockets) = a.split();
    iface.poll_egress(Instant::ZERO, &mut da, sockets);
    assert_eq!(da.tx.borrow().len(), 1, "the SYN, sent");
    let (iface, sockets) = b.split();
    iface.poll_ingress_single(Instant::ZERO, &mut db, sockets);
    settle(&mut a, &mut da, &mut b, &mut db, 1);
    let server = b.accept(&mut listener).unwrap().expect("accepted");
    b.close(server).unwrap();
    a.close(client).unwrap();
    b.close(listener).unwrap();
}
