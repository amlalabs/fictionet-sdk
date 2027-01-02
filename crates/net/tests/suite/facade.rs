//! `Net` and its handles, on two networks joined by an in-memory IP link:
//! every call, rollback of a refused open, the accept rules, consuming
//! close and abort, refused handles, a handle used on the wrong network,
//! the bootstrap round trip, and refusals as errors.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::mem::MaybeUninit;
use std::rc::Rc;

use core::time::Duration;
use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::{
    AcceptError, AddressRefused, BindError, BootstrapError, BootstrapRefusal, BuildError,
    ConnectError, InvalidHandle, ListenError, OptionsError, RecvError, SendError, UdpOptionsError,
    UdpRecvError,
};
use fictionet_net::memory::{IpMemory, LinkMemory, TcpMemory, UdpMemory};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp::{Algorithm, State, TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{DfMode, UdpBuffers, UdpOptions};
use fictionet_net::socket::{ListenEndpoint, LocalEndpoint, LocalPort};
use fictionet_net::{
    Error, Limits, Net, OwnedNet, Secrets, SocketError, TcpListener, TcpStream, UdpMetadata,
    UdpSocket,
};

use super::allocator::{FullNet, Ledger, build_full};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// One end of an in-memory IP link.
struct Pipe {
    rx: Shared,
    tx: Shared,
    frame: Vec<u8>,
    mtu: usize,
}

impl Device for Pipe {
    fn receive(&mut self, _: Time) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Time, len: usize) -> Option<&mut [u8]> {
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

/// Every secret made from `seed`, so a run repeats.
const fn secrets(seed: u8) -> Secrets {
    Secrets {
        tcp_sequence_numbers: [seed; 32],
        tcp_ports: [seed ^ 1; 32],
        udp_ports: [seed ^ 4; 32],
        ipv4_identifications: [6; 32],
        neighbor_times: [seed ^ 2; 32],
        duplicate_address_nonces: [seed ^ 3; 32],
    }
}

fn address(last: u8) -> Cidr {
    Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap()
}

/// The first network of [`world`] on `heap`, which makes no table larger: it has
/// `sockets` TCP sockets and as many UDP sockets only.
fn full_net(heap: &Ledger, sockets: usize) -> OwnedNet<&Ledger> {
    let mut net = Net::builder(HardwareAddress::Ip, secrets(1))
        .tcp_capacity(sockets)
        .udp_capacity(sockets)
        .allocator(heap)
        .build(&mut pipes().0, Time::ZERO)
        .unwrap();
    heap.keep_tables();
    net.set_ip_addrs(&[address(1)]).unwrap();
    net
}

fn net_with(device: &mut Pipe, last: u8) -> FullNet {
    let mut net = build_full(
        Net::builder(HardwareAddress::Ip, secrets(last))
            .tcp_capacity(3)
            .udp_capacity(3),
        device,
    );
    net.set_ip_addrs(&[address(last)]).unwrap();
    net
}

/// Two networks on one link, 10.0.0.1 and 10.0.0.2.
fn world() -> (FullNet, Pipe, FullNet, Pipe) {
    let (mut da, mut db) = pipes();
    let a = net_with(&mut da, 1);
    let b = net_with(&mut db, 2);
    (a, da, b, db)
}

/// Polls both at `ms` until the link is empty.
fn settle(a: &mut FullNet, da: &mut Pipe, b: &mut FullNet, db: &mut Pipe, ms: u64) {
    let now = Time::from_millis(ms);
    for _ in 0..64 {
        a.poll(now, da);
        b.poll(now, db);
        if da.rx.borrow().is_empty() && db.rx.borrow().is_empty() {
            return;
        }
    }
    panic!("the link never emptied");
}

fn server_end(port: u16) -> Endpoint {
    Endpoint::new(Address::V4([10, 0, 0, 2]), port)
}

/// TCP rows of `net` a new socket can take now: as many as take a
/// listener, each closed again.
fn tcp_free<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    net: &mut Net<TM, UM, LM, IM>,
) -> usize {
    let mut open = Vec::new();
    while let Ok(l) = net.listen(60_000 + open.len() as u16, 1, TCP, TcpOptions::new()) {
        open.push(l);
    }
    let free = open.len();
    for l in open {
        net.close(l).unwrap();
    }
    free
}

/// A connection from `a` to a listener on `b`'s `port`, accepted.
fn connect(
    a: &mut FullNet,
    da: &mut Pipe,
    b: &mut FullNet,
    db: &mut Pipe,
    listener: &mut TcpListener,
    to: Endpoint,
) -> (TcpStream, TcpStream) {
    let client = a
        .connect(to, LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    settle(a, da, b, db, 1);
    let server = b.accept(listener).unwrap().expect("accepted");
    (client, server)
}

/// The ways to name an address and a port agree, and print as the standard
/// library's do.
#[test]
fn ends_are_named_and_printed() {
    for text in ["10.0.0.1:80", "[fd00::1]:80"] {
        let std: std::net::SocketAddr = text.parse().unwrap();
        let end = Endpoint::from((std.ip(), std.port()));
        assert_eq!(end.address.to_string(), std.ip().to_string());
        assert_eq!(end.to_string(), text);
        let local = ListenEndpoint::from(end);
        assert_eq!(local, ListenEndpoint::from((std.ip(), std.port())));
        assert_eq!(local.to_string(), text);
    }
    assert_eq!(ListenEndpoint::from(80).to_string(), "*:80");
}

#[test]
fn limits_and_buffers_hold_their_defaults_until_set() {
    let named = Limits::default().tcp_resets(4).udp(&[]).tcp(&[]);
    assert_eq!(Limits::new(), named);
    let (sockets, buffers) = ([(2, TcpBuffers::new())], UdpBuffers::new());
    let limits = Limits::new().tcp(&sockets);
    assert_eq!(limits, Limits::new().tcp(&[(2, TcpBuffers::new())]));
    let smaller = TcpBuffers::new().send_bytes(2048);
    for other in [&[][..], &[(1, TcpBuffers::new())], &[(2, smaller)]] {
        assert_ne!(limits, Limits::new().tcp(other));
    }
    assert_ne!(limits, limits.udp(&[(1, buffers)]));
    assert_ne!(limits, limits.tcp_resets(5));
    assert_ne!(limits, limits.neighbors(5));
    let named = TcpBuffers::default()
        .send_bytes(65_536)
        .receive_bytes(65_536);
    assert_eq!(TcpBuffers::new(), named);
    let bytes = |buffers| Limits::new().tcp(&[(1, buffers)]).memory_bytes();
    assert_eq!(bytes(named), bytes(named.early_runs(256)));
    assert!(bytes(named) < bytes(named.early_runs(257)));
    let named = UdpBuffers::default().bytes(65_536).datagrams(16);
    assert_eq!(UdpBuffers::new(), named);
}

#[test]
fn a_network_without_sockets_says_what_to_set() {
    let heap = Ledger::new(usize::MAX);
    let mut net = full_net(&heap, 0);
    heap.grant(0);
    let refused = [
        net.listen(80, 1, TCP, TcpOptions::new())
            .err()
            .map(Error::from),
        net.bind_udp(80, UDP, UdpOptions::new())
            .err()
            .map(Error::from),
        net.connect(server_end(80), LocalPort::Any, TCP, TcpOptions::new())
            .err()
            .map(Error::from),
    ];
    for e in refused {
        let text = e.unwrap().to_string();
        assert!(
            text.contains("Limits::tcp") && text.contains("Limits::udp"),
            "{text}"
        );
    }
}

#[test]
fn secrets_print_none_of_their_octets() {
    let shown = format!("{:?}", secrets(0xab));
    assert_eq!(shown, "Secrets { .. }");
    let builder = Net::builder(HardwareAddress::Ip, secrets(0xab)).syn_cookies([0xab; 32]);
    let shown = format!("{builder:?}");
    assert!(
        !shown.contains("171") && !shown.to_lowercase().contains("ab,"),
        "{shown}"
    );
}

#[test]
fn a_connection_through_every_tcp_call() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut listener = b
        .listen(80, 1, TCP, TcpOptions::new().ack_delay(None))
        .unwrap();
    assert!(b.listener(&listener).is_listening().unwrap());
    let client = a
        .connect(
            server_end(80),
            LocalPort::Any,
            TCP,
            TcpOptions::new().nagle(false),
        )
        .unwrap();
    assert!(a.poll_at(Time::ZERO).is_some(), "the SYN is owed");
    assert_eq!(a.poll_delay(Time::ZERO), Some(Duration::ZERO));
    // Before the handshake a receive waits. RFC 9293 section 3.10.3,
    // SYN-SENT: "Queue for processing after entering ESTABLISHED state."
    assert_eq!(a.tcp(&client).status().unwrap().state, State::SynSent);
    assert_eq!(
        a.tcp_mut(&client).recv(&mut [0; 4]),
        Err(RecvError::WouldBlock)
    );
    assert_eq!(
        a.tcp_mut(&client).peek_slice(&mut [0; 4]),
        Err(RecvError::WouldBlock)
    );
    assert_eq!(a.tcp(&client).peek(usize::MAX), Err(RecvError::WouldBlock));
    assert_eq!(
        a.tcp_mut(&client).recv_with(|d| (d.len(), ())),
        Err(RecvError::WouldBlock)
    );
    settle(&mut a, &mut da, &mut b, &mut db, 1);
    let server = b.accept(&mut listener).unwrap().expect("accepted");
    assert_eq!(
        b.tcp(&server).options().unwrap().get_ack_delay(),
        None,
        "settings kept"
    );
    assert!(!a.tcp(&client).options().unwrap().get_nagle());
    assert!(a.tcp(&client).status().unwrap().may_send);

    // An open connection with nothing ready.
    assert_eq!(
        b.tcp_mut(&server).recv(&mut [0; 4]),
        Err(RecvError::WouldBlock)
    );
    assert_eq!(b.tcp(&server).peek(4), Err(RecvError::WouldBlock));
    assert_eq!(
        b.tcp_mut(&server).recv_with(|d| (d.len(), ())),
        Err(RecvError::WouldBlock)
    );

    let o = a.tcp(&client).options().unwrap().hop_limit(Some(0));
    assert_eq!(
        a.tcp_mut(&client).set_options(o),
        Err(OptionsError::InvalidOption)
    );

    assert_eq!(a.tcp_mut(&client).send(b"hello ").unwrap(), 6);
    assert_eq!(a.tcp_mut(&client).send_with(|_| (0, 7)).unwrap(), 7);
    assert_eq!(
        a.tcp_mut(&client).send_with(|room| (room.len() + 1, ())),
        Err(SendError::InvalidCount)
    );
    let r = a.tcp_mut(&client).send_with(|room| {
        room[..5].copy_from_slice(b"world");
        (5, "sent")
    });
    assert_eq!(r, Ok("sent"));
    let room = a.tcp_mut(&client).reserve().unwrap().len();
    assert!(room > 0);
    {
        let mut c = a.tcp_mut(&client);
        c.reserve().unwrap()[..1].copy_from_slice(b"!");
        c.commit(1).unwrap();
    }
    settle(&mut a, &mut da, &mut b, &mut db, 2);

    let mut s = b.tcp_mut(&server);
    assert_eq!(s.peek(3).unwrap(), b"hel");
    let mut first = [0; 2];
    assert_eq!(s.peek_slice(&mut first).unwrap(), 2);
    s.consume(2).unwrap();
    assert_eq!(
        s.recv_with(|d| (d.len() + 1, ())),
        Err(RecvError::InvalidCount)
    );
    assert_eq!(s.recv_with(|d| (4, d[..4].to_vec())).unwrap(), b"llo ");
    assert_eq!(s.peek(usize::MAX).unwrap(), b"world!");
    let mut rest = [0; 16];
    assert_eq!(s.recv(&mut rest).unwrap(), 6);
    assert_eq!(s.take_error().unwrap(), None);
    assert_eq!(s.take_abandoned().unwrap(), 0);

    // shutdown keeps the handle; the peer reads the end.
    a.tcp_mut(&client).shutdown().unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 3);
    assert_eq!(b.tcp(&server).status().unwrap().state, State::CloseWait);
    assert_eq!(b.tcp_mut(&server).recv(&mut rest), Err(RecvError::Finished));
    b.close(server).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 4);
    a.close(client).unwrap();
    b.close(listener).unwrap();
}

/// 3,000 octets ready, 1,596 of them before the end of the receive buffer.
/// `consume` takes what a call showed, in one step or several, across the
/// end too, and refuses one octet more. `recv_with` takes at most the run it
/// lent, even when `peek_slice` showed more.
#[test]
fn consume_takes_what_was_shown_and_no_more() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut listener = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let to = server_end(80);
    let (client, server) = connect(&mut a, &mut da, &mut b, &mut db, &mut listener, to);
    let data: Vec<u8> = (0..5500_u32).map(|i| i as u8).collect();
    let mut out = [0; 4096];
    assert_eq!(a.tcp_mut(&client).send(&data[..3000]), Ok(3000));
    settle(&mut a, &mut da, &mut b, &mut db, 2);
    assert_eq!(b.tcp_mut(&server).recv(&mut out[..2500]), Ok(2500));
    settle(&mut a, &mut da, &mut b, &mut db, 300);
    assert_eq!(a.tcp_mut(&client).send(&data[3000..]), Ok(2500));
    // The last short segment waits for the ACK of the others.
    settle(&mut a, &mut da, &mut b, &mut db, 301);
    settle(&mut a, &mut da, &mut b, &mut db, 600);
    assert_eq!(b.tcp(&server).status().unwrap().recv_queue, 3000);

    // The first run alone was shown.
    let mut s = b.tcp_mut(&server);
    assert_eq!(s.peek(usize::MAX).unwrap(), &data[2500..4096]);
    assert_eq!(s.consume(1597), Err(RecvError::InvalidCount));
    assert_eq!(
        s.recv_with(|d| (d.len() + 1, ())),
        Err(RecvError::InvalidCount)
    );

    // Both runs, all but the last 100 octets.
    assert_eq!(s.peek_slice(&mut out[..2900]), Ok(2900));
    assert_eq!(out[..2900], data[2500..5400]);
    assert_eq!(s.peek_slice(&mut out[..1]), Ok(1), "a shorter look");
    assert_eq!(s.consume(2901), Err(RecvError::InvalidCount));
    assert_eq!(
        s.recv_with(|d| (d.len() + 1, ())),
        Err(RecvError::InvalidCount),
        "past the run it lent"
    );
    // A valid recv_with takes within the run and lowers what stays shown: 2,895 left.
    assert_eq!(
        s.recv_with(|d| (5, d[..5].to_vec())),
        Ok(data[2500..2505].to_vec())
    );
    assert_eq!(s.consume(2896), Err(RecvError::InvalidCount));
    // A receive takes shown octets too: 2,890 stay shown.
    assert_eq!(s.recv(&mut out[..5]), Ok(5));
    assert_eq!(out[..5], data[2505..2510]);
    assert_eq!(s.consume(2891), Err(RecvError::InvalidCount));
    assert_eq!(s.consume(90), Ok(()));
    assert_eq!(s.consume(2801), Err(RecvError::InvalidCount));
    assert_eq!(s.consume(2800), Ok(()));
    assert_eq!(s.recv(&mut out), Ok(100));
    assert_eq!(out[..100], data[5400..]);
}

#[test]
fn a_udp_exchange_through_every_call() {
    let (mut a, mut da, mut b, mut db) = world();
    let ua = a
        .bind_udp(5000, UDP, UdpOptions::new().hop_limit(Some(9)))
        .unwrap();
    let ub = b.bind_udp(5001, UDP, UdpOptions::new()).unwrap();
    assert_eq!(a.udp(&ua).options().unwrap().get_hop_limit(), Some(9));
    assert_eq!(a.udp(&ua).status().unwrap().endpoint.port, 5000);
    let o = a.udp(&ua).options().unwrap().hop_limit(Some(0));
    assert_eq!(
        a.udp_mut(&ua).set_options(o),
        Err(UdpOptionsError::InvalidOption)
    );
    assert_eq!(
        b.udp_mut(&ub).recv_from(&mut [0; 8]),
        Err(UdpRecvError::WouldBlock),
        "none waits"
    );

    let to = (Address::V4([10, 0, 0, 2]), 5001);
    a.udp_mut(&ua).send_to(b"one", to).unwrap();
    assert_eq!(a.udp_mut(&ua).send_to_with(5, to, |_| None::<()>), Ok(None));
    let r = a.udp_mut(&ua).send_to_with(3, to, |room| {
        room.copy_from_slice(b"two");
        Some(2)
    });
    assert_eq!(r, Ok(Some(2)));
    {
        let mut u = a.udp_mut(&ua);
        u.reserve(5, to).unwrap().copy_from_slice(b"three");
        u.commit().unwrap();
    }
    a.udp_mut(&ua)
        .send_to(b"four", UdpMetadata::from(server_end(5001)))
        .unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 1);

    let mut u = b.udp_mut(&ub);
    let (data, from) = u.peek().unwrap();
    assert_eq!(data, b"one");
    assert_eq!(
        from.endpoint(),
        Endpoint::new(Address::V4([10, 0, 0, 1]), 5000)
    );
    assert_eq!(format!("{from}"), "10.0.0.1:5000");
    let mut out = [0; 8];
    assert_eq!(u.peek_slice(&mut out).unwrap().0, 3);
    assert_eq!(u.recv_from(&mut out).unwrap().0, 3);
    let d = u.recv_from_with(|d, _| d.to_vec()).unwrap();
    assert_eq!(d, b"two", "the datagram `None` gave up never went");
    assert_eq!(u.recv_from_with(|d, _| d.to_vec()).unwrap(), b"three");
    assert_eq!(u.recv_from(&mut [0; 2]), Err(UdpRecvError::Truncated));
    assert_eq!(u.recv_from_with(|d, _| d.len()), Ok(4), "it stayed");
    assert_eq!(
        u.recv_from_with(|d, _| d.len()),
        Err(UdpRecvError::WouldBlock)
    );
    assert_eq!(u.take_error().unwrap(), None);
    b.close(ub).unwrap();
    a.close(ua).unwrap();
}

#[test]
fn a_refused_open_frees_its_row() {
    let heap = Ledger::new(usize::MAX);
    let mut a = full_net(&heap, 3);
    assert_eq!(
        a.listen(0, 1, TCP, TcpOptions::new()).err(),
        Some(ListenError::Unaddressable)
    );
    assert_eq!(
        a.connect(
            Endpoint::new(Address::V4([0, 0, 0, 0]), 80),
            LocalPort::Any,
            TCP,
            TcpOptions::new()
        )
        .err(),
        Some(ConnectError::Unaddressable)
    );
    assert_eq!(
        a.listen(80, 1, TCP, TcpOptions::new().hop_limit(Some(0)))
            .err(),
        Some(ListenError::InvalidOption)
    );
    assert_eq!(tcp_free(&mut a), 3);
    let held: Vec<_> = (0..3)
        .map(|i| a.listen(80 + i, 1, TCP, TcpOptions::new()).unwrap())
        .collect();
    assert_eq!(
        a.listen(99, 1, TCP, TcpOptions::new()).err(),
        Some(ListenError::Full)
    );
    assert_eq!(
        a.connect(server_end(1), LocalPort::Any, TCP, TcpOptions::new())
            .err(),
        Some(ConnectError::Full)
    );
    for l in held {
        a.close(l).unwrap();
    }
    assert_eq!(tcp_free(&mut a), 3);
    let u: Vec<_> = (0..3)
        .map(|i| a.bind_udp(53 + i, UDP, UdpOptions::new()).unwrap())
        .collect();
    assert_eq!(
        a.bind_udp(99, UDP, UdpOptions::new()).err(),
        Some(BindError::Full)
    );
    for s in u {
        a.close(s).unwrap();
    }
}

/// An endpoint whose conversion panics.
struct Panics;

impl From<Panics> for Endpoint {
    fn from(_: Panics) -> Self {
        panic!("the caller's conversion")
    }
}

impl From<Panics> for LocalEndpoint {
    fn from(_: Panics) -> Self {
        panic!("the caller's conversion")
    }
}

impl From<Panics> for ListenEndpoint {
    fn from(_: Panics) -> Self {
        panic!("the caller's conversion")
    }
}

/// Each call that opens a socket reads the caller's endpoints before it
/// takes a row, so one whose conversion panics leaves every row free.
#[test]
fn an_endpoint_whose_conversion_panics_takes_no_row() {
    type Open = fn(&mut OwnedNet<&Ledger>);
    let opens: [(&str, Open); 4] = [
        ("listen", |net| {
            drop(net.listen(Panics, 1, TCP, TcpOptions::new()))
        }),
        ("connect, remote", |net| {
            drop(net.connect(Panics, LocalPort::Any, TCP, TcpOptions::new()))
        }),
        ("connect, local", |net| {
            drop(net.connect(server_end(80), Panics, TCP, TcpOptions::new()));
        }),
        ("bind_udp", |net| {
            drop(net.bind_udp(Panics, UDP, UdpOptions::new()))
        }),
    ];
    let mut taken = Vec::new();
    for (call, open) in opens {
        let heap = Ledger::new(usize::MAX);
        let mut net = full_net(&heap, 3);
        let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| open(&mut net)));
        assert!(run.is_err(), "{call} never converted its endpoint");
        let tcp = (0..4)
            .take_while(|i| net.listen(1000 + i, 1, TCP, TcpOptions::new()).is_ok())
            .count();
        let udp = (0..4)
            .take_while(|i| net.bind_udp(1000 + i, UDP, UdpOptions::new()).is_ok())
            .count();
        if (tcp, udp) != (3, 3) {
            taken.push((call, tcp, udp));
        }
    }
    assert!(taken.is_empty(), "rows still free of 3 and 3: {taken:?}");
}

/// `TcpOptions::new` and `UdpOptions::new` are the settings of a socket
/// opened without any.
#[test]
fn new_options_are_those_of_a_plain_socket() {
    let (mut net, ..) = world();
    let listener = net.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let stream = net
        .connect(server_end(80), LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    let socket = net.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    let tcp = format!("{:?}", TcpOptions::new());
    let udp = format!("{:?}", UdpOptions::new());
    assert_eq!(
        format!("{:?}", net.listener(&listener).options().unwrap()),
        tcp
    );
    assert_eq!(format!("{:?}", net.tcp(&stream).options().unwrap()), tcp);
    assert_eq!(format!("{:?}", net.udp(&socket).options().unwrap()), udp);
}

/// Each setter sets its own setting and no other, in a constant too.
#[test]
fn each_option_is_set_by_its_name() {
    const TCP_OPTIONS: TcpOptions = TcpOptions::new()
        .timeout(Some(Duration::from_secs(1)))
        .keep_alive(Some(Duration::from_secs(2)))
        .ack_delay(Some(Duration::from_millis(3)))
        .nagle(false)
        .hop_limit(Some(4))
        .tos(8)
        .congestion_control(Algorithm::Cubic)
        .timestamps(true);
    const UDP_OPTIONS: UdpOptions = UdpOptions::new().hop_limit(Some(5)).df_mode(DfMode::Do);
    let (mut net, ..) = world();
    let listener = net.listen(80, 1, TCP, TCP_OPTIONS).unwrap();
    let stream = net
        .connect(server_end(80), LocalPort::Any, TCP, TCP_OPTIONS)
        .unwrap();
    let socket = net.bind_udp(53, UDP, UDP_OPTIONS).unwrap();
    for read in [
        net.listener(&listener).options().unwrap(),
        net.tcp(&stream).options().unwrap(),
    ] {
        assert_eq!(read.get_timeout(), Some(Duration::from_secs(1)));
        assert_eq!(read.get_keep_alive(), Some(Duration::from_secs(2)));
        assert_eq!(read.get_ack_delay(), Some(Duration::from_millis(3)));
        assert!(!read.get_nagle());
        assert_eq!(read.get_hop_limit(), Some(4));
        assert_eq!(read.get_tos(), 8);
        assert_eq!(read.get_congestion_control(), Algorithm::Cubic);
        assert!(read.get_timestamps());
    }
    let read = net.udp(&socket).options().unwrap();
    assert_eq!(read.get_hop_limit(), Some(5));
    assert_eq!(read.get_df_mode(), DfMode::Do);
}

/// Timestamps switched on after the handshake change no segment of that
/// connection: its data segment has a 20-octet TCP header.
#[test]
fn timestamps_stay_as_the_handshake_agreed_them() {
    let (mut a, mut da, mut b, mut db) = world();
    let _listener = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let client = a
        .connect(server_end(80), LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 0);
    let options = a.tcp(&client).options().unwrap().timestamps(true);
    a.tcp_mut(&client).set_options(options).unwrap();
    assert!(a.tcp(&client).options().unwrap().get_timestamps());
    a.tcp_mut(&client).send(b"x").unwrap();
    a.poll(Time::from_millis(1), &mut da);
    let data = da.tx.borrow_mut().pop_front().unwrap();
    assert_eq!((data.len(), data[20 + 12] >> 4), (41, 5));
}

/// A call refused for its settings leaves every row free.
#[test]
fn refused_options_take_no_row() {
    let (mut net, ..) = world();
    let tcp = TcpOptions::new().hop_limit(Some(0));
    let udp = UdpOptions::new().hop_limit(Some(0));
    for _ in 0..4 {
        assert_eq!(
            net.listen(80, 1, TCP, tcp).err(),
            Some(ListenError::InvalidOption)
        );
        let refused = net.connect(server_end(80), LocalPort::Any, TCP, tcp).err();
        assert_eq!(refused, Some(ConnectError::InvalidOption));
        assert_eq!(
            net.bind_udp(53, UDP, udp).err(),
            Some(BindError::InvalidOption)
        );
    }
    let _ = net.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let _ = net.bind_udp(53, UDP, UdpOptions::new()).unwrap();
}

#[test]
fn a_udp_port_is_bound_once_for_an_address() {
    let (mut a, _da, _b, _db) = world();
    let any = a.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    assert_eq!(
        a.bind_udp(53, UDP, UdpOptions::new()).err(),
        Some(BindError::InUse)
    );
    let own = Address::V4([10, 0, 0, 1]);
    assert_eq!(
        a.bind_udp((own, 53), UDP, UdpOptions::new()).err(),
        Some(BindError::InUse)
    );
    let other = a.bind_udp((own, 54), UDP, UdpOptions::new()).unwrap();
    assert_eq!(
        a.bind_udp(54, UDP, UdpOptions::new()).err(),
        Some(BindError::InUse)
    );
    a.close(any).unwrap();
    let again = a.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    a.close(again).unwrap();
    a.close(other).unwrap();
}

#[test]
fn a_udp_bind_names_an_address_the_interface_holds() {
    // No poll yet: the bind reads the addresses the interface holds now.
    let (mut a, _da, _b, _db) = world();
    let foreign = Address::V4([10, 0, 0, 9]);
    assert_eq!(
        a.bind_udp((foreign, 53), UDP, UdpOptions::new()).err(),
        Some(BindError::NotLocal)
    );
    let own = a
        .bind_udp((Address::V4([10, 0, 0, 1]), 53), UDP, UdpOptions::new())
        .unwrap();
    a.close(own).unwrap();
}

#[test]
fn a_udp_bind_to_any_port_takes_an_ephemeral_one() {
    let (mut a, _da, _b, _db) = world();
    let first = a.bind_udp(LocalPort::Any, UDP, UdpOptions::new()).unwrap();
    let second = a.bind_udp(LocalPort::Any, UDP, UdpOptions::new()).unwrap();
    let port = |s| a.udp(s).status().unwrap().endpoint.port;
    let (p, q) = (port(&first), port(&second));
    assert!(p >= 1024 && q >= 1024 && p != q, "{p} {q}");
    a.close(first).unwrap();
    a.close(second).unwrap();
}

#[test]
fn accept_waits_through_the_handshake_and_rearms_on_a_fresh_row() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut listener = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    // LISTEN: nothing yet.
    assert_eq!(b.accept(&mut listener), Ok(None));
    let client = a
        .connect(server_end(80), LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    let now = Time::from_millis(1);
    a.poll(now, &mut da); // SYN out
    b.poll(now, &mut db); // SYN in, SYN-ACK out: SYN-RECEIVED
    assert_eq!(b.accept(&mut listener), Ok(None), "SYN-RECEIVED");
    assert!(b.listener(&listener).is_listening().unwrap());
    settle(&mut a, &mut da, &mut b, &mut db, 1);
    let server = b.accept(&mut listener).unwrap().expect("handed over");
    // The listener listens again, on another row.
    assert!(b.listener(&listener).is_listening().unwrap());
    assert_eq!(tcp_free(&mut b), 1);
    let second = a
        .connect(server_end(80), LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 2);
    let server2 = b.accept(&mut listener).unwrap().expect("second");
    // The listener holds the third row; a third connection takes it, and
    // with every row taken the listener waits for one.
    assert!(b.listener(&listener).is_listening().unwrap());
    let third = a
        .connect(server_end(80), LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 3);
    let server3 = b.accept(&mut listener).unwrap().expect("third");
    assert_eq!(tcp_free(&mut b), 0);
    assert!(!b.listener(&listener).is_listening().unwrap());
    assert_eq!(b.accept(&mut listener), Ok(None));
    b.abort(server2).unwrap();
    // A row is free again: the next accept listens on it.
    assert_eq!(b.accept(&mut listener), Ok(None));
    assert!(b.listener(&listener).is_listening().unwrap());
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
    let mut listener = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let client = a
        .connect(server_end(80), LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    let now = Time::from_millis(1);
    a.poll(now, &mut da);
    b.poll(now, &mut db); // SYN-RECEIVED
    let free_before = tcp_free(&mut b);
    // The client goes away; its network resets the SYN-ACK that finds no
    // socket.
    a.abort(client).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 2);
    assert_eq!(b.accept(&mut listener), Ok(None));
    assert!(b.listener(&listener).is_listening().unwrap());
    assert_eq!(tcp_free(&mut b), free_before, "the same row");
    // And it still takes the next client.
    let client = a
        .connect(server_end(80), LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 3);
    let server = b.accept(&mut listener).unwrap().expect("the next client");
    b.close(server).unwrap();
    a.close(client).unwrap();
    b.close(listener).unwrap();
}

#[test]
fn close_is_graceful_and_needs_polls_abort_resets() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut listener = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let (client, server) = connect(
        &mut a,
        &mut da,
        &mut b,
        &mut db,
        &mut listener,
        server_end(80),
    );
    a.tcp_mut(&client).send(b"bye").unwrap();
    a.close(client).unwrap();
    // Nothing left yet: the data and FIN go at the next poll.
    assert!(da.tx.borrow().is_empty());
    settle(&mut a, &mut da, &mut b, &mut db, 2);
    let mut out = [0; 8];
    assert_eq!(b.tcp_mut(&server).recv(&mut out).unwrap(), 3);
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
    let client = a
        .connect(server_end(9), LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 1);
    let status = a.tcp(&client).status().unwrap();
    assert_eq!(status.state, State::Closed);
    assert!(!status.may_send);
    a.close(client).unwrap();
}

#[test]
fn a_handle_of_another_generation_is_refused_and_comes_back() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut la = a.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let ua = a.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    // Each first row of b has had a socket before, so a handle of a's, of
    // the first generation, names none there.
    let used = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    b.close(used).unwrap();
    let used = b.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    b.close(used).unwrap();
    let lb = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let ub = b.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    let Err(refused) = b.close(ua) else {
        panic!("closed a socket of another generation")
    };
    assert_eq!(refused.error(), InvalidHandle);
    // It prints its error, and gives the socket back.
    assert_eq!(refused.to_string(), Error::InvalidHandle.to_string());
    let ua = SocketError::into_socket(refused);
    assert_eq!(b.udp(&ua).status().err(), Some(InvalidHandle));
    assert_eq!(b.accept(&mut la).err(), Some(AcceptError::InvalidHandle));
    assert_eq!(b.listener(&la).is_listening().err(), Some(InvalidHandle));
    assert_eq!(b.listener(&la).options().err(), Some(InvalidHandle));
    assert!(a.udp(&ua).status().is_ok(), "still open");

    let a_end = Endpoint::new(Address::V4([10, 0, 0, 1]), 80);
    let (client, server) = connect(&mut b, &mut db, &mut a, &mut da, &mut la, a_end);
    let Err(refused) = b.abort(server) else {
        panic!("aborted a stream of another generation")
    };
    assert_eq!(refused.error(), InvalidHandle);
    let server = refused.into_socket();
    assert_eq!(b.tcp_mut(&server).send(b"x"), Err(SendError::InvalidHandle));
    assert!(a.tcp(&server).status().is_ok());

    b.close(client).unwrap();
    a.close(server).unwrap();
    a.close(la).unwrap();
    b.close(lb).unwrap();
    b.close(ub).unwrap();
    a.close(ua).unwrap();
}

/// Nothing checks which network a handle is of. Used on another, it names
/// the row of its place there: the socket in it, when the generations are
/// the same.
#[test]
fn a_handle_used_on_another_network_acts_on_the_row_of_its_place() {
    let (mut d, _) = pipes();
    let heap = Ledger::new(usize::MAX);
    let mut x = net_with(&mut d, 2);
    let mut y = full_net(&heap, 1);
    let of_y = y.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    assert_eq!(
        x.udp(&of_y).status().err(),
        Some(InvalidHandle),
        "no socket in that row of x"
    );
    let of_x = x.bind_udp(54, UDP, UdpOptions::new()).unwrap();
    assert_eq!(x.udp(&of_y).status().unwrap().endpoint.port, 54, "x's own");
    x.close(of_y).unwrap();
    assert_eq!(
        x.udp(&of_x).status().err(),
        Some(InvalidHandle),
        "x's socket was closed"
    );
    assert_eq!(
        y.bind_udp(53, UDP, UdpOptions::new()).err(),
        Some(BindError::Full),
        "y's was not"
    );
}

/// The same for a listener. One waiting for a free row has no place yet, so
/// another network's `accept` gives it one there.
#[test]
fn a_listener_used_on_another_network_listens_there() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut l = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    // Take every row of b, so the listener waits with no row.
    for _ in 0..3 {
        let _ = connect(&mut a, &mut da, &mut b, &mut db, &mut l, server_end(80));
    }
    assert!(!b.listener(&l).is_listening().unwrap(), "no row free");
    let (mut d, _) = pipes();
    let mut other = net_with(&mut d, 3);
    assert!(other.accept(&mut l).unwrap().is_none());
    assert!(other.listener(&l).is_listening().unwrap());
    other.close(l).unwrap();
}

#[test]
fn ipv4_bootstrap_round_trip() {
    let (mut d, _) = pipes();
    // An ordinary network refuses, and gives the socket back.
    let mut plain = Net::builder(HardwareAddress::Ip, secrets(1))
        .build(&mut d, Time::ZERO)
        .unwrap();
    let u = plain.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let Err(refused) = plain.start_bootstrap(u) else {
        panic!("an ordinary network acquired")
    };
    assert_eq!(
        refused.error(),
        BootstrapError::Refused(BootstrapRefusal::NotAcquiring)
    );
    let u = refused.into_socket();
    plain.close(u).unwrap();

    let (mut d, mut peer) = pipes();
    let mut net = Net::builder(HardwareAddress::Ip, secrets(2))
        .acquiring()
        .build(&mut d, Time::ZERO)
        .unwrap();
    let shared = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    assert_eq!(
        net.bind_udp(68, UDP, UdpOptions::new()).err(),
        Some(BindError::InUse)
    );
    let boot = net.start_bootstrap(shared).unwrap();
    net.send_broadcast(&boot, 67, b"discover").unwrap();
    let r = net.send_broadcast_with(&boot, 67, 3, |room| {
        room.copy_from_slice(b"two");
        Some(())
    });
    assert_eq!(r, Ok(Some(())));
    net.poll(Time::ZERO, &mut d);
    let frames: Vec<Vec<u8>> = d.tx.borrow_mut().drain(..).collect();
    assert_eq!(frames.len(), 2);
    for f in &frames {
        assert_eq!(&f[12..16], &[0, 0, 0, 0], "from 0.0.0.0");
        assert_eq!(&f[16..20], &[255; 4], "to the limited broadcast");
    }
    assert_eq!(&frames[0][28..], b"discover");
    // The ordinary view works on it too.
    assert!(net.udp(&boot).status().is_ok());
    let udp = net.end_bootstrap(boot).unwrap();
    assert_eq!(net.udp(&udp).status().unwrap().endpoint.port, 68, "kept");
    net.close(udp).unwrap();
    let _ = peer.receive(Time::ZERO);
}

#[test]
fn refusals_are_errors_that_print() {
    let (mut d, _) = pipes();
    let mut small = pipes().0;
    small.mtu = 60;
    assert_eq!(
        Net::builder(HardwareAddress::Ip, secrets(1))
            .build(&mut small, Time::ZERO)
            .err(),
        Some(BuildError::Device)
    );
    assert!(matches!(
        Net::builder(HardwareAddress::Ip, secrets(1))
            .tcp_resets(0)
            .build(&mut d, Time::ZERO),
        Err(BuildError::Layout(_))
    ));
    let mut n = net_with(&mut d, 1);
    let refused = n.set_ip_addrs(&[Cidr::new(Address::V4([127, 0, 0, 1]), 8).unwrap()]);
    assert_eq!(refused, Err(AddressRefused));
    assert_eq!(n.ip_addrs(), &[address(1)]);
    // Every error prints a sentence; `?` takes each into `Box<dyn Error>`.
    assert_eq!(
        Error::InvalidHandle.to_string(),
        "the handle names no live socket of this network"
    );
    assert_eq!(
        BuildError::TooSmall { needed: 4096 }.to_string(),
        "need 4096 bytes for these limits"
    );
    fn boxed() -> Result<(), Box<dyn std::error::Error>> {
        Err(Error::Full)?
    }
    assert_eq!(
        boxed().unwrap_err().to_string(),
        "there is no memory for the socket: the allocator refused it, or Limits::tcp or Limits::udp has no free one as large"
    );
}

const MAX: Limits<'_> = Limits::new().tcp(&[(3, TCP)]).udp(&[(3, UDP)]);

#[test]
fn networks_on_declared_memory_use_it_again() {
    let mut memory = [MaybeUninit::uninit(); MAX.memory_bytes()];
    let (mut d, _) = pipes();
    for run in 0..3 {
        let (tcp, udp) = ([(1 + run, TCP)], [(run, UDP)]);
        let limits = Limits::new().tcp(&tcp).udp(&udp);
        let mut n = Net::builder_in(HardwareAddress::Ip, secrets(1), limits)
            .build_in(&mut memory, &mut d, Time::ZERO)
            .unwrap();
        let l = n.listen(80, 1, TCP, TcpOptions::new()).unwrap();
        assert!(n.listener(&l).is_listening().unwrap());
        n.close(l).unwrap();
    }
    let more = Limits::new().tcp(&[(4, TCP)]);
    match Net::builder_in(HardwareAddress::Ip, secrets(1), more).build_in(
        &mut memory,
        &mut d,
        Time::ZERO,
    ) {
        Err(BuildError::TooSmall { needed }) => assert_eq!(needed, more.memory_bytes()),
        other => panic!("{:?}", other.err()),
    }
    let limits = Limits::new().udp(&[(1, UDP)]);
    let mut n = Net::builder_in(HardwareAddress::Ip, secrets(2), limits)
        .acquiring()
        .build_in(&mut memory, &mut d, Time::ZERO)
        .unwrap();
    let u = n.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let boot = n.start_bootstrap(u).unwrap();
    n.close(boot).unwrap();
}

#[test]
fn the_partial_polls() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut listener = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let client = a
        .connect(server_end(80), LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    a.poll_egress(Time::ZERO, &mut da);
    assert_eq!(da.tx.borrow().len(), 1, "the SYN, sent");
    b.poll_ingress_single(Time::ZERO, &mut db);
    settle(&mut a, &mut da, &mut b, &mut db, 1);
    let server = b.accept(&mut listener).unwrap().expect("accepted");
    b.close(server).unwrap();
    a.close(client).unwrap();
    b.close(listener).unwrap();
}

/// What a shared borrow of the network reads: a stream's and a listener's
/// state, a UDP socket's binding.
fn read(
    net: &FullNet,
    stream: &TcpStream,
    listener: &TcpListener,
    udp: &UdpSocket,
) -> (State, Option<State>, u16) {
    (
        net.tcp(stream).status().unwrap().state,
        net.listener(listener).status().unwrap().map(|s| s.state),
        net.udp(udp).status().unwrap().endpoint.port,
    )
}

#[test]
fn views_read_through_a_shared_borrow() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut listener = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let (client, server) = connect(
        &mut a,
        &mut da,
        &mut b,
        &mut db,
        &mut listener,
        server_end(80),
    );
    let udp = b.bind_udp(53, UDP, UdpOptions::new()).unwrap();
    let net: &FullNet = &b;
    assert_eq!(
        read(net, &server, &listener, &udp),
        (State::Established, Some(State::Listen), 53)
    );
    let (stream, listening) = (
        net.tcp(&server).options().unwrap(),
        net.listener(&listener).options().unwrap(),
    );
    assert_eq!(
        (
            stream.get_hop_limit(),
            stream.get_ack_delay(),
            stream.get_nagle()
        ),
        (
            listening.get_hop_limit(),
            listening.get_ack_delay(),
            listening.get_nagle()
        )
    );
    assert!(net.listener(&listener).is_listening().unwrap());
    assert_eq!(net.tcp(&server).peek(16), Err(RecvError::WouldBlock));
    assert_eq!(a.tcp_mut(&client).send(b"hi").unwrap(), 2);
    settle(&mut a, &mut da, &mut b, &mut db, 2);
    let net: &FullNet = &b;
    assert_eq!(net.tcp(&server).peek(16).unwrap(), b"hi");
    assert_eq!(net.tcp(&server).peek(usize::MAX).unwrap(), b"hi");
    let mut out = [0; 4];
    assert_eq!(b.tcp_mut(&server).peek_slice(&mut out).unwrap(), 2);
}

/// A client of `a` whose SYN reached `b`'s listener on `port` and whose
/// SYN-ACK waits on the link, unread: the listener's row in SYN-RECEIVED.
fn half_open(
    a: &mut FullNet,
    da: &mut Pipe,
    b: &mut FullNet,
    db: &mut Pipe,
    port: u16,
) -> TcpStream {
    let client = a
        .connect(server_end(port), LocalPort::Any, TCP, TcpOptions::new())
        .unwrap();
    a.poll(Time::from_millis(1), da);
    b.poll(Time::from_millis(1), db);
    client
}

#[test]
fn a_listener_view_reads_its_row_and_changes_its_settings() {
    let (mut a, mut da, mut b, mut db) = world();
    let mut listener = b
        .listen(80, 1, TCP, TcpOptions::new().hop_limit(Some(9)))
        .unwrap();
    let status = b.listener(&listener).status().unwrap().unwrap();
    assert_eq!(status.state, State::Listen);
    assert_eq!(
        b.listener(&listener).options().unwrap().get_hop_limit(),
        Some(9)
    );

    let mut o = b.listener(&listener).options().unwrap().hop_limit(Some(0));
    assert_eq!(
        b.listener_mut(&mut listener).set_options(o),
        Err(OptionsError::InvalidOption)
    );
    assert_eq!(
        b.listener(&listener).options().unwrap().get_hop_limit(),
        Some(9)
    );

    let _client = half_open(&mut a, &mut da, &mut b, &mut db, 80);
    let status = b.listener(&listener).status().unwrap().unwrap();
    assert_eq!(status.state, State::SynReceived);
    assert!(b.listener(&listener).is_listening().unwrap());
    // The connection under way takes the setting with the listener.
    o = o.hop_limit(Some(7));
    b.listener_mut(&mut listener).set_options(o).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 2);
    let server = b.accept(&mut listener).unwrap().expect("accepted");
    assert_eq!(b.tcp(&server).options().unwrap().get_hop_limit(), Some(7));
    assert_eq!(
        b.listener(&listener).options().unwrap().get_hop_limit(),
        Some(7)
    );
    assert_eq!(b.listener_mut(&mut listener).set_options(o), Ok(()));
}

#[test]
fn abort_resets_the_connection_a_listener_was_taking() {
    let (mut a, mut da, mut b, mut db) = world();
    let listener = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let client = half_open(&mut a, &mut da, &mut b, &mut db, 80);
    assert_eq!(
        b.listener(&listener).status().unwrap().map(|s| s.state),
        Some(State::SynReceived)
    );
    let free = tcp_free(&mut b);
    b.abort(listener).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 2);
    assert_eq!(a.tcp(&client).status().unwrap().state, State::Closed);
    assert!(
        !a.tcp(&client).status().unwrap().may_send,
        "never connected"
    );
    assert_eq!(tcp_free(&mut b), free + 1);
}

#[test]
fn close_lets_the_connection_a_listener_was_taking_close() {
    let (mut a, mut da, mut b, mut db) = world();
    let listener = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let client = half_open(&mut a, &mut da, &mut b, &mut db, 80);
    b.close(listener).unwrap();
    settle(&mut a, &mut da, &mut b, &mut db, 2);
    // The handshake completes and the server's FIN follows (RFC 9293
    // section 3.10.4: CLOSE in SYN-RECEIVED).
    assert_eq!(a.tcp(&client).status().unwrap().state, State::CloseWait);

    // A listener with no connection under way frees its row at once.
    let listener = b.listen(81, 1, TCP, TcpOptions::new()).unwrap();
    let free = tcp_free(&mut b);
    b.close(listener).unwrap();
    assert_eq!(tcp_free(&mut b), free + 1);
}

#[test]
fn the_builder_makes_each_kind_of_network() {
    let (mut d, _) = pipes();
    // Not acquiring: no socket may bootstrap.
    let mut plain = Net::builder(HardwareAddress::Ip, secrets(1))
        .udp_capacity(1)
        .build(&mut d, Time::ZERO)
        .unwrap();
    let u = plain.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let refused = plain.start_bootstrap(u).unwrap_err();
    assert_eq!(
        refused.error(),
        BootstrapError::Refused(BootstrapRefusal::NotAcquiring)
    );
    // Acquiring: it may.
    let mut acquiring = Net::builder(HardwareAddress::Ip, secrets(2))
        .udp_capacity(1)
        .acquiring()
        .build(&mut d, Time::ZERO)
        .unwrap();
    let u = acquiring.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let boot = acquiring.start_bootstrap(u).unwrap();
    acquiring.close(boot).unwrap();
    // One number set leaves the others as they were.
    let builder = Net::builder(HardwareAddress::Ip, secrets(3));
    let mut net = build_full(builder.tcp_capacity(3).tcp_resets(2), &mut d);
    net.set_ip_addrs(&[address(1)]).unwrap();
    for _ in 0..3 {
        let _ = net
            .connect(server_end(80), LocalPort::Any, TCP, TcpOptions::new())
            .unwrap();
    }
    assert_eq!(
        net.connect(server_end(80), LocalPort::Any, TCP, TcpOptions::new())
            .err(),
        Some(ConnectError::Full)
    );
}

#[test]
fn packet_bytes_takes_a_device_mtu_above_1500() {
    let (mut d, _) = pipes();
    d.mtu = 9000;
    let (local, remote) = (Address::V4([10, 0, 0, 1]), Address::V4([10, 0, 0, 2]));
    // By default a network sends packets of up to 1500 octets.
    let mut standard = Net::builder(HardwareAddress::Ip, secrets(1))
        .tcp_capacity(1)
        .build(&mut d, Time::ZERO)
        .unwrap();
    standard.set_ip_addrs(&[address(1)]).unwrap();
    let mut jumbo = Net::builder(HardwareAddress::Ip, secrets(1))
        .tcp_capacity(1)
        .packet_bytes(9000)
        .build(&mut d, Time::ZERO)
        .unwrap();
    jumbo.set_ip_addrs(&[address(1)]).unwrap();
    let (_, one) = standard.udp_max_sizes(local, remote, 0);
    let (_, nine) = jumbo.udp_max_sizes(local, remote, 0);
    // The largest datagram IP sends whole: the link MTU less its header.
    assert_eq!((one, nine), (1500 - 20, 9000 - 20));
}

/// Of two listeners on one port, the one bound to the address a peer opens to
/// gets the connection, whichever listened first.
#[test]
fn a_listener_on_the_address_comes_before_one_on_every_address() {
    for every_address_first in [true, false] {
        let (mut a, mut da, mut b, mut db) = world();
        let on = ListenEndpoint::from((Address::V4([10, 0, 0, 2]), 80));
        let (mut bound, mut unbound) = if every_address_first {
            let unbound = b.listen(80, 1, TCP, TcpOptions::new()).unwrap();
            (b.listen(on, 1, TCP, TcpOptions::new()).unwrap(), unbound)
        } else {
            (
                b.listen(on, 1, TCP, TcpOptions::new()).unwrap(),
                b.listen(80, 1, TCP, TcpOptions::new()).unwrap(),
            )
        };
        let _client = a
            .connect(server_end(80), LocalPort::Any, TCP, TcpOptions::new())
            .unwrap();
        settle(&mut a, &mut da, &mut b, &mut db, 1);
        assert_eq!(b.accept(&mut unbound).map(|s| s.is_some()), Ok(false));
        assert_eq!(b.accept(&mut bound).map(|s| s.is_some()), Ok(true));
    }
}
