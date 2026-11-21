//! smoltcp 0.14's `examples/server.rs` and `examples/client.rs`, run
//! against each other over an in-memory IP link, and a UDP client against
//! the server's UDP echo.
//!
//! Each example's socket setup and loop body are smoltcp's, with the
//! imports changed. The other changes, all outside the stack's API:
//! - the TUN/TAP device and its command-line options become one end of
//!   [`Pipe`], an in-memory `Medium::Ip` link;
//! - `Instant::now()` becomes a shared mock clock, and `phy_wait` becomes
//!   advancing it by `poll_delay`, so the two run in one thread;
//! - `rand::random()` becomes a fixed seed;
//! - the `debug!` logging becomes records the test checks;
//! - the IPv6 addresses and route are dropped from the client's
//!   interface (this stack is IPv4 only); the server keeps them;
//! - each `loop` runs one iteration per call, so the two alternate.

#![allow(
    missing_docs,
    elided_lifetimes_in_paths,
    clippy::all,
    clippy::pedantic,
    clippy::nursery
)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::fmt::Write;
use std::rc::Rc;
use std::str;

use fictionet_net::iface::{Config, Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::{tcp, udp};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{EthernetAddress, IpAddress, IpCidr, Ipv4Address, Ipv6Address};

type Queue = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// One end of an in-memory IP link.
pub struct Pipe {
    rx: Queue,
    tx: Queue,
}

impl Pipe {
    pub fn pair() -> (Pipe, Pipe) {
        let a: Queue = Rc::default();
        let b: Queue = Rc::default();
        (
            Pipe {
                rx: a.clone(),
                tx: b.clone(),
            },
            Pipe { rx: b, tx: a },
        )
    }
}

pub struct Rx(Vec<u8>);
pub struct Tx(Queue);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

impl TxToken for Tx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = vec![0; len];
        let r = f(&mut packet);
        self.0.borrow_mut().push_back(packet);
        r
    }
}

impl Device for Pipe {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let packet = self.rx.borrow_mut().pop_front()?;
        Some((Rx(packet), Tx(self.tx.clone())))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        Some(Tx(self.tx.clone()))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = 1500;
        caps
    }
}

#[derive(Clone)]
struct Clock(Rc<RefCell<Instant>>);

impl Clock {
    fn now(&self) -> Instant {
        *self.0.borrow()
    }
    fn wait(&self, delay: Option<Duration>) {
        let d = delay
            .unwrap_or(Duration::from_millis(10))
            .min(Duration::from_millis(10));
        let d = if d == Duration::ZERO {
            Duration::from_millis(1)
        } else {
            d
        };
        *self.0.borrow_mut() += d;
    }
}

/// `examples/server.rs` up to its loop.
struct Server<'a> {
    iface: Interface,
    device: Pipe,
    sockets: SocketSet<'a>,
    udp_handle: SocketHandle,
    tcp1_handle: SocketHandle,
    tcp2_handle: SocketHandle,
    tcp3_handle: SocketHandle,
    tcp4_handle: SocketHandle,
    tcp_6970_active: bool,
    log: Vec<String>,
}

impl Server<'_> {
    fn new(mut device: Pipe) -> Self {
        // Create interface
        let mut config = match device.capabilities().medium {
            Medium::Ethernet => {
                Config::new(EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x01]).into())
            }
            Medium::Ip => Config::new(fictionet_net::wire::HardwareAddress::Ip),
        };

        config.random_seed = 0x5eed;

        let mut iface = Interface::new(config, &mut device, Instant::from_millis(0));
        iface.update_ip_addrs(|ip_addrs| {
            ip_addrs
                .push(IpCidr::new(IpAddress::v4(192, 168, 69, 1), 24))
                .unwrap();
            ip_addrs
                .push(IpCidr::new(IpAddress::v6(0xfdaa, 0, 0, 0, 0, 0, 0, 1), 64))
                .unwrap();
            ip_addrs
                .push(IpCidr::new(IpAddress::v6(0xfe80, 0, 0, 0, 0, 0, 0, 1), 64))
                .unwrap();
        });
        iface
            .routes_mut()
            .add_default_ipv4_route(Ipv4Address::new(192, 168, 69, 100))
            .unwrap();
        iface
            .routes_mut()
            .add_default_ipv6_route(Ipv6Address::new(0xfe80, 0, 0, 0, 0, 0, 0, 0x100))
            .unwrap();

        // Create sockets
        let udp_rx_buffer = udp::PacketBuffer::new(
            vec![udp::PacketMetadata::EMPTY, udp::PacketMetadata::EMPTY],
            vec![0; 65535],
        );
        let udp_tx_buffer = udp::PacketBuffer::new(
            vec![udp::PacketMetadata::EMPTY, udp::PacketMetadata::EMPTY],
            vec![0; 65535],
        );
        let udp_socket = udp::Socket::new(udp_rx_buffer, udp_tx_buffer);

        let tcp1_rx_buffer = tcp::SocketBuffer::new(vec![0; 64]);
        let tcp1_tx_buffer = tcp::SocketBuffer::new(vec![0; 128]);
        let tcp1_socket = tcp::Socket::new(tcp1_rx_buffer, tcp1_tx_buffer);

        let tcp2_rx_buffer = tcp::SocketBuffer::new(vec![0; 64]);
        let tcp2_tx_buffer = tcp::SocketBuffer::new(vec![0; 128]);
        let tcp2_socket = tcp::Socket::new(tcp2_rx_buffer, tcp2_tx_buffer);

        let tcp3_rx_buffer = tcp::SocketBuffer::new(vec![0; 65535]);
        let tcp3_tx_buffer = tcp::SocketBuffer::new(vec![0; 65535]);
        let tcp3_socket = tcp::Socket::new(tcp3_rx_buffer, tcp3_tx_buffer);

        let tcp4_rx_buffer = tcp::SocketBuffer::new(vec![0; 65535]);
        let tcp4_tx_buffer = tcp::SocketBuffer::new(vec![0; 65535]);
        let tcp4_socket = tcp::Socket::new(tcp4_rx_buffer, tcp4_tx_buffer);

        let mut sockets = SocketSet::new(vec![]);
        let udp_handle = sockets.add(udp_socket);
        let tcp1_handle = sockets.add(tcp1_socket);
        let tcp2_handle = sockets.add(tcp2_socket);
        let tcp3_handle = sockets.add(tcp3_socket);
        let tcp4_handle = sockets.add(tcp4_socket);

        Server {
            iface,
            device,
            sockets,
            udp_handle,
            tcp1_handle,
            tcp2_handle,
            tcp3_handle,
            tcp4_handle,
            tcp_6970_active: false,
            log: Vec::new(),
        }
    }

    /// One iteration of the example's loop.
    fn step(&mut self, clock: &Clock) {
        let Server {
            iface,
            device,
            sockets,
            udp_handle,
            tcp1_handle,
            tcp2_handle,
            tcp3_handle,
            tcp4_handle,
            tcp_6970_active,
            log,
        } = self;
        let (udp_handle, tcp1_handle, tcp2_handle, tcp3_handle, tcp4_handle) = (
            *udp_handle,
            *tcp1_handle,
            *tcp2_handle,
            *tcp3_handle,
            *tcp4_handle,
        );
        macro_rules! debug {
            ($($t:tt)*) => { log.push(format!($($t)*)) };
        }

        let timestamp = clock.now();
        iface.poll(timestamp, device, sockets);

        // udp:6969: respond "hello"
        let socket = sockets.get_mut::<udp::Socket>(udp_handle);
        if !socket.is_open() {
            socket.bind(6969).unwrap()
        }

        let client = match socket.recv() {
            Ok((data, endpoint)) => {
                debug!("udp:6969 recv data: {:?} from {}", data, endpoint);
                let mut data = data.to_vec();
                data.reverse();
                Some((endpoint, data))
            }
            Err(_) => None,
        };
        if let Some((endpoint, data)) = client {
            debug!("udp:6969 send data: {:?} to {}", data, endpoint,);
            socket.send_slice(&data, endpoint).unwrap();
        }

        // tcp:6969: respond "hello"
        let socket = sockets.get_mut::<tcp::Socket>(tcp1_handle);
        if !socket.is_open() {
            socket.listen(6969).unwrap();
        }

        if socket.can_send() {
            debug!("tcp:6969 send greeting");
            writeln!(socket, "hello").unwrap();
            debug!("tcp:6969 close");
            socket.close();
        }

        // tcp:6970: echo with reverse
        let socket = sockets.get_mut::<tcp::Socket>(tcp2_handle);
        if !socket.is_open() {
            socket.listen(6970).unwrap()
        }

        if socket.is_active() && !*tcp_6970_active {
            debug!("tcp:6970 connected");
        } else if !socket.is_active() && *tcp_6970_active {
            debug!("tcp:6970 disconnected");
        }
        *tcp_6970_active = socket.is_active();

        if socket.may_recv() {
            let data = socket
                .recv(|buffer| {
                    let recvd_len = buffer.len();
                    let mut data = buffer.to_owned();
                    if !data.is_empty() {
                        debug!("tcp:6970 recv data: {:?}", data);
                        data = data.split(|&b| b == b'\n').collect::<Vec<_>>().concat();
                        data.reverse();
                        data.extend(b"\n");
                    }
                    (recvd_len, data)
                })
                .unwrap();
            if socket.can_send() && !data.is_empty() {
                debug!("tcp:6970 send data: {:?}", data);
                socket.send_slice(&data[..]).unwrap();
            }
        } else if socket.may_send() {
            debug!("tcp:6970 close");
            socket.close();
        }

        // tcp:6971: sinkhole
        let socket = sockets.get_mut::<tcp::Socket>(tcp3_handle);
        if !socket.is_open() {
            socket.listen(6971).unwrap();
            socket.set_keep_alive(Some(Duration::from_millis(1000)));
            socket.set_timeout(Some(Duration::from_millis(2000)));
        }

        if socket.may_recv() {
            socket
                .recv(|buffer| {
                    if !buffer.is_empty() {
                        debug!("tcp:6971 recv {:?} octets", buffer.len());
                    }
                    (buffer.len(), ())
                })
                .unwrap();
        } else if socket.may_send() {
            socket.close();
        }

        // tcp:6972: fountain
        let socket = sockets.get_mut::<tcp::Socket>(tcp4_handle);
        if !socket.is_open() {
            socket.listen(6972).unwrap()
        }

        if socket.may_send() {
            socket
                .send(|data| {
                    if !data.is_empty() {
                        debug!("tcp:6972 send {:?} octets", data.len());
                        for (i, b) in data.iter_mut().enumerate() {
                            *b = (i % 256) as u8;
                        }
                    }
                    (data.len(), ())
                })
                .unwrap();
        }

        clock.wait(iface.poll_delay(timestamp, sockets));
    }
}

/// `examples/client.rs` up to its loop, connecting to `port`.
struct Client<'a> {
    iface: Interface,
    device: Pipe,
    sockets: SocketSet<'a>,
    tcp_handle: SocketHandle,
    tcp_active: bool,
    log: Vec<String>,
    done: bool,
}

impl Client<'_> {
    fn new(mut device: Pipe, address: IpAddress, port: u16) -> Self {
        // Create interface
        let mut config = match device.capabilities().medium {
            Medium::Ethernet => {
                Config::new(EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x01]).into())
            }
            Medium::Ip => Config::new(fictionet_net::wire::HardwareAddress::Ip),
        };
        config.random_seed = 0xc11e;

        let mut iface = Interface::new(config, &mut device, Instant::from_millis(0));
        iface.update_ip_addrs(|ip_addrs| {
            ip_addrs
                .push(IpCidr::new(IpAddress::v4(192, 168, 69, 2), 24))
                .unwrap();
        });
        iface
            .routes_mut()
            .add_default_ipv4_route(Ipv4Address::new(192, 168, 69, 100))
            .unwrap();

        // Create sockets
        let tcp_rx_buffer = tcp::SocketBuffer::new(vec![0; 1500]);
        let tcp_tx_buffer = tcp::SocketBuffer::new(vec![0; 1500]);
        let tcp_socket = tcp::Socket::new(tcp_rx_buffer, tcp_tx_buffer);
        let mut sockets = SocketSet::new(vec![]);
        let tcp_handle = sockets.add(tcp_socket);

        let socket = sockets.get_mut::<tcp::Socket>(tcp_handle);
        socket
            .connect(iface.context(), (address, port), 49500)
            .unwrap();

        Client {
            iface,
            device,
            sockets,
            tcp_handle,
            tcp_active: false,
            log: Vec::new(),
            done: false,
        }
    }

    /// One iteration of the example's loop; `done` where it breaks.
    fn step(&mut self, clock: &Clock) {
        let Client {
            iface,
            device,
            sockets,
            tcp_handle,
            tcp_active,
            log,
            done,
        } = self;
        macro_rules! debug {
            ($($t:tt)*) => { log.push(format!($($t)*)) };
        }

        let timestamp = clock.now();
        iface.poll(timestamp, device, sockets);

        let socket = sockets.get_mut::<tcp::Socket>(*tcp_handle);
        if socket.is_active() && !*tcp_active {
            debug!("connected");
        } else if !socket.is_active() && *tcp_active {
            debug!("disconnected");
            *done = true;
            return;
        }
        *tcp_active = socket.is_active();

        if socket.may_recv() {
            let data = socket
                .recv(|data| {
                    let mut data = data.to_owned();
                    if !data.is_empty() {
                        debug!(
                            "recv data: {:?}",
                            str::from_utf8(data.as_ref()).unwrap_or("(invalid utf8)")
                        );
                        data = data.split(|&b| b == b'\n').collect::<Vec<_>>().concat();
                        data.reverse();
                        data.extend(b"\n");
                    }
                    (data.len(), data)
                })
                .unwrap();
            if socket.can_send() && !data.is_empty() {
                debug!(
                    "send data: {:?}",
                    str::from_utf8(data.as_ref()).unwrap_or("(invalid utf8)")
                );
                socket.send_slice(&data[..]).unwrap();
            }
        } else if socket.may_send() {
            debug!("close");
            socket.close();
        }

        clock.wait(iface.poll_delay(timestamp, sockets));
    }
}

#[test]
fn client_reads_the_servers_greeting() {
    let (a, b) = Pipe::pair();
    let clock = Clock(Rc::new(RefCell::new(Instant::from_millis(0))));
    let mut server = Server::new(a);
    let mut client = Client::new(b, IpAddress::v4(192, 168, 69, 1), 6969);
    for _ in 0..10_000 {
        server.step(&clock);
        client.step(&clock);
        if std::env::var("TRACE").is_ok() {
            let c = client.sockets.get::<tcp::Socket>(client.tcp_handle);
            let s = server.sockets.get::<tcp::Socket>(server.tcp1_handle);
            eprintln!("{} client {:?} server {:?}", clock.now(), c, s);
        }
        if client.done {
            break;
        }
    }
    assert!(client.done, "client log: {:?}", client.log);
    assert_eq!(
        client.log,
        [
            "connected",
            "recv data: \"hello\\n\"",
            "send data: \"olleh\\n\"",
            "close",
            "disconnected"
        ]
    );
    assert!(server.log.contains(&"tcp:6969 send greeting".to_owned()));
}

#[test]
fn udp_echo_reverses() {
    let (a, mut b) = Pipe::pair();
    let clock = Clock(Rc::new(RefCell::new(Instant::from_millis(0))));
    let mut server = Server::new(a);
    // The server binds its UDP socket in its first iteration.
    server.step(&clock);
    let mut iface = Interface::new(
        Config::new(fictionet_net::wire::HardwareAddress::Ip),
        &mut b,
        Instant::from_millis(0),
    );
    iface.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::v4(192, 168, 69, 2), 24))
            .unwrap();
    });
    let rx = udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 4096]);
    let tx = udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 4], vec![0; 4096]);
    let mut sockets = SocketSet::new(vec![]);
    let handle = sockets.add(udp::Socket::new(rx, tx));
    let socket = sockets.get_mut::<udp::Socket>(handle);
    socket.bind(5000).unwrap();
    socket
        .send_slice(b"abc", (IpAddress::v4(192, 168, 69, 1), 6969))
        .unwrap();
    let mut answer = None;
    for _ in 0..100 {
        iface.poll(clock.now(), &mut b, &mut sockets);
        server.step(&clock);
        let socket = sockets.get_mut::<udp::Socket>(handle);
        if let Ok((data, from)) = socket.recv() {
            answer = Some((data.to_vec(), from.endpoint));
            break;
        }
    }
    let (data, from) = answer.expect("an answer");
    assert_eq!(data, b"cba");
    assert_eq!(from.port, 6969);
}
