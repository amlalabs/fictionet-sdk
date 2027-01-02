// Fictionet's stack (`fictionet-net`) as a [`crate::stack::Stack`].
// Included in `ours`, after `host.rs`; its device is `Queue`, in
// `device_ours.rs`.
//
// The network is made once, with places for as many TCP sockets as the
// host's config names. Each socket opens with the buffers its options name.
//
// The harness opens a TCP socket, then listens or connects on it, and a
// listening socket becomes its one connection, as smoltcp's does. On a
// network a listener hands each connection over (`accept`) and listens
// again; the host accepts after each poll and closes the listener then,
// so the harness's socket is the connection and nothing listens after it.
// Before the handshake is done the harness still sends on a listening
// socket and closes it (RFC 9293 sections 3.10.2 and 3.10.4). A listener has
// neither call, so the host holds both (`Early`) and makes them on the
// connection once it is handed over. The TCP layer's own tests
// (`connection_setup.rs`) make them in SYN-RECEIVED.

use fictionet_net::error::{BindError, RecvError};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use crate::stack::Way;
use core::time::Duration;
use fictionet_core::{Address, Cidr, Endpoint, Time};
use net::Route;
use net::address::{EthernetAddress, HardwareAddress};
use net::socket::udp::UdpStatus;
use net::{Error, TcpListener, TcpStream, UdpMetadata, UdpSocket};

fn from_net(address: Address) -> IpAddr {
    match address {
        Address::V4(octets) => IpAddr::from(octets),
        Address::V6(octets) => IpAddr::from(octets),
    }
}

/// Places for a host's UDP sockets: the scenario's, the DHCP client's and the
/// resolver's, one per query and source address.
const UDP_SOCKETS: usize = 16;
/// The queues of each UDP socket.
const UDP: UdpBuffers = UdpBuffers::new().datagrams(64).bytes(262_144);

trait ServiceTiming {
    fn poll(&mut self, net: &mut HostNet, now: Time, ports: &[u16]) -> bool;
    fn wake(&mut self) -> Option<i64>;
}

/// The settings a TCP socket opens with: the harness's options and the
/// settings changed since.
#[derive(Clone)]
struct Opening {
    options: TcpOptions,
    settings: Vec<TcpSetting>,
}

impl Opening {
    /// The buffers the socket opens with.
    const fn buffers(&self) -> tcp::TcpBuffers {
        tcp::TcpBuffers::new()
            .receive_bytes(self.options.rx_bytes)
            .send_bytes(self.options.tx_bytes)
    }

    /// These settings as the stack takes them.
    fn value(&self) -> tcp::TcpOptions {
        let new = tcp::TcpOptions::new();
        let options = &self.options;
        let opened = new
            .timestamps(options.timestamps)
            .nagle(options.nagle)
            .keep_alive(duration(options.keep_alive_ms))
            .timeout(duration(options.timeout_ms))
            .ack_delay(ack_delay(options.ack_delay, new.get_ack_delay()))
            .hop_limit(options.hop_limit)
            .congestion_control(algorithm(options.congestion));
        self.settings.iter().fold(opened, |o, s| set(o, *s))
    }
}

/// What the harness did on a connection still in SYN-RECEIVED.
#[derive(Default)]
struct Early {
    /// The connection's remote end.
    remote: Option<Endpoint>,
    /// The octets sent.
    data: Vec<u8>,
    /// Whether it was closed.
    closed: bool,
}

/// A socket of the host, as the harness numbers them.
enum Socket {
    /// Made, neither listening nor connected (CLOSED): what it opens with.
    Unopened(Opening),
    /// Listening for its one connection.
    Listening {
        listener: TcpListener,
        /// How large its send buffer is.
        send_bytes: usize,
        early: Early,
    },
    /// A connection.
    Stream(TcpStream),
    /// A listener closed or a connection aborted: CLOSED.
    Gone,
    /// A UDP socket; `None` when its bind was refused.
    Udp(Option<UdpSocket>),
}

/// A network, its device and its sockets.
pub struct Host {
    net: Box<HostNet>,
    /// The time of the last poll (or of the start).
    now: Time,
    device: Queue,
    handles: Vec<Socket>,
    /// The octets each socket held for a connection that ended before its
    /// handshake did, since the harness last asked.
    abandoned: Vec<u64>,
    services: Services,
}

/// The stack of the thread that builds a network, in octets.
const BUILD_STACK: usize = 16 << 20;

/// A network on `device` for `config` at `now`.
///
/// # Panics
///
/// When the network refuses `config`'s hardware address, MTU, addresses
/// or prefix lengths.
fn network(
    config: &HostConfig,
    device: &mut Queue,
    now: Time,
) -> Box<HostNet> {
    let hardware = HardwareAddress::Ethernet(EthernetAddress(config.mac));
    let build = || -> Box<HostNet> {
        Box::new(
            net::Net::builder(hardware, secrets_of(config.seed))
                .tcp_capacity(config.tcp_sockets)
                .udp_capacity(UDP_SOCKETS)
                // The largest device MTU a scenario draws.
                .packet_bytes(9000)
                .acquiring()
                .build(device, now)
                .expect("the device and the host's socket limits"),
        )
    };
    // Building a network of large arenas takes more stack than a test's thread has.
    let mut net = std::thread::scope(|scope| {
        let builder = std::thread::Builder::new().stack_size(BUILD_STACK);
        let thread = builder.spawn_scoped(scope, build).expect("a thread");
        thread.join().expect("the network")
    });
    let own: Vec<Cidr> = config
        .addresses
        .iter()
        .map(|(ip, prefix)| Cidr::new(Address::from(*ip), *prefix).expect("the prefix"))
        .collect();
    net.set_ip_addrs(&own).expect("the addresses");
    if let Some(IpAddr::V4(router)) = config.router4 {
        net.set_routes(&[Route::new_ipv4_gateway(router)]).unwrap();
    }
    net
}

impl Host {
    /// A host on `config`, started at `now_us`.
    ///
    /// # Panics
    ///
    /// When the network refuses `config`'s hardware address, MTU,
    /// addresses or prefix lengths.
    #[must_use]
    pub fn new(config: &HostConfig, now_us: i64) -> Self {
        let mut device = Queue::new(config.mtu);
        let now = Time::from_micros(now_us as u64);
        let net = network(config, &mut device, now);
        Self {
            net,
            now,
            device,
            handles: Vec::new(),
            abandoned: Vec::new(),
            services: Services::new(config),
        }
    }

    fn socket(&self, socket: usize) -> &Socket {
        &self.handles[socket]
    }

    /// The status of TCP socket `socket`: `None` for CLOSED with no
    /// connection.
    fn tcp_status(&self, socket: usize) -> Option<tcp::TcpStatus> {
        match self.socket(socket) {
            Socket::Listening { listener, .. } => self
                .net
                .listener(listener)
                .status()
                .expect("the harness's listener is live"),
            Socket::Stream(s) => Some(
                self.net
                    .tcp(s)
                    .status()
                    .expect("the harness's socket is live"),
            ),
            Socket::Unopened(_) | Socket::Gone => None,
            Socket::Udp(_) => panic!("socket {socket} is a UDP socket"),
        }
    }

    fn add(&mut self, socket: Socket) -> usize {
        self.handles.push(socket);
        self.abandoned.push(0);
        self.handles.len() - 1
    }

    /// Takes each listener's connection once its handshake is done: the
    /// harness's socket becomes the connection, and the listener closes.
    fn accept(&mut self) {
        for at in 0..self.handles.len() {
            let Socket::Listening {
                listener, early, ..
            } = &mut self.handles[at] else {
                continue;
            };
            let status = self
                .net
                .listener(listener)
                .status()
                .expect("the harness's listener is live");
            let state = status.map(|s| s.state);
            let remote = status.and_then(|s| s.remote);
            if early.remote.is_some()
                && (early.remote != remote
                    || matches!(state, None | Some(tcp::State::Listen | tcp::State::Closed)))
            {
                // The connection ended before its handshake did, and what
                // was held for it goes with it. Closed, it leaves nothing
                // listening.
                let ended = core::mem::take(early);
                self.abandoned[at] += ended.data.len() as u64;
                if ended.closed {
                    self.tcp_abort(at);
                    continue;
                }
            }
            // A row in CLOSED stays so, as the harness's socket did;
            // `accept` would listen on it again.
            if matches!(
                state,
                None | Some(tcp::State::Listen | tcp::State::SynReceived | tcp::State::Closed)
            ) {
                continue;
            }
            let Socket::Listening {
                mut listener,
                early,
                ..
            } = core::mem::replace(&mut self.handles[at], Socket::Gone)
            else {
                unreachable!()
            };
            let net = &mut self.net;
            let stream = net
                .accept(&mut listener)
                .expect("the harness's listener is live")
                .expect("the handshake is done");
            net.close(listener).expect("the harness's listener is live");
            let mut tcp = net.tcp_mut(&stream);
            if !early.data.is_empty() {
                // Refused when the peer reset the connection since.
                let sent = tcp.send(&early.data).unwrap_or(0);
                self.abandoned[at] += (early.data.len() - sent) as u64;
            }
            if early.closed {
                let _ = tcp.shutdown();
            }
            self.handles[at] = Socket::Stream(stream);
        }
    }

    /// The local ports of every UDP socket of the harness's.
    fn udp_ports(&self) -> Vec<u16> {
        let mut ports = Vec::new();
        for socket in &self.handles {
            if let Socket::Udp(Some(s)) = socket {
                ports.extend(udp_port(&self.net, s));
            }
        }
        ports
    }
}

/// The local port of the UDP socket `s`.
fn udp_port(net: &HostNet, s: &impl net::BoundUdp) -> Option<u16> {
    net.udp(s)
        .status()
        .ok()
        .map(|status: UdpStatus| status.endpoint.port)
}

/// The congestion controller (RFC 5681 Reno, RFC 9438 CUBIC).
const fn algorithm(congestion: crate::stack::Congestion) -> tcp::Algorithm {
    match congestion {
        crate::stack::Congestion::Reno => tcp::Algorithm::Reno,
        crate::stack::Congestion::Cubic => tcp::Algorithm::Cubic,
    }
}

/// The delayed-ACK time of `delay`, or `current` for the stack's default.
const fn ack_delay(delay: AckDelay, current: Option<Duration>) -> Option<Duration> {
    match delay {
        AckDelay::Default => current,
        AckDelay::Off => None,
        AckDelay::Ms(ms) => Some(Duration::from_millis(ms)),
    }
}

/// `o` with `setting`.
fn set(o: tcp::TcpOptions, setting: TcpSetting) -> tcp::TcpOptions {
    match setting {
        TcpSetting::Nagle(on) => o.nagle(on),
        TcpSetting::KeepAlive(ms) => o.keep_alive(duration(ms)),
        TcpSetting::Timeout(ms) => o.timeout(duration(ms)),
        TcpSetting::AckDelay(delay) => o.ack_delay(ack_delay(delay, o.get_ack_delay())),
        TcpSetting::HopLimit(hop) => o.hop_limit(hop),
        TcpSetting::Congestion(c) => o.congestion_control(algorithm(c)),
        TcpSetting::Timestamps(on) => o.timestamps(on),
    }
}

impl Stack for Host {
    fn name(&self) -> &'static str {
        NAME
    }

    fn receive(&mut self, frame: Vec<u8>) {
        self.device.rx.push_back(frame);
    }

    fn poll(&mut self, now_us: i64, out: &mut Vec<Vec<u8>>) {
        let now = Time::from_micros(now_us as u64);
        self.now = now;
        let _ = self.net.poll(now, &mut self.device);
        let ports = self.udp_ports();
        if self.services.poll(&mut self.net, now, &ports) {
            let _ = self.net.poll_egress(now, &mut self.device);
        }
        self.accept();
        out.append(&mut self.device.tx);
    }

    fn poll_at(&mut self, now_us: i64) -> Option<i64> {
        self.net
            .poll_at(Time::from_micros(now_us as u64))
            .map(|t| t.as_micros() as i64)
            .into_iter()
            .chain(self.services.wake())
            .min()
    }

    fn rx_pending(&self) -> Option<usize> {
        Some(self.device.rx.len())
    }

    fn device_room(&mut self, frames: usize) -> bool {
        self.device.room = frames;
        true
    }

    fn tcp_socket(&mut self, options: &TcpOptions) -> usize {
        self.add(Socket::Unopened(Opening {
            options: *options,
            settings: Vec::new(),
        }))
    }

    fn tcp_listen(&mut self, socket: usize, port: u16) -> Result<(), String> {
        let Socket::Unopened(opening) = &self.handles[socket] else {
            return Err(format!("{:?}", Error::InvalidState));
        };
        let opening = opening.clone();
        let listener = self
            .net
            .listen(port, 1, opening.buffers(), opening.value())
            .map_err(|e| format!("{e:?}"))?;
        self.handles[socket] = Socket::Listening {
            listener,
            send_bytes: opening.options.tx_bytes,
            early: Early::default(),
        };
        Ok(())
    }

    fn tcp_connect(
        &mut self,
        socket: usize,
        remote: SocketAddr,
        local_port: u16,
    ) -> Result<(), String> {
        let Socket::Unopened(opening) = &self.handles[socket] else {
            return Err(format!("{:?}", Error::InvalidState));
        };
        let remote = Endpoint::new(Address::from(remote.ip()), remote.port());
        let stream = self
            .net
            .connect(remote, local_port, opening.buffers(), opening.value())
            .map_err(|e| format!("{e:?}"))?;
        self.handles[socket] = Socket::Stream(stream);
        Ok(())
    }

    fn tcp_send(&mut self, socket: usize, data: &[u8]) -> usize {
        match &mut self.handles[socket] {
            Socket::Stream(s) => self.net.tcp_mut(s).send(data).unwrap_or(0),
            Socket::Listening {
                listener,
                send_bytes,
                early,
            } => {
                let status = self
                    .net
                    .listener(listener)
                    .status()
                    .expect("the harness's listener is live");
                match status {
                    Some(s) if s.state == tcp::State::SynReceived && !early.closed => {
                        early.remote = s.remote;
                        let room = *send_bytes - early.data.len();
                        let n = data.len().min(room);
                        early.data.extend_from_slice(&data[..n]);
                        n
                    }
                    _ => 0,
                }
            }
            Socket::Udp(_) => panic!("socket {socket} is a UDP socket"),
            Socket::Unopened(_) | Socket::Gone => 0,
        }
    }

    fn tcp_recv(&mut self, socket: usize, buffer: &mut [u8]) -> Received {
        match &self.handles[socket] {
            Socket::Stream(s) => match self.net.tcp_mut(s).recv(buffer) {
                Err(RecvError::WouldBlock) => Received::Nothing,
                Ok(n) => Received::Data(n),
                Err(RecvError::Finished) => Received::Finished,
                Err(_) => Received::Invalid,
            },
            // A listener's row reads nothing before the handshake is done,
            // and is handed over once it is.
            Socket::Udp(_) => panic!("socket {socket} is a UDP socket"),
            Socket::Listening { .. } | Socket::Unopened(_) | Socket::Gone => Received::Invalid,
        }
    }

    fn tcp_close(&mut self, socket: usize) {
        match core::mem::replace(&mut self.handles[socket], Socket::Gone) {
            Socket::Stream(s) => {
                let _ = self.net.tcp_mut(&s).shutdown();
                self.handles[socket] = Socket::Stream(s);
            }
            Socket::Listening {
                listener,
                send_bytes,
                mut early,
            } => {
                let status = self
                    .net
                    .listener(&listener)
                    .status()
                    .expect("the harness's listener is live");
                match status {
                    // The harness watches the connection to its end, so it
                    // is closed once it is handed over.
                    Some(s) if s.state == tcp::State::SynReceived => {
                        early.remote = s.remote;
                        early.closed = true;
                        self.handles[socket] = Socket::Listening {
                listener,
                send_bytes,
                early,
            };
                    }
                    _ => {
                        let _ = self.net.close(listener);
                    }
                }
            }
            other @ (Socket::Unopened(_) | Socket::Gone) => self.handles[socket] = other,
            Socket::Udp(_) => panic!("socket {socket} is a UDP socket"),
        }
    }

    fn tcp_abort(&mut self, socket: usize) {
        match core::mem::replace(&mut self.handles[socket], Socket::Gone) {
            Socket::Stream(s) => {
                let _ = self.net.abort(s);
            }
            Socket::Listening { listener, .. } => {
                // ABORT in LISTEN or SYN-RECEIVED (RFC 9293 section
                // 3.10.5): a connection under way is reset.
                let _ = self.net.abort(listener);
            }
            other @ (Socket::Unopened(_) | Socket::Gone) => self.handles[socket] = other,
            Socket::Udp(_) => panic!("socket {socket} is a UDP socket"),
        }
    }

    fn tcp_set(&mut self, socket: usize, setting: TcpSetting) -> bool {
        if setting == TcpSetting::AckDelay(AckDelay::Default) {
            return false;
        }
        match core::mem::replace(&mut self.handles[socket], Socket::Gone) {
            Socket::Unopened(mut opening) => {
                opening.settings.push(setting);
                self.handles[socket] = Socket::Unopened(opening);
            }
            Socket::Listening {
                mut listener,
                send_bytes,
                early,
            } => {
                let mut view = self.net.listener_mut(&mut listener);
                let o = view.options().expect("the harness's listener is live");
                view.set_options(set(o, setting))
                    .expect("the harness's options are valid");
                self.handles[socket] = Socket::Listening {
                listener,
                send_bytes,
                early,
            };
            }
            Socket::Stream(s) => {
                let mut view = self.net.tcp_mut(&s);
                let o = view.options().expect("the harness's socket is live");
                view.set_options(set(o, setting))
                    .expect("the harness's options are valid");
                self.handles[socket] = Socket::Stream(s);
            }
            Socket::Gone => {}
            Socket::Udp(_) => panic!("socket {socket} is a UDP socket"),
        }
        true
    }

    fn tcp_state(&self, socket: usize) -> TcpState {
        self.tcp_status(socket)
            .map_or(TcpState::Closed, |s| state(s.state))
    }

    fn tcp_send_queue(&self, socket: usize) -> usize {
        if let Socket::Listening { early, .. } = &self.handles[socket] {
            return early.data.len();
        }
        self.tcp_status(socket).map_or(0, |s| s.send_queue)
    }

    fn tcp_abandoned(&mut self, socket: usize) -> u64 {
        let held = core::mem::take(&mut self.abandoned[socket]);
        match &self.handles[socket] {
            Socket::Stream(s) => held + self.net.tcp_mut(s).take_abandoned().unwrap_or(0),
            Socket::Udp(_) => panic!("socket {socket} is a UDP socket"),
            Socket::Listening { .. } | Socket::Unopened(_) | Socket::Gone => held,
        }
    }

    fn udp_socket(&mut self, port: u16) -> usize {
        let socket = match self.net.bind_udp(port, UDP, UdpOptions::new()) {
            Ok(s) => Some(s),
            Err(BindError::Full) => panic!("the host's network has memory for a UDP socket"),
            Err(_) => None,
        };
        self.add(Socket::Udp(socket))
    }

    fn udp_send(&mut self, socket: usize, data: &[u8], to: SocketAddr) -> Result<(), String> {
        let Socket::Udp(s) = &self.handles[socket] else {
            panic!("socket {socket} is a TCP socket");
        };
        let s = s.as_ref().ok_or_else(|| format!("{:?}", Error::NotBound))?;
        self.net
            .udp_mut(s)
            .send_to(data, Endpoint::new(Address::from(to.ip()), to.port()))
            .map_err(|e| format!("{e:?}"))
    }

    fn udp_recv(&mut self, socket: usize) -> Option<(Vec<u8>, SocketAddr)> {
        let Socket::Udp(s) = &self.handles[socket] else {
            panic!("socket {socket} is a TCP socket");
        };
        let (data, from) = self
            .net
            .udp_mut(s.as_ref()?)
            .recv_from_with(|data, meta: UdpMetadata| (data.to_vec(), meta.endpoint()))
            .ok()?;
        Some((data, SocketAddr::new(from_net(from.address), from.port)))
    }

    fn udp_close(&mut self, socket: usize) {
        let Socket::Udp(s) = &mut self.handles[socket] else {
            panic!("socket {socket} is a TCP socket");
        };
        if let Some(s) = s.take() {
            self.net.close(s).expect("the harness's socket is live");
        }
    }

    fn udp_errors(&mut self, socket: usize) -> Option<u64> {
        let Socket::Udp(Some(s)) = &self.handles[socket] else {
            return None;
        };
        // It keeps the last one only.
        let error = self.net.udp_mut(s).take_error();
        Some(error.expect("the harness's socket is live").map_or(0, |_| 1))
    }

    fn set_routes(&mut self, routes: &[Way]) -> bool {
        let routes: Vec<Route> = (routes.iter())
            .map(|way| Route {
                cidr: Cidr::new(Address::from(way.to), way.prefix).expect("the prefix"),
                via_router: Address::from(way.via),
                expires_at: None,
            })
            .collect();
        self.net.set_routes(&routes).expect("room for the routes");
        true
    }

    fn dhcp_socket(&mut self) -> usize {
        self.service_dhcp_socket()
    }

    fn dhcp_lease(&mut self, socket: usize) -> Option<Lease> {
        self.service_dhcp_lease(socket)
    }

    fn dns_socket(&mut self, servers: &[IpAddr]) -> usize {
        self.service_dns_socket(servers)
    }

    fn dns_query(&mut self, socket: usize, name: &str, v6: bool) -> Result<usize, String> {
        self.service_dns_query(socket, name, v6)
    }

    fn dns_answer(&mut self, socket: usize, query: usize) -> Answer {
        self.service_dns_answer(socket, query)
    }
}
