// Fictionet's stack (`fictionet-net`) as a [`crate::stack::Stack`].
// Included in `ours`, after `host.rs`; its device is `Queue`, in
// `device_ours.rs`.
//
// The socket set is made once, on memory it owns, for limits fixed when it
// is made: as many TCP rows as the host's config names, every one with
// buffers of one size. The host makes its set for the sizes its config
// names (DST names its scenario's, which are per host) and makes it again,
// still empty, for the sizes of the first TCP socket when they differ. Every TCP socket of a host after the first
// takes the same sizes (each scenario's do).

use net::iface::{Config, AcquiringOwnedSocketSet, SocketConfig, TcpHandle, UdpHandle, UdpPortSource};
use net::socket::udp::UdpTo;

/// The UDP rows of a host's set: the scenario's sockets, the DHCP client's
/// and the resolver's, one per query and source address.
const UDP_SOCKETS: usize = 16;
/// The datagrams each UDP queue holds.
const UDP_ENTRIES: usize = 64;
/// The octets of each UDP queue.
const UDP_BYTES: usize = 262_144;

trait ServiceTiming {
    fn poll(&mut self, sockets: &mut AcquiringOwnedSocketSet, now: Instant) -> bool;
    fn wake(&mut self) -> Option<i64>;
}

/// A socket of the host, as the harness numbers them.
#[derive(Clone, Copy)]
enum Socket {
    Tcp(TcpHandle),
    Udp(UdpHandle),
}

/// A stack, its device and its sockets.
pub struct Host {
    iface: Interface,
    sockets: AcquiringOwnedSocketSet,
    /// The set's TCP rows: the most sockets the host opens (rows are never
    /// freed, as the harness never removes a socket).
    tcp_sockets: usize,
    /// The receive and send buffer sizes of the set's TCP rows.
    tcp_bytes: (usize, usize),
    /// The id of the set; a set made again takes the next.
    set_id: u32,
    seed: u64,
    /// The time of the last poll (or of the start).
    now: Instant,
    device: Queue,
    handles: Vec<Socket>,
    services: Services,
}

/// The limits of a set `id` of `rows` TCP rows with `rx` and `tx` octet
/// buffers.
const fn limits(id: u32, rows: usize, (rx, tx): (usize, usize)) -> SocketConfig {
    SocketConfig {
        id,
        tcp: fictionet_layer_tcp::Config {
            connections: rows,
            receive_bytes: rx,
            send_bytes: tx,
            runs: fictionet_layer_tcp::runs_for(tx),
            early_runs: fictionet_layer_tcp::EARLY_RUNS,
            resets: fictionet_layer_tcp::RESETS,
        },
        udp: fictionet_layer_udp::Config {
            sockets: UDP_SOCKETS,
            entries: UDP_ENTRIES,
            payload_bytes: UDP_BYTES,
        },
    }
}

/// A set `id` of `rows` TCP rows for sockets on `iface`, its UDP ports
/// drawn from `seed`.
fn socket_set(
    iface: &Interface,
    id: u32,
    seed: u64,
    rows: usize,
    tcp_bytes: (usize, usize),
) -> AcquiringOwnedSocketSet {
    let mut key = [7; 32];
    key[..8].copy_from_slice(&seed.to_le_bytes());
    net::iface::acquiring_owned_socket_set(&limits(id, rows, tcp_bytes), iface, UdpPortSource::new(key))
        .expect("the host's socket limits make a set")
}

impl Host {
    /// A host on `config`, started at `now_us`.
    ///
    /// # Panics
    ///
    /// When the interface refuses `config`'s hardware address, MTU,
    /// addresses or prefix lengths.
    #[must_use]
    pub fn new(config: &HostConfig, now_us: i64) -> Self {
        let mut device = Queue::new(config.mtu);
        let iface_config = config_of(
            HardwareAddress::Ethernet(EthernetAddress(config.mac)),
            config.seed,
        );
        let now = Instant::from_micros(now_us);
        let mut iface = Interface::new(iface_config, &mut device, now).expect("the device");
        iface.update_ip_addrs(|addrs| {
            for (ip, prefix) in &config.addresses {
                let _ = addrs.push(IpCidr::new(to_net(*ip), *prefix).expect("the prefix"));
            }
        }).expect("the addresses");
        if let Some(IpAddr::V4(router)) = config.router4 {
            iface.update_routes(|routes| {
                let _ = routes.add_default_ipv4_route(router);
            });
        }
        let (tcp_sockets, tcp_bytes) = (config.tcp_sockets, config.tcp_bytes);
        let sockets = socket_set(&iface, 1, config.seed, tcp_sockets, tcp_bytes);
        Self {
            iface,
            sockets,
            tcp_sockets,
            tcp_bytes,
            set_id: 1,
            seed: config.seed,
            now,
            device,
            handles: Vec::new(),
            services: Services::new(config),
        }
    }

    /// The handle of the harness's TCP socket `socket`.
    fn tcp_handle(&self, socket: usize) -> TcpHandle {
        match self.handles[socket] {
            Socket::Tcp(h) => h,
            Socket::Udp(_) => panic!("socket {socket} is a UDP socket"),
        }
    }

    /// The handle of the harness's UDP socket `socket`.
    fn udp_handle(&self, socket: usize) -> UdpHandle {
        match self.handles[socket] {
            Socket::Udp(h) => h,
            Socket::Tcp(_) => panic!("socket {socket} is a TCP socket"),
        }
    }

    fn tcp_status(&self, socket: usize) -> tcp::TcpStatus {
        self.sockets
            .tcp()
            .status(self.tcp_handle(socket))
            .expect("the harness's socket is live")
    }

    fn add(&mut self, socket: Socket) -> usize {
        self.handles.push(socket);
        self.handles.len() - 1
    }

    /// Whether the set holds no socket.
    fn set_is_empty(&self) -> bool {
        (0..self.tcp_sockets).all(|at| self.sockets.tcp_at(at).is_none())
            && (0..UDP_SOCKETS).all(|at| self.sockets.udp_at(at).is_none())
    }

    /// Makes the set's TCP rows `rx` and `tx` octets: makes the set again
    /// while it is empty.
    ///
    /// # Panics
    ///
    /// When the set holds a socket and its rows are another size.
    fn size_tcp(&mut self, tcp_bytes: (usize, usize)) {
        if tcp_bytes == self.tcp_bytes {
            return;
        }
        assert!(
            self.set_is_empty(),
            "a host's TCP sockets share one buffer size: the set has {:?}, a socket asks {tcp_bytes:?}",
            self.tcp_bytes
        );
        self.set_id += 1;
        self.sockets = socket_set(
            &self.iface,
            self.set_id,
            self.seed,
            self.tcp_sockets,
            tcp_bytes,
        );
        self.tcp_bytes = tcp_bytes;
    }

    /// Changes the options of TCP socket `socket` with `f`.
    fn tcp_options(&mut self, socket: usize, f: impl FnOnce(&mut tcp::TcpOptions)) {
        let h = self.tcp_handle(socket);
        let tcp = self.sockets.tcp_mut();
        let mut options = tcp.options(h).expect("the harness's socket is live");
        f(&mut options);
        tcp.set_options(h, &options)
            .expect("the harness's options are valid");
    }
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

impl Stack for Host {
    fn name(&self) -> &'static str {
        NAME
    }

    fn receive(&mut self, frame: Vec<u8>) {
        self.device.rx.push_back(frame);
    }

    fn poll(&mut self, now_us: i64, out: &mut Vec<Vec<u8>>) {
        crate::stack::set_clock(now_us);
        let now = Instant::from_micros(now_us);
        self.now = now;
        let _ = self.iface.poll(now, &mut self.device, &mut self.sockets);
        if self.services.poll(&mut self.sockets, now) {
            let _ = self
                .iface
                .poll_egress(now, &mut self.device, &mut self.sockets);
        }
        out.append(&mut self.device.tx);
    }

    fn poll_at(&mut self, now_us: i64) -> Option<i64> {
        self.iface
            .poll_at(Instant::from_micros(now_us), &self.sockets)
            .map(|t| t.total_micros())
            .into_iter()
            .chain(self.services.wake())
            .min()
    }

    fn tcp_socket(&mut self, options: &TcpOptions) -> usize {
        self.size_tcp((options.rx_bytes, options.tx_bytes));
        let h = self
            .sockets
            .add_tcp()
            .expect("the host's set has a free TCP row");
        let at = self.add(Socket::Tcp(h));
        self.tcp_options(at, |o| {
            o.timestamps = options.timestamps;
            o.nagle_enabled = options.nagle;
            o.keep_alive = duration(options.keep_alive_ms);
            o.timeout = duration(options.timeout_ms);
            o.ack_delay = ack_delay(options.ack_delay, o.ack_delay);
            o.hop_limit = options.hop_limit;
            o.congestion_control = algorithm(options.congestion);
        });
        at
    }

    fn tcp_listen(&mut self, socket: usize, port: u16) -> Result<(), String> {
        let h = self.tcp_handle(socket);
        self.sockets
            .tcp_mut()
            .listen(h, port.into())
            .map_err(|e| format!("{e:?}"))
    }

    fn tcp_connect(
        &mut self,
        socket: usize,
        remote: SocketAddr,
        local_port: u16,
    ) -> Result<(), String> {
        let h = self.tcp_handle(socket);
        let remote = IpEndpoint::new(to_net(remote.ip()), remote.port());
        self.sockets
            .tcp_mut()
            .connect(h, self.iface.context(), remote.into(), local_port.into())
            .map_err(|e| format!("{e:?}"))
    }

    fn tcp_send(&mut self, socket: usize, data: &[u8]) -> usize {
        let h = self.tcp_handle(socket);
        self.sockets.tcp_mut().send_slice(h, data).unwrap_or(0)
    }

    fn tcp_recv(&mut self, socket: usize, buffer: &mut [u8]) -> Received {
        let h = self.tcp_handle(socket);
        match self.sockets.tcp_mut().recv_slice(h, buffer) {
            Ok(0) | Err(tcp::RecvError::WouldBlock) => Received::Nothing,
            Ok(n) => Received::Data(n),
            Err(tcp::RecvError::Finished) => Received::Finished,
            Err(_) => Received::Invalid,
        }
    }

    fn tcp_close(&mut self, socket: usize) {
        let h = self.tcp_handle(socket);
        let _ = self.sockets.tcp_mut().close(h);
    }

    fn tcp_abort(&mut self, socket: usize) {
        let h = self.tcp_handle(socket);
        let _ = self.sockets.tcp_mut().abort(h);
    }

    fn tcp_set(&mut self, socket: usize, setting: TcpSetting) -> bool {
        if setting == TcpSetting::AckDelay(AckDelay::Default) {
            return false;
        }
        self.tcp_options(socket, |o| match setting {
            TcpSetting::Nagle(on) => o.nagle_enabled = on,
            TcpSetting::KeepAlive(ms) => o.keep_alive = duration(ms),
            TcpSetting::Timeout(ms) => o.timeout = duration(ms),
            TcpSetting::AckDelay(delay) => o.ack_delay = ack_delay(delay, o.ack_delay),
            TcpSetting::HopLimit(hop) => o.hop_limit = hop,
            TcpSetting::Congestion(c) => o.congestion_control = algorithm(c),
            TcpSetting::Timestamps(on) => o.timestamps = on,
        });
        true
    }

    fn tcp_state(&self, socket: usize) -> TcpState {
        state(self.tcp_status(socket).state)
    }

    fn tcp_send_queue(&self, socket: usize) -> usize {
        self.tcp_status(socket).send_queue
    }

    fn tcp_abandoned(&mut self, socket: usize) -> u64 {
        let h = self.tcp_handle(socket);
        self.sockets.tcp_mut().take_abandoned(h).unwrap_or(0)
    }

    fn udp_socket(&mut self, port: u16) -> usize {
        let h = self
            .sockets
            .add_udp()
            .expect("the host's set has a free UDP row");
        let _ = self.sockets.udp_mut().bind(h, port.into());
        self.add(Socket::Udp(h))
    }

    fn udp_send(&mut self, socket: usize, data: &[u8], to: SocketAddr) -> Result<(), String> {
        let h = self.udp_handle(socket);
        let to = UdpTo::from(IpEndpoint::new(to_net(to.ip()), to.port()));
        self.sockets
            .udp_mut()
            .send_slice(h, data, &to)
            .map_err(|e| format!("{e:?}"))
    }

    fn udp_recv(&mut self, socket: usize) -> Option<(Vec<u8>, SocketAddr)> {
        let h = self.udp_handle(socket);
        let (data, to) = self.sockets.udp_mut().recv(h).ok()?;
        let from = IpEndpoint::from(to.remote);
        Some((
            data.to_vec(),
            SocketAddr::new(from_net(from.addr), from.port),
        ))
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
