// A stack behind smoltcp 0.14's interface, driven as a [`crate::stack::Stack`].
// Included twice: in `ours` with `net` = `fictionet_net`, in `smol` with
// `net` = `smoltcp`. Whatever compiles here runs the same calls on both.

use std::collections::VecDeque;
use std::net::{IpAddr, SocketAddr};

use net::iface::{Config, Interface, SocketHandle, SocketSet};
use net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use net::socket::{dhcpv4, dns, tcp, udp};
use net::time::{Duration, Instant};
use net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};

use crate::stack::{
    AckDelay, Answer, HostConfig, Lease, Received, Stack, TcpOptions, TcpSetting, TcpState,
};

/// The device: frames in from the link, frames out to it.
struct Queue {
    rx: VecDeque<Vec<u8>>,
    tx: Vec<Vec<u8>>,
    mtu: usize,
}

struct Rx(Vec<u8>);
struct Tx<'a>(&'a mut Vec<Vec<u8>>);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

impl TxToken for Tx<'_> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut frame = vec![0; len];
        let r = f(&mut frame);
        self.0.push(frame);
        r
    }
}

impl Device for Queue {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx<'a>;

    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx<'_>)> {
        let frame = self.rx.pop_front()?;
        Some((Rx(frame), Tx(&mut self.tx)))
    }

    fn transmit(&mut self, _: Instant) -> Option<Tx<'_>> {
        Some(Tx(&mut self.tx))
    }

    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ethernet;
        caps.max_transmission_unit = self.mtu + 14;
        caps
    }
}

const fn to_net(ip: IpAddr) -> IpAddress {
    match ip {
        IpAddr::V4(a) => IpAddress::Ipv4(a),
        IpAddr::V6(a) => IpAddress::Ipv6(a),
    }
}

const fn from_net(ip: IpAddress) -> IpAddr {
    match ip {
        IpAddress::Ipv4(a) => IpAddr::V4(a),
        IpAddress::Ipv6(a) => IpAddr::V6(a),
    }
}

/// A stack, its device and its sockets.
pub struct Host {
    iface: Interface,
    sockets: SocketSet<'static>,
    device: Queue,
    handles: Vec<SocketHandle>,
    dns_queries: Vec<dns::QueryHandle>,
}

impl Host {
    /// A host on `config`, started at `now_us`.
    #[must_use]
    pub fn new(config: &HostConfig, now_us: i64) -> Self {
        let mut device = Queue {
            rx: VecDeque::new(),
            tx: Vec::new(),
            mtu: config.mtu,
        };
        let mut iface_config = Config::new(HardwareAddress::Ethernet(EthernetAddress(config.mac)));
        seed_sources(&mut iface_config, config.seed);
        let mut iface = Interface::new(iface_config, &mut device, Instant::from_micros(now_us));
        iface.update_ip_addrs(|addrs| {
            for (ip, prefix) in &config.addresses {
                let _ = addrs.push(IpCidr::new(to_net(*ip), *prefix));
            }
        });
        if let Some(IpAddr::V4(router)) = config.router4 {
            let _ = iface.routes_mut().add_default_ipv4_route(router);
        }
        let sockets = new_sockets();
        Self {
            iface,
            sockets,
            device,
            handles: Vec::new(),
            dns_queries: Vec::new(),
        }
    }

    fn tcp(&self, socket: usize) -> &tcp::Socket<'static> {
        self.sockets.get::<tcp::Socket<'static>>(self.handles[socket])
    }

    fn tcp_mut(&mut self, socket: usize) -> &mut tcp::Socket<'static> {
        self.sockets.get_mut::<tcp::Socket<'static>>(self.handles[socket])
    }

    fn add(&mut self, handle: SocketHandle) -> usize {
        self.handles.push(handle);
        self.handles.len() - 1
    }
}

fn duration(ms: Option<u64>) -> Option<Duration> {
    ms.map(Duration::from_millis)
}

const fn state(state: tcp::State) -> TcpState {
    match state {
        tcp::State::Closed => TcpState::Closed,
        tcp::State::Listen => TcpState::Listen,
        tcp::State::SynSent => TcpState::SynSent,
        tcp::State::SynReceived => TcpState::SynReceived,
        tcp::State::Established => TcpState::Established,
        tcp::State::FinWait1 => TcpState::FinWait1,
        tcp::State::FinWait2 => TcpState::FinWait2,
        tcp::State::CloseWait => TcpState::CloseWait,
        tcp::State::Closing => TcpState::Closing,
        tcp::State::LastAck => TcpState::LastAck,
        tcp::State::TimeWait => TcpState::TimeWait,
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
        let _ = self.iface.poll(now, &mut self.device, &mut self.sockets);
        out.append(&mut self.device.tx);
    }

    fn poll_at(&mut self, now_us: i64) -> Option<i64> {
        self.iface
            .poll_at(Instant::from_micros(now_us), &self.sockets)
            .map(|t| t.total_micros())
    }

    fn tcp_socket(&mut self, options: &TcpOptions) -> usize {
        let mut socket = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; options.rx_bytes]),
            tcp::SocketBuffer::new(vec![0; options.tx_bytes]),
        );
        if options.timestamps {
            socket.set_tsval_generator(Some(crate::stack::tsval));
        }
        socket.set_nagle_enabled(options.nagle);
        socket.set_keep_alive(duration(options.keep_alive_ms));
        socket.set_timeout(duration(options.timeout_ms));
        match options.ack_delay {
            AckDelay::Default => {}
            AckDelay::Off => socket.set_ack_delay(None),
            AckDelay::Ms(ms) => socket.set_ack_delay(Some(Duration::from_millis(ms))),
        }
        socket.set_hop_limit(options.hop_limit);
        set_congestion(&mut socket, options.congestion);
        let handle = self.sockets.add(socket);
        self.add(handle)
    }

    fn tcp_listen(&mut self, socket: usize, port: u16) -> Result<(), String> {
        self.tcp_mut(socket)
            .listen(port)
            .map_err(|e| format!("{e:?}"))
    }

    fn tcp_connect(
        &mut self,
        socket: usize,
        remote: SocketAddr,
        local_port: u16,
    ) -> Result<(), String> {
        let handle = self.handles[socket];
        let cx = self.iface.context();
        let remote = IpEndpoint::new(to_net(remote.ip()), remote.port());
        self.sockets
            .get_mut::<tcp::Socket<'static>>(handle)
            .connect(cx, remote, local_port)
            .map_err(|e| format!("{e:?}"))
    }

    fn tcp_send(&mut self, socket: usize, data: &[u8]) -> usize {
        self.tcp_mut(socket).send_slice(data).unwrap_or(0)
    }

    fn tcp_recv(&mut self, socket: usize, buffer: &mut [u8]) -> Received {
        match self.tcp_mut(socket).recv_slice(buffer) {
            Ok(0) => Received::Nothing,
            Ok(n) => Received::Data(n),
            Err(tcp::RecvError::Finished) => Received::Finished,
            Err(_) => Received::Invalid,
        }
    }

    fn tcp_close(&mut self, socket: usize) {
        self.tcp_mut(socket).close();
    }

    fn tcp_abort(&mut self, socket: usize) {
        self.tcp_mut(socket).abort();
    }

    fn tcp_set(&mut self, socket: usize, setting: TcpSetting) -> bool {
        let socket = self.tcp_mut(socket);
        match setting {
            TcpSetting::Nagle(on) => socket.set_nagle_enabled(on),
            TcpSetting::KeepAlive(ms) => socket.set_keep_alive(duration(ms)),
            TcpSetting::Timeout(ms) => socket.set_timeout(duration(ms)),
            TcpSetting::AckDelay(AckDelay::Default) => return false,
            TcpSetting::AckDelay(AckDelay::Off) => socket.set_ack_delay(None),
            TcpSetting::AckDelay(AckDelay::Ms(ms)) => {
                socket.set_ack_delay(Some(Duration::from_millis(ms)));
            }
            TcpSetting::HopLimit(hop) => socket.set_hop_limit(hop),
            TcpSetting::Congestion(c) => set_congestion(socket, c),
            TcpSetting::Timestamps(on) => {
                socket.set_tsval_generator(on.then_some(crate::stack::tsval as fn() -> u32));
            }
        }
        true
    }

    fn tcp_state(&self, socket: usize) -> TcpState {
        state(self.tcp(socket).state())
    }

    fn tcp_send_queue(&self, socket: usize) -> usize {
        self.tcp(socket).send_queue()
    }

    fn tcp_abandoned(&mut self, socket: usize) -> u64 {
        abandoned(self.tcp_mut(socket))
    }

    fn udp_socket(&mut self, port: u16) -> usize {
        let mut socket = udp::Socket::new(
            udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 64], vec![0; 262_144]),
            udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 64], vec![0; 262_144]),
        );
        let _ = socket.bind(port);
        let handle = self.sockets.add(socket);
        self.add(handle)
    }

    fn udp_send(&mut self, socket: usize, data: &[u8], to: SocketAddr) -> Result<(), String> {
        let handle = self.handles[socket];
        let to = IpEndpoint::new(to_net(to.ip()), to.port());
        self.sockets
            .get_mut::<udp::Socket<'static>>(handle)
            .send_slice(data, to)
            .map_err(|e| format!("{e:?}"))
    }

    fn udp_recv(&mut self, socket: usize) -> Option<(Vec<u8>, SocketAddr)> {
        let handle = self.handles[socket];
        let (data, meta) = self
            .sockets
            .get_mut::<udp::Socket<'static>>(handle)
            .recv()
            .ok()?;
        let from = SocketAddr::new(from_net(meta.endpoint.addr), meta.endpoint.port);
        Some((data.to_vec(), from))
    }

    fn dhcp_socket(&mut self) -> usize {
        let handle = self.sockets.add(dhcpv4::Socket::new());
        self.add(handle)
    }

    fn dhcp_lease(&mut self, socket: usize) -> Option<Lease> {
        let handle = self.handles[socket];
        let event = self.sockets.get_mut::<dhcpv4::Socket<'static>>(handle).poll()?;
        let dhcpv4::Event::Configured(config) = event else {
            return None;
        };
        let address = config.address;
        let router = config.router;
        let dns_servers: Vec<IpAddr> = config.dns_servers.iter().map(|a| IpAddr::V4(*a)).collect();
        self.iface.update_ip_addrs(|addrs| {
            addrs.clear();
            let _ = addrs.push(IpCidr::new(IpAddress::Ipv4(address.address()), address.prefix_len()));
        });
        if let Some(router) = router {
            let _ = self.iface.routes_mut().add_default_ipv4_route(router);
        }
        Some(Lease {
            address: (IpAddr::V4(address.address()), address.prefix_len()),
            router: router.map(IpAddr::V4),
            dns: dns_servers,
        })
    }

    fn dns_socket(&mut self, servers: &[IpAddr]) -> usize {
        let servers: Vec<IpAddress> = servers.iter().map(|s| to_net(*s)).collect();
        let slots: Vec<Option<dns::DnsQuery>> = (0..4).map(|_| None).collect();
        let socket = dns::Socket::new(&servers, slots);
        let handle = self.sockets.add(socket);
        self.add(handle)
    }

    fn dns_query(&mut self, socket: usize, name: &str, v6: bool) -> Result<usize, String> {
        let handle = self.handles[socket];
        let kind = if v6 {
            net::wire::DnsQueryType::Aaaa
        } else {
            net::wire::DnsQueryType::A
        };
        let cx = self.iface.context();
        let query = self
            .sockets
            .get_mut::<dns::Socket<'static>>(handle)
            .start_query(cx, name, kind)
            .map_err(|e| format!("{e:?}"))?;
        self.dns_queries.push(query);
        Ok(self.dns_queries.len() - 1)
    }

    fn dns_answer(&mut self, socket: usize, query: usize) -> Answer {
        let handle = self.handles[socket];
        let query = self.dns_queries[query];
        match self
            .sockets
            .get_mut::<dns::Socket<'static>>(handle)
            .get_query_result(query)
        {
            Ok(addresses) => Answer::Addresses(addresses.into_iter().map(from_net).collect()),
            Err(dns::GetQueryResultError::Pending) => Answer::Pending,
            Err(_) => Answer::Failed,
        }
    }
}
