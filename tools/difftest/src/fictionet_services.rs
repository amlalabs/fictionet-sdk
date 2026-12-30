// The simulated application drives DHCP and DNS over its own UDP sockets.
use fictionet_core::Stream;
use fictionet_engine_dhcp as dhcp_engine;
use fictionet_engine_dns as dns_engine;
use fictionet_net::socket::udp::{SendRefusal, UdpError};

struct Services {
    seed: u64,
    mac: [u8; 6],
    dhcp: Vec<DhcpClient>,
    dns: Vec<Resolver>,
}

impl Services {
    const fn new(config: &HostConfig) -> Self {
        Self {
            seed: config.seed,
            mac: config.mac,
            dhcp: Vec::new(),
            dns: Vec::new(),
        }
    }
}

impl Services {
    /// Whether the services hold no socket.
    fn is_empty(&self) -> bool {
        self.dhcp.is_empty() && self.dns.iter().all(|r| r.bindings.is_empty())
    }
}

impl ServiceTiming for Services {
    fn poll(&mut self, net: &mut HostNet, now: Instant, ports: &[u16]) -> bool {
        let mut sent = false;
        for client in &mut self.dhcp {
            sent |= client.poll(net, now);
        }
        for at in 0..self.dns.len() {
            // The ports every other UDP socket of the host holds.
            let mut taken = ports.to_vec();
            for client in &self.dhcp {
                taken.extend(client.socket.as_ref().and_then(|s| s.port(net)));
            }
            for (other, resolver) in self.dns.iter().enumerate() {
                if other != at {
                    for (_, socket, _) in &resolver.bindings {
                        taken.extend(udp_port(net, socket));
                    }
                }
            }
            sent |= self.dns[at].poll(net, service_ms(now), &taken);
        }
        sent
    }

    fn wake(&mut self) -> Option<i64> {
        self.dhcp
            .iter()
            .filter_map(DhcpClient::wake)
            .chain(
                self.dns
                    .iter()
                    .filter_map(|client| client.engine.wake().map(|at| at.0)),
            )
            .min()
            .map(|ms| ms.saturating_mul(1000).try_into().unwrap_or(i64::MAX))
    }
}

impl Host {
    /// The path MTU a Fragmentation Needed or Packet Too Big about a
    /// datagram of UDP socket `socket` gave since this was last asked, or
    /// IP's refusal of one it queued (RFC 1122 4.1.3.3: the program is
    /// told). `ip_header` is what a refusal's length does not count.
    pub fn udp_path_mtu(&mut self, socket: usize, ip_header: usize) -> Option<usize> {
        let Socket::Udp(Some(s)) = &self.handles[socket] else {
            return None;
        };
        let message = match self.net.udp_mut(s).take_error().ok()?? {
            UdpError::Icmp(message) => message,
            UdpError::Refused(SendRefusal::TooLarge(most)) => {
                return Some(usize::try_from(most).ok()? + ip_header);
            }
            UdpError::Refused(_) => return None,
        };
        match (message.kind, message.code) {
            (3, 4) => {
                let [_, _, mtu @ ..] = message.rest;
                Some(usize::from(u16::from_be_bytes(mtu)))
            },
            (2, 0) => usize::try_from(u32::from_be_bytes(message.rest)).ok(),
            _ => None,
        }
    }

    fn service_dhcp_socket(&mut self) -> usize {
        let net = &mut self.net;
        let socket = net.bind_udp(68).expect("the host's network binds port 68");
        let socket = match net.start_bootstrap(socket) {
            Ok(boot) => DhcpSocket::Acquiring(boot),
            Err(refused) => DhcpSocket::Plain(refused.into_socket()),
        };
        let at = self.services.dhcp.len();
        self.services.dhcp.push(DhcpClient::new(
            socket,
            self.services.mac,
            self.services.seed,
            service_ms(self.now),
        ));
        at
    }

    fn service_dhcp_lease(&mut self, socket: usize) -> Option<Lease> {
        let lease = self.services.dhcp.get_mut(socket)?.lease.take()?;
        let address = Cidr::new(Address::from(lease.address.0), lease.address.1).expect("the prefix");
        self.net
            .set_ip_addrs(&[address])
            .expect("the leased address");
        if let Some(IpAddr::V4(router)) = lease.router {
            self.net
                .set_routes(&[Route::new_ipv4_gateway(router)])
                .expect("room for a route");
        }
        Some(lease)
    }

    fn service_dns_socket(&mut self, servers: &[IpAddr]) -> usize {
        let at = self.services.dns.len();
        let seed = service_seed(self.services.seed, at as u64, 5);
        self.services
            .dns
            .push(Resolver::new(&self.net, servers, seed, service_ms(self.now)));
        at
    }

    fn service_dns_query(&mut self, socket: usize, name: &str, v6: bool) -> Result<usize, String> {
        let now = service_ms(self.now);
        self.services.dns[socket].start(name, v6, now)
    }

    fn service_dns_answer(&mut self, socket: usize, query: usize) -> Answer {
        let current = &mut self.services.dns[socket].answers[query];
        if *current == Answer::Pending {
            Answer::Pending
        } else {
            core::mem::replace(current, Answer::Failed)
        }
    }
}

fn service_ms(now: Instant) -> u64 {
    now.total_millis().try_into().unwrap_or(0)
}

fn service_seed(seed: u64, at: u64, tag: u8) -> [u8; 32] {
    let mut bytes = [tag; 32];
    bytes[..8].copy_from_slice(&seed.to_le_bytes());
    bytes[8..16].copy_from_slice(&at.to_le_bytes());
    bytes
}

struct DhcpDraw(u64);

impl dhcp_engine::Entropy for DhcpDraw {
    fn word(&self, index: u64) -> u32 {
        Stream::new(service_seed(self.0, index, 4)).random_u32()
    }

    fn bounded(&self, index: u64, upper: u64) -> u64 {
        let mut source = Stream::new(service_seed(self.0, index, 4));
        if upper == u64::MAX {
            source.random_u64()
        } else {
            source.random_below(upper + 1)
        }
    }
}

/// The DHCP client's socket: acquiring an IPv4 address (sending from
/// 0.0.0.0) or not.
enum DhcpSocket {
    Plain(UdpSocket),
    Acquiring(net::BootstrapSocket),
}

impl DhcpSocket {
    /// Its local port.
    fn port(&self, net: &HostNet) -> Option<u16> {
        match self {
            Self::Plain(s) => udp_port(net, s),
            Self::Acquiring(s) => udp_port(net, s),
        }
    }

    /// The socket, acquiring when `acquiring` and the network lets it.
    fn acquiring(self, net: &mut HostNet, acquiring: bool) -> Self {
        match (self, acquiring) {
            (Self::Plain(s), true) => match net.start_bootstrap(s) {
                Ok(boot) => Self::Acquiring(boot),
                Err(refused) => Self::Plain(refused.into_socket()),
            },
            (Self::Acquiring(s), false) => match net.end_bootstrap(s) {
                Ok(plain) => Self::Plain(plain),
                Err(refused) => Self::Acquiring(refused.into_socket()),
            },
            (same, _) => same,
        }
    }

    const fn is_acquiring(&self) -> bool {
        matches!(self, Self::Acquiring(_))
    }
}

struct DhcpClient {
    /// Always `Some` between calls.
    socket: Option<DhcpSocket>,
    draws: DhcpDraw,
    engine: dhcp_engine::Client<Vec<u8>, dhcp_engine::Owned>,
    lease: Option<Lease>,
}

impl DhcpClient {
    fn new(socket: DhcpSocket, mac: [u8; 6], seed: u64, start: u64) -> Self {
        use dhcp_engine::{Client, ClientId, Command, Duration, Hardware, Limits};
        let limits = Limits {
            offers: 4,
            outputs: 8,
        };
        let mut engine = Client::builder(Hardware::Ethernet(mac), limits)
            .client_id(ClientId::Hardware)
            .request_list(&[1, 3, 6])
            .hears_unicast_unconfigured(true)
            .lease_least(Duration::Seconds(1))
            .build(fictionet_core::Time(start))
            .expect("the DHCP client's settings are good");
        let draws = DhcpDraw(seed);
        let _ = engine.take_above(
            &draws,
            dhcp_engine::Application::Command(Command::Boot(None)),
        );
        Self {
            socket: Some(socket),
            draws,
            engine,
            lease: None,
        }
    }

    fn wake(&self) -> Option<u64> {
        self.engine.wake().map(|wake| wake.0)
    }

    /// Makes the socket acquiring or not; whether it is now as asked.
    fn set_acquiring(&mut self, net: &mut HostNet, acquiring: bool) -> bool {
        let socket = self.socket.take().expect("the DHCP client's socket");
        let socket = socket.acquiring(net, acquiring);
        let done = socket.is_acquiring() == acquiring;
        self.socket = Some(socket);
        done
    }

    fn poll(&mut self, net: &mut HostNet, now: Instant) -> bool {
        use dhcp_engine::{Notice, Output, ProbeResult};
        let _ = self
            .engine
            .step(fictionet_core::Time(service_ms(now)), &self.draws);
        loop {
            let read = |payload: &[u8], from: UdpMetadata| {
                (from.endpoint().port == 67).then(|| payload.to_vec())
            };
            let taken = match self.socket.as_ref().expect("the DHCP client's socket") {
                DhcpSocket::Plain(s) => net.udp_mut(s).recv_from_with(read),
                DhcpSocket::Acquiring(s) => net.udp_mut(s).recv_from_with(read),
            };
            let Ok(payload) = taken else { break };
            if let Some(received) = payload.and_then(dhcp_engine::Received::new) {
                let _ = self
                    .engine
                    .take_below(self.engine.now(), &self.draws, received);
            }
        }

        let mut sent = false;
        while let Some(output) = self.engine.give(&self.draws) {
            match output {
                Output::Send(packet) => {
                    let acquiring = packet.source == 0;
                    if !self.set_acquiring(net, acquiring) && acquiring {
                        continue;
                    }
                    let mut wire = [0; 576];
                    let Some(count) = self.engine.encode(&packet, &mut wire) else {
                        continue;
                    };
                    let to = Endpoint::new(
                        Address::from(std::net::Ipv4Addr::from_bits(packet.destination)),
                        67,
                    );
                    let source = Address::from(std::net::Ipv4Addr::from_bits(packet.source));
                    let to = UdpMetadata::new(to, Some(source));
                    let data = &wire[..count];
                    sent |= match self.socket.as_ref().expect("the DHCP client's socket") {
                        DhcpSocket::Plain(s) => net.udp_mut(s).send_to(data, to),
                        DhcpSocket::Acquiring(s) => net.udp_mut(s).send_to(data, to),
                    }
                    .is_ok();
                }
                Output::CheckAddress(address) => {
                    let _ = self.engine.take_above(
                        &self.draws,
                        dhcp_engine::Application::Probe(address, ProbeResult::Clear),
                    );
                }
                Output::Notice(Notice::Initialized(config)) => {
                    self.lease = Some(lease_of(&config));
                    let _ = self.set_acquiring(net, false);
                }
                Output::Notice(_) | Output::AnnounceAddress(_) => {}
            }
        }
        sent
    }
}

fn lease_of(config: &dhcp_engine::Configuration<Vec<u8>>) -> Lease {
    use fictionet_proto_dhcp::dhcp::{Value, option};

    let read = |code| {
        let mut bytes = [0; 255];
        let Some(message) = &config.source else {
            return Vec::new();
        };
        let Value::Held(count) = option(
            message.payload(),
            message.reading().overload,
            code,
            &mut bytes,
        ) else {
            return Vec::new();
        };
        bytes[..count]
            .as_chunks::<4>()
            .0
            .iter()
            .copied()
            .map(std::net::Ipv4Addr::from)
            .collect::<Vec<_>>()
    };
    let address = std::net::Ipv4Addr::from_bits(config.address);
    let mask = read(1).first().map_or_else(
        || dhcp_engine::unsubnetted_mask(config.address),
        |ip| ip.to_bits(),
    );
    Lease {
        address: (IpAddr::V4(address), mask.leading_ones() as u8),
        router: read(3).first().copied().map(IpAddr::V4),
        dns: read(6).into_iter().map(IpAddr::V4).collect(),
    }
}

use fictionet_core::Time as EngineTime;
use fictionet_proto_dns::dns_message::Scratch;

const MAX_RECORDS: usize = 128;

struct Resolver {
    engine: dns_engine::Resolver<dns_engine::Owned>,
    servers: Vec<dns_engine::Server>,
    entropy: Stream,
    answers: Vec<Answer>,
    bindings: Vec<(usize, UdpSocket, Endpoint)>,
    scratch: Scratch,
}

impl Resolver {
    fn new(net: &HostNet, servers: &[IpAddr], seed: [u8; 32], now: u64) -> Self {
        let addresses: Vec<Address> = net
            .ip_addrs()
            .iter()
            .map(|cidr| cidr.address())
            .filter(|address| {
                let ip = from_net(*address);
                !ip.is_unspecified() && !ip.is_multicast()
            })
            .collect();
        let limits = dns_engine::Limits {
            lookups: 4,
            servers: servers.len().max(1),
            work: 4,
            connections: 1,
        };
        let engine = dns_engine::Resolver::builder(limits, &addresses)
            .sends_per_server(2)
            .tcp_wait(core::time::Duration::from_secs(5))
            .build(EngineTime(now))
            .expect("a resolver of these limits");
        let servers = servers
            .iter()
            .map(|address| {
                let remote = Endpoint::from((*address, 53));
                dns_engine::Server {
                    remote,
                    local: net.source_address(remote.address),
                }
            })
            .collect();
        Self {
            engine,
            servers,
            entropy: Stream::new(seed),
            answers: Vec::new(),
            bindings: Vec::new(),
            scratch: Scratch::new(),
        }
    }

    fn start(&mut self, name: &str, v6: bool, now: u64) -> Result<usize, String> {
        use dns_engine::{Application, EdnsMode, Lookup, Name, Question};
        self.engine.step(EngineTime(now));
        let handle = self.answers.len();
        let lookup = Lookup {
            handle: handle as u64,
            question: Question {
                name: Name::from_text(name).map_err(|error| error.to_string())?,
                qtype: if v6 { 28 } else { 1 },
                qclass: 1,
            },
            servers: &self.servers,
            deadline: EngineTime(now.saturating_add(30_000)),
            tcp_first: false,
            edns: EdnsMode::Optional,
        };
        match self.engine.take_above(Application::Lookup(lookup)) {
            dns_engine::Answer::Consumed => self.answers.push(Answer::Pending),
            dns_engine::Answer::Busy => return Err("DNS query table is full".into()),
            dns_engine::Answer::Refused => self.answers.push(Answer::Failed),
        }
        Ok(handle)
    }

    fn poll(&mut self, net: &mut HostNet, now: u64, taken: &[u16]) -> bool {
        use dns_engine::{Application, Draw, Output, Route};

        self.take_replies(net, now);
        self.engine.step(EngineTime(now));
        let mut sent = false;
        for _ in 0..64 {
            let mut case = [0; 32];
            self.entropy.fill(&mut case);
            let id = self.entropy.random_u32() as u16;
            let port = 1024 + self.entropy.random_below(64512) as u16;
            if taken.contains(&port)
                || self
                    .bindings
                    .iter()
                    .any(|(_, socket, _)| udp_port(net, socket) == Some(port))
            {
                continue;
            }
            let draw = Draw { id, port, case };
            let _ = self.engine.take_above(Application::Entropy(draw));
            let Some(output) = self.engine.give() else {
                break;
            };
            match output {
                Output::Query {
                    handle,
                    route: Route::Udp { local, remote },
                    id,
                    question,
                    opt,
                } => {
                    let handle = handle as usize;
                    let socket = self.query_binding(net, handle, local);
                    let mut wire = [0; 512];
                    let Some(n) = dns_engine::query::query_wire(
                        id,
                        &question,
                        opt,
                        &mut self.scratch,
                        &mut wire,
                    ) else {
                        continue;
                    };
                    sent |= net
                        .udp_mut(&self.bindings[socket].1)
                        .send_to(&wire[..n], remote)
                        .is_ok();
                }
                Output::Connect { local, remote, .. } => {
                    // This simulation supplies DNS over UDP. It never supplies a TCP DNS connection.
                    let failed = Application::ConnectFailed { local, remote };
                    let _ = self.engine.take_above(failed);
                }
                Output::Failed { handle, .. } => self.answers[handle as usize] = Answer::Failed,
                Output::Query { .. } | Output::Close { .. } => {}
            }
        }
        let (kept, done): (Vec<_>, Vec<_>) = core::mem::take(&mut self.bindings)
            .into_iter()
            .partition(|(handle, _, _)| self.answers[*handle] == Answer::Pending);
        for (_, socket, _) in done {
            let _ = net.close(socket);
        }
        self.bindings = kept;
        sent
    }

    /// The place in `bindings` of the socket of query `handle` from
    /// `local`, bound now when it has none.
    fn query_binding(
        &mut self,
        net: &mut HostNet,
        handle: usize,
        local: Endpoint,
    ) -> usize {
        if let Some(at) = self
            .bindings
            .iter()
            .position(|(owner, _, endpoint)| *owner == handle && *endpoint == local)
        {
            return at;
        }
        let socket = net
            .bind_udp(local)
            .expect("the resolver chose a bound source port");
        self.bindings.push((handle, socket, local));
        self.bindings.len() - 1
    }

    fn take_replies(&mut self, net: &mut HostNet, now: u64) {
        use dns_engine::{
            Route, Taken,
            message::{Message, RecordAt},
        };
        for (_, socket, local) in &self.bindings {
            while let Ok((payload, from)) = net
                .udp_mut(socket)
                .recv_from_with(|payload, from| (payload.to_vec(), from.endpoint()))
            {
                let mut records = [RecordAt::EMPTY; MAX_RECORDS];
                let Ok(reply) = Message::read(&payload, &mut records) else {
                    continue;
                };
                let route = Route::Udp {
                    local: *local,
                    remote: from,
                };
                let taken = self.engine.take_below(EngineTime(now), route, reply);
                if let Ok(Taken::Answer { handle, name }) = taken {
                    let addresses = reply
                        .answers()
                        .iter()
                        .filter(|record| reply.is_at(record, &name))
                        .filter_map(|record| address_of(record.kind.0, reply.data(record)))
                        .collect();
                    self.answers[handle as usize] = Answer::Addresses(addresses);
                }
            }
        }
    }
}

/// The address in the data of an A (1) or AAAA (28) record.
fn address_of(kind: u16, data: &[u8]) -> Option<IpAddr> {
    match kind {
        1 => Some(IpAddr::from(<[u8; 4]>::try_from(data).ok()?)),
        28 => Some(IpAddr::from(<[u8; 16]>::try_from(data).ok()?)),
        _ => None,
    }
}

#[cfg(test)]
mod service_tests {
    use super::*;

    fn host(mac_end: u8, address: Option<IpAddr>) -> Host {
        Host::new(
            &HostConfig {
                mac: [2, 0, 0, 0, 0, mac_end],
                addresses: address.into_iter().map(|address| (address, 24)).collect(),
                router4: None,
                seed: u64::from(mac_end),
                mtu: 1500,
                tcp_sockets: crate::stack::DEFAULT_TCP_SOCKETS,
                tcp: TcpOptions::default(),
            },
            0,
        )
    }

    fn poll_link(from: &mut Host, to: &mut Host, time: i64) {
        let mut frames = Vec::new();
        from.poll(time, &mut frames);
        for frame in frames {
            to.receive(frame);
        }
    }

    #[test]
    fn host_sends_dhcp_discover_with_no_ipv4_address() {
        let mut client = host(1, None);
        let mut server = host(2, Some(IpAddr::from([192, 0, 2, 1])));
        let server_udp = server.udp_socket(67);
        let _ = client.dhcp_socket();
        for time in (0..12_000_000).step_by(100_000) {
            poll_link(&mut client, &mut server, time);
            poll_link(&mut server, &mut client, time);
            if let Some((payload, from)) = server.udp_recv(server_udp) {
                let message = fictionet_proto_dhcp::dhcp::decode(&payload).unwrap();
                assert_eq!(
                    message.kind,
                    fictionet_proto_dhcp::dhcp::MessageType::Discover
                );
                assert_eq!(from, SocketAddr::from(([0, 0, 0, 0], 68)));
                return;
            }
        }
        panic!("the server did not receive the DHCP Discover");
    }

    #[test]
    fn host_dispatches_a_dns_query_and_takes_its_udp_reply() {
        let mut client = host(1, Some(IpAddr::from([192, 0, 2, 2])));
        let server_ip = IpAddr::from([192, 0, 2, 1]);
        let mut server = host(2, Some(server_ip));
        let server_udp = server.udp_socket(53);
        let application = client.dns_socket(&[server_ip]);
        let query = client.dns_query(application, "example.com", false).unwrap();
        let expected = IpAddr::from([192, 0, 2, 30]);
        for time in (0..3_000_000).step_by(100_000) {
            poll_link(&mut client, &mut server, time);
            poll_link(&mut server, &mut client, time);
            if let Some((wire, from)) = server.udp_recv(server_udp) {
                // The header and the question, `example.com.` with its type and class.
                let mut reply = wire[..12 + 13 + 4].to_vec();
                reply[2..4].copy_from_slice(&0x8180_u16.to_be_bytes());
                reply[6..8].copy_from_slice(&1_u16.to_be_bytes());
                reply[10..12].copy_from_slice(&0_u16.to_be_bytes());
                reply.extend_from_slice(&[0xc0, 12, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 192, 0, 2, 30]);
                server.udp_send(server_udp, &reply, from).unwrap();
            }
            match client.dns_answer(application, query) {
                Answer::Pending => {}
                answer => {
                    assert_eq!(answer, Answer::Addresses(vec![expected]));
                    return;
                }
            }
        }
        panic!("the DNS client did not receive an answer");
    }
}
