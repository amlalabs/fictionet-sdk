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
                    .iter_mut()
                    .filter_map(|client| client.engine.wake()),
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
        let address = IpCidr::new(to_net(lease.address.0), lease.address.1).expect("the prefix");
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
            .push(Resolver::new(&self.net, servers, seed));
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

struct DhcpMemory;

impl dhcp_engine::Memory for DhcpMemory {
    type Values = [u8; 3];
    type Defaults = [dhcp_engine::Parameter; 0];
    type Vendors = [dhcp_engine::server::Span; 0];
    type Scratch = Vec<u8>;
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
    start: u64,
    draws: DhcpDraw,
    engine: dhcp_engine::Client<Vec<u8>, DhcpMemory, 4, 8>,
    lease: Option<Lease>,
}

impl DhcpClient {
    fn new(socket: DhcpSocket, mac: [u8; 6], seed: u64, start: u64) -> Self {
        use dhcp_engine::{
            Arenas, Client, ClientConfig, ClientId, Command, HostContext, XidPolicy, server::Span,
        };
        let mut chaddr = [0; 16];
        chaddr[..6].copy_from_slice(&mac);
        let config = ClientConfig {
            htype: 1,
            hlen: 6,
            chaddr,
            client_id: ClientId::Hardware,
            prl: Some(Span {
                start: 0,
                length: 3,
            }),
            vendor_class: None,
            requested_ip: None,
            requested_lease: None,
            known_server: None,
            maximum_size: 576,
            can_receive_unconfigured_unicast: true,
            host: HostContext::STANDARD,
            acceptable_servers: None,
            required_offer_parameters: Span {
                start: 0,
                length: 0,
            },
            minimum_offer_lease: dhcp_engine::Duration::Seconds(1),
            collect_milliseconds: 0,
            request_attempts: 4,
            reboot_fallback: true,
            transaction_identifiers: XidPolicy::Random,
            retransmission_identifiers: XidPolicy::Reuse,
            lease_seconds_min: dhcp_engine::LEASE_SECONDS_MIN,
            nak_backoff_milliseconds_max: dhcp_engine::NAK_BACKOFF_MILLISECONDS_MAX,
        };
        let scratch = vec![0; dhcp_engine::layout(&config).scratch_bytes];
        let mut engine = Client::new(
            config,
            Arenas {
                values: [1, 3, 6],
                defaults: [],
                vendors: [],
                scratch,
            },
        )
        .expect("DHCP configuration fits the application buffers");
        let draws = DhcpDraw(seed);
        let _ = engine.command(&draws, Command::Boot(None));
        Self {
            socket: Some(socket),
            start,
            draws,
            engine,
            lease: None,
        }
    }

    fn wake(&self) -> Option<u64> {
        self.engine
            .wake()
            .map(|wake| self.start.saturating_add(wake))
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
        let elapsed = service_ms(now)
            .saturating_sub(self.start)
            .saturating_sub(self.engine.now());
        let _ = self.engine.tick(&self.draws, elapsed);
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
                let _ = self.engine.receive(&self.draws, received);
            }
        }

        let mut sent = false;
        while let Some(output) = self.engine.drain(&self.draws) {
            match output {
                Output::Send(packet) => {
                    let acquiring = packet.source == 0;
                    if !self.set_acquiring(net, acquiring) && acquiring {
                        continue;
                    }
                    let mut wire = [0; 576];
                    let Some(count) =
                        packet.encode(self.engine.config(), self.engine.values(), &mut wire)
                    else {
                        continue;
                    };
                    let to = IpEndpoint::new(
                        IpAddress::Ipv4(std::net::Ipv4Addr::from_bits(packet.destination)),
                        67,
                    );
                    let source = IpAddress::Ipv4(std::net::Ipv4Addr::from_bits(packet.source));
                    let to = UdpMetadata::new(to, Some(source));
                    let data = &wire[..count];
                    sent |= match self.socket.as_ref().expect("the DHCP client's socket") {
                        DhcpSocket::Plain(s) => net.udp_mut(s).send_to(data, to),
                        DhcpSocket::Acquiring(s) => net.udp_mut(s).send_to(data, to),
                    }
                    .is_ok();
                }
                Output::CheckAddress(address) => {
                    let _ = self.engine.probe(&self.draws, address, ProbeResult::Clear);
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

use fictionet_codec::parse::Span as DnsSpan;
use fictionet_codec::parse::{Feed, Parse};
use fictionet_core::Piece;
use fictionet_engine_dns::message::Record as EngineRecord;
use fictionet_engine_dns::{Name as EngineName, message::Message as EngineMessage};
use fictionet_proto_dns::dns_message::{
    Event as DnsEvent, Message as ProtoMessage, Name as ProtoName, ReadMessage,
    Record as ProtoRecord, Scratch, Section,
};

const DNS_SERVERS: usize = 4;
const DNS_SOURCES: usize = 16;
const MAX_RECORDS: usize = 128;
const DNS_MAX_NAME_SIZE: usize = 255;
type Engine = dns_engine::Dns<4, DNS_SERVERS, 4, 36, 36, DNS_SOURCES, 0>;

struct Resolver {
    engine: Engine,
    servers: [dns_engine::Endpoint; DNS_SERVERS],
    sources: [dns_engine::Address; DNS_SERVERS],
    server_count: usize,
    entropy: Stream,
    answers: Vec<Answer>,
    bindings: Vec<(usize, UdpSocket, dns_engine::Endpoint)>,
    parser: ReadMessage,
    scratch: Scratch,
}

impl Resolver {
    fn new(net: &HostNet, servers: &[IpAddr], seed: [u8; 32]) -> Self {
        use dns_engine::{Address, Config, Endpoint};

        let mut unicast = [Address::ZERO; DNS_SOURCES];
        let mut local_endpoints = [Endpoint::ZERO; DNS_SOURCES];
        let mut count = 0;
        for ip in net.ip_addrs().iter().map(|cidr| from_net(cidr.address())) {
            if ip.is_unspecified() || ip.is_multicast() {
                continue;
            }
            let Some(source) = local_endpoints.get_mut(count) else {
                break;
            };
            *source = dns_endpoint(ip, 53);
            unicast[count] = dns_address(ip);
            count += 1;
        }
        let engine = Engine::new(Config {
            work_limit: 4,
            max_retained: 36,
            max_lookups: 4,
            udp_receive: 1232,
            udp_minimum: dns_engine::UDP_MINIMUM_LOWER_MS,
            no_history: dns_engine::NO_HISTORY_LOWER_MS,
            retry_limit: 2,
            tcp_wait: 5000,
            server_idle: 1000,
            sources: local_endpoints,
            source_count: count,
            excluded: [],
            excluded_count: 0,
            unicast,
            unicast_count: count,
        })
        .expect("DNS resolver has bounded tables");
        let mut remotes = [Endpoint::ZERO; DNS_SERVERS];
        let mut sources = [Address::ZERO; DNS_SERVERS];
        for ((remote, source), addr) in remotes.iter_mut().zip(&mut sources).zip(servers) {
            *remote = dns_endpoint(*addr, 53);
            *source = net
                .source_address(to_net(*addr))
                .map_or(Address::ZERO, |source| dns_address(from_net(source)));
        }
        Self {
            engine,
            servers: remotes,
            sources,
            server_count: servers.len().min(DNS_SERVERS),
            entropy: Stream::new(seed),
            answers: Vec::new(),
            bindings: Vec::new(),
            parser: ProtoMessage::parser(),
            scratch: Scratch::new(),
        }
    }

    fn start(&mut self, name: &str, v6: bool, now: u64) -> Result<usize, String> {
        use dns_engine::{EdnsMode, Input, Lookup, Question};
        self.tick(now);
        if !self.engine.lookup_room() {
            return Err("DNS query table is full".into());
        }
        let name = dns_name(name).ok_or("invalid DNS name")?;
        let handle = self.answers.len();
        let question = Question {
            name,
            qtype: if v6 { 28 } else { 1 },
            qclass: 1,
        };
        let result = self.engine.step(Input::Lookup(Lookup {
            handle: handle as u64,
            question,
            servers: self.servers,
            server_count: self.server_count,
            sources: self.sources,
            deadline: now.saturating_add(30_000),
            tcp_first: false,
            edns: EdnsMode::Optional,
        }));
        self.answers.push(
            if matches!(result, Some(dns_engine::Output::Failed { .. })) {
                Answer::Failed
            } else {
                Answer::Pending
            },
        );
        Ok(handle)
    }

    fn tick(&mut self, now: u64) {
        let elapsed_ms = now.saturating_sub(self.engine.now());
        if elapsed_ms > 0 {
            let _ = self.engine.step(dns_engine::Input::Tick { elapsed_ms });
        }
    }

    fn poll(&mut self, net: &mut HostNet, now: u64, taken: &[u16]) -> bool {
        use dns_engine::{Input, Output, Route};

        self.take_replies(net);
        self.tick(now);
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
            let _ = self.engine.step(Input::Entropy { id, port, case });
            let _ = self.engine.step(Input::Tick { elapsed_ms: 0 });
            let Some(output) = self.engine.step(Input::Drain) else {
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
                    let to = IpEndpoint::new(to_net(ip_of_dns(remote)), remote.port);
                    sent |= net
                        .udp_mut(&self.bindings[socket].1)
                        .send_to(&wire[..n], to)
                        .is_ok();
                }
                Output::Connect { local, remote } => {
                    // This simulation supplies DNS over UDP. It never supplies a TCP DNS connection.
                    let _ = self.engine.step(Input::ConnectFailed { local, remote });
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
        local: dns_engine::Endpoint,
    ) -> usize {
        if let Some(at) = self
            .bindings
            .iter()
            .position(|(owner, _, endpoint)| *owner == handle && endpoint.same(&local))
        {
            return at;
        }
        let at = net::wire::IpListenEndpoint::from((to_net(ip_of_dns(local)), local.port));
        let socket = net
            .bind_udp(at)
            .expect("the resolver chose a bound source port");
        self.bindings.push((handle, socket, local));
        self.bindings.len() - 1
    }

    fn take_replies(&mut self, net: &mut HostNet) {
        use dns_engine::{Input, Route, Taken};
        for (owner, socket, local) in &self.bindings {
            let (owner, local) = (*owner, *local);
            while let Ok((payload, from)) = net
                .udp_mut(socket)
                .recv_from_with(|payload, from| (payload.to_vec(), from.endpoint()))
            {
                let payload = payload.as_slice();
                let remote = dns_endpoint(from_net(from.addr), from.port);
                let route = Route::Udp { local, remote };
                let Some(msg) = decode_reply(&mut self.parser, payload, 1232) else {
                    continue;
                };
                let lookup = self.engine.reply_lookup(&route, &msg);
                if self.engine.handle_at(lookup) != Some(owner as u64)
                    || !matches!(self.engine.take_reply(lookup, &route, &msg), Taken::Answer)
                {
                    continue;
                }
                self.answers[owner] = match dns_addresses(&msg, payload) {
                    Some(addresses) if !addresses.is_empty() => Answer::Addresses(addresses),
                    _ => Answer::Failed,
                };
                let _ = self.engine.step(Input::Cancel {
                    handle: owner as u64,
                });
            }
        }
    }
}

fn dns_name(name: &str) -> Option<EngineName> {
    let name = name.strip_suffix('.').unwrap_or(name);
    let mut wire = [0; DNS_MAX_NAME_SIZE];
    let mut used = 0;
    for label in name.as_bytes().split(|byte| *byte == b'.') {
        if label.is_empty() || label.len() > 63 {
            return None;
        }
        *wire.get_mut(used)? = label.len() as u8;
        let start = used + 1;
        used = start + label.len();
        wire.get_mut(start..used)?.copy_from_slice(label);
    }
    EngineName::from_wire(wire.get(..used + 1)?)
}

fn dns_address(ip: IpAddr) -> dns_engine::Address {
    let endpoint = dns_endpoint(ip, 0);
    dns_engine::Address {
        addr: endpoint.addr,
        wide: endpoint.wide,
    }
}

fn dns_endpoint(ip: IpAddr, port: u16) -> dns_engine::Endpoint {
    let (addr, wide) = match ip {
        IpAddr::V4(v4) => {
            let mut addr = [0; 16];
            addr[..4].copy_from_slice(&v4.octets());
            (addr, false)
        }
        IpAddr::V6(v6) => (v6.octets(), true),
    };
    dns_engine::Endpoint { addr, wide, port }
}

fn ip_of_dns(endpoint: dns_engine::Endpoint) -> IpAddr {
    if endpoint.wide {
        IpAddr::from(endpoint.addr)
    } else {
        IpAddr::from([
            endpoint.addr[0],
            endpoint.addr[1],
            endpoint.addr[2],
            endpoint.addr[3],
        ])
    }
}

struct ReplyBytes<'a>(&'a [u8]);

impl dns_engine::message::Octets for ReplyBytes<'_> {
    fn octets(&self) -> &[u8] {
        self.0
    }
}

type Reply<'a> = EngineMessage<ReplyBytes<'a>, MAX_RECORDS>;

fn dns_addresses(msg: &Reply<'_>, payload: &[u8]) -> Option<Vec<IpAddr>> {
    let question = expand_wire_name(
        payload,
        usize::from(msg.question_at),
        usize::from(msg.question_end).checked_sub(4)?,
    )?;
    let type_start = usize::from(msg.question_end).checked_sub(4)?;
    let qtype = u16::from_be_bytes(payload.get(type_start..type_start + 2)?.try_into().ok()?);
    let answers = msg.records.get(..usize::from(msg.answers))?;
    let mut owner = question;
    for hop in 0..=16 {
        let alias = answers
            .iter()
            .find(|r| r.class == 1 && r.kind == 5 && msg.name_is(usize::from(r.name_at), &owner));
        if let Some(record) = alias {
            if hop == 16 {
                return None;
            }
            owner = expand_wire_name(
                payload,
                usize::from(record.data_start),
                usize::from(record.data_end),
            )?;
            continue;
        }
        return Some(
            answers
                .iter()
                .filter_map(|record| {
                    if record.class != 1
                        || record.kind != qtype
                        || !msg.name_is(usize::from(record.name_at), &owner)
                    {
                        return None;
                    }
                    let address = payload
                        .get(usize::from(record.data_start)..usize::from(record.data_end))?;
                    match qtype {
                        1 => Some(IpAddr::from(<[u8; 4]>::try_from(address).ok()?)),
                        28 => Some(IpAddr::from(<[u8; 16]>::try_from(address).ok()?)),
                        _ => None,
                    }
                })
                .collect(),
        );
    }
    None
}

/// Decodes a wire DNS message with `fictionet_proto_dns::dns_message::ReadMessage`
/// into an `EngineMessage` for verified reply matching.
fn decode_reply<'p>(
    parser: &mut ReadMessage,
    payload: &'p [u8],
    size_max: usize,
) -> Option<Reply<'p>> {
    if payload.len() < 12 || payload.len() > size_max {
        return None;
    }
    let octets = ReplyBytes(payload);
    parser.reset();
    let mut input = Piece::new(payload);
    let mut msg = EngineMessage {
        octets,
        question_at: 12,
        question_end: 12,
        records: [EngineRecord::ZERO; MAX_RECORDS],
        answers: 0,
        authorities: 0,
        additionals: 0,
    };
    let mut rec_count = 0usize;
    let mut saw_header = false;
    let mut saw_question = false;

    loop {
        parser.feed(&mut input);
        let Some(event_res) = parser.next() else {
            parser.end().ok()?;
            break;
        };
        let fed = event_res.ok()?;
        let is_last = fed.is_last();
        match fed.found() {
            DnsEvent::Header(_) => saw_header = true,
            DnsEvent::Question(q) => {
                if !saw_question {
                    msg.question_at = q.name.wire.start as u16;
                    saw_question = true;
                }
                msg.question_end = q.name.wire.end.saturating_add(4) as u16;
            }
            DnsEvent::Record(section, r) => {
                push_decoded_record(&mut msg, &mut rec_count, section, r)?;
            }
        }
        if is_last {
            if !input.is_empty() {
                return None;
            }
            break;
        }
    }

    saw_header.then_some(msg)
}

fn push_decoded_record(
    msg: &mut Reply<'_>,
    rec_count: &mut usize,
    section: Section,
    r: ProtoRecord,
) -> Option<()> {
    let slot = msg.records.get_mut(*rec_count)?;
    *slot = EngineRecord {
        name_at: r.name.wire.start as u16,
        kind: r.kind,
        class: r.class,
        ttl: r.ttl,
        data_start: r.data.start as u16,
        data_end: r.data.end as u16,
    };
    *rec_count = rec_count.saturating_add(1);
    match section {
        Section::Answer => msg.answers = msg.answers.saturating_add(1),
        Section::Authority => msg.authorities = msg.authorities.saturating_add(1),
        Section::Additional => msg.additionals = msg.additionals.saturating_add(1),
    }
    Some(())
}

/// Expands a (possibly compressed) wire name inside `payload[start..end]`
/// into an uncompressed `EngineName` using `fictionet_proto_dns::dns_message::Name::labels`.
fn expand_wire_name(payload: &[u8], start: usize, end: usize) -> Option<EngineName> {
    let proto_name = ProtoName {
        wire: DnsSpan { start, end },
    };
    let labels = proto_name.labels(payload).ok()?;
    let mut wire = [0u8; DNS_MAX_NAME_SIZE];
    let mut len = 0usize;
    for label in labels {
        if label.is_empty() || label.len() > 63 {
            return None;
        }
        let needed = len
            .checked_add(1)?
            .checked_add(label.len())?
            .checked_add(1)?;
        if needed > DNS_MAX_NAME_SIZE {
            return None;
        }
        *wire.get_mut(len)? = label.len() as u8;
        len = len.saturating_add(1);
        let next = len.checked_add(label.len())?;
        let dst = wire.get_mut(len..next)?;
        dst.copy_from_slice(label);
        len = next;
    }
    *wire.get_mut(len)? = 0;
    len = len.saturating_add(1);
    let name = EngineName::from_wire(wire.get(..len)?)?;
    if name.valid() { Some(name) } else { None }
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
                let question = decode_reply(&mut ProtoMessage::parser(), &wire, 1232).unwrap();
                let mut reply = wire[..usize::from(question.question_end)].to_vec();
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
