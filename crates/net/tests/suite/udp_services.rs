//! DHCP and DNS engines using ordinary UDP sockets on an Ethernet link.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_engine_dhcp as dhcp;
use fictionet_engine_dns as dns;
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address, Ipv6Address};
use fictionet_net::error::UdpSendError;
use fictionet_net::time::Instant;
use fictionet_net::{AcquiringOwnedNet, BootstrapSocket, Net, UdpMetadata, UdpSocket};

use super::memory::net_sized;
use super::support::{dhcp_fixture, fixed_pipe::FixedPipe};

const CLIENT_MAC: EthernetAddress = EthernetAddress([2, 0, 0, 0, 0, 2]);
const SERVER_MAC: EthernetAddress = EthernetAddress([2, 0, 0, 0, 0, 1]);
const CLIENT_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 2);
const SERVER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 1);
const OFFERED_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 10);

/// A network on `device` whose UDP sockets may acquire IPv4, its UDP
/// ports drawn from `[udp; 32]`, holding one UDP socket of queues of 3
/// datagrams and 4096 octets; at `ip`/24 when given.
fn network(
    device: &mut FixedPipe,
    address: EthernetAddress,
    udp: u8,
    ip: Option<Ipv4Address>,
) -> AcquiringOwnedNet {
    let mut net = Net::builder(
        HardwareAddress::Ethernet(address),
        super::secrets_of(u64::from(address.0[5]), udp),
        net_sized(0, 4096, 1, 3, 4096),
    )
    .acquiring()
    .build(device, Instant::ZERO)
    .unwrap();
    if let Some(ip) = ip {
        net.set_ip_addrs(&[Cidr::new(Address::from(ip), 24).unwrap()])
            .unwrap();
    }
    net
}

fn endpoint(address: Ipv4Address, port: u16) -> Endpoint {
    Endpoint::new(Address::from(address), port)
}

struct ClientMemory;

impl dhcp::Memory for ClientMemory {
    type Values = [u8; 0];
    type Defaults = [dhcp::Parameter; 0];
    type Vendors = [dhcp::server::Span; 0];
    type Scratch = Vec<u8>;
}

struct DhcpDraw;

impl dhcp::Entropy for DhcpDraw {
    fn word(&self, index: u64) -> u32 {
        0x1234_5678_u32.wrapping_add(index as u32)
    }

    fn bounded(&self, _: u64, _: u64) -> u64 {
        0
    }
}

fn dhcp_client() -> dhcp::Client<Vec<u8>, ClientMemory, 2, 8> {
    let mut chaddr = [0; 16];
    chaddr[..6].copy_from_slice(&CLIENT_MAC.0);
    let config = dhcp::ClientConfig {
        htype: 1,
        hlen: 6,
        chaddr,
        client_id: dhcp::ClientId::Absent,
        prl: None,
        vendor_class: None,
        requested_ip: None,
        requested_lease: None,
        known_server: None,
        maximum_size: 1432,
        can_receive_unconfigured_unicast: true,
        host: dhcp::HostContext::STANDARD,
        acceptable_servers: None,
        required_offer_parameters: dhcp::server::Span {
            start: 0,
            length: 0,
        },
        minimum_offer_lease: dhcp::Duration::Seconds(0),
        collect_milliseconds: 0,
        request_attempts: 4,
        reboot_fallback: true,
        transaction_identifiers: dhcp::XidPolicy::Random,
        retransmission_identifiers: dhcp::XidPolicy::Reuse,
        lease_seconds_min: dhcp::LEASE_SECONDS_MIN,
        nak_backoff_milliseconds_max: dhcp::NAK_BACKOFF_MILLISECONDS_MAX,
    };
    let scratch = vec![0; dhcp::layout(&config).scratch_bytes];
    dhcp::Client::new(
        config,
        dhcp::Arenas {
            values: [],
            defaults: [],
            vendors: [],
            scratch,
        },
    )
    .unwrap()
}

#[test]
fn dhcp_engines_exchange_a_lease_over_udp_before_ipv4_is_configured() {
    use dhcp::server::{Authority, Link, Outcome, Pool, REPLY_BYTES_MAX};

    let (mut client_device, mut server_device) = FixedPipe::pair();
    let mut client_net = network(&mut client_device, CLIENT_MAC, 1, None);
    let mut server_net = network(&mut server_device, SERVER_MAC, 2, Some(SERVER_IP));
    let client_handle = client_net.bind_udp(68).unwrap();
    let server_handle = server_net.bind_udp(67).unwrap();
    let client_handle = client_net.start_bootstrap(client_handle).unwrap();

    let pools = [Pool {
        network: Ipv4Address::new(192, 0, 2, 0).to_bits(),
        mask: 0xffff_ff00,
        server_address: SERVER_IP.to_bits(),
        first: OFFERED_IP.to_bits(),
        last: OFFERED_IP.to_bits(),
        authority: Authority::Extends,
        renewal_time: None,
        rebinding_time: None,
    }];
    let mut server = dhcp_fixture::server_engine(dhcp_fixture::server_config(&pools, &[], &[]));
    let mut client = dhcp_client();
    assert_eq!(
        client.command(&DhcpDraw, dhcp::Command::Boot(None)),
        dhcp::Answer::Consumed
    );
    let mut outgoing = [0; 1432];
    let mut reply = [0; REPLY_BYTES_MAX];

    for (step, kind) in [dhcp::SendType::Discover, dhcp::SendType::Request]
        .into_iter()
        .enumerate()
    {
        let now = Instant::from_millis((step * 1000) as i64);
        assert!(client.tick(&DhcpDraw, 1000));
        let Some(dhcp::Output::Send(send)) = client.drain(&DhcpDraw) else {
            panic!("expected a DHCP message");
        };
        assert_eq!(send.kind, kind);
        let length = send
            .encode(client.config(), client.values(), &mut outgoing)
            .unwrap();
        let dest = endpoint(Ipv4Address::from_bits(send.destination), 67);
        let to = UdpMetadata::new(dest, Some(Address::from(Ipv4Address::UNSPECIFIED)));
        client_net
            .udp_mut(&client_handle)
            .send_to(&outgoing[..length], to)
            .unwrap();
        client_net.poll(now, &mut client_device);
        server_net.poll(now, &mut server_device);

        let result = server_net
            .udp_mut(&server_handle)
            .recv_from_with(|request, from| {
                assert_eq!(from.endpoint(), endpoint(Ipv4Address::UNSPECIFIED, 68));
                server.receive(request, SERVER_IP.to_bits(), &mut reply)
            })
            .unwrap();
        let (length, dest) = match result {
            Outcome::Reply { length, dest } if step == 0 => (length, dest),
            Outcome::Commit { length, dest, .. } if step == 1 => (length, dest),
            other => panic!("unexpected server result {other:?}"),
        };
        assert_eq!(
            dest.link,
            Link::Hardware {
                length: 6,
                address: client.config().chaddr
            }
        );
        assert_eq!(dest.destination, OFFERED_IP.to_bits());
        server_net.learn_neighbor(OFFERED_IP, CLIENT_MAC);
        server_net
            .udp_mut(&server_handle)
            .send_to(&reply[..length], endpoint(OFFERED_IP, dest.port))
            .unwrap();
        server_net.poll(now, &mut server_device);
        client_net.poll(now, &mut client_device);

        let (payload, from) = client_net
            .udp_mut(&client_handle)
            .recv_from_with(|payload, from| (payload.to_vec(), from))
            .unwrap();
        assert_eq!(from.endpoint(), endpoint(SERVER_IP, 67));
        assert_eq!(from.local_address(), Some(Address::from(OFFERED_IP)));
        let parsed = dhcp::Received::new(payload).unwrap();
        assert!(client.receive(&DhcpDraw, parsed).is_none());
    }

    if let Some(dhcp::Output::CheckAddress(address)) = client.drain(&DhcpDraw) {
        assert_eq!(address, OFFERED_IP.to_bits());
        assert_eq!(
            client.probe(&DhcpDraw, address, dhcp::ProbeResult::Clear),
            dhcp::Answer::Consumed
        );
    }
    assert_eq!(client.address(), Some(OFFERED_IP.to_bits()));
    client_net
        .set_ip_addrs(&[Cidr::new(Address::from(OFFERED_IP), 24).unwrap()])
        .unwrap();
    let _plain = client_net.end_bootstrap(client_handle).unwrap();
}

#[test]
fn dns_engines_query_an_authoritative_server_over_udp() {
    use dns::responder::{Ask, Limits, Outcome, Server, Transport, Zone};
    use dns::{Class, Data, Name, Record, Soa};
    use hickory_proto::op::{Message, MessageType};

    let (mut client_device, mut server_device) = FixedPipe::pair();
    let mut client_net = network(&mut client_device, CLIENT_MAC, 1, Some(CLIENT_IP));
    let mut server_net = network(&mut server_device, SERVER_MAC, 2, Some(SERVER_IP));
    let client_handle = client_net.bind_udp(49152).unwrap();
    let server_handle = server_net.bind_udp(53).unwrap();
    client_net.learn_neighbor(SERVER_IP, SERVER_MAC);
    server_net.learn_neighbor(CLIENT_IP, CLIENT_MAC);

    let limits = Limits {
        zones: 1,
        records: 16,
        blocked: 1,
        octets: 1024,
        reply_records: 16,
    };
    let mut server = Server::builder(limits).build().unwrap();
    let origin = Name::from_text("example.").unwrap();
    let primary = Name::from_text("ns.example.").unwrap();
    let name = Name::from_text("www.example.").unwrap();
    let zone = Zone {
        origin: &origin,
        class: Class::IN,
        soa: Soa {
            primary: &primary,
            mailbox: &Name::from_text("hostmaster.example.").unwrap(),
            serial: 1,
            refresh_s: 3600,
            retry_s: 600,
            expire_s: 86400,
            minimum_s: 300,
        },
        soa_ttl_s: 3600,
        name_server: &primary,
        name_server_ttl_s: 3600,
    };
    let zone = server.add_zone(&zone).unwrap();
    let address = Record {
        owner: &name,
        ttl_s: 300,
        data: Data::A(Ipv4Address::new(192, 0, 2, 42)),
    };
    server.add_record(zone, &address).unwrap();

    let question = dns::Question {
        name,
        qtype: 1,
        qclass: 1,
    };
    let mut query = [0; 512];
    let mut scratch = fictionet_proto_dns::dns_message::Scratch::new();
    let length = dns::query::query_wire(0x1234, &question, None, &mut scratch, &mut query).unwrap();
    client_net
        .udp_mut(&client_handle)
        .send_to(&query[..length], endpoint(SERVER_IP, 53))
        .unwrap();
    client_net.poll(Instant::ZERO, &mut client_device);
    server_net.poll(Instant::ZERO, &mut server_device);

    let mut answer = [0; 1232];
    let (outcome, from) = server_net
        .udp_mut(&server_handle)
        .recv_from_with(|payload, from| {
            (
                server.answer(Transport::Udp, payload, &mut answer, Ask::Never),
                from,
            )
        })
        .unwrap();
    assert_eq!(from.endpoint(), endpoint(CLIENT_IP, 49152));
    let Outcome::Reply { length } = outcome else {
        panic!("expected a DNS answer");
    };
    server_net
        .udp_mut(&server_handle)
        .send_to(&answer[..length], from.endpoint())
        .unwrap();
    server_net.poll(Instant::ZERO, &mut server_device);
    client_net.poll(Instant::ZERO, &mut client_device);

    let (payload, from) = client_net
        .udp_mut(&client_handle)
        .recv_from_with(|payload, from| (payload.to_vec(), from))
        .unwrap();
    assert_eq!(from.endpoint(), endpoint(SERVER_IP, 53));
    let response = Message::from_vec(&payload).unwrap();
    assert_eq!(response.metadata.id, 0x1234);
    assert_eq!(response.metadata.message_type, MessageType::Response);
    assert_eq!(response.answers.len(), 1);
    assert_eq!(response.answers[0].data.to_string(), "192.0.2.42");
}

const BROADCAST: Ipv4Address = Ipv4Address::new(255, 255, 255, 255);

/// A client with no address whose socket on port 68 holds the bootstrap
/// permission, and a server with an address on port 67.
struct Bootstrapping {
    client_device: FixedPipe,
    server_device: FixedPipe,
    client_net: AcquiringOwnedNet,
    server_net: AcquiringOwnedNet,
    client: Option<BootstrapSocket>,
    server: UdpSocket,
}

impl Bootstrapping {
    fn new() -> Self {
        let (mut client_device, mut server_device) = FixedPipe::pair();
        let mut client_net = network(&mut client_device, CLIENT_MAC, 1, None);
        let mut server_net = network(&mut server_device, SERVER_MAC, 2, Some(SERVER_IP));
        let client = client_net.bind_udp(68).unwrap();
        let server = server_net.bind_udp(67).unwrap();
        let client = client_net.start_bootstrap(client).unwrap();
        Self {
            client_device,
            server_device,
            client_net,
            server_net,
            client: Some(client),
            server,
        }
    }

    fn poll(&mut self) {
        let now = Instant::ZERO;
        self.client_net.poll(now, &mut self.client_device);
        self.server_net.poll(now, &mut self.server_device);
    }

    /// What the server took, oldest first.
    fn received(&mut self) -> Vec<Vec<u8>> {
        let mut got = Vec::new();
        while let Ok((data, from)) = self
            .server_net
            .udp_mut(&self.server)
            .recv_from_with(|data, from| (data.to_vec(), from))
        {
            assert_eq!(from.endpoint(), endpoint(Ipv4Address::UNSPECIFIED, 68));
            got.push(data);
        }
        got
    }

    /// Ends the client's permission, and gives it again.
    fn end_and_permit(&mut self, between: impl FnOnce(&mut AcquiringOwnedNet, &UdpSocket)) {
        let client = self.client.take().unwrap();
        let plain = self.client_net.end_bootstrap(client).unwrap();
        between(&mut self.client_net, &plain);
        self.client = Some(self.client_net.start_bootstrap(plain).unwrap());
    }
}

fn from_zero() -> UdpMetadata {
    UdpMetadata::new(
        endpoint(BROADCAST, 67),
        Some(Address::from(Ipv4Address::UNSPECIFIED)),
    )
}

#[test]
fn a_datagram_queued_from_zero_never_goes_after_the_permission_ends() {
    let mut t = Bootstrapping::new();
    t.client_net
        .udp_mut(t.client.as_ref().unwrap())
        .send_to(b"old", from_zero())
        .unwrap();
    t.end_and_permit(|_, _| {});
    t.client_net
        .udp_mut(t.client.as_ref().unwrap())
        .send_to(b"new", from_zero())
        .unwrap();
    t.poll();
    assert_eq!(t.received(), vec![b"new".to_vec()]);
}

/// The commit is the send, and it is judged by the permission there is then: with
/// none, 0.0.0.0 is no source of the host (RFC 1122 section 4.1.3.6).
#[test]
fn a_place_from_zero_is_refused_for_its_source_after_the_permission_ended() {
    let mut t = Bootstrapping::new();
    let mut u = t.client_net.udp_mut(t.client.as_ref().unwrap());
    let place = u.reserve(3, from_zero()).unwrap();
    place.copy_from_slice(b"old");
    t.end_and_permit(|net, plain| {
        assert_eq!(
            net.udp_mut(plain).commit(),
            Err(UdpSendError::Unaddressable)
        );
    });
    t.poll();
    assert!(t.received().is_empty());
}

#[test]
fn a_place_from_zero_goes_under_the_permission_given_again() {
    let mut t = Bootstrapping::new();
    let mut u = t.client_net.udp_mut(t.client.as_ref().unwrap());
    let place = u.reserve(3, from_zero()).unwrap();
    place.copy_from_slice(b"new");
    t.end_and_permit(|_, _| {});
    let mut u = t.client_net.udp_mut(t.client.as_ref().unwrap());
    assert_eq!(u.commit(), Ok(()));
    t.poll();
    assert_eq!(t.received(), vec![b"new".to_vec()]);
}

/// Two datagrams from 0.0.0.0 that a socket without the permission reserves,
/// which go from the host's own address: one before the permission is given
/// and ended, one after it ended, before a copy of the bootstrap handle ends
/// it again. Neither end gives the place up.
#[test]
fn a_place_reserved_without_the_permission_stays_when_the_permission_ends() {
    let mut t = Bootstrapping::new();
    t.client_net
        .set_ip_addrs(&[Cidr::new(Address::from(CLIENT_IP), 24).unwrap()])
        .unwrap();
    t.poll();
    let client = t.client.take().unwrap();
    let copy = client.clone();
    let plain = t.client_net.end_bootstrap(client).unwrap();

    let mut u = t.client_net.udp_mut(&plain);
    u.reserve(3, from_zero()).unwrap().copy_from_slice(b"one");
    let plain = t.client_net.end_bootstrap(copy).unwrap();
    assert_eq!(t.client_net.udp_mut(&plain).commit(), Ok(()));

    let mut u = t.client_net.udp_mut(&plain);
    u.reserve(3, from_zero()).unwrap().copy_from_slice(b"two");
    let client = t.client_net.start_bootstrap(plain).unwrap();
    let plain = t.client_net.end_bootstrap(client).unwrap();
    assert_eq!(t.client_net.udp_mut(&plain).commit(), Ok(()));

    t.poll();
    for data in [b"one", b"two"] {
        let got = t
            .server_net
            .udp_mut(&t.server)
            .recv_from_with(|data, from| (data.to_vec(), from.endpoint()))
            .unwrap();
        assert_eq!(got, (data.to_vec(), endpoint(CLIENT_IP, 68)));
    }
}

#[test]
fn send_to_on_a_bootstrap_socket_with_no_ipv4_address_is_refused_and_does_not_block_send_broadcast()
{
    let mut t = Bootstrapping::new();
    let client = t.client.as_ref().unwrap();

    assert_eq!(
        t.client_net
            .udp_mut(client)
            .send_to(b"by send_to", endpoint(BROADCAST, 67)),
        Err(UdpSendError::Unaddressable)
    );
    assert_eq!(t.client_net.udp(client).status().unwrap().send_queue, 0);
    assert_eq!(
        t.client_net
            .udp_mut(client)
            .send_to_with(4, endpoint(BROADCAST, 67), |_| Some(())),
        Err(UdpSendError::Unaddressable)
    );
    assert_eq!(
        t.client_net
            .udp_mut(client)
            .reserve(4, endpoint(BROADCAST, 67))
            .err(),
        Some(UdpSendError::Unaddressable)
    );
    assert_eq!(
        t.client_net
            .udp_mut(client)
            .send_to(b"unicast", endpoint(SERVER_IP, 67)),
        Err(UdpSendError::Unaddressable)
    );
    assert_eq!(t.client_net.udp(client).status().unwrap().send_queue, 0);

    t.client_net
        .send_broadcast(client, 67, b"by send_broadcast")
        .unwrap();
    t.poll();
    assert_eq!(t.received(), vec![b"by send_broadcast".to_vec()]);
    assert_eq!(
        t.client_net
            .udp_mut(t.client.as_ref().unwrap())
            .take_error(),
        Ok(None)
    );

    // Control: naming 0.0.0.0 explicitly still sends under the bootstrap permission.
    t.client_net
        .udp_mut(t.client.as_ref().unwrap())
        .send_to(b"from zero", from_zero())
        .unwrap();
    t.poll();
    assert_eq!(t.received(), vec![b"from zero".to_vec()]);

    // Control: once an IPv4 address is configured, send_to leaves from it.
    t.client_net
        .set_ip_addrs(&[Cidr::new(Address::from(CLIENT_IP), 24).unwrap()])
        .unwrap();
    t.client_net
        .udp_mut(t.client.as_ref().unwrap())
        .send_to(b"addressed", endpoint(BROADCAST, 67))
        .unwrap();
    t.poll();
    let got = t
        .server_net
        .udp_mut(&t.server)
        .recv_from_with(|data, from| (data.to_vec(), from.endpoint()))
        .unwrap();
    assert_eq!(got, (b"addressed".to_vec(), endpoint(CLIENT_IP, 68)));
}

#[test]
fn a_refused_ipv4_broadcast_on_an_ipv6_only_host_does_not_block_ipv6_behind_it() {
    let (mut client_device, mut server_device) = FixedPipe::pair();
    let mut client_net = network(&mut client_device, CLIENT_MAC, 1, None);
    let mut server_net = network(&mut server_device, SERVER_MAC, 2, None);

    let client_v6 = Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1));
    let server_v6 = Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 2));
    client_net
        .set_ip_addrs(&[Cidr::new(client_v6, 64).unwrap()])
        .unwrap();
    server_net
        .set_ip_addrs(&[Cidr::new(server_v6, 64).unwrap()])
        .unwrap();

    // Finish IPv6 duplicate address detection before sending.
    let mut ms = 0i64;
    while ms <= 3_000 {
        let now = Instant::from_millis(ms);
        client_net.poll(now, &mut client_device);
        server_net.poll(now, &mut server_device);
        ms += 100;
    }

    let client = client_net.bind_udp(68).unwrap();
    let server = server_net.bind_udp(67).unwrap();

    assert_eq!(
        client_net
            .udp_mut(&client)
            .send_to(b"bcast", endpoint(BROADCAST, 67)),
        Err(UdpSendError::Unaddressable)
    );
    assert_eq!(client_net.udp(&client).status().unwrap().send_queue, 0);

    client_net
        .udp_mut(&client)
        .send_to(b"v6", Endpoint::new(server_v6, 67))
        .unwrap();

    for step in 1..=20 {
        let now = Instant::from_millis(3_000 + step * 10);
        client_net.poll(now, &mut client_device);
        server_net.poll(now, &mut server_device);
    }

    let got = server_net
        .udp_mut(&server)
        .recv_from_with(|data, from| (data.to_vec(), from.endpoint()))
        .unwrap();
    assert_eq!(got, (b"v6".to_vec(), Endpoint::new(client_v6, 68)));
}
