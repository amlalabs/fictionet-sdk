//! DHCP and DNS engines using ordinary UDP sockets on an Ethernet link.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_engine_dhcp as dhcp;
use fictionet_engine_dns as dns;
use fictionet_net::iface::{AcquiringOwnedSocketSet, Interface, UdpHandle};
use fictionet_net::socket::udp_to;
use fictionet_net::time::Instant;
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address,
};

use super::memory::{acquiring_owned, sized};
use super::support::{dhcp_fixture, dns_fixture, fixed_pipe::FixedPipe};

const CLIENT_MAC: EthernetAddress = EthernetAddress([2, 0, 0, 0, 0, 2]);
const SERVER_MAC: EthernetAddress = EthernetAddress([2, 0, 0, 0, 0, 1]);
const CLIENT_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 2);
const SERVER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 1);
const OFFERED_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 10);

fn interface(
    device: &mut FixedPipe,
    address: EthernetAddress,
    ip: Option<Ipv4Address>,
) -> Interface {
    let mut iface = Interface::new(
        super::config_of(HardwareAddress::Ethernet(address), u64::from(address.0[5])),
        device,
        Instant::ZERO,
    )
    .unwrap();
    if let Some(ip) = ip {
        iface
            .update_ip_addrs(|addrs| {
                addrs
                    .push(IpCidr::new(IpAddress::Ipv4(ip), 24).unwrap())
                    .unwrap()
            })
            .unwrap();
    }
    iface
}

/// A set of one UDP socket, its queues of 3 datagrams and 4096 octets.
fn sockets(id: u32, iface: &Interface) -> AcquiringOwnedSocketSet {
    acquiring_owned(&sized(id, 0, 4096, 1, 3, 4096), iface)
}

fn udp(sockets: &mut AcquiringOwnedSocketSet, port: u16) -> UdpHandle {
    let handle = sockets.add_udp().unwrap();
    sockets.udp_mut().bind(handle, port.into()).unwrap();
    handle
}

fn endpoint(address: Ipv4Address, port: u16) -> IpEndpoint {
    IpEndpoint::new(IpAddress::Ipv4(address), port)
}

struct ClientMemory;

impl dhcp::Memory for ClientMemory {
    type Values = [u8; 0];
    type Defaults = [dhcp::Parameter; 0];
    type Vendors = [dhcp::Span; 0];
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
        required_offer_parameters: dhcp::Span {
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
    let mut client_iface = interface(&mut client_device, CLIENT_MAC, None);
    let mut server_iface = interface(&mut server_device, SERVER_MAC, Some(SERVER_IP));
    let mut client_sockets = sockets(1, &client_iface);
    let mut server_sockets = sockets(2, &server_iface);
    let client_handle = udp(&mut client_sockets, 68);
    let server_handle = udp(&mut server_sockets, 67);
    client_sockets.permit_ipv4_bootstrap(client_handle).unwrap();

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
        let to = udp_to(dest, Some(IpAddress::Ipv4(Ipv4Address::UNSPECIFIED)));
        client_sockets
            .udp_mut()
            .send_slice(client_handle, &outgoing[..length], &to)
            .unwrap();
        client_iface.poll(now, &mut client_device, &mut client_sockets);
        server_iface.poll(now, &mut server_device, &mut server_sockets);

        let (request, from) = server_sockets.udp_mut().recv(server_handle).unwrap();
        assert_eq!(from.remote, endpoint(Ipv4Address::UNSPECIFIED, 68).into());
        let result = server.receive(request, SERVER_IP.to_bits(), &mut reply);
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
        server_iface.learn_neighbour4(OFFERED_IP, CLIENT_MAC);
        server_sockets
            .udp_mut()
            .send_slice(
                server_handle,
                &reply[..length],
                &endpoint(OFFERED_IP, dest.port).into(),
            )
            .unwrap();
        server_iface.poll(now, &mut server_device, &mut server_sockets);
        client_iface.poll(now, &mut client_device, &mut client_sockets);

        let (payload, from) = client_sockets.udp_mut().recv(client_handle).unwrap();
        assert_eq!(from.remote, endpoint(SERVER_IP, 67).into());
        assert_eq!(from.local, Some(Address::V4(OFFERED_IP.octets())));
        let parsed = dhcp::Received::new(payload.to_vec()).unwrap();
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
    client_iface
        .update_ip_addrs(|addrs| {
            addrs
                .push(IpCidr::new(IpAddress::Ipv4(OFFERED_IP), 24).unwrap())
                .unwrap();
        })
        .unwrap();
    client_sockets.end_ipv4_bootstrap(client_handle).unwrap();
}

#[test]
fn dns_engines_query_an_authoritative_server_over_udp() {
    use dns::responder::{Ask, Data, Limits, Outcome, Transport};
    use hickory_proto::op::{Message, MessageType};

    let (mut client_device, mut server_device) = FixedPipe::pair();
    let mut client_iface = interface(&mut client_device, CLIENT_MAC, Some(CLIENT_IP));
    let mut server_iface = interface(&mut server_device, SERVER_MAC, Some(SERVER_IP));
    let mut client_sockets = sockets(1, &client_iface);
    let mut server_sockets = sockets(2, &server_iface);
    let client_handle = udp(&mut client_sockets, 49152);
    let server_handle = udp(&mut server_sockets, 53);
    client_iface.learn_neighbour4(SERVER_IP, SERVER_MAC);
    server_iface.learn_neighbour4(CLIENT_IP, CLIENT_MAC);

    let limits = Limits {
        zones: 1,
        records: 16,
        blocked: 1,
        octets: 1024,
        reply_records: 16,
    };
    let mut server = dns_fixture::server(&limits, 1232);
    let origin = dns_fixture::wire_name("example.");
    let primary = dns_fixture::wire_name("ns.example.");
    let name = dns_fixture::wire_name("www.example.");
    let zone = server
        .add_zone(
            &origin,
            1,
            3600,
            &dns_fixture::soa_rdata("ns.example."),
            Data {
                owner: &origin,
                kind: 2,
                ttl: 3600,
                data: &primary,
            },
        )
        .unwrap();
    server
        .add_record(
            zone,
            Data {
                owner: &name,
                kind: 1,
                ttl: 300,
                data: &[192, 0, 2, 42],
            },
        )
        .unwrap();

    let question = dns::Question {
        name: dns::Name::from_wire(&name).unwrap(),
        qtype: 1,
        qclass: 1,
    };
    let mut query = [0; 512];
    let mut scratch = fictionet_proto_dns::dns_message::Scratch::new();
    let length = dns::query::query_wire(0x1234, &question, None, &mut scratch, &mut query).unwrap();
    client_sockets
        .udp_mut()
        .send_slice(
            client_handle,
            &query[..length],
            &endpoint(SERVER_IP, 53).into(),
        )
        .unwrap();
    client_iface.poll(Instant::ZERO, &mut client_device, &mut client_sockets);
    server_iface.poll(Instant::ZERO, &mut server_device, &mut server_sockets);

    let (payload, from) = server_sockets.udp_mut().recv(server_handle).unwrap();
    assert_eq!(from.remote, endpoint(CLIENT_IP, 49152).into());
    let mut answer = [0; 1232];
    let Outcome::Reply { length } = server.answer(Transport::Udp, payload, &mut answer, Ask::Never)
    else {
        panic!("expected a DNS answer");
    };
    server_sockets
        .udp_mut()
        .send_slice(
            server_handle,
            &answer[..length],
            &IpEndpoint::from(from.remote).into(),
        )
        .unwrap();
    server_iface.poll(Instant::ZERO, &mut server_device, &mut server_sockets);
    client_iface.poll(Instant::ZERO, &mut client_device, &mut client_sockets);

    let (payload, from) = client_sockets.udp_mut().recv(client_handle).unwrap();
    assert_eq!(from.remote, endpoint(SERVER_IP, 53).into());
    let response = Message::from_vec(payload).unwrap();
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
    client_iface: Interface,
    server_iface: Interface,
    client_sockets: AcquiringOwnedSocketSet,
    server_sockets: AcquiringOwnedSocketSet,
    client: UdpHandle,
    server: UdpHandle,
}

impl Bootstrapping {
    fn new() -> Self {
        let (mut client_device, mut server_device) = FixedPipe::pair();
        let client_iface = interface(&mut client_device, CLIENT_MAC, None);
        let server_iface = interface(&mut server_device, SERVER_MAC, Some(SERVER_IP));
        let mut client_sockets = sockets(1, &client_iface);
        let mut server_sockets = sockets(2, &server_iface);
        let client = udp(&mut client_sockets, 68);
        let server = udp(&mut server_sockets, 67);
        client_sockets.permit_ipv4_bootstrap(client).unwrap();
        Self {
            client_device,
            server_device,
            client_iface,
            server_iface,
            client_sockets,
            server_sockets,
            client,
            server,
        }
    }

    fn poll(&mut self) {
        let now = Instant::ZERO;
        self.client_iface
            .poll(now, &mut self.client_device, &mut self.client_sockets);
        self.server_iface
            .poll(now, &mut self.server_device, &mut self.server_sockets);
    }

    /// What the server took, oldest first.
    fn received(&mut self) -> Vec<Vec<u8>> {
        let mut got = Vec::new();
        while let Ok((data, from)) = self.server_sockets.udp_mut().recv(self.server) {
            assert_eq!(from.remote, endpoint(Ipv4Address::UNSPECIFIED, 68).into());
            got.push(data.to_vec());
        }
        got
    }
}

fn from_zero() -> fictionet_net::socket::udp::UdpTo {
    udp_to(
        endpoint(BROADCAST, 67),
        Some(IpAddress::Ipv4(Ipv4Address::UNSPECIFIED)),
    )
}

#[test]
fn a_datagram_queued_from_zero_never_goes_after_the_permission_ends() {
    let mut t = Bootstrapping::new();
    t.client_sockets
        .udp_mut()
        .send_slice(t.client, b"old", &from_zero())
        .unwrap();
    t.client_sockets.end_ipv4_bootstrap(t.client).unwrap();
    t.client_sockets.permit_ipv4_bootstrap(t.client).unwrap();
    t.client_sockets
        .udp_mut()
        .send_slice(t.client, b"new", &from_zero())
        .unwrap();
    t.poll();
    assert_eq!(t.received(), vec![b"new".to_vec()]);
}

#[test]
fn a_place_from_zero_is_given_up_when_the_permission_ends() {
    let mut t = Bootstrapping::new();
    let place = t
        .client_sockets
        .udp_mut()
        .send_room(t.client, 3, &from_zero())
        .unwrap();
    place.copy_from_slice(b"old");
    t.client_sockets.end_ipv4_bootstrap(t.client).unwrap();
    assert_eq!(
        t.client_sockets.udp_mut().send_written(t.client),
        Err(fictionet_net::socket::udp::UdpSendError::InvalidCount)
    );
    t.client_sockets.permit_ipv4_bootstrap(t.client).unwrap();
    t.poll();
    assert!(t.received().is_empty());
}
