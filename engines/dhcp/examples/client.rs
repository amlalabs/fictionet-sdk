//! A DHCP client gets an address from a DHCP server. The two are separate
//! networks joined by an in-memory Ethernet cable. The client and the
//! server are this crate's engines; the program carries their messages over
//! UDP sockets.
//!
//! ```sh
//! cargo run -p fictionet-engine-dhcp --example client
//! ```

use std::cell::RefCell;
use std::collections::VecDeque;
use std::error::Error;
use std::rc::Rc;

use fictionet_engine_dhcp as dhcp;
use fictionet_engine_dhcp::server;
use fictionet_net::iface::{
    DadSource, Ipv4IdKey, IsnKey, LinkSources, NdSource, PortSource, UdpPortSource,
};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address,
};
use fictionet_net::{AcquiringOwnedNet, BootstrapSocket, Config, Net, UdpSocket};
use fictionet_proto_dhcp::dhcp as wire;

const CLIENT_MAC: EthernetAddress = EthernetAddress([2, 0, 0, 0, 0, 2]);
const SERVER_MAC: EthernetAddress = EthernetAddress([2, 0, 0, 0, 0, 1]);
const SERVER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 1);

/// One direction of the cable: the frames on their way.
type Queue = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// One end of the cable.
struct Cable {
    incoming: Queue,
    outgoing: Queue,
    received: Vec<u8>,
    sending: Vec<u8>,
}

impl Cable {
    fn pair() -> (Self, Self) {
        let (a, b) = (Queue::default(), Queue::default());
        let end = |incoming: &Queue, outgoing: &Queue| Self {
            incoming: incoming.clone(),
            outgoing: outgoing.clone(),
            received: Vec::new(),
            sending: Vec::new(),
        };
        (end(&a, &b), end(&b, &a))
    }
}

impl Device for Cable {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            loopback: false,
        }
    }
    fn receive(&mut self, _now: Instant) -> Option<&[u8]> {
        self.received = self.incoming.borrow_mut().pop_front()?;
        Some(&self.received)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _now: Instant, len: usize) -> Option<&mut [u8]> {
        self.sending = vec![0; len];
        Some(&mut self.sending)
    }
    fn send(&mut self) {
        let frame = std::mem::take(&mut self.sending);
        self.outgoing.borrow_mut().push_back(frame);
    }
}

/// A network at one end of the cable. `seed` makes the two ends differ; a
/// real program reads each secret from its platform's secure random source.
fn network(
    cable: &mut Cable,
    mac: EthernetAddress,
    seed: u8,
) -> Result<AcquiringOwnedNet, fictionet_net::Error> {
    let config = Config::new(
        HardwareAddress::Ethernet(mac),
        IsnKey::new([seed; 32]),
        PortSource::new([seed + 1; 32]),
        LinkSources {
            nd: NdSource::new([seed + 2; 32]),
            dad: DadSource::new([seed + 3; 32]),
        },
        Ipv4IdKey::new([seed + 4; 32]),
    )
    .udp_ports(UdpPortSource::new([seed + 4; 32]));
    // `acquiring`: a UDP socket may be used before there is an address.
    Net::builder(config)
        .udp(1, 4, 4096)
        .acquiring()
        .build(cable, Instant::ZERO)
}

/// The client's random numbers. Fixed so the output repeats.
struct Draw;

impl dhcp::Entropy for Draw {
    fn word(&self, index: u64) -> u32 {
        0x1234_5678_u32.wrapping_add(index as u32)
    }
    fn bounded(&self, _index: u64, _upper: u64) -> u64 {
        0
    }
}

struct ClientMemory;

impl dhcp::Memory for ClientMemory {
    type Values = [u8; 0];
    type Defaults = [dhcp::Parameter; 0];
    type Vendors = [dhcp::Span; 0];
    type Scratch = Vec<u8>;
}

type Client = dhcp::Client<Vec<u8>, ClientMemory, 2, 8>;

/// A plain client: nothing requested beyond an address.
fn client_engine() -> Result<Client, Box<dyn Error>> {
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
    let arenas = dhcp::Arenas {
        values: [],
        defaults: [],
        vendors: [],
        scratch: vec![0; dhcp::layout(&config).scratch_bytes],
    };
    Ok(Client::new(config, arenas).ok_or("bad client configuration")?)
}

struct ServerMemory;

impl server::Memory for ServerMemory {
    type Bindings = Vec<server::Binding>;
    type Offers = Vec<server::Offer>;
    type Declined = Vec<server::Declined>;
    type Places = Vec<server::Place>;
    type Joined = Vec<u8>;
}

/// A server that leases from `pools`.
fn server_engine(
    pools: &[server::Pool],
) -> Result<server::Server<'_, ServerMemory>, Box<dyn Error>> {
    // The server sends the subnet mask (option 1) only when it is given as a
    // parameter; it does not take it from the pool.
    let subnets = &[server::SubnetParam {
        pool: 0,
        code: 1,
        value: dhcp::Span {
            start: 0,
            length: 4,
        },
    }];
    let config = server::Config {
        pools,
        values: &[255, 255, 255, 0],
        explicit: &[],
        clients: &[],
        classes: &[],
        subnets,
        recognized: dhcp::Codes::NONE,
        host: dhcp::HostContext::STANDARD,
        default_lease: dhcp::Duration::Seconds(3600),
        maximum_lease: dhcp::Duration::Seconds(7200),
        lease_requests: server::LeaseRequests::Honored,
        offer_hold_ms: 60_000,
        decline_probation_s: None,
        unicast: server::Unicast::Possible,
        boot_server: 0,
        server_name: b"",
        boot_file: b"",
        client_id_bytes_max: 64,
        hardware_clients_max: 4,
        vendor_items: server::VendorItems::One,
    };
    let limits = server::Limits {
        leases: 8,
        offers: 8,
        declined: 2,
    };
    let size = server::layout(&limits, pools).ok_or("limits too large")?;
    let declined = server::Declined {
        address: 0,
        at_s: 0,
    };
    let arenas = server::Arenas {
        bindings: vec![server::Binding::EMPTY; size.bindings],
        offers: vec![server::Offer::EMPTY; size.offers],
        declined: vec![declined; size.declined],
        places: vec![server::Place::EMPTY; size.places],
        joined: vec![0; size.joined],
    };
    let restored = server::Restored {
        bindings: 0,
        declined: 0,
    };
    Ok(server::Server::new(config, arenas, 0, restored).ok_or("bad server configuration")?)
}

/// Does what the client engine asks, until it has nothing more.
fn drive_client(
    client: &mut Client,
    net: &mut AcquiringOwnedNet,
    socket: &BootstrapSocket,
) -> Result<(), Box<dyn Error>> {
    while let Some(output) = client.drain(&Draw) {
        match output {
            dhcp::Output::Send(send) => {
                // Every message of a first lease is a broadcast.
                assert_eq!(send.destination, dhcp::BROADCAST);
                let mut message = [0; 1432];
                let len = send
                    .encode(client.config(), client.values(), &mut message)
                    .ok_or("message not written")?;
                println!("client sends {:?}", send.kind);
                net.send_broadcast_with(socket, 67, len, |room| {
                    room.copy_from_slice(&message[..len]);
                    Some(())
                })?;
            }
            // A real program first looks for another host using the
            // address. This one does not look and reports it free.
            dhcp::Output::CheckAddress(address) => {
                client.probe(&Draw, address, dhcp::ProbeResult::Clear);
            }
            dhcp::Output::Notice(dhcp::Notice::Initialized(lease)) => {
                // Option 1 is the subnet mask.
                let reply = lease.source.ok_or("no reply kept")?;
                let mut mask = [0; 4];
                let overload = reply.reading().overload;
                if wire::option(reply.payload(), overload, 1, &mut mask) != wire::Value::Held(4) {
                    return Err("no subnet mask".into());
                }
                let prefix = u32::from_be_bytes(mask).leading_ones() as u8;
                let address = IpAddress::Ipv4(Ipv4Address::from_bits(lease.address));
                net.set_ip_addrs(&[IpCidr::new(address, prefix)?])?;
                println!("client now has {address}/{prefix}");
            }
            _ => {}
        }
    }
    Ok(())
}

/// Hands one waiting datagram to the server engine and sends its reply.
fn drive_server(
    server: &mut server::Server<'_, ServerMemory>,
    net: &mut AcquiringOwnedNet,
    socket: &UdpSocket,
) -> Result<(), Box<dyn Error>> {
    let mut reply = [0; server::REPLY_BYTES_MAX];
    let request = net
        .udp_mut(socket)
        .recv_from_with(|data, _from| server.receive(data, SERVER_IP.to_bits(), &mut reply));
    let outcome = match request {
        Ok(outcome) => outcome,
        Err(fictionet_net::Error::WouldBlock) => return Ok(()),
        Err(e) => return Err(e.into()),
    };
    let (server::Outcome::Reply { length, dest } | server::Outcome::Commit { length, dest, .. }) =
        outcome
    else {
        return Err(format!("no reply: {outcome:?}").into());
    };
    // The client cannot answer ARP for an address it does not have yet, so
    // the server's network is told where the address is.
    let address = Ipv4Address::from_bits(dest.destination);
    net.learn_neighbour4(address, CLIENT_MAC);
    let to = IpEndpoint::new(IpAddress::Ipv4(address), dest.port);
    net.udp_mut(socket).send_to_with(length, to, |room| {
        room.copy_from_slice(&reply[..length]);
        Some(())
    })?;
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let (mut client_cable, mut server_cable) = Cable::pair();
    let mut client_net = network(&mut client_cable, CLIENT_MAC, 10)?;
    let mut server_net = network(&mut server_cable, SERVER_MAC, 20)?;
    server_net.set_ip_addrs(&[IpCidr::new(IpAddress::Ipv4(SERVER_IP), 24)?])?;

    let server_socket = server_net.bind_udp(67)?;
    // A bootstrap socket sends from 0.0.0.0 to the broadcast address.
    let client_socket = client_net.bind_udp(68)?;
    let client_socket = client_net.start_bootstrap(client_socket)?;

    let pools = [server::Pool {
        network: Ipv4Address::new(192, 0, 2, 0).to_bits(),
        mask: 0xffff_ff00,
        server_address: SERVER_IP.to_bits(),
        first: Ipv4Address::new(192, 0, 2, 10).to_bits(),
        last: Ipv4Address::new(192, 0, 2, 20).to_bits(),
        authority: server::Authority::Extends,
        renewal_time: None,
        rebinding_time: None,
    }];
    let mut server = server_engine(&pools)?;
    let mut client = client_engine()?;
    client.command(&Draw, dhcp::Command::Boot(None));

    // Each turn is 100 ms of the program's clock, 10 s in all.
    for turn in 0..100 {
        let now = Instant::from_millis(turn * 100);
        client.tick(&Draw, 100);
        server.tick(100);
        drive_client(&mut client, &mut client_net, &client_socket)?;
        client_net.poll(now, &mut client_cable);
        server_net.poll(now, &mut server_cable);
        drive_server(&mut server, &mut server_net, &server_socket)?;
        server_net.poll(now, &mut server_cable);
        client_net.poll(now, &mut client_cable);
        let answer = client_net
            .udp_mut(&client_socket)
            .recv_from_with(|data, _from| data.to_vec());
        if let Ok(data) = answer {
            let message = dhcp::Received::new(data).ok_or("not a DHCP message")?;
            client.receive(&Draw, message);
        }
        drive_client(&mut client, &mut client_net, &client_socket)?;
        if client.address().is_some() {
            // Back to an ordinary socket now that there is an address.
            let socket = client_net.end_bootstrap(client_socket)?;
            client_net.close(socket)?;
            return Ok(());
        }
    }
    Err("no address after 10 s".into())
}
