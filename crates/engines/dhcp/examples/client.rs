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

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_engine_dhcp as dhcp;
use fictionet_engine_dhcp::server;
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use fictionet_net::error::{BuildError, UdpRecvError};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{AcquiringOwnedNet, BootstrapSocket, Net, Secrets, UdpSocket};
use fictionet_proto_dhcp::dhcp as wire;

const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);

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
) -> Result<AcquiringOwnedNet, BuildError> {
    let secrets = Secrets {
        tcp_sequence_numbers: [seed; 32],
        tcp_ports: [seed + 1; 32],
        udp_ports: [seed + 4; 32],
        ipv4_identifications: [seed + 4; 32],
        neighbor_times: [seed + 2; 32],
        duplicate_address_nonces: [seed + 3; 32],
    };
    // `acquiring`: a UDP socket may be used before there is an address.
    Net::builder(HardwareAddress::Ethernet(mac), secrets)
        .udp_capacity(1)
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

type Client = dhcp::Client<Vec<u8>, dhcp::Owned>;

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
    let config = server::Config {
        pools,
        values: &[],
        explicit: &[],
        clients: &[],
        classes: &[],
        subnets: &[],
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
    while let Some(output) = client.give(&Draw) {
        match output {
            dhcp::Output::Send(send) => {
                // Every message of a first lease is a broadcast.
                assert_eq!(send.destination, dhcp::BROADCAST);
                let mut message = [0; dhcp::MAX_SEND];
                let len = client
                    .encode(&send, &mut message)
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
                client.take_above(
                    &Draw,
                    dhcp::Application::Probe(address, dhcp::ProbeResult::Clear),
                );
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
                let address = Address::from(Ipv4Address::from_bits(lease.address));
                net.set_ip_addrs(&[Cidr::new(address, prefix)?])?;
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
        Err(UdpRecvError::WouldBlock) => return Ok(()),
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
    net.learn_neighbor(address, CLIENT_MAC);
    let to = Endpoint::new(Address::from(address), dest.port);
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
    server_net.set_ip_addrs(&[Cidr::new(Address::from(SERVER_IP), 24)?])?;

    let server_socket = server_net.bind_udp(67, UDP, UdpOptions::new())?;
    // A bootstrap socket sends from 0.0.0.0 to the broadcast address.
    let client_socket = client_net.bind_udp(68, UDP, UdpOptions::new())?;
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
    let limits = dhcp::Limits {
        offers: 2,
        outputs: 8,
    };
    let mut client = dhcp::Client::builder(dhcp::Hardware::Ethernet(CLIENT_MAC.0), limits)
        .hears_unicast_unconfigured(true)
        .request_list(&[1]) // the subnet mask
        .build(fictionet_core::Time(0))?;
    client.take_above(&Draw, dhcp::Application::Command(dhcp::Command::Boot(None)));

    // Each turn is 100 ms of the program's clock, 10 s in all.
    for turn in 1..=100 {
        let time = fictionet_core::Time(turn * 100);
        let now = Instant::from_millis(time.0 as i64);
        assert!(client.step(time, &Draw));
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
            client
                .take_below(time, &Draw, message)
                .map_err(|_| "server reply not taken")?;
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
