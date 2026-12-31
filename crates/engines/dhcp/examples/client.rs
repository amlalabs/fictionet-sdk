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
                assert_eq!(send.destination, Ipv4Address::BROADCAST);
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
                let address = Address::from(lease.address);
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
    server: &mut server::Server<server::Owned>,
    net: &mut AcquiringOwnedNet,
    socket: &UdpSocket,
) -> Result<(), Box<dyn Error>> {
    let mut reply = [0; server::REPLY_BYTES_MAX];
    let request = net
        .udp_mut(socket)
        .recv_from_with(|data, _from| server.receive(data, SERVER_IP, &mut reply));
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
    let address = dest.destination;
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
        network: Cidr::new(Address::from(SERVER_IP), 24)?,
        server_address: SERVER_IP,
        first: Ipv4Address::new(192, 0, 2, 10),
        last: Ipv4Address::new(192, 0, 2, 20),
        authority: server::Authority::Extends,
        renewal_time: None,
        rebinding_time: None,
    }];
    let limits = server::Limits {
        leases: 11,
        offers: 11,
        declined: 2,
    };
    let mut server = server::Server::builder(limits, &pools)
        .unicasts_unconfigured(true)
        .build(fictionet_core::Time(0))?;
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
