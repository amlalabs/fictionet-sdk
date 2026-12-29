//! Two hosts joined by `fictionet::wire`, copied with `clone` while a packet is on
//! its way. Both copies then deliver the same bytes at the same times.
//!
//! ```sh
//! cargo run -p fictionet --example two_hosts
//! ```

use fictionet::net::address::HardwareAddress;
use fictionet::net::phy::{Device, DeviceCapabilities, Medium};
use fictionet::net::socket::LocalPort;
use fictionet::net::time::Instant;
use fictionet::net::{Error, Limits, Net, OwnedNet, Secrets};
use fictionet::wire::{Config, Due, Lane, Link, Memory, Network, Node, Setup, Size, Tables};
use fictionet::{Address, Cidr, Time};
use std::collections::VecDeque;
use std::{iter, mem, ops::Range};

fn main() -> Result<(), Error> {
    let mut world = World::new()?;
    let mut listener = world.hosts[0].net.listen(80)?;
    let client = &mut world.hosts[1].net;
    let stream = client.connect((address(0), 80), LocalPort::Any)?;
    client.tcp_mut(&stream).send(b"hello")?;
    world.run(0..50); // The connection is open, and "hello" is on its way.

    let mut copy = world.clone();
    let packets = world.run(50..100);
    assert_eq!(packets, copy.run(50..100)); // The same bytes at the same times.

    // The connection goes on in the copy.
    let server = &mut copy.hosts[0].net;
    let stream = server.accept(&mut listener)?.expect("the client connected");
    let mut text = [0; 64];
    let n = server.tcp_mut(&stream).recv(&mut text)?;
    println!("{}", String::from_utf8_lossy(&text[..n])); // hello
    Ok(())
}

/// Two hosts and the network between them.
#[derive(Clone)]
struct World {
    hosts: Vec<Host>,
    wire: Network<Arrays>,
}

#[derive(Clone)]
struct Host {
    net: OwnedNet,
    device: Queues,
}

const fn address(host: u8) -> Address {
    Address::V4([10, 0, 0, host + 1])
}

impl World {
    fn new() -> Result<Self, Error> {
        let wire = wire().expect("room for two hosts");
        Ok(Self {
            hosts: vec![Host::new(0)?, Host::new(1)?],
            wire,
        })
    }

    /// Runs from one millisecond to another. Gives every packet that arrived, and when.
    fn run(&mut self, time: Range<u32>) -> Vec<(u32, Vec<u8>)> {
        let mut arrived = Vec::new();
        for ms in time {
            for (n, host) in self.hosts.iter_mut().enumerate() {
                host.net
                    .poll(Instant::from_millis(ms.into()), &mut host.device);
                let link = self.wire.at(n);
                link.step(
                    Time(ms.into()),
                    &mut host.device.leaving.drain(..),
                    &mut |_| {},
                );
                while let Some(delivery) = link.delivery() {
                    arrived.push((ms, delivery.packet.clone()));
                    host.device.arriving.push_back(delivery.packet);
                }
            }
        }
        arrived
    }
}

impl Host {
    fn new(host: u8) -> Result<Self, Error> {
        let mut device = Queues::default();
        let secret = |purpose: u8| [16 * host + purpose; 32];
        let secrets = Secrets {
            tcp_sequence_numbers: secret(1),
            tcp_ports: secret(2),
            udp_ports: secret(3),
            ipv4_identifications: secret(4),
            neighbor_times: secret(5),
            duplicate_address_nonces: secret(6),
        };
        let mut net = Net::builder(HardwareAddress::Ip, secrets, Limits::new().tcp_sockets(2))
            .build(&mut device, Instant::ZERO)?;
        net.set_ip_addrs(&[Cidr::new(address(host), 24)?])?;
        Ok(Self { net, device })
    }
}

/// The packets that wait for a host, and those it sends.
#[derive(Clone, Default)]
struct Queues {
    arriving: VecDeque<Vec<u8>>,
    writing: Vec<u8>,
    leaving: Vec<Vec<u8>>,
}

impl Device for Queues {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            loopback: false,
        }
    }
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.arriving.front().map(Vec::as_slice)
    }
    fn release(&mut self) {
        self.arriving.pop_front();
    }
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.writing = vec![0; len];
        Some(&mut self.writing)
    }
    fn send(&mut self) {
        self.leaving.push(mem::take(&mut self.writing));
    }
}

/// Room for two hosts, and for 64 packets on the way to each.
const SIZE: Size = Size::of(2, 2, 0).unwrap();
const LINK: Link = Link {
    delay: 10,
    holds: 64,
};

#[derive(Clone)]
struct Arrays;

impl Memory for Arrays {
    type Packet = Vec<u8>;
    type Links = [Link; 2];
    type Gateways = [bool; 2];
    type Routes = [(Cidr, usize); 2];
    type Nodes = [Node; SIZE.v4_nodes];
    type Rows = Vec<Option<Due<Vec<u8>>>>;
    type Lanes = [Lane<Self::Rows>; 2];
    type Order = [usize; 2];
    type Places = [Option<usize>; 2];
    type Times = [Option<u128>; 2];
}

/// Each host on a link that delays what it carries by 10 ms.
fn wire() -> Option<Network<Arrays>> {
    let mut config = Config::new(Setup {
        links: [LINK; 2],
        gateways: [false; 2],
        routes: [(Cidr::ANY_V4, 0); 2],
        v4: [Node::LEAF; SIZE.v4_nodes],
        v6: [Node::LEAF; SIZE.v4_nodes],
    })?;
    for host in 0..2 {
        let port = config.attach(LINK)?;
        config.route(Cidr::new(address(host), 32).ok()?, port);
    }
    let lane = || Lane::new(iter::repeat_with(|| None).take(LINK.holds).collect());
    let tables = Tables {
        lanes: [lane(), lane()],
        order: [0; 2],
        places: [None; 2],
        times: [None; 2],
    };
    Network::new(config, tables)
}

#[test]
fn both_copies_run_the_same() -> Result<(), Error> {
    main()
}
