//! TCP over IPv6 on Ethernet, between two hosts on one cable, with the clock of the
//! machine.
//!
//! A new IPv6 address can't be used at once. The host first asks on the cable whether
//! another has it, which takes about a second (RFC 4862). Until then
//! `source_address` is `None` and `connect` answers `Unaddressable`.
//!
//! ```sh
//! cargo run -p fictionet-net --example ipv6_ethernet
//! ```

use fictionet_core::{Address, Cidr};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::{Device, DeviceCapabilities, Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::{Net, OwnedNet, Secrets};
use std::error::Error;

fn main() -> Result<(), Box<dyn Error>> {
    let mut cable = Cable::new();
    let mut client = host(1, &mut cable)?;
    let mut server = host(2, &mut cable)?;
    let (buffers, options) = (TcpBuffers::new(), TcpOptions::new());
    let mut listener = server.listen(80, 1, buffers, options)?;
    let mut sending = None;
    let mut receiving = None;

    let start = std::time::Instant::now();
    loop {
        let now = Instant::from_micros(i64::try_from(start.elapsed().as_micros())?);
        client.poll(now, &mut cable);
        cable.turn();
        server.poll(now, &mut cable);
        cable.turn();

        // The client's address can be used from here on.
        if sending.is_none() && client.source_address(address(2)).is_some() {
            println!("connecting after {} ms", now.total_millis());
            let stream = client.connect((address(2), 80), LocalPort::Any, buffers, options)?;
            client.tcp_mut(&stream).send(b"hello over Ethernet")?;
            sending = Some(stream);
        }
        if receiving.is_none() {
            receiving = server.accept(&mut listener)?;
        }
        if let Some(stream) = &receiving
            && server.tcp(stream).status()?.can_recv
        {
            let mut text = [0; 64];
            let n = server.tcp_mut(stream).recv(&mut text)?;
            println!("server got {:?}", String::from_utf8_lossy(&text[..n]));
            return Ok(());
        }

        if cable.is_empty() {
            let delays = [client.poll_delay(now), server.poll_delay(now)];
            let next = delays.into_iter().flatten().min();
            let sleep = next.unwrap_or(Duration::from_secs(1));
            std::thread::sleep(std::time::Duration::from_micros(sleep.total_micros()));
        }
    }
}

/// A unique local address (RFC 4193).
const fn address(host: u8) -> Address {
    Address::V6([0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, host])
}

fn host(number: u8, cable: &mut Cable) -> Result<OwnedNet, Box<dyn Error>> {
    let secrets = Secrets {
        tcp_sequence_numbers: random()?,
        tcp_ports: random()?,
        udp_ports: random()?,
        ipv4_identifications: random()?,
        neighbor_times: random()?,
        duplicate_address_nonces: random()?,
    };
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, number]));
    let mut net = Net::builder(hardware, secrets).build(cable, Instant::ZERO)?;
    net.set_ip_addrs(&[Cidr::new(address(number), 64)?])?;
    Ok(net)
}

fn random() -> Result<[u8; 32], getrandom::Error> {
    let mut bytes = [0; 32];
    getrandom::fill(&mut bytes)?;
    Ok(bytes)
}

/// One end of a cable: a queue of frames for each direction.
struct Cable {
    arriving: Loopback,
    leaving: Loopback,
}

impl Cable {
    fn new() -> Self {
        let queue = Loopback::new(Medium::Ethernet);
        Self {
            arriving: queue.clone(),
            leaving: queue,
        }
    }

    /// Goes to the other end: what left there arrives here.
    const fn turn(&mut self) {
        std::mem::swap(&mut self.arriving, &mut self.leaving);
    }

    fn is_empty(&self) -> bool {
        self.arriving.queued() == 0 && self.leaving.queued() == 0
    }
}

impl Device for Cable {
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            // An IP packet of 1500 bytes and the 14 bytes of Ethernet in front.
            max_transmission_unit: 1514,
            loopback: false,
        }
    }
    fn receive(&mut self, now: Instant) -> Option<&[u8]> {
        self.arriving.receive(now)
    }
    fn release(&mut self) {
        self.arriving.release();
    }
    fn transmit(&mut self, now: Instant, len: usize) -> Option<&mut [u8]> {
        self.leaving.transmit(now, len)
    }
    fn send(&mut self) {
        self.leaving.send();
    }
}
