//! See the packets. A device that wraps the loopback device prints each
//! packet and writes it to a capture file that Wireshark and tcpdump open.
//! The traffic is one TCP connection that carries one line.
//!
//! ```sh
//! cargo run -p fictionet-net --example frames -- frames.pcap
//! tcpdump -r frames.pcap
//! ```
//!
//! With no file name, the file is `fictionet-frames.pcap` in the system's
//! temporary folder.

use std::fs::File;
use std::io::Write;
use std::path::PathBuf;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Device, DeviceCapabilities, Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, Secrets};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(2048).send_bytes(2048);

/// A loopback device that records each packet as the network receives it.
struct Tap {
    inner: Loopback,
    capture: File,
    failed: Option<std::io::Error>,
}

impl Device for Tap {
    fn capabilities(&self) -> DeviceCapabilities {
        self.inner.capabilities()
    }

    fn receive(&mut self, now: Instant) -> Option<&[u8]> {
        let packet = self.inner.receive(now)?;
        print_packet(now, packet);
        if let Err(e) = write_record(&mut self.capture, now, packet) {
            self.failed = Some(e);
        }
        Some(packet)
    }

    fn release(&mut self) {
        self.inner.release();
    }

    fn transmit(&mut self, now: Instant, len: usize) -> Option<&mut [u8]> {
        self.inner.transmit(now, len)
    }

    fn send(&mut self) {
        self.inner.send();
    }
}

/// The pcap file header: version 2.4, packets that start at the IP header.
fn write_header(out: &mut File) -> std::io::Result<()> {
    out.write_all(&0xa1b2_c3d4_u32.to_le_bytes())?;
    out.write_all(&2_u16.to_le_bytes())?;
    out.write_all(&4_u16.to_le_bytes())?;
    out.write_all(&[0; 8])?;
    out.write_all(&65_535_u32.to_le_bytes())?;
    out.write_all(&101_u32.to_le_bytes())
}

/// One pcap record: the time, the length twice, the packet.
fn write_record(out: &mut File, now: Instant, packet: &[u8]) -> std::io::Result<()> {
    let micros = now.total_micros();
    let len = packet.len() as u32;
    out.write_all(&((micros / 1_000_000) as u32).to_le_bytes())?;
    out.write_all(&((micros % 1_000_000) as u32).to_le_bytes())?;
    out.write_all(&len.to_le_bytes())?;
    out.write_all(&len.to_le_bytes())?;
    out.write_all(packet)
}

/// One line for an IPv4 TCP packet: ports, flags and payload length.
fn print_packet(now: Instant, packet: &[u8]) {
    let ms = now.total_micros() / 1000;
    let ip_header = usize::from(packet[0] & 0x0f) * 4;
    let tcp = &packet[ip_header..];
    let port = |at: usize| u16::from_be_bytes([tcp[at], tcp[at + 1]]);
    let flags: Vec<&str> = [(2, "SYN"), (16, "ACK"), (8, "PSH"), (1, "FIN"), (4, "RST")]
        .iter()
        .filter(|(bit, _)| tcp[13] & bit != 0)
        .map(|&(_, name)| name)
        .collect();
    let payload = tcp.len() - usize::from(tcp[12] >> 4) * 4;
    println!(
        "{ms:4} ms  {:5} -> {:5}  {:11}  {payload} bytes of data",
        port(0),
        port(2),
        flags.join(",")
    );
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::args_os().nth(1).map_or_else(
        || std::env::temp_dir().join("fictionet-frames.pcap"),
        PathBuf::from,
    );
    let mut capture = File::create(&path)?;
    write_header(&mut capture)?;
    let mut device = Tap {
        inner: Loopback::new(Medium::Ip),
        capture,
        failed: None,
    };
    run(&mut device)?;
    if let Some(e) = device.failed {
        return Err(e.into());
    }
    println!("wrote {}", path.display());
    Ok(())
}

/// A client connects, sends a line and closes; the server reads it and
/// closes too.
fn run(device: &mut Tap) -> Result<(), fictionet_net::Error> {
    // Fixed so the output repeats. A real program reads each of these from
    // its platform's secure random source.
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [5; 32],
        ipv4_identifications: [6; 32],
        neighbor_times: [3; 32],
        duplicate_address_nonces: [4; 32],
    };
    let mut net = Net::builder(HardwareAddress::Ip, secrets)
        .tcp_capacity(3)
        .build(device, Instant::ZERO)?;
    let address = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(address, 24)?])?;

    let mut listener = net.listen(7, 1, TCP, TcpOptions::new())?;
    let client = net.connect(
        Endpoint::new(address, 7),
        LocalPort::Any,
        TCP,
        TcpOptions::new(),
    )?;
    let (mut server, mut sent, mut closed) = (None, false, false);
    for ms in 0..1000 {
        net.poll(Instant::from_millis(ms), device);
        if server.is_none() {
            server = net.accept(&mut listener)?;
        }
        if !sent && net.tcp(&client).status()?.may_send {
            net.tcp_mut(&client).send_with(|out| {
                out[..6].copy_from_slice(b"hello\n");
                (6, ())
            })?;
            net.tcp_mut(&client).shutdown()?;
            sent = true;
        }
        let Some(stream) = &server else { continue };
        if !closed && net.tcp(stream).status()?.can_recv {
            net.tcp_mut(stream).recv_with(|data| (data.len(), ()))?;
            net.tcp_mut(stream).shutdown()?;
            closed = true;
        }
    }
    net.close(client)?;
    net.close(listener)?;
    if let Some(stream) = server {
        net.close(stream)?;
    }
    Ok(())
}
