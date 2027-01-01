//! Several connections at once on one port. Four clients connect together,
//! each sends its own name, and the server greets each one. All are on one
//! network over a loopback device.
//!
//! The backlog of the listener says how many clients can wait until the server
//! accepts them. One that comes when so many wait is refused.
//!
//! ```sh
//! cargo run -p fictionet-net --example many_connections
//! ```

use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::{Error, Net, OwnedNet, Secrets, TcpStream};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(1024).send_bytes(1024);

const NAMES: [&str; 4] = ["ada", "grace", "alan", "edsger"];

fn main() -> Result<(), Error> {
    let mut device = Loopback::new(Medium::Ip);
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
    // The listener takes a TCP socket for each client that can wait, and each
    // connection takes one: here four, the four it hands over, and four clients.
    let mut net = Net::builder(HardwareAddress::Ip, secrets)
        .tcp_capacity(12)
        .build(&mut device, Time::ZERO)?;
    let address = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(address, 24)?])?;

    let mut listener = net.listen(7, NAMES.len(), TCP, TcpOptions::new())?;
    // The clients, each with whether it has sent and whether it was greeted.
    let mut clients = Vec::new();
    for name in NAMES {
        let stream = net.connect(
            Endpoint::new(address, 7),
            LocalPort::Any,
            TCP,
            TcpOptions::new(),
        )?;
        clients.push((name, stream, false, false));
    }
    let mut served = Vec::new();

    let start = std::time::Instant::now();
    for _ in 0..1000 {
        let now = Time::ZERO + start.elapsed();
        net.poll(now, &mut device);
        while let Some(stream) = net.accept(&mut listener)? {
            served.push(stream);
        }
        for stream in &served {
            greet(&mut net, stream)?;
        }
        for (name, stream, sent, greeted) in &mut clients {
            if !*sent && net.tcp(stream).status()?.may_send {
                net.tcp_mut(stream).send_with(|out| {
                    out[..name.len()].copy_from_slice(name.as_bytes());
                    (name.len(), ())
                })?;
                *sent = true;
            }
            if net.tcp(stream).status()?.can_recv {
                net.tcp_mut(stream).recv_with(|data| {
                    println!("{name} got {:?}", String::from_utf8_lossy(data));
                    (data.len(), ())
                })?;
                *greeted = true;
            }
        }
        if clients.iter().all(|c| c.3) {
            println!(
                "{} connections served on port 7, after {} ms",
                served.len(),
                now.as_millis()
            );
            return Ok(());
        }
    }
    panic!("not every client was greeted");
}

/// Answers a connection that has sent its name.
fn greet(net: &mut OwnedNet, stream: &TcpStream) -> Result<(), Error> {
    if !net.tcp(stream).status()?.can_recv {
        return Ok(());
    }
    let mut tcp = net.tcp_mut(stream);
    let mut reply = *b"hello, ..........";
    let len = tcp.recv_with(|name| {
        let n = name.len().min(reply.len() - 7);
        reply[7..7 + n].copy_from_slice(&name[..n]);
        (name.len(), 7 + n)
    })?;
    tcp.send_with(|out| {
        out[..len].copy_from_slice(&reply[..len]);
        (len, ())
    })?;
    Ok(())
}
