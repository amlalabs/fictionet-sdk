//! Several connections at once on one port. Four clients connect together,
//! each sends its own name, and the server greets each one. All are on one
//! network over a loopback device.
//!
//! A listener takes one connection at a time, and with no cookie key a
//! client that connects while it is busy is reset. So a server that expects
//! several clients at once listens on the port several times, as with
//! smoltcp.
//!
//! ```sh
//! cargo run -p fictionet-net --example many_connections
//! ```

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::time::Instant;
use fictionet_net::{Error, Limits, Net, OwnedNet, Secrets, TcpStream};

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
    // Every listener and every connection takes one TCP socket: here four
    // listeners, the four connections they take, and four clients.
    let limits = Limits::new()
        .tcp_sockets(12)
        .tcp_receive_bytes(1024)
        .tcp_send_bytes(1024);
    let mut net =
        Net::builder(HardwareAddress::Ip, secrets, limits).build(&mut device, Instant::ZERO)?;
    let address = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(address, 24)?])?;

    let mut listeners = Vec::new();
    for _ in NAMES {
        listeners.push(net.listen(7)?);
    }
    // The clients, each with whether it has sent and whether it was greeted.
    let mut clients = Vec::new();
    for name in NAMES {
        let stream = net.connect(Endpoint::new(address, 7), LocalPort::Any)?;
        clients.push((name, stream, false, false));
    }
    let mut served = Vec::new();

    for ms in 0..1000 {
        net.poll(Instant::from_millis(ms), &mut device);
        for listener in &mut listeners {
            if let Some(stream) = net.accept(listener)? {
                served.push(stream);
            }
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
                "{} connections served on port 7, after {ms} ms",
                served.len()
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
