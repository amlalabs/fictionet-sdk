//! A TCP echo server and its client, on one network over a loopback device.
//!
//! The client sends 64 KiB through buffers of 4 KiB, so both buffers fill
//! and wrap many times. Every send and receive works on the socket's own
//! buffer.
//!
//! ```sh
//! cargo run -p fictionet-net --example tcp_echo
//! ```

use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::{RecvError, SendError};
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::{Error, Net, OwnedNet, Secrets, TcpStream};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);

const TOTAL: usize = 64 * 1024;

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
    // Three TCP sockets: the listener, the connection it takes, the client.
    let mut net = Net::builder(HardwareAddress::Ip, secrets)
        .tcp_capacity(3)
        .build(&mut device, Time::ZERO)?;
    let address = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(address, 24)?])?;

    let mut listener = net.listen(7, 1, TCP, TcpOptions::new())?;
    let client = net.connect(
        Endpoint::new(address, 7),
        LocalPort::Any,
        TCP,
        TcpOptions::new(),
    )?;
    let mut server = None;
    let (mut sent, mut echoed) = (0, 0);

    let start = std::time::Instant::now();
    for _ in 0..60_000 {
        let now = Time::ZERO + start.elapsed();
        net.poll(now, &mut device);
        if server.is_none() {
            server = net.accept(&mut listener)?;
        }
        if let Some(stream) = &server {
            echo(&mut net, stream)?;
        }
        if net.tcp(&client).status()?.may_send {
            sent += send_pattern(&mut net, &client, sent)?;
            echoed += check_pattern(&mut net, &client, echoed)?;
        }
        if echoed == TOTAL {
            println!("client sent {sent} bytes and read the same {echoed} back");
            println!("done after {} ms", now.as_millis());
            net.close(client)?;
            net.close(listener)?;
            if let Some(stream) = server {
                net.close(stream)?;
            }
            // Close does not send by itself: poll to send each side FIN.
            for _ in 0..100 {
                net.poll(Time::ZERO + start.elapsed(), &mut device);
            }
            return Ok(());
        }
    }
    panic!("only {echoed} of {TOTAL} bytes came back");
}

/// The server: takes no more from the receive buffer than the send buffer
/// has room for, so nothing is lost when the client reads slowly.
fn echo(net: &mut OwnedNet, stream: &TcpStream) -> Result<(), Error> {
    let mut tcp = net.tcp_mut(stream);
    let room = match tcp.reserve() {
        Ok(room) => room.len(),
        Err(SendError::WouldBlock) => return Ok(()), // The send buffer is full.
        Err(e) => return Err(e.into()),
    };
    // No call lends both buffers of a connection at once, so the echoed
    // bytes pass through a small buffer of the server's own.
    let mut chunk = [0; 1024];
    let taken = tcp.recv_with(|ready| {
        let n = ready.len().min(room).min(chunk.len());
        chunk[..n].copy_from_slice(&ready[..n]);
        (n, n)
    });
    match taken {
        Ok(n) => Ok(tcp.send_with(|out| {
            out[..n].copy_from_slice(&chunk[..n]);
            (n, ())
        })?),
        Err(RecvError::WouldBlock) => Ok(()), // Nothing to read yet.
        Err(e) => Err(e.into()),
    }
}

/// Byte `i` of the client's data.
const fn pattern(i: usize) -> u8 {
    (i % 251) as u8
}

/// Writes the next bytes straight into the send buffer: how many.
fn send_pattern(net: &mut OwnedNet, stream: &TcpStream, sent: usize) -> Result<usize, SendError> {
    if sent == TOTAL {
        return Ok(0);
    }
    let result = net.tcp_mut(stream).send_with(|out| {
        let n = out.len().min(TOTAL - sent);
        for (i, byte) in out[..n].iter_mut().enumerate() {
            *byte = pattern(sent + i);
        }
        (n, n)
    });
    match result {
        Err(SendError::WouldBlock) => Ok(0),
        other => other,
    }
}

/// Reads the echo in the receive buffer and checks it: how many bytes.
fn check_pattern(net: &mut OwnedNet, stream: &TcpStream, seen: usize) -> Result<usize, RecvError> {
    let result = net.tcp_mut(stream).recv_with(|ready| {
        for (i, byte) in ready.iter().enumerate() {
            assert_eq!(*byte, pattern(seen + i), "byte {}", seen + i);
        }
        (ready.len(), ready.len())
    });
    match result {
        Err(RecvError::WouldBlock) => Ok(0),
        other => other,
    }
}
