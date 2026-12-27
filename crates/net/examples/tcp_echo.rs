//! A TCP echo server and its client, on one network over a loopback device.
//!
//! The client sends 64 KiB through buffers of 4 KiB, so both buffers fill
//! and wrap many times. Every send and receive works on the socket's own
//! buffer.
//!
//! ```sh
//! cargo run -p fictionet-net --example tcp_echo
//! ```

use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource};
use fictionet_net::LinkSources;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Config, Error, Net, OwnedNet, TcpStream};

const TOTAL: usize = 64 * 1024;

fn main() -> Result<(), Error> {
    let mut device = Loopback::new(Medium::Ip);
    // Fixed so the output repeats. A real program reads each of these from
    // its platform's secure random source.
    let config = Config::new(
        HardwareAddress::Ip,
        IsnKey::new([1; 32]),
        PortSource::new([2; 32]),
        LinkSources {
            nd: NdSource::new([3; 32]),
            dad: DadSource::new([4; 32]),
        },
        Ipv4IdKey::new([6; 32]),
    );
    // Three TCP sockets: the listener, the connection it takes, the client.
    let mut net = Net::builder(config)
        .tcp(3, 4096, 4096)
        .build(&mut device, Instant::ZERO)?;
    let address = IpAddress::v4(10, 0, 0, 1);
    net.set_ip_addrs(&[IpCidr::new(address, 24)?])?;

    let mut listener = net.listen(7)?;
    let client = net.connect(IpEndpoint::new(address, 7), 0)?;
    let mut server = None;
    let (mut sent, mut echoed) = (0, 0);

    for ms in 0..60_000 {
        net.poll(Instant::from_millis(ms), &mut device);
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
            println!("done after {ms} ms of the program's clock");
            net.close(client)?;
            net.close(listener)?;
            if let Some(stream) = server {
                net.close(stream)?;
            }
            // Close does not send by itself: poll to send each side FIN.
            for later in ms + 1..ms + 100 {
                net.poll(Instant::from_millis(later), &mut device);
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
        Err(Error::WouldBlock) => return Ok(()), // The send buffer is full.
        Err(e) => return Err(e),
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
        Ok(n) => tcp.send_with(|out| {
            out[..n].copy_from_slice(&chunk[..n]);
            (n, ())
        }),
        Err(Error::WouldBlock) => Ok(()), // Nothing to read yet.
        Err(e) => Err(e),
    }
}

/// Byte `i` of the client's data.
const fn pattern(i: usize) -> u8 {
    (i % 251) as u8
}

/// Writes the next bytes straight into the send buffer: how many.
fn send_pattern(net: &mut OwnedNet, stream: &TcpStream, sent: usize) -> Result<usize, Error> {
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
        Err(Error::WouldBlock) => Ok(0),
        other => other,
    }
}

/// Reads the echo in the receive buffer and checks it: how many bytes.
fn check_pattern(net: &mut OwnedNet, stream: &TcpStream, seen: usize) -> Result<usize, Error> {
    let result = net.tcp_mut(stream).recv_with(|ready| {
        for (i, byte) in ready.iter().enumerate() {
            assert_eq!(*byte, pattern(seen + i), "byte {}", seen + i);
        }
        (ready.len(), ready.len())
    });
    match result {
        Err(Error::WouldBlock) => Ok(0),
        other => other,
    }
}
