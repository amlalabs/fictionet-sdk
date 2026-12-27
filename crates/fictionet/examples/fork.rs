//! Forks a network in the middle of a conversation: `clone` copies it, with
//! its open connection, and each copy goes on by itself.
//!
//! ```sh
//! cargo run -p fictionet --example fork
//! ```

use fictionet::net::iface::{DadSource, Ipv4IdKey, IsnKey, LinkSources, NdSource, PortSource};
use fictionet::net::phy::{Loopback, Medium};
use fictionet::net::time::Instant;
use fictionet::net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet::net::{Config, Error, Net, OwnedNet, TcpStream};

/// Polls `net` for 100 ms from `start`, and gives what `reader` then reads.
fn run(
    net: &mut OwnedNet,
    wire: &mut Loopback,
    start: i64,
    reader: &TcpStream,
) -> Result<String, Error> {
    for ms in start..start + 100 {
        net.poll(Instant::from_millis(ms), wire);
    }
    let mut text = [0; 100];
    let n = net.tcp_mut(reader).recv(&mut text)?;
    Ok(String::from_utf8_lossy(&text[..n]).into_owned())
}

fn main() -> Result<(), Error> {
    // A real program draws these from its platform's secure randomness.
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
    let mut wire = Loopback::new(Medium::Ip);
    let mut net = Net::builder(config)
        .tcp(3, 4096, 4096)
        .build(&mut wire, Instant::ZERO)?;
    let host = IpAddress::v4(10, 0, 0, 1);
    net.set_ip_addrs(&[IpCidr::new(host, 24)?])?;

    // A server asks its client a question.
    let mut listener = net.listen(80)?;
    let client = net.connect(IpEndpoint::new(host, 80), 0)?;
    run(&mut net, &mut wire, 0, &client)?;
    let server = net.accept(&mut listener)?.expect("the client connected");
    net.tcp_mut(&server).send(b"Red or blue?")?;
    println!("server: {}", run(&mut net, &mut wire, 100, &client)?);

    // The fork: the network and the packets on the wire. The handles name
    // the same sockets in both.
    let mut fork = net.clone();
    let mut fork_wire = wire.clone();

    // One connection, two answers. Neither copy sees the other's.
    net.tcp_mut(&client).send(b"Red.")?;
    fork.tcp_mut(&client).send(b"Blue.")?;
    println!("client: {}", run(&mut net, &mut wire, 200, &server)?);
    println!(
        "client, in the fork: {}",
        run(&mut fork, &mut fork_wire, 200, &server)?
    );
    Ok(())
}
