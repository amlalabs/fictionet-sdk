//! Forks a network in the middle of a conversation: `clone` copies it, with
//! its open connection, and each copy goes on by itself.
//!
//! ```sh
//! cargo run -p fictionet --example fork
//! ```

use fictionet::net::address::HardwareAddress;
use fictionet::net::phy::{Loopback, Medium};
use fictionet::net::socket::LocalPort;
use fictionet::net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet::net::time::Instant;
use fictionet::net::{Error, Net, OwnedNet, Secrets, TcpStream};
use fictionet::{Address, Cidr, Endpoint};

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
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [5; 32],
        ipv4_identifications: [6; 32],
        neighbor_times: [3; 32],
        duplicate_address_nonces: [4; 32],
    };
    let mut wire = Loopback::new(Medium::Ip);
    let mut net = Net::builder(HardwareAddress::Ip, secrets)
        .tcp_capacity(3)
        .build(&mut wire, Instant::ZERO)?;
    let host = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(host, 24)?])?;

    // A server asks its client a question.
    let mut listener = net.listen(80, 1, TcpBuffers::new(), TcpOptions::new())?;
    let client = net.connect(
        Endpoint::new(host, 80),
        LocalPort::Any,
        TcpBuffers::new(),
        TcpOptions::new(),
    )?;
    run(&mut net, &mut wire, 0, &client)?;
    let server = net.accept(&mut listener)?.expect("the client connected");
    net.tcp_mut(&server).send(b"Red or blue?")?;
    let question = run(&mut net, &mut wire, 100, &client)?;
    assert_eq!(question, "Red or blue?");
    println!("server: {question}");

    // The fork: the network and the packets on the wire. The handles name
    // the same sockets in both.
    let mut fork = net.clone();
    let mut fork_wire = wire.clone();

    // One connection, two answers. Neither copy sees the other's.
    net.tcp_mut(&client).send(b"Red.")?;
    fork.tcp_mut(&client).send(b"Blue.")?;
    let original = run(&mut net, &mut wire, 200, &server)?;
    let copy = run(&mut fork, &mut fork_wire, 200, &server)?;
    assert_eq!(original, "Red.");
    assert_eq!(copy, "Blue.");
    println!("client: {original}");
    println!("client, in the fork: {copy}");
    Ok(())
}

#[test]
fn each_copy_gets_its_own_answer() -> Result<(), Error> {
    main()
}
