//! TCP over IPv6: one line from a client to a server, on one network over a
//! loopback device. The calls are the same as for IPv4; only the addresses
//! differ.
//!
//! ```sh
//! cargo run -p fictionet-net --example ipv6
//! ```

use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::{HardwareAddress, Ipv6Address};
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::{Error, Net, Secrets};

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
    let mut net = Net::builder(HardwareAddress::Ip, secrets)
        .tcp_capacity(3)
        .build(&mut device, Time::ZERO)?;
    // A unique local address (RFC 4193).
    let address = Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, 1));
    net.set_ip_addrs(&[Cidr::new(address, 64)?])?;

    let mut listener = net.listen(80, 1, TcpBuffers::new(), TcpOptions::new())?;
    let client = net.connect(
        Endpoint::new(address, 80),
        LocalPort::Any,
        TcpBuffers::new(),
        TcpOptions::new(),
    )?;
    // It goes out once the connection is open.
    net.tcp_mut(&client).send(b"hello over IPv6")?;
    let mut server = None;
    let start = std::time::Instant::now();
    for _ in 0..1000 {
        net.poll(Time::ZERO + start.elapsed(), &mut device);
        if server.is_none() {
            server = net.accept(&mut listener)?;
        }
        let Some(stream) = &server else { continue };
        let status = net.tcp(stream).status()?;
        let Some(remote) = status.remote else {
            continue;
        };
        if status.can_recv {
            net.tcp_mut(stream).recv_with(|data| {
                let text = String::from_utf8_lossy(data);
                println!("server got {text:?} from {remote}");
                (data.len(), ())
            })?;
            return Ok(());
        }
    }
    panic!("nothing arrived");
}
