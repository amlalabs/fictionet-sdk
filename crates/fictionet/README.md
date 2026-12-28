# fictionet

One crate with all of Fictionet: the TCP/IP stack, the router, the protocols
and the simulated network.

```toml
[dependencies]
fictionet = { git = "https://github.com/amlalabs/fictionet-sdk" }
```

This program sends a UDP datagram from one socket to another on one network.
It is whole: paste it into `src/main.rs` and run it.

```rust
use fictionet::net::phy::{Loopback, Medium};
use fictionet::net::time::Instant;
use fictionet::{Address, Cidr};
use fictionet::net::socket::{Endpoint, LocalPort};
use fictionet::net::wire::HardwareAddress;
use fictionet::net::{Error, Limits, Net, Secrets};

fn main() -> Result<(), Error> {
    let mut device = Loopback::new(Medium::Ip);
    // Fixed here. A real program draws each from a secure random source.
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [3; 32],
        ipv4_identifications: [4; 32],
        neighbor_times: [5; 32],
        duplicate_address_nonces: [6; 32],
    };
    // Two UDP sockets.
    let limits = Limits::new().udp_sockets(2);
    let mut net = Net::builder(HardwareAddress::Ip, secrets, limits).build(&mut device, Instant::ZERO)?;
    let address = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(address, 24)?])?;

    let server = net.bind_udp(7000)?;
    let client = net.bind_udp(LocalPort::Any)?;
    net.udp_mut(&client).send_to(b"hello", Endpoint::new(address, 7000))?;
    net.poll(Instant::ZERO, &mut device); // sends it
    net.poll(Instant::ZERO, &mut device); // receives it

    let mut data = [0; 64];
    let (n, from) = net.udp_mut(&server).recv_from(&mut data)?;
    println!("{} from {from}", String::from_utf8_lossy(&data[..n]));
    Ok(())
}
```

`cargo run -p fictionet --example fork` copies a network with an open
connection and lets each copy go its own way.

The feature `rustls` adds `fictionet::tls_rustls`. With
`default-features = false` the crate needs no standard library and no heap;
`crypto`, the HTTP and SSH engines, and the HTTP/1, HPACK, QPACK and JOSE
messages are left out then.
