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
use fictionet::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
use fictionet::net::LinkSources;
use fictionet::net::phy::{Loopback, Medium};
use fictionet::net::time::Instant;
use fictionet::net::wire::{HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet::net::{Config, Error, Net};

fn main() -> Result<(), Error> {
    let mut device = Loopback::new(Medium::Ip);
    // Fixed here. A real program draws each from a secure random source.
    let config = Config::new(
        HardwareAddress::Ip,
        IsnKey::new([1; 32]),
        PortSource::new([2; 32]),
        LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
        Ipv4IdKey::new([5; 32]),
    )
    .udp_ports(UdpPortSource::new([6; 32]));
    // Two UDP sockets, each with room for 4 datagrams in 2048 bytes.
    let mut net = Net::builder(config).udp(2, 4, 2048).build(&mut device, Instant::ZERO)?;
    let address = IpAddress::v4(10, 0, 0, 1);
    net.set_ip_addrs(&[IpCidr::new(address, 24)?])?;

    let server = net.bind_udp(7000)?;
    let client = net.bind_udp(0)?; // 0: any free port
    net.udp_mut(&client).send_to(b"hello", IpEndpoint::new(address, 7000))?;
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

The feature `rustls` adds `fictionet::tls_rustls`. For a target without a heap,
use `fictionet-net` with `default-features = false`.
