# fictionet

Networks inside your program: TCP and UDP sockets that don't use the operating
system, a router, and the protocols that run over them.

```toml
[dependencies]
fictionet = { git = "https://github.com/amlalabs/fictionet-sdk" }
```

It needs Rust 1.100 or later.

This program sends a UDP datagram from one socket to another. Both are on one
network inside the program, so it runs anywhere:

```rust
use fictionet::net::phy::{Loopback, Medium};
use fictionet::Time;
use fictionet::net::socket::LocalPort;
use fictionet::net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet::net::{Error, Net, Secrets};
use fictionet::net::address::HardwareAddress;
use fictionet::{Address, Cidr};

fn main() -> Result<(), Error> {
    let mut device = Loopback::new(Medium::Ip);
    // Fixed so that the example is short. A real program draws each value from a
    // secure random source at every start: the page of `net` shows how.
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [3; 32],
        ipv4_identifications: [4; 32],
        neighbor_times: [5; 32],
        duplicate_address_nonces: [6; 32],
    };
    let mut net = Net::builder(HardwareAddress::Ip, secrets).build(&mut device, Time::ZERO)?;
    let address = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(address, 24)?])?;

    let (buffers, options) = (UdpBuffers::new(), UdpOptions::new());
    let server = net.bind_udp(7000, buffers, options)?;
    let client = net.bind_udp(LocalPort::Any, buffers, options)?;
    net.udp_mut(&client).send_to(b"hello", (address, 7000))?;
    net.poll(Time::ZERO, &mut device); // sends it
    net.poll(Time::ZERO, &mut device); // receives it

    let mut data = [0; 64];
    let (n, from) = net.udp_mut(&server).recv_from(&mut data)?;
    assert_eq!(&data[..n], b"hello");
    println!("hello from {from}");
    Ok(())
}
```

`cargo run -p fictionet --example fork` copies a network with an open
connection and lets each copy go its own way.

## Features

| Feature | Default | What it does |
|---|---|---|
| `std` | yes | Uses the standard library. Turns on `alloc`. |
| `alloc` | yes | Uses the global allocator for a network's memory when you give no other, and adds `net::phy::Loopback`, `router::OwnedRouter`, `crypto`, the HTTP and SSH engines, the simulated websites in `web_apps`, and the modules for HTTP/1, HPACK, QPACK and JOSE messages. |
| `socket-tcp-cubic` | yes | Adds CUBIC, a second way for TCP to choose its speed. The proofs are about the build with it. |
| `small` | no | Makes the code of the network smaller, and keeps 4 ICMP messages by default instead of 16. |
| `rustls` | no | Adds `tls_rustls`. |

With `default-features = false` the crate needs no standard library and no heap.
