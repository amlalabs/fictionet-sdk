# Fictionet

Fictionet is a TCP/IP stack in Rust that runs inside your program. You hand it
packets, the time and memory; it gives you TCP and UDP sockets. It is `no_std`,
does no I/O of its own, and a whole network, open connections included, can be
copied with `clone`.

A computer-checked proof shows that the stack follows its RFCs.

## Use it

```toml
[dependencies]
fictionet = { git = "https://github.com/amlalabs/fictionet-sdk" }
```

It needs Rust 1.99 or later. This program is a TCP server and its client on
one network, joined by a loopback device:

```rust
use fictionet::net::iface::{DadSource, Ipv4IdKey, IsnKey, LinkSources, NdSource, PortSource};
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
    );
    // Three TCP sockets (a listener and both ends of a connection), each
    // with 4096 bytes to receive and 4096 to send.
    let mut net = Net::builder(config).tcp(3, 4096, 4096).build(&mut device, Instant::ZERO)?;
    let address = IpAddress::v4(10, 0, 0, 1);
    net.set_ip_addrs(&[IpCidr::new(address, 24)?])?;

    let mut listener = net.listen(80)?;
    let client = net.connect(IpEndpoint::new(address, 80), 0)?;
    let mut server = None;
    for ms in 0..100 {
        net.poll(Instant::from_millis(ms), &mut device);
        if let Some(stream) = net.accept(&mut listener)? {
            net.tcp_mut(&stream).send(b"hello")?;
            server = Some(stream);
        }
    }
    assert!(server.is_some());

    let mut text = [0; 64];
    let n = net.tcp_mut(&client).recv(&mut text)?;
    println!("{}", String::from_utf8_lossy(&text[..n])); // hello
    Ok(())
}
```

To send and receive on a real network, implement the `Device` trait for your
network card, TAP interface or packet queue. [`crates/net`](crates/net/)
explains the calls and has more examples.

## What is in it

| | |
|---|---|
| `fictionet::net` | The TCP/IP stack: Ethernet or bare IP, IPv4 and IPv6, TCP and UDP. |
| `fictionet::router` | A router between networks, with rules you write as functions. |
| `fictionet::wire` | A simulated network that joins many hosts in one program. |
| `fictionet::engines` | DHCP, DNS, HTTP, SSH and other protocols as state machines. |
| `fictionet::protocols` | Reading and writing the packets of 26 protocols. |

`fictionet-net` is the stack alone, for a smaller build or a target without a
heap. [`crates/fictionet-c`](crates/fictionet-c/) is its C API.

## The proofs

The Rust code is translated to Lean 4. There a theorem says that whatever
packets arrive and whatever calls the program makes, what the TCP/IP stack
does is allowed by the RFCs of its four layers, apart from the departures we
list. The router, TLS and the other protocols are not part of that theorem.
[docs/proofs.md](docs/proofs.md) says what it covers, what it does not, and
how to check it yourself.

## Test it

```sh
git clone https://github.com/amlalabs/fictionet-sdk
cd fictionet-sdk
cargo test -p fictionet-net
cargo run -p fictionet-net --example tcp_echo
```

## Folders

- [`crates/`](crates/): all the code, each crate with its proofs beside it.
- [`rfc/`](rfc/): the RFCs, and their rules written in Lean.
- [`docs/`](docs/): guides.
- [`tools/`](tools/): the build tool, benchmarks and tests against Linux.

To change something, read [CONTRIBUTING.md](.github/CONTRIBUTING.md). To report
a security problem, read [SECURITY.md](.github/SECURITY.md).

## License

[Apache 2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT), at your option.
