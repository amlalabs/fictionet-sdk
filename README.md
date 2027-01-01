# Fictionet

Fictionet is a TCP/IP stack in Rust that runs inside your program. You hand it
packets, the time and memory; it gives you TCP and UDP sockets. It is `no_std`,
does no I/O of its own, and has a C API.

A computer-checked proof shows that the stack follows its RFCs.

On one TCP connection, a message of 1,460 bytes costs 6,184 processor instructions,
both ends counted; it costs 7,137 with smoltcp and 6,123 with lwIP. When a 100 Mbit/s
link with a round trip of 50 ms loses 1% of the packets, one transfer of 16 MiB runs
at 2.65 Mbit/s, against 1.67 with smoltcp and 2.44 with lwIP. The price is size:
Fictionet takes about four to seven times their flash.
[Size and speed](crates/net/README.md#size-and-speed) has all the figures, and where
the others are ahead.

## Use it

```toml
[dependencies]
fictionet = { git = "https://github.com/amlalabs/fictionet-sdk" }
```

It needs Rust 1.100 or later. This program is a TCP server and its client on
one network, joined by a loopback device:

```rust
use fictionet::net::address::HardwareAddress;
use fictionet::net::phy::{Loopback, Medium};
use fictionet::net::socket::LocalPort;
use fictionet::net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet::net::time::Instant;
use fictionet::net::{Error, Net, Secrets};
use fictionet::{Address, Cidr, Endpoint};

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
    let mut net = Net::builder(HardwareAddress::Ip, secrets).build(&mut device, Instant::ZERO)?;
    let address = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(address, 24)?])?;

    // At most 16 clients can wait until we accept them.
    let (buffers, options) = (TcpBuffers::new(), TcpOptions::new());
    let mut listener = net.listen(80, 16, buffers, options)?;
    let client = net.connect(Endpoint::new(address, 80), LocalPort::Any, buffers, options)?;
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

## Copy a network

`clone` copies a whole network, open connections included. Time and random values
come from your program, so the same input gives the same run every time. These
lines go before the `Ok(())` above:

```rust
    // The client answers. One poll puts the packet in the device.
    let server = server.expect("the client connected");
    net.tcp_mut(&client).send(b"hello yourself")?;
    net.poll(Instant::from_millis(100), &mut device);

    // Copy both while it is on its way.
    let (mut copy, mut copied_device) = (net.clone(), device.clone());
    for ms in 101..200 {
        net.poll(Instant::from_millis(ms), &mut device);
        copy.poll(Instant::from_millis(ms), &mut copied_device);
    }
    let mut copied = [0; 64];
    let n = net.tcp_mut(&server).recv(&mut text)?;
    let m = copy.tcp_mut(&server).recv(&mut copied)?;
    assert_eq!(text[..n], copied[..m]); // hello yourself
```

`fictionet::wire` joins many hosts, with a delay on each link, and is copied the
same way: see [`two_hosts.rs`](crates/fictionet/examples/two_hosts.rs).

## Use it from C

This echo server polls the network and accepts connections when it has room.
When one client resets its connection, the other clients keep theirs.

```c
/* ethernetif_input and sys_check_timeouts. */
CHECK(fnet_poll(net, &device, ms * 1000, NULL));

/* on_accept. Leave a waiting connection on the listener until there is room. */
fnet_err_t e;
if (nconns < MAX_CONNS) {
    e = fnet_accept(net, listener, &conns[nconns]);
    if (e == FNET_OK) {
        nconns++;
    } else if (e != FNET_ERR_WOULD_BLOCK) {
        CHECK(e);
    }
}

/* on_recv, for each connection. */
for (int i = 0; i < nconns;) {
    e = serve(net, conns[i]);
    /* A reset can leave readable bytes but no way to send them back. */
    if (e == FNET_ERR_FINISHED || e == FNET_ERR_RESET || e == FNET_ERR_TIMED_OUT ||
        e == FNET_ERR_REFUSED || e == FNET_ERR_INVALID_STATE) {
        CHECK(fnet_tcp_close(net, &conns[i]));
        conns[i] = conns[--nconns];
        continue;
    }
    if (e != FNET_ERR_WOULD_BLOCK) {
        CHECK(e);
    }
    i++;
}
```

For each connection, `serve` takes only the bytes it could send back.
The comments name the lwIP calls it replaces.

```c
static fnet_err_t serve(fnet_net_t *net, fnet_tcp_stream_t conn) {
    uint8_t line[256];
    size_t n = 0, sent = 0;
    fnet_err_t e = fnet_tcp_peek_slice(net, conn, line, sizeof line, &n);
    if (e == FNET_OK) {
        e = fnet_tcp_send(net, conn, line, n, &sent); /* tcp_write, tcp_output */
    }
    if (e == FNET_OK) {
        e = fnet_tcp_consume(net, conn, sent); /* tcp_recved */
    }
    return e; /* FNET_ERR_WOULD_BLOCK: nothing came, or no room */
}
```

The whole program is [`echo_server.c`](crates/fictionet-c/examples/echo_server.c).
[`crates/fictionet-c`](crates/fictionet-c/) says how to build it, and
[the porting guide](crates/fictionet-c/docs/porting.md) goes through lwIP's calls.

## What is in it

| | |
|---|---|
| `fictionet::net` | The TCP/IP stack: Ethernet or bare IP, IPv4 and IPv6, TCP and UDP. |
| `fictionet::router` | A router between networks, with rules you write as functions. |
| `fictionet::wire` | A simulated network that joins many hosts in one program. |
| `fictionet::engines` | DHCP, DNS, HTTP, SSH and other protocols as state machines. |
| `fictionet::protocols` | Reading and writing the packets of 26 protocols. |

`fictionet-net` is the stack alone, for a smaller build or a target without a
heap.

## The proofs

The Rust code is translated to Lean 4. There a theorem says that whatever
packets arrive and whatever calls the program makes, what the TCP/IP stack
does is allowed by the RFCs of its four layers, apart from the departures we
list.
[docs/proofs.md](docs/proofs.md) says what it covers, what it does not, and
how to check it yourself.

We also test the stack against Linux and other TCP/IP stacks.
[What that found in the others](tools/difftest/other-stacks.md) lists each fault
with the command that shows it.

## Test it

Install Rust with [rustup](https://rustup.rs). In this repository it fetches by itself
the version we develop with, 1.101.0. Then:

```sh
git clone https://github.com/amlalabs/fictionet-sdk
cd fictionet-sdk
cargo test -p fictionet-net
cargo run -p fictionet-net --example tcp_echo
```

The code is in [`crates/`](crates/), with the proofs beside it. [`rfc/`](rfc/) has
the RFCs and their rules written in Lean, and [`tools/`](tools/) the benchmarks and
the tests against Linux.

To change something, read [CONTRIBUTING.md](.github/CONTRIBUTING.md). To report
a security problem, read [SECURITY.md](.github/SECURITY.md).

## License

[Apache 2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT), at your option.
