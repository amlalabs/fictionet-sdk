# fictionet-router

A router between two or more networks, IPv4 and IPv6. It forwards packets
between ports, answers ARP and neighbor discovery, sends the ICMP errors a
router owes, and runs a rule you write as a Rust function on each packet.

```rust
use fictionet_router::{Hop, Origin, Packet, Refusal};

const LAN: usize = 0;
const GUESTS: usize = 1;

/// Guests reach the internet and nothing on the local network.
fn guests_stay_out(packet: &mut Packet, hop: &mut Hop) -> Result<(), Refusal> {
    match (packet.origin(), hop) {
        (Origin::Port(GUESTS), Hop::Port { port: LAN, .. }) => Err(Refusal::Drop),
        _ => Ok(()),
    }
}
```

[`examples/src`](examples/src/) has whole programs: a gateway, a guest network,
a rate limit, address translation, virtual machines that come and go, and one
without a heap. `cargo test -p fictionet-router` runs them all.

It is tested packet by packet against Linux as a router
(`cargo xtask difftest --part router`). It is not proved. The rules it follows
are in [`rfc/router`](https://github.com/amlalabs/fictionet-sdk/tree/main/rfc/router),
with a list of where it departs from them.
