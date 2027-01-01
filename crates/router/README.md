# fictionet-router

A router between networks, for IPv4 and IPv6, that runs inside your program. It
sends the packets that arrive on one network out on the right other one, and a
Rust function of yours decides which may pass:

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
(`cargo xtask difftest --part router`), and
[`rfc/router/DEVIATIONS.md`](https://github.com/amlalabs/fictionet-sdk/blob/main/rfc/router/DEVIATIONS.md)
says where it departs from the RFCs. Their rules for a router are written in Lean in
[`rfc/router`](https://github.com/amlalabs/fictionet-sdk/tree/main/rfc/router). That the
router keeps them is not proved yet.

The theorem `router_answers`, in
[`RouterAcceptance.lean`](https://github.com/amlalabs/fictionet-sdk/blob/main/crates/router/verification/RouterAcceptance.lean),
says that every call returns after a bounded number of steps, and that the router comes
to rest when nothing comes in. It asks that the calls of your devices and of your rule
return. It covers a router on arrays or a `Vec`. It is not yet shown for one on borrowed
slices, nor for a rule that is a function, like the one above.

The theorem `router_contained`, in
[`RouterContained.lean`](https://github.com/amlalabs/fictionet-sdk/blob/main/crates/router/verification/RouterProofs/Contained/Top/RouterContained.lean),
says that everything the router sends is allowed by its routes, its rule and the packets
that came in. It is about calls that returned, for the same routers, with any rule and any
device.
