# fictionet-wire

A simulated network that joins many hosts in one program. Each host has a
port on a link, and each link has a delay and room for a number of packets.
The network forwards whole IP packets by the longest matching route. It works
on memory you give it and allocates nothing.

It has a proof of its own, about this crate alone: a packet is never invented,
goes only where the routes send it, and is delivered, dropped or held exactly
once. See
[`verification/`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/wire/verification).
