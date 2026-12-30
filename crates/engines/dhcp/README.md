# fictionet-engine-dhcp

The DHCP engine models one interface's DHCP client state and message exchange, sitting above DHCP protocol encoding and the network stack without doing device I/O.

Give the builder the current `fictionet_core::Time` when calling `build` or
`build_in`. Use the same millisecond clock for `step` and `take_below`.
Call `step` by the instant returned by `wake`. A reply at a deadline runs
the due timers first. Commands and address probe results go to `take_above`
at the last accepted time.

Take sends, probes and notices in order with `give`. A full queue returns
the original packet without spending entropy. To retry when a packet and
a timer need space together, run `step` at the arrival time, take the queued
outputs and submit the packet again at that time. A backwards reading or
one past the local clock limit is invalid.

Programs use it through [`fictionet`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/fictionet). Its proofs are in
[`verification/`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/engines/dhcp/verification).
