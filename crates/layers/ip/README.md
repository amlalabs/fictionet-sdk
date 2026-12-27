# fictionet-layer-ip

The IP layer implements IPv4, IPv6, and ICMP host behavior between link frames and transport datagrams without performing device I/O.

Programs use it through [`fictionet`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/fictionet). Its proofs are in
[`verification/`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/layers/ip/verification).
