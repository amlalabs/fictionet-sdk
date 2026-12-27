# fictionet-layer-tcp

The TCP layer manages a host's TCP connections between IP datagrams and the socket-facing transport interface, independently of device I/O.

Programs use it through [`fictionet`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/fictionet). Its proofs are in
[`verification/`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/layers/tcp/verification).
