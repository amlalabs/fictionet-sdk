# fictionet-layer-udp

The UDP layer manages datagram socket state and message exchange between the IP layer and the socket-facing interface without performing device I/O.

Programs use it through [`fictionet`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/fictionet). Its proofs are in
[`verification/`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/layers/udp/verification).
