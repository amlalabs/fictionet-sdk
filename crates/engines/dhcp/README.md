# fictionet-engine-dhcp

The DHCP engine models one interface's DHCP client state and message exchange, sitting above DHCP protocol encoding and the network stack without doing device I/O.

Programs use it through [`fictionet`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/fictionet). Its proofs are in
[`verification/`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/engines/dhcp/verification).
