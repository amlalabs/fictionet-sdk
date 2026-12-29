# The code

Start with [`fictionet`](fictionet/): it is the one crate a program imports,
and it brings in the rest. Read [`net`](net/) next, for the sockets.

| Folder | What it is |
|---|---|
| [`fictionet`](fictionet/) | The one crate a program imports. |
| [`net`](net/) | A network with TCP and UDP sockets. |
| [`stack`](stack/) | The four layers joined into one TCP/IP stack, under `net`. |
| [`layers`](layers/) | Link, IP, UDP and TCP, one crate each. |
| [`interfaces`](interfaces/) | What two neighboring layers hand each other. |
| [`protocols`](protocols/) | Reading and writing the packets of 26 protocols. |
| [`engines`](engines/) | DHCP, DNS, HTTP, SSH and others as state machines. |
| [`web-apps`](web-apps/) | Simulated websites. Reddit is the first. |
| [`router`](router/) | A router between networks. |
| [`wire`](wire/) | A simulated network between hosts. |
| [`tls-rustls`](tls-rustls/) | TLS over a TCP stream, with rustls. |
| [`fictionet-c`](fictionet-c/) | The C API. |
| [`base`](base/) | Parts the others are made of. |

A crate that is proved, or translated to be proved, has a `verification/`
folder: the Rust as Lean in `generated/`, and the proofs about it. See
[docs/proofs.md](../docs/proofs.md).
