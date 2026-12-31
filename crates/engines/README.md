# Engines

Protocols as state machines. An engine does no I/O: you give it what arrived
and the time, and it gives you what to send.

| Folder | What it is | Proofs |
|---|---|---|
| `dhcp` | DHCPv4 client and server | yes |
| `dns` | DNS stub resolver and primary server | in part |
| `http1` | HTTP/1.1 client or server connection | yes |
| `http2` | HTTP/2 client or server connection | no |
| `http3` | HTTP/3 connection over a QUIC provider you bring | no |
| `modbus` | Modbus TCP connection | no |
| `mptcp` | Data mapping of Multipath TCP | no |
| `ssh` | SSH server: transport, login and channels | in part |

Two examples run an engine over the stack's UDP sockets:

```sh
cargo run -p fictionet-engine-dhcp --example client
cargo run -p fictionet-engine-dns --example lookup
```
