# Engines

Protocols as state machines. An engine does no I/O: you give it what arrived
and the time, and it gives you what to send.

| Folder | What it is | Proofs |
|---|---|---|
| `dhcp` | DHCPv4 client and server | yes |
| `dns` | DNS stub resolver and primary server | in part |
| `http1` | HTTP/1.1 client or server connection | yes |
| `http2` | HTTP/2 timers, PING and sending headers | no |
| `http3` | HTTP/3 connection control and stream management over a supplied QUIC provider | no |
| [`imap`](imap/) | IMAP client and server with application-owned mailboxes | no |
| `modbus` | Modbus TCP connection | no |
| `mptcp` | Data mapping of Multipath TCP | no |
| [`pop3`](pop3/) | POP3 client and server with a locked maildrop snapshot | no |
| [`smtp`](smtp/) | SMTP, submission and LMTP client and server | no |
| `ssh` | SSH server: transport, login and channels | in part |

Neither HTTP/2 nor HTTP/3 can serve a page yet. HTTP/2 lacks the frame
reader for incoming requests. HTTP/3 lacks field sections and DATA.

Two examples run an engine over the stack's UDP sockets:

```sh
cargo run -p fictionet-engine-dhcp --example client
cargo run -p fictionet-engine-dns --example lookup
```
