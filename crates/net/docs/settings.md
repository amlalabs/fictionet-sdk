# Settings

## Packets above 1500 bytes

A network is made for IP packets of up to 1500 bytes. For more, choose the size
when you compile:

```rust,ignore
use fictionet_net::memory::{message_arena, reassembly_arena};

const IP_MTU: usize = 9000;
let net = Net::builder(config)
    .tcp(4, 65536, 65536)
    .ip_arenas::<{ reassembly_arena(IP_MTU) }, { message_arena(IP_MTU) }>()
    .build(&mut device, now)?;
```

A device that offers more than this is used up to this size. On Ethernet the
size leaves out the Ethernet header. No network is made on a device that takes
less than 68 bytes.

## A port that stays open between `listen` calls

A listener takes one connection at a time. Between one connection and the next
call of `accept`, a client that connects is reset, as in smoltcp.

`Config::cookie_key` changes that. While a connection that the port accepted is
still open, a client that finds no free listener gets an answer with a SYN
cookie (RFC 4987) and a window of 0, and takes no socket. Its next packet that
arrives once a listener is free opens the connection. Until then its packets
are dropped.

What to know about it:

- If the server speaks first, as in SMTP and SSH, the client sends one packet
  and then waits. If no listener is free at that moment, the client waits for
  ever. Such a server needs two or more listeners on the port.
- A cookie is good for 60 to 120 seconds. After that the client is reset.
- When the last accepted connection of the port is gone (TIME-WAIT included), a
  waiting client is reset unless a listener is free.
- A client whose address and port still has a connection in TIME-WAIT gets no
  cookie.
- A client that ignores the window of 0 and sends more than one packet has the
  later ones reset.
- A copy of a client's packet that arrives within the cookie's life, after the
  connection has ended, opens the connection again. All SYN cookies have this.

[`rfc/tcp/DEVIATIONS.md`](../../../rfc/tcp/DEVIATIONS.md) says where this
departs from RFC 9293.
