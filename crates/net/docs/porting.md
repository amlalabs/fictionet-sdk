# Porting from smoltcp and lwIP

A program written for smoltcp 0.14 or for lwIP's raw API (`NO_SYS=1`)
ports to a `Net` call for call. This page maps the calls and
ports one program from each.

## What stays the same

- **Sans-IO polling.** You own the device, the clock and the loop.
  `net.poll(now, &mut device)` does what smoltcp's
  `iface.poll(now, &mut device, &mut sockets)` does, and what lwIP's receive
  loop and `sys_check_timeouts()` do. `net.poll_delay(now)` says how long
  you may sleep.
- **The network owns every socket; you hold handles**, as smoltcp's
  `SocketHandle` and lwIP's `struct tcp_pcb *`. A socket stays open until
  you close it.

## What differs

- **Typed handles.** `TcpListener`,
  `TcpStream`, `UdpSocket` and
  `BootstrapSocket` are distinct
  types. A listener hands each connection over as a stream
  (`net.accept`), as `tcp_accept` does, and keeps listening. A handle of a
  closed socket is refused with `InvalidHandle`; it never reaches the row's
  next socket. Using a handle on another network is the program's mistake,
  as with smoltcp's `SocketHandle`.
- **Closing takes the handle.** `net.close(handle)` closes gracefully (the
  FIN goes after the data, at a later poll) and gives the handle up, as
  lwIP's `tcp_close`; `net.abort(stream)` resets, as `tcp_abort`. Both
  take a listener too: `close` lets a connection it was taking close
  gracefully, `abort` resets it. The view's `shutdown()` is smoltcp's
  `close`: FIN, keep reading, keep the handle. Closing a UDP socket frees
  its port and drops unread datagrams. Later polls send or refuse datagrams
  it already queued. Until that queue is settled, `net.bind_udp` may give
  `Full`. smoltcp's `close` empties both buffers.
- **A call that fails keeps the datagram.** `recv_from` into a buffer that
  is too small answers `Truncated` and leaves the datagram queued, where
  smoltcp's `recv_slice` drops it and Linux's `recv` cuts it short and loses
  the rest. A loop that skips errors would meet it again: take its length
  from `peek()` and read it, or drop it with `recv_from_with(|_, _| ())`. A
  `reserve` that fails keeps the place reserved before it.
- **Views read or change.** `net.tcp(&stream)`, `net.udp(&socket)` and
  `net.listener(&listener)` borrow the network shared and read: status,
  settings, ready octets. `net.tcp_mut`, `net.udp_mut` and
  `net.listener_mut` borrow it mutably and make every call, as smoltcp's
  `get` and `get_mut`.
- **Each socket has its own buffers.** `listen`, `connect` and `bind_udp` take
  the sizes (`TcpBuffers`, `UdpBuffers`) and the memory for them, as smoltcp's
  sockets are given theirs. A poll takes more only for a TCP connection with many
  small packets on their way and for ICMP messages that wait. With `.build(..)`
  it comes from an allocator; `.build_in(..)` takes an array of `limits.memory_bytes()`
  octets, and `Limits` says how many sockets of each size are in it.
- **Randomness is yours.** `Secrets` holds one secret for
  each use, such as TCP sequence numbers and UDP ports. Draw new ones at
  every start and never store them. smoltcp takes
  one `random_seed`; lwIP calls `LWIP_RAND()`.
- **An error type for each kind of call.** `connect` gives a
  `ConnectError`, a TCP `recv` a `RecvError`, with only the cases that call
  can give ([`error`](crate::error)). `?` takes each into `Error`, their sum,
  which prints a short sentence. A refused `close` gives the handle back in
  `SocketError`.

## Questions every port asks

- **An empty receive.** On a connection with nothing ready, also before its
  handshake is done, every TCP read gives `Err(WouldBlock)`, and so does every
  UDP read when no datagram waits. A send gives it when there is no room.
- **The end of a connection.** What was received in order stays readable until
  it is read or the handle is given up, also once `status()?.state` is
  `State::Closed`. After it every read gives the end, the same each time:
  `Err(Finished)` when the peer closed its side, else `Err(Reset)`,
  `Err(Refused)` or `Err(TimedOut)`. Linux's `recv` gives such an error once and
  then 0.
- **When a connection is open.** `status()?.may_send` turns true when the
  handshake is done, as in smoltcp; `can_send` adds that the send buffer has
  room. Unlike smoltcp's, `send` takes data before that, and sends it once the
  connection is open.
- **A refused or failed connect.** `connect` only queues the SYN. Without a route
  to the address it answers `Unaddressable` at once. A reset from the peer
  leaves `status()?.state` at `State::Closed` with `may_send` never set, and a
  read gives `Err(Refused)`; an ICMP error is in `take_error()`, and
  with a user timeout set (`TcpOptions::timeout`) the connection closes when it
  runs out (`Err(TimedOut)`). The handle stays valid: close it.
- **A local port of the network's choice.** `connect(remote, LocalPort::Any, ..)` and
  `bind_udp(LocalPort::Any, ..)` take a free one. Port 0 is refused with
  `Unaddressable`, by `listen` too.
- **A UDP port in use.** A second `bind_udp` on a port another socket holds for
  the address is `InUse`, and one to an address the network does not hold
  `NotLocal`, as Linux answers.
- **Short writes.** TCP `send` queues what fits and gives the count, or
  `Err(WouldBlock)` when the buffer is full and `data` is not empty.
  `send_queue` in the status counts bytes sent and not yet acknowledged as well
  as those not yet sent.
- **Dropping the network.** It sends nothing: no FIN and no reset leave. Close
  the streams and poll until they have closed first.

## smoltcp 0.14

| smoltcp | Fictionet |
|---|---|
| `Interface::new` + `SocketSet::new` | `Net::builder(hardware, secrets).build(&mut device, now)?` |
| `IpAddress::v4(10, 0, 0, 1)`, `IpEndpoint`, `IpListenEndpoint` | `Address::V4([10, 0, 0, 1])`, or `from` a standard library address; `Endpoint`, `ListenEndpoint` |
| `iface.update_ip_addrs(f)` | `net.set_ip_addrs(&[address])?` (the whole list; refuses an address a host may not hold) |
| `iface.routes_mut()` | `net.set_routes(&[Route::new_ipv4_gateway(router)])?` (the whole list) |
| `iface.join_multicast_group(a)` | `net.join_multicast_group(a)?` |
| `iface.poll(now, dev, &mut sockets)` | `net.poll(now, &mut dev)` |
| `iface.poll_at` / `poll_delay` | `net.poll_at(now)` / `net.poll_delay(now)` |
| `sockets.add(tcp::Socket::new(..))` then `listen(80)` | `net.listen(80, 1, buffers, options)?`: the buffers' sizes, and how many clients can wait |
| a listening socket that became a connection | `net.accept(&mut listener)?`: `Some(stream)` once the handshake is done |
| `socket.connect(iface.context(), remote, local)` | `net.connect(remote, local, buffers, options)?`; `LocalPort::Any` for a free local port |
| setting options before `listen` or `connect` | the `options` of the call: `TcpOptions::new().ack_delay(None)` |
| `sockets.get::<tcp::Socket>(h)` / `get_mut` | `net.tcp(&stream)` (reads) / `net.tcp_mut(&stream)` |
| `send_slice` / `recv_slice` | `net.tcp_mut(&stream).send(..)` / `recv(..)` |
| `peek` / `peek_slice` | `peek` on `net.tcp(&stream)`, `peek_slice` on `net.tcp_mut(&stream)` |
| `send(\|buf\| (n, r))` / `recv(\|buf\| (n, r))` | `net.tcp_mut(&stream).send_with(..)` / `recv_with(..)` |
| `state()`, `may_send()`, `can_recv()` and the other questions | `net.tcp(&stream).status()?`: one copy with every answer |
| `set_nagle_enabled`, `set_keep_alive`, `set_timeout`, `set_ack_delay`, `set_hop_limit` | on `net.tcp_mut(&stream)` or `net.listener_mut(&mut listener)`: `set_options(options.nagle(false))?`, `options` from `options()?` |
| `state()` of a listening socket | `net.listener(&listener).status()?`: `State::Listen`, or `State::SynReceived` during a handshake |
| ICMP errors | `take_error()?` |
| `close()` | `net.tcp_mut(&stream).shutdown()?` (keeps the handle) or `net.close(stream)?` |
| `abort()` | `net.abort(stream)?`; on a listening socket, `net.abort(listener)?` |
| `sockets.remove(h)` | `net.close(handle)?` |
| `udp::Socket::bind(port)` | `net.bind_udp(port, buffers, options)?` |
| `udp.send_slice(data, meta)` / `send_with` | `net.udp_mut(&socket).send_to(data, meta)?` / `send_to_with`: `meta` an `Endpoint`, `(address, port)` or `UdpMetadata` |
| `udp.recv_slice(buf)` / `recv()` / `peek` | `net.udp_mut(&socket).recv_from(buf)?` / `recv_from_with(\|data, meta\| ..)?` / `peek()?`, giving a `UdpMetadata`: its fields are the methods `endpoint()` and `local_address()` |
| `dhcpv4::Socket`, `dns::Socket` | A DHCP or DNS engine (`fictionet-engine-dhcp`, `fictionet-engine-dns`) over a UDP socket; a DHCP client sends from 0.0.0.0 through `net.start_bootstrap(socket)` |
| `icmp::Socket`, `raw::Socket` | none yet |

The zero-copy calls in two steps (`reserve` and `commit`, `peek` and
`consume`) are on the views. The partial polls
are `net.poll_ingress_single(now, &mut device)` and
`net.poll_egress(now, &mut device)`.

### Example: a smoltcp echo server

The smoltcp program:

```rust,ignore
let mut sockets = SocketSet::new(vec![]);
let h = sockets.add(tcp::Socket::new(rx_buffer, tx_buffer));
sockets.get_mut::<tcp::Socket>(h).listen(7)?;
loop {
    iface.poll(now, &mut device, &mut sockets);
    let socket = sockets.get_mut::<tcp::Socket>(h);
    if socket.can_recv() {
        let n = socket.recv_slice(&mut buffer)?;
        socket.send_slice(&buffer[..n])?;
    }
    if socket.state() == tcp::State::CloseWait {
        socket.close();
    }
    sleep(iface.poll_delay(now, &sockets));
}
```

The same program on a `Net`, with a client on the same network, over a
loopback device, sending it one line:

```rust
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions};
use fictionet_core::Time;
use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::error::RecvError;
use fictionet_net::socket::LocalPort;
use fictionet_net::address::HardwareAddress;
use fictionet_net::{Error, Net, Secrets};

fn main() -> Result<(), Error> {
    let mut device = Loopback::new(Medium::Ip);
    // Fixed here. A real program draws new ones from a secure random source at every start.
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [3; 32],
        ipv4_identifications: [4; 32],
        neighbor_times: [5; 32],
        duplicate_address_nonces: [6; 32],
    };
    let mut net = Net::builder(HardwareAddress::Ip, secrets).build(&mut device, Time::ZERO)?;
    let address = Cidr::new(Address::V4([10, 0, 0, 1]), 24)?;
    net.set_ip_addrs(&[address])?;

    let (buffers, options) = (TcpBuffers::new(), TcpOptions::new());
    let mut listener = net.listen(7, 1, buffers, options)?;
    let mut conn = None;
    let server = Endpoint::new(Address::V4([10, 0, 0, 1]), 7);
    let client = net.connect(server, LocalPort::Any, buffers, options)?;
    let mut buffer = [0; 1024];
    let (mut sent, mut echoed) = (false, Vec::new());
    let start = std::time::Instant::now();
    for _ in 0..100 {
        net.poll(Time::ZERO + start.elapsed(), &mut device);

        // The server: the socket smoltcp's program holds is `conn` here.
        if let Some(c) = net.accept(&mut listener)? {
            conn = Some(c);
        }
        if let Some(c) = &conn {
            let mut socket = net.tcp_mut(c);
            let status = socket.status()?;
            if status.can_recv {
                // Copy one run of the ready octets, and take only what the
                // send buffer queued.
                let data = socket.peek(buffer.len())?;
                let n = data.len();
                buffer[..n].copy_from_slice(data);
                let queued = socket.send(&buffer[..n])?;
                socket.consume(queued)?;
            }
            if status.state == State::CloseWait {
                socket.shutdown()?;
            }
        }

        // The client: one line, then read the echo.
        let mut c = net.tcp_mut(&client);
        if !sent && c.status()?.may_send {
            sent = c.send(b"hello\n")? == 6;
        }
        if sent {
            match c.recv(&mut buffer) {
                Ok(n) => echoed.extend_from_slice(&buffer[..n]),
                Err(RecvError::WouldBlock) => {}
                Err(e) => return Err(e.into()),
            }
        }
        if echoed == b"hello\n" {
            break;
        }
    }
    assert_eq!(echoed, b"hello\n");
    net.close(client)?;
    if let Some(c) = conn {
        net.close(c)?;
    }
    net.close(listener)?;
    Ok(())
}
```

## lwIP raw API (`NO_SYS=1`)

| lwIP | Fictionet |
|---|---|
| `netif_add`, `netif_set_up` | `Net::builder(hardware, secrets).build(..)`, or `Net::builder_in(hardware, secrets, limits).build_in(..)` in an array of yours |
| `netif_set_addr` | `net.set_ip_addrs(&[address])?` and `net.set_routes(&[route])?` |
| the receive loop and `sys_check_timeouts()` | `net.poll(now, &mut device)`; sleep for `net.poll_delay(now)` |
| `pbuf` | none: the device lends each frame's bytes in place, and the views lend the socket buffers in place (`send_with`, `recv_with`, `reserve`, `peek`) |
| `tcp_new` + `tcp_bind` + `tcp_listen` | `net.listen(port, backlog, buffers, options)?` |
| `tcp_accept` callback | after a poll, `net.accept(&mut listener)?` |
| `tcp_connect` + `connected` callback | `net.connect(remote, local, buffers, options)?`; after a poll, `status()?.may_send` |
| `tcp_recv` callback + `tcp_recved` | after a poll, `net.tcp_mut(&stream).recv(..)`, or `recv_with(\|data\| (taken, r))` |
| `tcp_write` + `tcp_output` | `net.tcp_mut(&stream).send(..)`; the next poll sends |
| `tcp_sent` callback | after a poll, `status()?.send_queue`: octets not yet acknowledged or not yet sent |
| `tcp_err` callback | after a poll, `status()?.state == State::Closed`, and `take_error()` |
| `tcp_close` | `net.close(stream)?` |
| `tcp_abort` | `net.abort(stream)?` |
| `tcp_nagle_disable`, `SOF_KEEPALIVE` | `set_options(options.nagle(false))?` or `.keep_alive(..)`, `options` from `options()?` |
| `udp_new` + `udp_bind` | `net.bind_udp(port, buffers, options)?` |
| `udp_sendto` | `net.udp_mut(&socket).send_to(data, (address, port))?` |
| `ERR_RTE` from `udp_sendto` | `Err(UdpSendError::Unaddressable)` from `send_to` |
| `udp_recv` callback | after a poll, `net.udp_mut(&socket).recv_from(..)` or `recv_from_with(..)` |
| `udp_remove` | `net.close(socket)?` |
| `udp_connect`, `udp_disconnect` | none yet: pass the remote to each send, and check the sender of each datagram |
| `igmp_joingroup`, `mld6_joingroup` | `net.join_multicast_group(a)?` |
| `dhcp_start`, `dns_gethostbyname` | A DHCP or DNS engine over a UDP socket, as above |
| `autoip_start` | none yet |

### Example: an lwIP echo server

The lwIP program, with its callbacks:

```c
static err_t on_recv(void *arg, struct tcp_pcb *pcb, struct pbuf *p, err_t err) {
    if (p == NULL) { tcp_close(pcb); return ERR_OK; }
    tcp_write(pcb, p->payload, p->len, TCP_WRITE_FLAG_COPY);
    tcp_recved(pcb, p->len);
    pbuf_free(p);
    return ERR_OK;
}
static err_t on_accept(void *arg, struct tcp_pcb *pcb, err_t err) {
    tcp_recv(pcb, on_recv);
    return ERR_OK;
}
/* main: pcb = tcp_new(); tcp_bind(pcb, IP_ADDR_ANY, 7);
 *       pcb = tcp_listen(pcb); tcp_accept(pcb, on_accept);
 *       for (;;) { ethernetif_input(&netif); sys_check_timeouts(); } */
```

On a `Net` the callbacks become the work after each poll: `accept` is
`on_accept`, and the receive is `on_recv`, which takes only what it could
send. The listener keeps listening after each connection, as lwIP's does. A
SYN that arrives while as many clients wait as `listen` was told is reset,
unless `Builder::syn_cookies` is set; here that is one, and the second client
connects after the first is accepted.

```rust
use fictionet_net::phy::{Loopback, Medium};
use fictionet_core::Time;
use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::error::RecvError;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::address::HardwareAddress;
use fictionet_net::{Error, Net, Secrets, TcpStream};

fn main() -> Result<(), Error> {
    let mut device = Loopback::new(Medium::Ip);
    // Fixed here. A real program draws new ones from a secure random source at every start.
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [3; 32],
        ipv4_identifications: [4; 32],
        neighbor_times: [5; 32],
        duplicate_address_nonces: [6; 32],
    };
    let mut net = Net::builder(HardwareAddress::Ip, secrets).build(&mut device, Time::ZERO)?;
    let address = Cidr::new(Address::V4([10, 0, 0, 1]), 24)?;
    net.set_ip_addrs(&[address])?;

    // tcp_new, tcp_bind, tcp_listen.
    let (buffers, options) = (TcpBuffers::new(), TcpOptions::new());
    let mut listener = net.listen(7, 1, buffers, options)?;
    let mut conns: Vec<TcpStream> = Vec::new();

    let server = Endpoint::new(Address::V4([10, 0, 0, 1]), 7);
    let mut clients = vec![net.connect(server, LocalPort::Any, buffers, options)?];
    let mut echoed = vec![Vec::new(), Vec::new()];
    let mut sent = [false; 2];

    let start = std::time::Instant::now();
    for _ in 0..300 {
        // ethernetif_input and sys_check_timeouts.
        net.poll(Time::ZERO + start.elapsed(), &mut device);

        // on_accept.
        if let Some(conn) = net.accept(&mut listener)? {
            conns.push(conn);
            if clients.len() < 2 {
                clients.push(net.connect(server, LocalPort::Any, buffers, options)?);
            }
        }

        // on_recv, for each connection.
        let mut i = 0;
        while i < conns.len() {
            let mut tcp = net.tcp_mut(&conns[i]);
            let mut line = [0; 256];
            let ready = tcp.peek(line.len()).map(|data| {
                line[..data.len()].copy_from_slice(data);
                data.len()
            });
            match ready {
                // tcp_write, then tcp_recved for what was queued.
                Ok(n) => {
                    let queued = tcp.send(&line[..n])?;
                    tcp.consume(queued)?;
                    i += 1;
                }
                // Nothing yet.
                Err(RecvError::WouldBlock) => i += 1,
                // p == NULL (the client closed), or the connection failed.
                Err(_) => net.close(conns.swap_remove(i))?,
            }
        }

        // The clients: one line each, read the echo, then close.
        for (k, c) in clients.iter().enumerate() {
            let mut tcp = net.tcp_mut(c);
            if !sent[k] && tcp.status()?.may_send {
                sent[k] = tcp.send(b"ping\n")? == 5;
            }
            if sent[k] && tcp.status()?.may_recv {
                let mut out = [0; 16];
                match tcp.recv(&mut out) {
                    Ok(n) => echoed[k].extend_from_slice(&out[..n]),
                    Err(RecvError::WouldBlock) => {}
                    Err(e) => return Err(e.into()),
                }
                if echoed[k] == b"ping\n" {
                    tcp.shutdown()?;
                }
            }
        }
        if clients.len() == 2 && conns.is_empty() && echoed.iter().all(|e| e == b"ping\n") {
            break;
        }
    }
    assert_eq!(echoed, [b"ping\n".to_vec(), b"ping\n".to_vec()]);
    assert!(conns.is_empty(), "both connections closed");
    for c in clients {
        net.close(c)?;
    }
    net.close(listener)?;
    Ok(())
}
```
