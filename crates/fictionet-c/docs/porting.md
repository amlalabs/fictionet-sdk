# Porting from lwIP

A program written for lwIP's raw API (`NO_SYS=1`) ports to `fictionet.h`
call for call. The program keeps its loop and its clock. It calls the
network after each poll in place of lwIP's callbacks and supplies either
a block of memory or an allocator.

## What stays the same

- **You own the loop.** `fnet_poll(net, &device, now_us, NULL)` is
  lwIP's receive loop (`ethernetif_input`) and `sys_check_timeouts()`
  together. `fnet_poll_delay` says how long the program may sleep.
- **The stack owns the sockets; the program holds handles**, as lwIP's
  `struct tcp_pcb *` and `struct udp_pcb *`. A socket stays open until the
  program closes it.
- **The device is the program's.** lwIP's `netif->linkoutput` and
  `netif->input` become the four callbacks of `fnet_device_t`: `transmit`
  and `send` give the stack a frame's storage and send it, `receive` and
  `release` hand it a received frame and take it back. Neither copies a
  frame.

## What differs

- **No callbacks per socket.** After each poll the program asks:
  `fnet_accept` for new connections, `fnet_tcp_recv` for data,
  `fnet_tcp_status` for what `tcp_sent`, `tcp_err` and `connected` would
  have said. Nothing runs inside the stack but the device callbacks, and a
  device callback that calls back into the network gets `FNET_ERR_BUSY`.
- **Each socket has its own memory.** Each call that opens a socket takes the
  sizes of its buffers, where lwIP has `TCP_WND` and `TCP_SND_BUF` for all.
  `fnet_create` takes the blocks from the program's own `alloc`, `realloc` and
  `free`, as with `MEM_LIBC_MALLOC`: a socket's buffers when it opens, more
  places for sockets when needed, and a larger table of sent packets during
  `fnet_poll` when many small TCP packets await acknowledgment.
  `fnet_capacity_t` reserves places at creation. With `fnet_new`, the
  program supplies all storage up front. `fnet_limits_t` gives the number
  of sockets of each size, and `fnet_layout` gives the total number of
  octets they take (any alignment). A socket that is
  opened takes the smallest free one that is large enough. There is no `pbuf`
  pool and no `MEMP_NUM_*`, and no packet is allocated. A listener takes a TCP
  socket for each client of its backlog: a server with one listener, a backlog
  of 1 and four open connections needs five.
- **Packets have a size too.** `packet_bytes` of `fnet_capacity_t` and
  `fnet_limits_t` is the largest IP packet the network sends, 1500 by default,
  like lwIP's `netif->mtu`. `icmp_messages` is how many ICMP messages, such as
  answers to pings, it keeps until they can be sent, 16 by default and 4 at
  least. A build with `--features fictionet-net/small` keeps 4 by default.
- **Making a network takes stack.** `fnet_new` and `fnet_create` need
  up to 70,000 octets of stack in a release build, depending on the
  compiler's flags. Call them on a thread that has as much.
- **Handles are checked.** `fnet_tcp_listener_t`, `fnet_tcp_stream_t`,
  `fnet_udp_t` and `fnet_bootstrap_t` are small structs passed by value.
  A handle of a closed socket or a cleared one is refused with
  `FNET_ERR_INVALID_HANDLE`; it never reaches another socket, where a stale
  `tcp_pcb *` in lwIP is a use after free. Using a handle on another network
  is the program's mistake, and nothing checks for it.
- **Close clears the handle.** `fnet_tcp_close(net, &stream)` clears
  `stream`, so a second close is refused instead of freeing twice.
- **A listener stays a listener.** `tcp_listen` returns a new pcb and
  frees the old one; `fnet_listen` gives a listener that keeps listening
  after each `fnet_accept`.
- **Randomness is the program's.** `fnet_config_t` takes one secret
  source per use (TCP sequence numbers, TCP ports, UDP ports, neighbor
  discovery). Draw new ones at every start. lwIP calls `LWIP_RAND()`.
- **One error code.** Every call returns `fnet_err_t`; results come back
  through pointers. On success, `fnet_tcp_recv`, `fnet_tcp_peek_slice`,
  `fnet_udp_recv_from` and `fnet_bootstrap_recv_from` zero the part of the
  buffer after the copied octets, up to `cap`. On refusal they leave the
  buffer untouched. A refused commit or consume still gives an in-place
  buffer back.
- **A zeroed options struct is not the defaults.** A `timeout_us` of 0
  times a connection out. Pass `NULL` for the defaults, or set every field:
  `timeout_us` -1, `keep_alive_us` -1, `ack_delay_us` 10000, `nagle` 1,
  `hop_limit` 0, `tos` 0, `congestion` `FNET_RENO`, `timestamps` 0.
- **The backlog's memory is taken at once.** `fnet_listen` takes a backlog, as
  `tcp_listen_with_backlog` does, and the sockets for all those clients, so a
  flood of clients takes no memory. With no cookie key, a client that comes
  when so many wait gets `FNET_ERR_REFUSED`.

## Calls

| lwIP | `fictionet.h` |
|---|---|
| `lwip_init`, `netif_add`, `netif_set_up` | `fnet_layout`, then `fnet_new` on the program's memory; or `fnet_create` with its allocator |
| `mem_malloc`, `mem_free`, `MEM_LIBC_MALLOC` | the functions of `fnet_allocator_t`, for `fnet_create`; each gets the size and the alignment |
| `netif_remove` | `fnet_destroy` (sends nothing: close and poll first) |
| `ethernetif_input` + `sys_check_timeouts()` | `fnet_poll` |
| the time to the next timer | `fnet_poll_delay` |
| `netif_set_addr`, `netif_set_ipaddr`, `netif_set_netmask` | `fnet_set_addresses` |
| `netif_set_gw` | `fnet_set_default_route` (the router's address); `fnet_remove_default_route` |
| `igmp_joingroup`, `mld6_joingroup` and the leaves | `fnet_join_multicast`, `fnet_leave_multicast` |
| `tcp_new` + `tcp_bind` + `tcp_listen_with_backlog` | `fnet_listen(net, &local, backlog, buffers_or_NULL, options_or_NULL, &listener)` |
| `tcp_accept` callback | after a poll, `fnet_accept(net, listener, &stream)`: `FNET_OK`, or `FNET_ERR_WOULD_BLOCK` for none yet |
| `tcp_new` + `tcp_connect` | `fnet_connect(net, &remote, &local_or_NULL, buffers_or_NULL, options_or_NULL, &stream)` |
| `ERR_RTE` from `tcp_connect` | `FNET_ERR_UNADDRESSABLE` from `fnet_connect` |
| `connected` callback | after a poll, `fnet_tcp_status`: `may_send` is 1 |
| `tcp_write` + `tcp_output` | `fnet_tcp_send` (queues what fits; the next poll sends), or `fnet_tcp_reserve` and `fnet_tcp_commit` to write in place |
| `tcp_sndbuf` | `fnet_tcp_status`: `send_capacity - send_queue` |
| `tcp_sent` callback | after a poll, `fnet_tcp_status`: `send_queue` and `state` (see [the count](#what-lwip-has-that-this-does-not)) |
| `tcp_recv` callback + `tcp_recved` | after a poll, `fnet_tcp_recv` (copies and takes), or `fnet_tcp_peek_slice` then `fnet_tcp_consume`, or `fnet_tcp_peek` then `fnet_tcp_consume` to read in place |
| `tcp_recv` with `p == NULL` (the peer closed) | `FNET_ERR_FINISHED` from `fnet_tcp_recv` once every octet was read |
| `tcp_err` callback | after a poll, `fnet_tcp_status`: `state` is `FNET_CLOSED`; once every octet was read, `fnet_tcp_recv` gives `FNET_ERR_RESET` (`ERR_RST`), `FNET_ERR_REFUSED` or `FNET_ERR_TIMED_OUT` (`ERR_ABRT`) |
| `tcp_shutdown(pcb, 0, 1)` | `fnet_tcp_shutdown` (the handle stays valid) |
| `tcp_close` | `fnet_tcp_close(net, &stream)` |
| `tcp_abort` | `fnet_tcp_abort(net, &stream)` |
| closing a listening pcb | `fnet_listener_close(net, &listener)` |
| `tcp_nagle_disable`, `SOF_KEEPALIVE`, `pcb->ttl`, `pcb->tos` | `fnet_tcp_options`, change the field, `fnet_tcp_set_options` |
| `udp_new` + `udp_bind` | `fnet_bind_udp(net, &local, buffers_or_NULL, options_or_NULL, &socket)` |
| `udp_sendto` | `fnet_udp_send_to`, or `fnet_udp_reserve` and `fnet_udp_commit` to write in place |
| `ERR_RTE` from `udp_sendto` | `FNET_ERR_UNADDRESSABLE` from `fnet_udp_send_to`; if the route goes away after the send, `fnet_udp_take_error` tells once the datagram's turn to go has come |
| `pcb->ttl` of a UDP pcb | `fnet_udp_options`, change the field, `fnet_udp_set_options` |
| `udp_recv` callback | after a poll, `fnet_udp_recv_from`, or `fnet_udp_peek` and `fnet_udp_consume` to read in place |
| `ip_current_header()` in it, for the IP options | `fnet_udp_peek_options`, before the datagram is taken |
| `udp_remove` | `fnet_udp_close(net, &socket)` |
| a DHCP client's socket, sending from 0.0.0.0 | `fnet_start_bootstrap`, `fnet_bootstrap_send_broadcast`, `fnet_bootstrap_recv_from`, then `fnet_end_bootstrap` |
| `lwip_strerr` | `fnet_error_message` |

`FNET_FAMILY_NONE` in an endpoint's address is `IP_ADDR_ANY` for a
listen or a bind. Port 0 takes an ephemeral port for `fnet_connect` and
`fnet_bind_udp`; it is refused for `fnet_listen`.

## In-place buffers

`fnet_tcp_reserve`, `fnet_tcp_peek`, `fnet_udp_reserve` and
`fnet_udp_peek` give a pointer into the socket's own buffer, where
lwIP gives a `pbuf`. One such buffer is out per network at a time. Until
the matching call gives it back (`fnet_tcp_commit`, `fnet_tcp_consume`,
`fnet_udp_commit`, `fnet_udp_consume`) or `fnet_cancel` does, every other
call on the network, `fnet_poll` included, gives `FNET_ERR_BUSY`. So the
octets never move under the program, and a program that forgets to give
a buffer back sees it at its next call. A commit gives the room back even
when it refuses the count.

## An echo server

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

The same server on `fictionet.h`: the callbacks are the work after each
poll, and the receive takes only what it could send.

```c
fnet_endpoint_t local = {.port = 7};
fnet_tcp_listener_t listener;
fnet_tcp_stream_t conns[MAX_CONNS];
int nconns = 0;
fnet_listen(net, &local, 4, NULL, NULL, &listener);
for (;;) {
    fnet_poll(net, &device, now_us(), NULL);
    fnet_tcp_stream_t conn;
    if (fnet_accept(net, listener, &conn) == FNET_OK) {  /* on_accept */
        if (nconns < MAX_CONNS)
            conns[nconns++] = conn;
        else
            fnet_tcp_close(net, &conn);
    }
    for (int i = 0; i < nconns;) {                       /* on_recv */
        const uint8_t *data;
        uint8_t line[256];
        size_t n = 0, sent = 0;
        fnet_err_t e = fnet_tcp_peek(net, conns[i], sizeof line, &data, &n);
        if (e == FNET_OK) {
            memcpy(line, data, n);
            fnet_cancel(net);                            /* buffer back */
            e = fnet_tcp_send(net, conns[i], line, n, &sent); /* tcp_write */
            if (e == FNET_OK)
                fnet_tcp_consume(net, conns[i], sent);   /* tcp_recved */
        }
        if (e == FNET_OK || e == FNET_ERR_WOULD_BLOCK) {
            i++;
        } else {                  /* p == NULL, or the connection failed */
            fnet_tcp_close(net, &conns[i]);
            conns[i] = conns[--nconns];
        }
    }
}
```

`examples/echo_server.c` is a whole program with a server like this one and
a client on the same network over a loopback device; `examples/udp_client.c`
is a UDP client and an echo service on two networks joined by a link. The
crate's tests build both with the system's C compiler and run them.

## What lwIP has that this does not

- **Per-socket callbacks** (`tcp_accept`, `tcp_recv`, `tcp_sent`,
  `tcp_err`, `tcp_poll`, `udp_recv`): by design. The program asks after
  each poll. `tcp_poll`'s periodic call is the program's own loop.
- **The count acknowledged since the last call** (`tcp_sent`'s `len`):
  the status gives `send_queue`, the octets not yet acknowledged. After a
  poll, the octets acknowledged since the last look are the old `send_queue`,
  plus what the sends since then accepted, less the new `send_queue`. Look at
  `state` in the same status first. In `FNET_CLOSED` the queue is empty however
  the connection ended, a timeout included, so the count stops at the last look
  before it. Acknowledged means that the other machine has the octets, not
  that the program there has read them.
- **Why packets of a connection were lost** (the Rust API's `take_error`): no
  C call yet. How a connection ended comes from `fnet_tcp_recv`. For
  datagrams there is `fnet_udp_take_error`.
- **Routes other than the default** (`set_routes`), reading back addresses
  and routes, `source_address`, `has_multicast_group`, `learn_neighbor`,
  `udp_max_sizes`, and a listener's status, settings and abort: in the Rust
  API, no C call yet (`fnet_is_listening` gives part of the status).
- **`udp_connect` and `udp_disconnect`**: none yet. Pass the remote to
  each send and check the sender of each datagram.
- **The local address a datagram came to, or goes from**: the Rust API's
  `UdpMetadata` carries it; the C calls give and take the remote end only.
- **The settings and status of a bootstrap socket**: in the Rust API, no C
  call yet.
- **Changing the hardware address of a network**, `netif_set_link_up`
  and `netif_set_down`, the partial polls (`poll_ingress_single`,
  `poll_egress`), and the interface's other settings (`any_ip`, the
  reassembly timeout, the receive limit): in the Rust API, no C call yet.
- **Raw sockets, ICMP echo (`ping`), `AutoIP`, PPP, SNMP, `netconn` and the
  BSD socket layer**: none. DHCP and DNS are engines in the SDK that run
  over a UDP socket (`fictionet-engine-dhcp`, `fictionet-engine-dns`), in
  Rust; a C DHCP client uses `fnet_start_bootstrap`.
- **Choosing how many runs of early octets a TCP socket keeps**
  (`TcpBuffers::early_runs` in Rust): each socket keeps 256, the default.
- **`LWIP_TCP_KEEPALIVE` defaults and `TCP_MSS` as build options**: the
  settings are per socket (`fnet_tcp_options_t`), and the MSS follows the
  device's MTU.
