# TCP sockets over whole IP packets

This copy uses smoltcp 0.14.0, under the license in LICENSE-0BSD.txt.
The upstream release is https://github.com/smoltcp-rs/smoltcp/releases/tag/v0.14.0.

The caller supplies whole TCP packets, an explicit clock, an MTU, a local
address, and the random seed in `iface::Config`. `Socket::process` takes a
parsed segment; `Socket::dispatch` emits a segment through a closure.
`Socket::poll_at` and `SocketSet` expose the next work without a runtime.

Receive and send buffers use upstream byte rings backed by borrowed slices
or owned vectors. `Socket::peek` borrows unread bytes without consuming them.
Cloning a socket copies its rings into independent owned storage and clones
its options. The receive and send capacities bound the buffered bytes.

Handshake options are configured with `set_syn_options` and
`set_syn_ipv4_options`. A socket's generic `SegmentOptions` type sees
incoming and outgoing segments, rewrites application bytes within the room
provided, and releases held bytes synchronously after application reads.
An ordinary abort preserves unread bytes; a hook reset rejects them.

Transport settings control option layout, receive windows, timestamps,
acknowledgments, keepalive payloads, and time wait. Separate setters select
the hop limit, IPv4 identification, and advertised MSS. IPv4 packet helpers
expose the DF flag, identification, and TTL; TCP representations can ignore
unsupported window scaling and SACK extensions.

`SocketState` reads connections without callbacks, with instants relative to an
explicit time. `shift_times` moves retained instants with a cloned world's
clock. A state projection returns `None` when an installed callback or an
unrepresentable clock difference prevents a complete projection.
