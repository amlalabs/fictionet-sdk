# HTTP/1.1 on Fictionet TCP

The program owns Net, the device, its sites and the inputs to each visit.
A server owns one TCP listener and the work on its accepted connections.
A client owns one stream to one origin. Neither polls the network. See the
[Reddit client and server](tests/reddit.rs) and [device loop](../web-apps/reddit/examples/serve/linux.rs).

Use the same microsecond clock for network polls, clients and servers.
Supply Unix seconds at tick zero in the limits to add Date. For cleartext HTTP the
program supplies all time and randomness. To branch a simulation,
copy the network, devices, HTTP values, site and future inputs together.
A handle used on its original network still names the original socket.

The web driver has no proof yet. The [TCP/IP stack and HTTP/1.1 engine](../../docs/proofs.md) have separate proofs.

## Serving a site

1. Give a listener and limits to `Server::http1`. Connection capacity
   is separate from the backlog. A full server leaves new accepts in Net.
2. Call `drive(now, &mut net, &site, budget)`. One unit buys an admission
   probe or a connection transition. The server offers the head to
   `Site::begin`. Refuse there with a final reply or start a private upload.
   An automatic Continue may already be on its way.
3. `Site::receive` reports the number of bytes taken from the front of
   the piece. Zero retains that piece and stops TCP reads on that row.
   Drive again on application progress. Keep effects private to the
   upload until finish. Dropping an incomplete upload must discard them.
   A small site can use the [bounded form](../web-apps/common/src/upload.rs).
4. On `Turn::Request(ready)`, inspect the origin and TCP peer if needed,
   then call `ready.answer(&mut site, visit)`. This commits once via
   `Site::finish`. Dropping the borrow leaves the request pending. The
   server owns the reply through partial writes. A failure after commit
   does not undo a site action.
5. On More, drive again. Idle reports a quiet rotation. Run on network
   or site progress and at the earliest wake. Allow Net to send before
   sleeping. Use `server.abort(&mut net)` to release the listener and
   remaining sockets. A dropped value cannot close handles in Net.

Fields preserve order, repeated lines and byte values. Use `one` when
duplicates are a problem and `values` to iterate all lines. The driver
owns routing, framing and Date. Check the target origin at each visit.
Only the transport supplies the peer address and port. Trailers stay
separate. The driver does not support tunnels or upgrades.

## Serving HTTPS

With the optional `rustls` feature use
`Server::<MySite>::https(listener, config, limits)` on a dedicated
listener. Give it a rustls server configuration with a certificate
resolver for the names you serve. Use the same site, drive loop and
request handling as for cleartext. See the [two-name example](tests/https.rs).

The listener disables early data. It offers only HTTP/1.1 and also accepts
a client that omits ALPN. Each request needs a host matching the TLS
server name, including on a reused connection. A mismatch gets 421
before the site sees the request. The site sees `Scheme::Https` and
the default port is 443. The idle clock starts at TCP acceptance, so a
client that never begins TLS still loses its place at the deadline.

This adapter requires the standard library. A live rustls server cannot
be cloned. Its provider draws randomness independently, so replaying the
network inputs cannot reproduce a TLS connection. The client below
supports cleartext HTTP only.

## Sending a request

Give a TCP stream and an HTTP origin to `Client::http1`. Call `take_above`
with an owned request. A refusal returns the entire request. The client
admits one exchange at a time and never replays it. Alternate `drive`
with network polls. Pull `give_above` after each turn for interim and
final heads, content, and an end or failure. Drive through `close` until
the handle is released, or use `abort` to end the exchange immediately.

Both directions accept a `Body` that owns its cursor and returns at most
one granted piece at a time. A known length is exact. An unknown one
uses chunked framing. See the [transfer tests](tests/transfer.rs).
The driver limits pieces to 8 KiB. The configured content limit defaults
to 1 GiB. This is a length check. Only the application decides what to
store. Size TCP queues and retained application data separately.

## Running the checks

Follow the [isolation instructions](../web-apps/common/README.md).
The Linux curl check needs unprivileged user and network namespaces,
ip and curl. It runs curl and its local byte relay in a fresh namespace
with only loopback. The simulated peer uses Fictionet TCP.

Ordinary `cargo test` leaves out checks that start an external client.
Run the Reddit logins over HTTP and HTTPS and the Paste and Git checks with

```sh
cargo test -p fictionet-web -p fictionet-web-app-paste -p fictionet-web-app-github --features fictionet-web/rustls --test git --test curl --test site -- --ignored
```

The `test-web-clients` step of `cargo xtask verify` runs these checks.
Each test starts both ends under `unshare -Urn` and brings up only
loopback. If the host denies namespace creation, verification fails.
Use a Linux host that allows it.
