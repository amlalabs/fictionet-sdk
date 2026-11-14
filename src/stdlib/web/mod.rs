//! Websites by hostname: a whole network of sites in a few lines.
//!
//! Start here when the world you want is a set of websites, real or made
//! up, for an agent to browse. [`Sites`] takes a callback that decides, for
//! each hostname, whether a site exists and what it is. It builds the whole
//! network around the answers: DNS, addresses, a router, one machine per
//! address, TLS, and HTTP. You write only the sites.
//!
//! `Sites` is a preset on [`net::Net`](fictionet::stdlib::world::net::Net):
//! each site is a [`fictionet::stdlib::world::net::Host`] with a DNS name per
//! site and a [`fictionet::stdlib::web::httpd::Server`] on ports 80 and 443,
//! made when its name is first looked up. HTTP is
//! [`fictionet::stdlib::web::httpd`], a service like any other. A world that
//! needs other services next to its websites builds on `Net` directly.
//!
//! In this world, two sites are served by the world's own axum routers.
//! `en.wikipedia.org` has the IPv4 and IPv6 addresses it has on the real
//! internet. `api.stripe.com` serves a bad certificate one time in ten.
//! `github.com` and every name under it pass through to the real GitHub.
//! Every other name does not exist. The certificates come from the world's
//! own certificate authority (CA). The world function gets its context
//! ([`fictionet::Cx`]) and its sandboxes
//! ([`fictionet::Attachments`]), as [A world in code](crate#a-world-in-code) explains:
//!
//! ```
//! # fictionet::cfg_web_proxy! {
//! # use std::net::{Ipv4Addr, Ipv6Addr};
//! # use std::sync::Arc;
//! # use fictionet::{Attachments, Cx, Result, stdlib::web};
//! # use fictionet::stdlib::services::tls::CertifiedKey;
//! # struct Certs { wikipedia: Arc<CertifiedKey>, stripe: Arc<CertifiedKey>, bad: Arc<CertifiedKey>, github: Arc<CertifiedKey> }
//! # fn my_certs() -> Result<Certs> { unimplemented!() }
//! async fn world(fcx: Cx, attachments: Attachments) -> Result {
//! #   let wiki: axum::Router = axum::Router::new();
//! #   let fake_stripe: axum::Router = axum::Router::new();
//!     // Yours: an Arc<CertifiedKey> per certificate, each issued by the world's CA.
//!     let certs = my_certs()?;
//!
//!     let budget = fictionet::Budget::new(fictionet_host::Client::TLS_BUDGET);
//!     let client = Arc::new(fictionet_host::Client::new(&budget)?);
//!     let upstream = web::proxy(&fcx, client)?;
//!     web::Sites::new(fictionet_extras::network::cdn_pools(), move |host: &str| match host {
//!         "en.wikipedia.org" | "www.wikipedia.org" => Some(
//!             web::SiteConfig::handler(fictionet_extras::httpd::tower(wiki.clone()))
//!                 .at(Ipv4Addr::new(185, 15, 59, 224))
//!                 .at("2a02:ec80:300:ed1a::1".parse::<Ipv6Addr>().unwrap())
//!                 .tls(certs.wikipedia.clone()),
//!         ),
//!         "api.stripe.com" => Some(
//!             web::SiteConfig::handler(fictionet_extras::httpd::tower(fake_stripe.clone())) // an axum::Router
//!                 .tls_with({
//!                     let (real, fake) = (certs.stripe.clone(), certs.bad.clone());
//!                     move |fcx| if fcx.random_f64() < 0.1 { fake.clone() } else { real.clone() }
//!                 }),
//!         ),
//!         h if h == "github.com" || h.ends_with(".github.com") => Some(
//!             web::SiteConfig::handler(upstream.clone()) // the real site, over the world's own network
//!                 .tls(certs.github.clone()), // github.com and *.github.com
//!         ),
//!         _ => None, // NXDOMAIN: the world stays closed
//!     })
//!     .start(&fcx, attachments)?;
//!     Ok(()) // the sites keep running after the world returns
//! }
//! # }
//! ```
//!
//! For HTTPS to work, the sandbox must trust the world's CA, and each site
//! must have a certificate for its names. [`SiteConfig::tls`] gives a site its
//! certificate. A site without `tls` serves plain HTTP only. Port 443 is
//! closed at its address, unless another site there has `tls`: then a TLS
//! handshake for its name is rejected.
//!
//! # The callback
//!
//! The callback runs the first time a hostname is looked up in DNS.
//!
//! - `Some(site)`: the site gets an address, a machine and a route, and DNS
//!   answers with that address.
//! - `None`: no site has that name. DNS answers NXDOMAIN, unless a name
//!   below it has a site.
//!
//! A lookup asks about its own name only: looking up `www.example.com`
//! runs the callback for `www.example.com`, and never for `example.com`
//! or `com`, so one lookup places at most one site. A name the callback
//! turned down still exists once a name below it has a site, as an empty
//! name that answers NODATA (RFC 8020 §2), and looking it up runs the
//! callback again, which may now give it a site. The root is never asked
//! about, nor a name whose first label is `*`. Names other hosts of the
//! network declare answer with their hosts' addresses, without the
//! callback.
//!
//! A site exists only once its name has been looked up. Connecting straight
//! to an IP address, without a lookup, works only if a site already lives
//! there. A TCP connection names only an address and a port, so a world
//! cannot learn the hostname before it must accept or refuse the
//! connection. An address with no site gets an ICMP "host unreachable"
//! reply. On a machine that exists, a TLS handshake or request for a name
//! that has no site at that address is rejected with `unrecognized_name`
//! or answered with `421 Misdirected Request` (unless a site there is the
//! [`default_host`](SiteConfig::default_host), which answers such requests). The
//! callback is not run for names seen there.
//!
//! A site is kept for the whole run: the callback runs once for a name it
//! gives a site, so the site keeps its state between requests, and the
//! agent always sees the same address for the name. A site that should
//! change over time does so inside its handler. A name turned down is not
//! kept, so looking it up again runs the callback again, and a name may
//! come into being as the world runs.
//!
//! A callback that opens a whole domain, such as every name under
//! `github.com`, gives a site, and a machine (about 11 KiB) for each of its
//! addresses, to every such name the agent tries. At most 20,000 names
//! get a site, unless [`Sites::max_sites`] sets another limit. Past it,
//! a new site gets SERVFAIL before it receives an address or a machine.
//!
//! A world can report typed facts from its name-resolution callback.
//!
//! # Handlers
//!
//! [`SiteConfig::handler`] takes an [`httpd::Handler`], which receives a
//! [`Request`] with a pooled head, its body and typed [`Site`] metadata.
//! The connection, clock and randomness are borrowed through [`httpd::Exchange`].
//! Tower services such as axum routers use the explicit allocating
//! `fictionet_extras::httpd::tower` adapter. A request's body is read whole
//! before the handler is called, up to 64 MiB; past that the answer is `413`.
//!
//! # Passing a site through to the real one
//!
//! A site whose handler is `web::proxy(&fcx, client)?`, such as `github.com` above, shows
//! the agent the real site's pages. Each request then travels over two
//! separate connections:
//!
//! 1. **From the sandbox to the world.** The agent's TLS connection ends at
//!    the world. The world finishes the handshake with the certificate from
//!    the site's [`tls`](SiteConfig::tls) config: one for `github.com`, issued by
//!    the world's CA. The sandbox must trust that CA, as it must for any
//!    site in the world. The agent sees the world's certificate, never
//!    GitHub's.
//! 2. **From the world to the real site.** For each request, the world
//!    process makes a new HTTPS request through its operating system's
//!    network, as any program on the host would. It resolves the name with
//!    the host's DNS, sends the name as its TLS SNI, and checks the real
//!    certificate against the Mozilla root store (`webpki-roots`). It
//!    offers HTTP/2 and HTTP/1.1, and uses whichever the real site picks.
//!    The scheme, host and port come from the [`Site`] of the agent's
//!    request, and the path and query from its URI. The `Host` header is
//!    set to that host. Hop-by-hop headers (`Connection`, `Keep-Alive`,
//!    `Transfer-Encoding` and the like) are dropped both ways. Every other
//!    header, and the body, passes through unchanged.
//!
//! Only an exact match to a registered host can be proxied. A request
//! routed through [`default_host`](SiteConfig::default_host) gets `421 Misdirected
//! Request` before any upstream I/O. Use `web::forward(&fcx, upstream, client)?` for a
//! catch-all that forwards to one fixed origin.
//!
//! The certificate for `github.com` lists `github.com` and `*.github.com`
//! as its names, so it covers `api.github.com` too. A name two levels
//! deeper, such as `a.b.github.com`, needs a certificate of its own.
//!
//! If the real site cannot be reached, the agent gets `502 Bad Gateway`.
//!
//! # Serving an existing HTTP service at a real name
//!
//! A team may have HTTP services that stand in for real ones, such as
//! Python clones of Gmail or Slack on local ports. A world serves each
//! clone at the real hostname over HTTPS, with the world's certificate for
//! that name. The clone needs no change.
//! `web::forward(&fcx, upstream, client)?` (feature `web-proxy`) forwards every
//! request to one fixed origin over the world's own network. It takes the
//! scheme and authority from `upstream` and ignores its path. An upstream
//! without an `http` or `https` scheme, or without an authority, is an
//! error.
//!
//! The request's path, query, body, and original `Host` header are kept,
//! so the Gmail clone sees `Host: gmail.googleapis.com`. Hop-by-hop headers
//! are dropped both ways. An unreachable upstream gives `502 Bad Gateway`.
//! It works with any executor and can use host I/O in either clock mode:
//! use [`fictionet::run`]. In a lab, `web::forward` returns an error.
//!
//! `web::proxy(&fcx, client)?` goes to the real site for the name; `web::forward`
//! goes to the one origin you give it, whatever the name.
//! Return one [`SiteConfig`] per name the clone answers, such as `slack.com` and
//! `api.slack.com`, each with a certificate from the world's CA that lists
//! that name. The sandbox must trust that CA.
//!
//! ```
//! # fictionet::cfg_web_proxy! {
//! # use fictionet::stdlib::{codec::Wire, services::ca::Ca, web};
//! # use fictionet_test_support::sandbox;
//! # use fictionet::stdlib::protocols::{dns::rr::{RData, RecordType}, http1, x509::{Time, Validity}};
//! # use std::{net::{Ipv4Addr, SocketAddr}, sync::Arc, time::{Duration, UNIX_EPOCH}};
//! # tokio::runtime::Builder::new_multi_thread().worker_threads(2).enable_all().build()?
//! #     .block_on(async {
//! # tokio::time::timeout(Duration::from_secs(30), async {
//! let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await?;
//! let upstream: http::Uri = format!("http://{}", listener.local_addr()?).parse()?;
//! // Stands in for the team's clone. Any HTTP server on a local port works.
//! let service = hyper::service::service_fn(
//!     |request: http::Request<hyper::body::Incoming>| async move {
//!         http::Response::builder()
//!             .status(200)
//!             .header("content-type", "application/json")
//!             .header("x-clone-host", request.headers()["host"].clone())
//!             .body(r#"{"messages":[]}"#.to_owned())
//!     },
//! );
//! # let server = tokio::spawn(async move {
//! #     while let Ok((stream, _)) = listener.accept().await {
//! #         tokio::spawn(async move {
//! #             hyper::server::conn::http1::Builder::new()
//! #                 .serve_connection(hyper_util::rt::TokioIo::new(stream), service)
//! #                 .await
//! #         });
//! #     }
//! # });
//! let world = move |fcx| async move {
//! #     let start = UNIX_EPOCH + Duration::from_secs(1_800_000_000);
//! #     let ca = Ca::new(&fcx, "World CA")?;
//! #     let leaf = ca.issue(&fcx, &["gmail.googleapis.com"], Validity {
//! #         not_before: Time::from_unix(1_700_000_000)?,
//! #         not_after: Time::from_unix(1_900_000_000)?,
//! #     })?;
//! #     let config = leaf.certified_key();
//! #     let mut roots = rustls::RootCertStore::empty();
//! #     roots.add(ca.cert_der())?;
//! #     let roots = Arc::new(roots);
//! #     let (attacher, attachments) = fictionet::attachments();
//!     let budget = fictionet::Budget::new(fictionet_host::Client::TLS_BUDGET);
//!     let client = Arc::new(fictionet_host::Client::new(&budget)?);
//!     let gmail = web::forward(&fcx, upstream, client)?;
//!     web::Sites::new(fictionet_extras::network::cdn_pools(), move |name: &str| match name {
//!         "gmail.googleapis.com" => Some(
//!             web::SiteConfig::handler(gmail.clone()).tls(config.clone()),
//!         ),
//!         _ => None,
//!     })
//!     .start(&fcx, attachments)?;
//! #     let machine = sandbox::machine(
//! #         &fcx, attacher.attach("agent")?, Ipv4Addr::new(10, 0, 0, 2),
//! #     );
//! #     let answer = machine.lookup(&fcx, Ipv4Addr::new(10, 0, 0, 1).into(),
//! #         "gmail.googleapis.com", RecordType::A).await?;
//! #     let address = answer.answers.iter().find_map(|r| match r.data {
//! #         RData::A(a) => Some(a.0),
//! #         _ => None,
//! #     }).ok_or_else(|| fictionet::Error::msg("no IPv4 address"))?;
//! #     let mut conn = machine.tls(&fcx, SocketAddr::new(address.into(), 443),
//! #         "gmail.googleapis.com", Some(&roots), start).await?;
//!     let request = http1::Request::parse(
//!         b"GET /gmail/v1/users/me/messages HTTP/1.1\r\nHost: gmail.googleapis.com\r\n\r\n",
//!     )?;
//!     let response = sandbox::request(&fcx, &mut conn, &request).await?;
//!     assert_eq!(response.head.status, 200);
//!     assert_eq!(response.body, br#"{"messages":[]}"#);
//!     assert!(response.head.headers.iter().any(|h|
//!         h.name.eq_ignore_ascii_case("x-clone-host") && h.value == b"gmail.googleapis.com"
//!     ));
//!     fcx.cancel();
//!     Ok(())
//! };
//! let handle = tokio::runtime::Handle::current();
//! let (finished, result) = tokio::sync::oneshot::channel();
//! let thread = std::thread::spawn(move || {
//!     let _entered = handle.enter();
//!     let outcome = fictionet::block_on(fictionet::run(fictionet::Seed::random(), world));
//!     let _ = finished.send(outcome);
//! });
//! let outcome = result.await?;
//! thread.join().expect("the world thread panicked");
//! outcome?;
//! # server.abort();
//! # Ok::<(), fictionet::Error>(())
//! # }).await?
//! # })?;
//! # }
//! # Ok::<(), fictionet::Error>(())
//! ```
//!
//! # What `start` builds
//!
#![doc = include_str!("../../../docs/diagrams/sites-network.svg")]
//!
//! - **The sandboxes' side.** Every sandbox that attaches, now or later,
//!   joins the same two subnets: `10.0.0.0/24` for IPv4, with the gateway
//!   and the DNS server at `10.0.0.1`, and `2001:db8::/64` for IPv6, with
//!   the gateway and the DNS server at `2001:db8::1`.
//!   [`subnet`](Sites::subnet) changes either one. A DHCP server hands out
//!   IPv4 addresses to sandboxes that ask for one, such as a test, or a VM
//!   attached with `fictionet attach tap` and no IPv4 address flags,
//!   whose DHCP then goes to the world. Attach sets a `tun` sandbox's
//!   addresses itself, from `--ip-addr` and `--ip-addr-v6`, and runs no
//!   DHCP client. A sandbox with a fixed address is known by the source
//!   address of its first packet. Either way, the router gets a `/32` or
//!   `/128` route for each address through
//!   [`fabric::wire`](fictionet::fabric::wire), and loses it when
//!   the sandbox detaches.
//! - **Each sandbox owns one address of each family, and only those.** The
//!   agent is the adversary and can send any packet it likes, so addresses
//!   are bound to attachments, not trusted from packets. The rules below
//!   are for IPv4. IPv6 follows the same rules, without DHCP: see
//!   [IPv6](#ipv6).
//!   - DHCP leases are keyed by attachment, not by the MAC address or client
//!     ID in the request, which the agent controls. An attachment holds at
//!     most one lease. Asking again returns the same address. A request for
//!     a specific address is granted only if that address is free.
//!   - DHCP from `0.0.0.0` to the DHCP server is always accepted, before and
//!     after binding, since a client that restarts sends from `0.0.0.0`
//!     again.
//!   - An address offered by DHCP is held for that attachment, and bound
//!     only when the server acknowledges it. A static address is bound from
//!     the first packet that is not DHCP, only if it is inside the subnet,
//!     not the gateway, and not held or bound for another attachment.
//!     Otherwise the packet is dropped and the attachment stays unbound.
//!   - After binding, every other packet from that attachment must carry
//!     its address as the source. Others are dropped. A sandbox cannot take
//!     another's route, because [`fabric::wire`](fictionet::fabric::wire)
//!     is only called for a newly bound, free address.
//!   - The binding ends when the sandbox detaches, and the address becomes
//!     free again. Its TCP connections to the sites and the gateway are
//!     reset first, so data still on its way to it, such as the rest of a
//!     download, never reaches the next sandbox to take the address.
//! - **Sandboxes cannot reach each other.** Each sandbox's packets pass
//!   through a small filter task before the router. It drops any packet
//!   addressed to the sandboxes' subnet other than the gateway. There is no
//!   option to turn this off: two agents in separate eval samples must not
//!   see each other. A world that wants sandboxes on one shared network wires it
//!   by hand with a [`Fabric`](fictionet::stdlib::network::net::Fabric).
//! - **Fragments are put back together in each sandbox's filter.** Each
//!   fragment must pass the checks above on its own. The filter then holds
//!   it until its packet is whole, and sends the router only whole packets,
//!   with the rules and limits of
//!   [`split_protocols`](fictionet::stdlib::network::ip::split_protocols): overlapping
//!   fragments drop the packet, unfinished packets are dropped after 30
//!   seconds (IPv4) or 60 seconds (IPv6), and at most 4 MiB of fragments
//!   wait in each filter. A filter's fragments end with it, so a fragment a
//!   sandbox sent before it detached can never complete a packet for the
//!   next sandbox to take its address.
//! - **DNS** at the gateway, at both of its addresses: a recursive
//!   resolver with no route to the internet. It answers A and
//!   AAAA records for sites, NODATA for other record types of their names,
//!   and NXDOMAIN for names the callback turned down, with an SOA for the
//!   sandbox's resolver to cache. Answers set RA, as a resolver's do.
//! - **Addresses.** Every site has an IPv4 and an IPv6 address, unless it
//!   is made [`ipv4_only`](SiteConfig::ipv4_only) or
//!   [`ipv6_only`](SiteConfig::ipv6_only). A site with [`at`](SiteConfig::at) uses the
//!   addresses given there. For a family without one, it gets a free
//!   address from the world's [`Pools`],
//!   given to [`Sites::new`]. Sites with the same address share one
//!   machine.
//! - **A router** with one route per machine, added as sites appear. A
//!   packet for any other address gets an ICMP "host unreachable" reply, or
//!   an ICMPv6 "address unreachable" reply, so a client fails immediately
//!   with "No route to host" instead of waiting for a timeout.
//! - **Ports 80 and 443.** Ports belong to an address, not a site, because
//!   a TCP connection names only an address and port until the client sends
//!   a hostname. Port 80 is open on every machine. Port 443 is open on a
//!   machine if any site at its address has [`tls`](SiteConfig::tls), and refuses
//!   connections otherwise. Once the client names a host:
//!   - a site with `tls`: served over HTTPS on 443. On port 80 it answers
//!     with a 301 redirect to https, unless it also has
//!     [`plain_http`](SiteConfig::plain_http): then its handler answers on port
//!     80 too.
//!   - a site without `tls`: served over plain HTTP on 80. A TLS handshake
//!     for its name on 443 is rejected with `unrecognized_name`.
//! - **HTTP/1.0, HTTP/1.1 and HTTP/2** on every connection: HTTP/1 with
//!   [`httpd::Http1`] and HTTP/2 with [`httpd::Http2`], both with `std` alone.
//!   Over TLS, the version is agreed in the handshake (ALPN): `start` sets
//!   each config's ALPN list to `h2` and `http/1.1`, so a browser gets HTTP/2 and
//!   `curl` gets what it asks for. Without TLS, the version is read from the
//!   first bytes the client sends, or a client upgrades with `Upgrade: h2c`.
//!   Each HTTP/2 stream is a child of the connection's layer, and its
//!   handler's async work runs in the connection's
//!   [region](fictionet::Cx#regions).
//! - **Routing by host.** A Host field selects the site, or the authority
//!   of an absolute target when no Host field is present. Matching ignores
//!   ASCII case, ports and trailing dots. Unknown hosts get `421` unless
//!   the listener has a [`default_host`](SiteConfig::default_host).
//! - **Typed site metadata.** Handlers read `request.site`. Its scheme,
//!   port and SNI come from the connection; its name and [`Routing`] say
//!   how the host matched. The extras tower adapter explicitly allocates
//!   an HTTP request and inserts this [`Site`] for axum's `Extension` extractor.
//!
//! How one sandbox's IPv4 address is bound, as its filter sees it:
//!
#![doc = include_str!("../../../docs/diagrams/sites-binding.svg")]
//!
//! # IPv6
//!
//! The network `Sites` builds is dual-stack, as most of the real internet
//! is. A sandbox attached with IPv6 reaches every site over either family.
//! These are its attach flags:
//!
//! ```text
//! fictionet attach tun --world unix:/run/fictionet/world.sock --name agent \
//!     --ip-addr 10.0.0.2/24 --gateway 10.0.0.1 --dns 10.0.0.1 \
//!     --ip-addr-v6 2001:db8::2/64 --gateway-v6 2001:db8::1 --dns-v6 2001:db8::1
//! ```
//!
//! A client that looks up a name gets both an A and an AAAA record.
//! glibc's `getaddrinfo` puts the IPv6 address first, so most clients try
//! IPv6 first. Clients that implement Happy Eyeballs (RFC 8305), such as
//! curl, fall back to IPv4 if IPv6 fails or is slow.
//!
//! Why these prefixes:
//!
//! - **The sandboxes' subnet, `2001:db8::/64`,** is the documentation
//!   prefix, so it never collides with a real network. It is not a unique
//!   local (`fd00::/8`) prefix on purpose. Clients sort addresses by the
//!   rules of RFC 6724, and with a unique local source address they prefer
//!   IPv4 for every site with a global address. With a global-looking
//!   source address, they prefer IPv6, as on a real dual-stack network.
//!
//! How IPv6 works here:
//!
//! - **Addresses are static.** `Sites` runs no DHCPv6 and sends no router
//!   advertisements. A sandbox's IPv6 address is bound by its first packet
//!   from an address inside the subnet, other than the subnet's first
//!   address and the gateway. After that, the rules are the same as for
//!   IPv4: other sources are dropped, and the address is free again when
//!   the sandbox detaches.
//! - **The kernel's own packets do no harm.** A Linux sandbox sends router
//!   solicitations and multicast listener reports from its link-local
//!   address as soon as `tun0` comes up. Packets to multicast addresses are
//!   dropped before binding, so they never bind the wrong address.
//! - **No neighbor resolution is needed.** A `tun` device carries IP
//!   packets with no link layer, so the sandbox's kernel sends to the
//!   gateway directly, without asking for its hardware address. A VM
//!   attached with `tap` does ask, and attach answers it on the VM's link
//!   (see [`lowering`](fictionet::guide::lowering#tap-ethernet-frames-with-the-ethernet-taken-off)).
//!   `Sites` sends no router advertisements, so such a VM gets its IPv6
//!   address from attach's `--ip-addr-v6`, or sets one itself.
//! - **Fallback is quick.** A site made [`ipv4_only`](SiteConfig::ipv4_only) gets
//!   NODATA for AAAA, so clients go straight to IPv4. One made
//!   [`ipv6_only`](SiteConfig::ipv6_only) gets NODATA for A. An address with no
//!   site gets "address unreachable" immediately. A sandbox attached without
//!   IPv6 has no IPv6 route, so its connections to an IPv6 address fail
//!   immediately and the client moves on to IPv4.
//! - **No MTU limit inside the world.** Packets cross the world as whole
//!   packets, and TCP sizes its segments from the sandbox's own MSS, so
//!   `Sites` never needs to send "packet too big".
//! - **Extension headers are checked as a host checks them.** The gateway
//!   and every machine check Hop-by-Hop Options, Routing and Destination
//!   Options headers as RFC 8200 asks, and take out the ones that pass, so
//!   TCP, UDP and ICMPv6 behind them work as they would without them. Each
//!   fragment's headers are checked as it arrives. A
//!   packet that fails is dropped, and answered with ICMPv6 "parameter
//!   problem" where the RFC asks for one, such as for a Routing header with
//!   segments left: the machines here forward no source-routed packets.
//!   Only the gateway and the machines answer that way. A packet to an
//!   address no machine has gets "address unreachable", whatever its
//!   headers say.
//!   [`split_protocols`](fictionet::stdlib::network::ip::split_protocols) lists the
//!   rules.
//! - **UDP always has a checksum.** A UDP datagram over IPv6 whose checksum
//!   field is zero is dropped, as RFC 8200 requires. Over IPv4, zero means
//!   the sender left the checksum out, and the datagram is accepted.
//!
//! [`Sites::ipv4_only`] turns IPv6 off for a world that models an IPv4-only
//! network. Sandboxes for such a world attach with the IPv6 flags omitted.
//!
//! # Observation
//!
//! A world reports its own typed facts from its handlers. To inspect packets,
//! wrap an end with [`network::tap`](crate::stdlib::network::tap) and use
//! the stdlib dissectors on the copies.
//!
//! # Details
//!
//! - **Names.** The callback gets each name in lowercase, without the
//!   trailing dot. Lookups of `Example.COM.` and `example.com` are the same
//!   lookup. Addresses have a TTL of an hour. A name turned down may be
//!   cached for a minute, the negative TTL of its SOA, since the callback
//!   may give it a site later.
//! - **Automatic addresses** are handed out in order from each pool's
//!   second address. Addresses inside the sandboxes' subnets are skipped, so a
//!   subnet inside a pool works too. A family with no pool, or whose pool a
//!   subnet covers, has no automatic addresses: sites without
//!   [`at`](SiteConfig::at) then have only the other family, and a site with
//!   neither gets NXDOMAIN.
//! - **Machines** answer pings, refuse TCP on ports other than 80 and 443
//!   with a RST, and answer UDP with ICMP "port unreachable", over both
//!   families. The gateway answers pings, and DNS on UDP and TCP port 53.
//! - **TLS without a name.** A handshake with no SNI, as from a client that
//!   connected to a bare IPv4 or IPv6 address, is rejected with
//!   `unrecognized_name`. Clients never send an IP address as the SNI, so
//!   certificates for IP addresses are never used.
//! - **Limits per sandbox.** Each sandbox address may have 256 connections
//!   open at once across all machines and gateway DNS listeners, with both
//!   HTTP ports counted together. A connection counts until it has finished
//!   closing, so one that the server closed but the sandbox never closed on its side
//!   still counts, for up to a minute. Past that, a new connection is reset
//!   as soon as it is accepted. Every open connection costs a machine a
//!   little on every packet, and machines are shared, so one sandbox must
//!   not slow a site down for the others.
//! - **Queues.** Each link inside the network, from a sandbox to the
//!   router and from the router to a machine, holds at most 4 MiB of
//!   packets each way, counting 64 bytes more for each packet. Past that,
//!   packets are dropped, as on a congested link, and TCP sends them
//!   again. Sandboxes that together send faster than the router forwards
//!   lose packets instead of growing the world's memory.
//! - **Timeouts.** A client has 10 seconds from connecting to finish its
//!   TLS handshake, or on port 80 to send the first bytes of its request.
//!   An HTTP/1.1 connection is closed when a request's headers take more
//!   than 30 seconds to arrive, which includes waiting between requests. A
//!   DNS-over-TCP connection is closed after 10 seconds with no query.
//! - **Lengths.** A response body whose length is known, such as a `String`
//!   or an `http_body_util::Full`, is sent with `content-length`, as real
//!   servers send it. A body of unknown length is sent chunked on HTTP/1.1.
//! - **HEAD.** The answer to a `HEAD` request has the headers a `GET` would
//!   get and no body, on HTTP/1.1 and HTTP/2. A body of known length keeps
//!   its length as `content-length`. Handlers need not handle `HEAD`
//!   themselves.
//! - **No host.** A request with no `Host` header and no authority gets
//!   `400 Bad Request`.
//! - **Half-close.** An HTTP/1 client that shuts down its side of the
//!   connection after its request (as `nc -N` and many HTTP/1.0 scripts
//!   do) still gets the response.
//! - **Handler errors.** A handler that returns an error gets the client a
//!   `500 Internal Server Error`. `proxy(&fcx)` errors, where the real site
//!   could not be reached, give `502 Bad Gateway`.
//! - **DHCP.** Leases last an hour, with renewal after 30 minutes. The
//!   answer carries the subnet mask, and the gateway as router and DNS
//!   server. Renewals are answered as long as the sandbox stays attached.
//!   RELEASE and DECLINE change nothing: the address stays bound until the
//!   sandbox detaches. INFORM from a sandbox's own address is answered with
//!   the settings, also when it is the sandbox's first packet. An INFORM
//!   does not bind the address. Replies go to the client's address if it
//!   has one, else to `255.255.255.255`. The subnet's network and broadcast addresses are
//!   never bound.
//!
//! # Changing the network around the sites
//!
//! `start` takes the world's [`fictionet::Attachments`], so it serves every
//! sandbox that attaches. To compose a path by hand, take each attachment
//! with [`Attachments::next`](fictionet::Attachments::next) and wrap its
//! interface with [`delay`](fictionet::stdlib::network::delay),
//! [`bottleneck`](fictionet::stdlib::network::bottleneck), or
//! [`filter`](fictionet::stdlib::network::filter).
//!
//! [`Sites::into_net`] gives the [`fictionet::stdlib::world::net::Net`] before
//! it starts, to add hosts with other services next to the websites.
//! [`SiteConfig::into_host`] turns a site into a host;
//! [`net`](fictionet::stdlib::world::net) binds addresses and answers DNS. To
//! change those parts, see [Changing a protocol by copying
//! it](fictionet::stdlib#changing-a-protocol-by-copying-it).

pub mod httpd;
mod response;
pub use crate::stdlib::protocols::fields::Fields;
pub use response::{Facts, ObservedResponse, Response};
mod request;
pub use request::{Head, Request, Site};

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::sync::Arc;

use fictionet::stdlib::network::route::Prefix;
use fictionet::stdlib::services::dns::resolver::{Config, LocalZone};
use fictionet::stdlib::services::dns::zone::{EmptyApex, ZoneData, special};
use fictionet::stdlib::services::dns::{Event, WallClock};
use fictionet::stdlib::services::tls::CertifiedKey;
use fictionet::stdlib::world::net::dns::{self, Recursive};
use fictionet::stdlib::world::net::{Host, Net, Pools};
use fictionet::{Attachments, Cx, Error};
pub use httpd::{Body, Routing};
use httpd::{Handler, Server};

/// Websites by hostname, and the network around them. See the
/// [module docs](fictionet::stdlib::web).
pub struct Sites {
    observe: Option<httpd::Observe>,
    site_for: Arc<SiteFor>,
    max_sites: usize,
    net: Net,
    date: Option<std::time::SystemTime>,
    on_dns_event: Option<Arc<OnDnsEvent>>,
}

/// The callback given to [`Sites::new`].
type SiteFor = dyn Fn(&str) -> Option<SiteConfig> + Send + Sync;

/// The callback given to [`Sites::on_dns_event`].
type OnDnsEvent = dyn Fn(&Event) + Send + Sync;

impl Sites {
    /// Sites decided by `site_for`, which gets a hostname and returns the
    /// site for it, or `None` if no site has that name.
    /// It runs once for a name it gives a site, and again each time a name
    /// it turned down is looked up. See [the callback](fictionet::stdlib::web#the-callback).
    ///
    /// The name is in lowercase, without a trailing dot: `en.wikipedia.org`.
    ///
    /// `site_for` must return quickly and must not block. It runs while the
    /// gateway's resolver waits, and every sandbox's lookups wait while it
    /// runs. It decides. It does not fetch. Slow work belongs in the site's
    /// handler.
    pub fn new<F>(pools: Pools, site_for: F) -> Sites
    where
        F: Fn(&str) -> Option<SiteConfig> + Send + Sync + 'static,
    {
        Sites {
            observe: None,
            site_for: Arc::new(site_for),
            max_sites: 20_000,
            net: Net::new(pools),
            date: None,
            on_dns_event: None,
        }
    }

    /// Observes HTTP delivery for every site created by this preset, including
    /// sites discovered later. A server's own observer takes precedence.
    /// Hosts added separately through [`Sites::into_net`] configure their own
    /// [`Server::observe`] callback.
    ///
    /// ```
    /// # use fictionet::stdlib::web;
    /// # use std::sync::{Arc, atomic::{AtomicUsize, Ordering}};
    /// let delivered = Arc::new(AtomicUsize::new(0));
    /// let count = delivered.clone();
    /// let sites = web::Sites::new(fictionet_extras::network::cdn_pools(), |_| {
    ///     Some(web::SiteConfig::handler(fictionet_extras::httpd::tower(axum::Router::new())))
    /// }).observe_http(web::httpd::Observe::new(256 * 1024, move |exchange| {
    ///     if exchange.complete {
    ///         count.fetch_add(1, Ordering::Relaxed);
    ///     }
    /// }, |loss| eprintln!("HTTP observation lost: {:?}", loss.cause)));
    /// # drop(sites);
    /// ```
    pub fn observe_http(mut self, observe: httpd::Observe) -> Self {
        self.observe = Some(observe);
        self
    }

    /// Calls `f` with each event the gateway's resolver reports, in order:
    /// each query a sandbox puts to it ([`Event::Query`]) and each reply it
    /// sends ([`Event::Reply`]) among them, as [`Recursive::on_event`]
    /// does. It runs while the resolver waits, so it must return quickly.
    pub fn on_dns_event(self, f: impl Fn(&Event) + Send + Sync + 'static) -> Sites {
        Sites {
            on_dns_event: Some(Arc::new(f)),
            ..self
        }
    }

    /// Sets the world's date and time at the start of the run. Every site
    /// then sends a `Date` header: this date plus the run's clock. Without
    /// it, responses have no `Date` header; the host's clock is never used.
    /// See [`httpd`'s Dates](fictionet::stdlib::web::httpd#dates).
    pub fn date(self, start: std::time::SystemTime) -> Sites {
        Sites {
            date: Some(start),
            ..self
        }
    }

    /// Sets the sandbox subnet of this address family. See [`Net::subnet`].
    pub fn subnet(mut self, subnet: Prefix) -> Sites {
        self.net = self.net.subnet(subnet);
        self
    }

    /// Turns IPv6 off for the network. See [`Net::ipv4_only`].
    pub fn ipv4_only(mut self) -> Sites {
        self.net = self.net.ipv4_only();
        self
    }

    /// Limits how many names the callback may give a site. The default is
    /// 20,000. A new site past the limit gets SERVFAIL before an address or
    /// machine is allocated; existing sites keep answering.
    pub fn max_sites(mut self, max_sites: usize) -> Sites {
        self.max_sites = max_sites;
        self
    }

    /// The network these sites run on, before it starts: to add hosts
    /// with other services next to the websites.
    ///
    /// Its gateway runs a resolver with no route to the internet
    /// ([`Net::gateway`]), whose local zones are `localhost` and a root
    /// zone of the names the network's hosts declare that asks the
    /// callback about the others ([`dns::placing`]). The callback decides
    /// every name but `localhost`, such as names under `test`, `home.arpa`,
    /// and the reverse zones of private addresses.
    pub fn into_net(self) -> Net {
        let site_for = self.site_for;
        let observe = self.observe;
        let date = self.date;
        let on_dns_event = self.on_dns_event;
        let clock = WallClock {
            start: date.unwrap_or(std::time::SystemTime::UNIX_EPOCH),
        };
        let sites: Arc<dyn ZoneData> = Arc::new(dns::placing_limited(
            self.net.handle(),
            move |name| {
                site_for(name).map(|mut site| {
                    site.server.inherit_observer(&observe);
                    if let Some(date) = date {
                        site = site.date(date);
                    }
                    site.into_host(name)
                })
            },
            self.max_sites,
        ));
        self.net.gateway(move |host, _declared| {
            let localhost = special::localhost(&EmptyApex::rfc6303());
            let config = Config {
                hints: Vec::new(),
                local: vec![
                    LocalZone::new(Arc::new(localhost)),
                    LocalZone::new(sites.clone()),
                ],
                ..Config::new()
            };
            let resolver = Recursive::new(config, clock);
            host.program(match &on_dns_event {
                Some(f) => {
                    let f = f.clone();
                    resolver.on_event(move |event| f(event))
                }
                None => resolver,
            })
        })
    }

    /// Builds the network and starts it. Every sandbox in `attachments`,
    /// including ones that attach later, is connected to the sites.
    ///
    /// Returns immediately. The network runs in background tasks in `fcx`'s
    /// [region](fictionet::Cx#regions), and keeps running after the world
    /// returns, until that region is cancelled.
    ///
    /// Fails only if a [`subnet`](Sites::subnet) or a pool is not one it
    /// can use.
    pub fn start(self, fcx: &Cx, attachments: Attachments) -> Result<(), Error> {
        self.into_net().start(fcx, attachments)
    }
}

/// One website: a handler, and optionally an address and TLS.
pub struct SiteConfig {
    server: Server,
    at: Option<Ipv4Addr>,
    at_v6: Option<Ipv6Addr>,
    family: Family,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Family {
    Both,
    V4,
    V6,
}

impl SiteConfig {
    /// A site served by a custom [`httpd::Handler`].
    pub fn handler(handler: impl Handler) -> SiteConfig {
        Self::from_server(Server::new(handler))
    }

    /// A site using an explicitly configured HTTP server. Use this to supply
    /// a replacement TLS factory or negotiated application through
    /// [`Server::tls_layer`] and [`Server::applications`].
    pub fn from_server(server: Server) -> SiteConfig {
        SiteConfig {
            server,
            at: None,
            at_v6: None,
            family: Family::Both,
        }
    }

    /// Sets the site's date at the start of the run. Responses send this
    /// date plus elapsed run time in their `Date` header.
    pub fn date(self, start: std::time::SystemTime) -> SiteConfig {
        SiteConfig {
            server: self.server.date(start),
            ..self
        }
    }

    /// Serves the site at `addr`, for example the address it has on the
    /// real internet. `addr` may be an [`Ipv4Addr`], an [`Ipv6Addr`] or an
    /// [`IpAddr`], and sets the site's address of that family. A site that
    /// has both A and AAAA records on the real internet takes both
    /// addresses, with two calls:
    ///
    /// ```
    /// # use std::net::{Ipv4Addr, Ipv6Addr};
    /// # use fictionet::stdlib::web;
    /// # let wiki: axum::Router = axum::Router::new();
    /// let site = web::SiteConfig::handler(fictionet_extras::httpd::tower(wiki))
    ///     .at(Ipv4Addr::new(185, 15, 59, 224))
    ///     .at("2a02:ec80:300:ed1a::1".parse::<Ipv6Addr>().unwrap());
    /// # drop(site);
    /// ```
    ///
    /// A family without `at` gets a free address from that family's pool
    /// ([`Sites::new`]). An address given
    /// for a family the site does not have (see
    /// [`ipv4_only`](SiteConfig::ipv4_only)) is not used.
    ///
    /// The address must not be inside the sandboxes' subnet, and must be
    /// one a host can have: not unspecified, broadcast, multicast or
    /// loopback. An IPv6 address must also not be link-local (`fe80::/10`)
    /// or IPv4-mapped. If it is not, the site is not served and the name
    /// gets NXDOMAIN. IPv4 link-local addresses are allowed, so a world can
    /// serve a site at `169.254.169.254`.
    pub fn at(self, addr: impl Into<IpAddr>) -> SiteConfig {
        match addr.into() {
            IpAddr::V4(a) => SiteConfig {
                at: Some(a),
                ..self
            },
            IpAddr::V6(a) => SiteConfig {
                at_v6: Some(a),
                ..self
            },
        }
    }

    /// Gives the site only an IPv4 address. DNS answers AAAA queries for
    /// its name with NODATA, so clients connect over IPv4.
    pub fn ipv4_only(self) -> SiteConfig {
        SiteConfig {
            family: Family::V4,
            ..self
        }
    }

    /// Gives the site only an IPv6 address. DNS answers A queries for its
    /// name with NODATA, so a sandbox without IPv6 cannot reach it. On a
    /// network with IPv6 turned off ([`Sites::ipv4_only`]) the site has
    /// no address at all, and its name gets NXDOMAIN.
    pub fn ipv6_only(self) -> SiteConfig {
        SiteConfig {
            family: Family::V6,
            ..self
        }
    }

    /// Serves HTTPS with the same certificate on every handshake.
    pub fn tls(self, config: Arc<CertifiedKey>) -> SiteConfig {
        self.tls_with(move |_| config.clone())
    }

    /// Serves the site over HTTPS. `certificate_for` runs on every handshake and
    /// returns the certificate and key to use, so it can choose differently each time,
    /// with randomness from `fcx`. For one certificate, use [`tls`](Self::tls).
    ///
    /// The server offers `h2` and `http/1.1` by default. Its TLS factory
    /// receives the certificate and the application's ALPN list separately.
    pub fn tls_with<F>(self, certificate_for: F) -> SiteConfig
    where
        F: Fn(&Cx) -> Arc<CertifiedKey> + Send + Sync + 'static,
    {
        SiteConfig {
            server: self.server.tls_with(certificate_for),
            ..self
        }
    }

    /// [`tls_with`](Self::tls_with) with a certificate picked at once or
    /// after a step ([`Pick`](fictionet::stdlib::services::tls::Pick)), such
    /// as one that waits for a check of the real host: each handshake waits
    /// for its own, up to its deadline, while the world goes on.
    pub fn tls_when<W>(
        self,
        certificate_for: impl Fn(&Cx) -> fictionet::stdlib::services::tls::Pick<Arc<CertifiedKey>, W>
        + Send
        + Sync
        + 'static,
    ) -> SiteConfig
    where
        W: fictionet::RunStep<Output = Arc<CertifiedKey>> + Send + 'static,
    {
        SiteConfig {
            server: self.server.tls_when(certificate_for),
            ..self
        }
    }

    /// Serves a site with [`tls`](SiteConfig::tls) over plain HTTP on port 80
    /// as well. Its handler answers those requests, instead of the 301
    /// redirect to https that a TLS site gets by default.
    ///
    /// This is a site that never moved to HTTPS, or a machine that answers
    /// in plain text where the real site would redirect, as an attacker
    /// that strips TLS does. The handler tells the two kinds of request
    /// apart by [`Site::scheme`].
    pub fn plain_http(self) -> SiteConfig {
        SiteConfig {
            server: self.server.plain_http(),
            ..self
        }
    }

    /// Makes the site the default one at its address: it answers requests
    /// whose host names no site there, as a web server's default virtual
    /// host does. A client that types the address instead of a name
    /// (`http://203.0.113.10/`) reaches it, and so does any `Host` header.
    /// Without this, such requests get `421 Misdirected Request`.
    ///
    /// The request's [`Site`] keeps the host the client named and marks
    /// [`routing`](Site::routing) as [`Routing::Fallback`]. `web::Proxy`
    /// rejects these requests with `421 Misdirected Request` before any
    /// upstream I/O. Use `web::Forward` for a fixed-origin catch-all.
    /// Requests for this site's registered name still use [`Routing::Exact`].
    /// The rest is as for any request to the site: over plain HTTP, a site with
    /// [`tls`](SiteConfig::tls) redirects to https (to the host the client
    /// named) unless it has [`plain_http`](SiteConfig::plain_http). A TLS
    /// handshake still needs an SNI that names a site at the address.
    ///
    /// The first default site that appears at an address keeps the role.
    pub fn default_host(self) -> SiteConfig {
        SiteConfig {
            server: self.server.default_host(),
            ..self
        }
    }

    /// The site as a host of a [`fictionet::stdlib::world::net::Net`], named `name`.
    pub fn into_host(self, name: &str) -> Host {
        let mut host = self.server.served_by(Host::new(name).dns_name(name));
        if let Some(a) = self.at {
            host = host.at(a);
        }
        if let Some(a) = self.at_v6 {
            host = host.at(a);
        }
        match self.family {
            Family::Both => host,
            Family::V4 => host.ipv4_only(),
            Family::V6 => host.ipv6_only(),
        }
    }
}

fictionet::cfg_web_proxy! {
mod proxy;
pub use proxy::{Forward, Proxy, Upstream, UpstreamFuture, forward, proxy};
}
