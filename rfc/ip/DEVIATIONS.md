# Where the IP host departs from, or chooses within, the RFCs

## Reassembly uses fixed storage

- **Does** The host uses a fixed number of reassembly slots and a fixed
  amount of storage per slot. When every slot is in use and none is past its
  deadline, a new datagram takes the slot of the oldest incomplete one, the one
  whose first fragment came first. No ICMP message goes about the datagram given
  up. Linux gives none up: it drops new fragments, but only once its queues hold
  4 MiB (`ipfrag_high_thresh`).
  The Time Exceeded of a reassembly that ended while every place for an owed
  message was taken keeps one of the slots until a place is free, and is never
  given up. Only while such a message has a slot and the others are in use, no
  datagram is given up either: the fragments of a new one are dropped, as Linux
  drops them (`inet_frag_find`: `if (!high_thresh || frag_mem_limit(fqdir) >
  high_thresh) return NULL;`). As soon as no such message waits, a new datagram
  takes the slot of the oldest again.
- **RFC 1122 section 3.3.2** Specifies the minimum datagram size a host
  must be able to reassemble and discusses memory used by reassembly. It does
  not say what to do when that memory is used up.
- **Kind** Adds a limit.
- **Why** The configured storage bounds the memory used by incomplete
  datagrams. A host has few slots, so a few lost fragments would stop all
  fragmented traffic until a timeout if the new datagram were dropped.
- **Goes away** No.

## An ICMP message can be lost when the allocator refuses its octets

- **Does** On memory of a fixed size every message that has a place has its
  octets. A network on a heap has at first the octets of one Time Exceeded for
  each reassembly slot, which no other message takes, and of four IPv4 errors of
  576 octets. A message that finds none free asks the allocator once to make the
  queue long enough for it, or twice as long as it is if that is more, and never
  longer than the longest messages take in all places. So the allocator may refuse a
  request though it still had the octets of this one message.
  When the allocator refuses, this one message is lost, and nothing else: what is
  owed stays, and no fragment is dropped for it. It can be
  1. the answer to a packet: an Echo Reply, or a Parameter Problem over IPv6;
  2. the error for a datagram that a transport handed back;
  3. the answer to a datagram that was put together from fragments;
  4. the Time Exceeded of a reassembly.
- **RFC 1122 section 3.2.2.6** "Every host MUST implement an ICMP Echo server
  function that receives Echo Requests and sends corresponding Echo Replies." RFC
  4443 section 4.2 says the same of IPv6.
- **RFC 1122 section 3.3.2** "If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message sent to the source
  host (if fragment zero has been received)." RFC 8200 section 4.5 says the same
  of IPv6.
- **Kind** Departs, only when the allocator refuses.
- **Why** There is no memory to write the message in. To keep its octets ready the
  host could only refuse the fragments of a new datagram, which may arrive whole.
- **Goes away** No.

## Some IPv6 fragments are discarded in silence

- **Does** The host discards an IPv6 fragment that carries no data, one whose
  Fragment header starts past octet 128 of its packet, and one whose data ends
  past what a reassembly slot holds. No ICMPv6 message goes about it. On a link
  with an MTU of 1280 or more a slot holds a packet of 1500 octets, so only a
  larger packet is discarded for its size. With a smaller MTU, which RFC 8200
  does not allow for IPv6, a slot may hold less.
- **RFC 8200 section 5** "A node must be able to accept a fragmented packet
  that, after reassembly, is as large as 1500 octets." Section 4.5 says nothing
  about a fragment without data or about how long the headers before the
  Fragment header may be: the 128 octets are the host's own limit.
- **Kind** Adds a limit.
- **Why** A slot has 128 octets for the headers and a fixed amount for the
  data. Linux discards a fragment without data too, and its datagram with it
  (`ip6_frag_queue`).
- **Goes away** No.

## Ordinary links reject packets sourced from an assigned IPv4 address

- **Does** When receiving an IPv4 packet, the host rejects a source address
  assigned to the receiving interface. A loopback device permits its own
  transmissions to return.
- **RFC 1122 section 3.2.1.3** Describes source address validation on receipt.
- **Kind** Adds an ingress policy.
- **Why** A packet arriving from an ordinary link should name a source on
  that link or beyond it.
- **Goes away** No.

## 169.254.255.255 is the address of no host, on every network

- **Does** The host discards a datagram from 169.254.255.255, the broadcast
  address of the IPv4 Link-Local prefix, also when none of its own networks is
  on that prefix. It sends no ICMP error to that address, and has it neither as
  an address of its own nor as one that it takes in under `any_ip`. `connect`
  refuses to open a TCP connection to it. Linux knows that address as a
  broadcast address only at a host on that prefix: elsewhere it takes the
  datagram and answers it (v6.12, `__fib_validate_source` in
  net/ipv4/fib_frontend.c, which asks the routes what kind of address the
  source is), and sends a SYN there (`tcp_v4_connect` in net/ipv4/tcp_ipv4.c,
  which asks the route too).
- **RFC 1122 section 3.2.1.3** "A host MUST silently discard an incoming
  datagram containing an IP source address that is invalid by the rules of this
  section." **RFC 3927 section 2.6.2** calls 169.254.255.255 "the broadcast
  address for the Link-Local prefix" where it says how to send to that prefix,
  and goes on: "This MUST be done whether the interface is configured with a
  Link-Local or a routable IPv4 address." **RFC 9293 section 3.9.2.3** "A TCP
  implementation MUST reject as an error a local OPEN call for an invalid
  remote IP address (e.g., a broadcast or multicast address) (MUST-46)."
- **Kind** Follows the RFCs.
- **Why** The prefix is the same on every link, for a host with a routable
  address too, so its broadcast address is never that of a single host.
- **Goes away** No.

## A program does not reach its own host at a loopback address

- **Does** The host holds no address in 127.0.0.0/8 and not `::1`, on any
  device, a loopback device included. A UDP send or a TCP connect to one is
  refused at the call. Linux delivers such a datagram inside the host on
  every machine: `lo` holds 127.0.0.1/8 (v6.12, `inetdev_event` in
  net/ipv4/devinet.c) and `::1` (`init_loopback` in net/ipv6/addrconf.c), and
  the route of a local address goes out on `lo`
  (`ip_route_output_key_hash_rcu` in net/ipv4/route.c).
- **RFC 1122 section 3.2.1.3 (g)** Calls 127.0.0.0/8 the "Internal host
  loopback address" and forbids it outside a host. RFC 4291 section 2.5.3 says
  that a node may use `::1` to send an IPv6 packet to itself.
- **Kind** Leaves out a facility.
- **Why** The host has one interface, and its addresses are the ones the
  program gives it. An address that must not appear on a network is none of
  them.
- **Goes away** Open.

## A program sends its own host no datagram longer than the host receives

- **Does** A datagram to an address of the host itself crosses no link, so no
  link's MTU bounds it, neither one that a router names nor the estimate of a
  path. It is at most as long as a datagram that the host receives, which
  `Limits::data_max` sets and which is never less than the MTU of the device. A
  longer one is refused, and the refusal names this length. Linux sends such a
  datagram over `lo`, whose MTU is 65,536 (v6.12, `loopback_setup` in
  drivers/net/loopback.c). A loopback device that takes IP packets without
  Ethernet carries the host's own packets itself, so there the device's MTU
  still bounds them, as that of `lo` does.
- **RFC 1122 section 3.3.2** "We designate the largest datagram size that can be
  reassembled by EMTU_R".
- **Kind** Adds a limit.
- **Why** Ours: the host sets aside the memory for one packet to itself when it
  is made, so that it has that packet without a heap too.
- **Goes away** No.

## A UDP socket sends no datagram longer than its send queue

- **Does** A datagram that has more octets, with its IP options, than the send
  queue that the socket was opened with (`UdpBuffers::bytes`) is refused as too
  large, also when the queue is empty. The default queue, 65,536 octets, has
  room for every datagram. Linux takes a datagram longer than `SO_SNDBUF` when
  nothing waits to be sent (`sock_alloc_send_pskb`, net/core/sock.c).
- **Kind** Adds a limit.
- **Why** The queue is memory set aside when the socket opens. A later poll makes
  no room for such a datagram, so the program is not told to try again.
- **Goes away** No.

## A Fragmentation Needed about a datagram inside the host changes nothing there

- **Does** When an ICMP Fragmentation Needed quotes a datagram that the host
  sent to an address of its own, later datagrams to that address stay as they
  were: whole, and with DF set unless the program asks for no path MTU
  discovery. Linux takes such a message. On Linux 7.3.9 one that named an MTU
  of 300 and quoted a datagram of a connected UDP socket under
  `IP_PMTUDISC_DO` set the MTU of the local route to 552. After it, datagrams
  of 1,028 octets that sockets under `IP_PMTUDISC_WANT` sent to that address
  went over `lo` in fragments with DF clear. One that quoted a datagram of an
  unconnected socket under `IP_PMTUDISC_WANT` changed nothing.
- **RFC 1191 section 4** "When a router is unable to forward a datagram because
  it exceeds the MTU of the next-hop network and its Don't Fragment bit is set,
  the router is required to return an ICMP Destination Unreachable message to
  the source of the datagram".
- **Kind** Ignores a message.
- **Why** No router lies on the way of such a datagram, so no router can have
  sent the message in truth. A host that took it would let anyone on the link
  change how it talks to itself.
- **Goes away** No.

## IPv4 source routes are discarded on ingress

- **Does** The host discards an incoming IPv4 datagram carrying a Loose
  Source and Record Route or Strict Source and Record Route option before
  ordinary delivery, address acquisition, or fragment reassembly.
  Reassembly retains the admitted first header, including its options.
  Echo Replies use the request source as the destination.
- **RFC 1122 sections 3.2.1.8 and 3.2.2.6** Describe IPv4 option handling
  and reversing a completed source route in an Echo Reply.
- **Kind** Departs.
- **Why** The host uses the Linux default that rejects IPv4 source routes.
- **Goes away** No.

## An expired reassembly ends at the next call that looks for it

- **Does** The host has no timer of its own. A reassembly whose deadline has
  come ends when a fragment of the same datagram arrives, when a fragment
  arrives whose datagram has no reassembly (then every expired one ends, of
  both families, whether or not a slot is free), or at the next poll. It is
  discarded, and its Time Exceeded is queued then if fragment zero had come.
  When every place for an owed message is taken, it waits behind them and is not
  lost.
- **RFC 1122 section 3.3.2** "If this timeout expires, the
  partially-reassembled datagram MUST be discarded and an ICMP Time Exceeded
  message sent to the source host (if fragment zero has been received)."
  RFC 8200 section 4.5 asks the same.
- **Kind** Chooses the moment.
- **Why** The caller brings the time with each call. Linux ends each one by
  its own timer (`ip_expire`, `ip6_frag_expire`).
- **Goes away** No.

## No Time Exceeded goes about an ICMP message Linux counts as an error

- **Does** When an IPv4 reassembly times out and its first fragment carries an
  ICMP message of type 1 to 7, 9 to 12, or 19 and up, or an ICMP message with
  no octets at all, the host discards the fragments and sends no Time
  Exceeded. About an Echo, Echo Reply, Timestamp, Information or Address Mask
  message (types 0, 8 and 13 to 18) it sends one.
- **RFC 1122 section 3.3.2** "If this timeout expires, the
  partially-reassembled datagram MUST be discarded and an ICMP Time Exceeded
  message sent to the source host (if fragment zero has been received)."
  Section 3.2.2 forbids an error about "an ICMP error message" (types 3, 4, 5,
  11 and 12) and says nothing of the other types.
- **Kind** Departs (for types 1, 2, 6, 7, 9, 10, and 19 and up, and for a
  message with no octets; types 3, 4, 5, 11 and 12 follow section 3.2.2).
- **Why** Linux does the same: `__icmp_send` sends no error about types 1, 2,
  6, 7, 9 and 10 (`icmp_pointers[].error`), about any type above 18 (its
  comment: assume any unknown ICMP type is an error), or about a message too
  short to hold its type.
- **Goes away** No.

## An ICMP error about an IPv4 datagram has its quote cut to a small MTU

- **Does** An ICMP error quotes as much of the datagram as fits in the smallest
  of 576 octets, the link's MTU and the path estimate for the error's
  destination. When that is below 96 octets, the datagram's whole header and 8
  octets of its data may not fit, and the error goes with the shorter quote. No
  path estimate is below the smaller of the link's MTU and 552, so this needs a
  link with an MTU below 96. The quoted header itself can be cut: an MTU of 68
  leaves 40 octets of quote, and a header has up to 60. This holds for the Time
  Exceeded of a reassembly and for a Destination Unreachable. Only an error
  whose own header has no options is cut, and this host's errors never have any.
  The whole error, sent in fragments, stays allowed too; this host sends the
  short one.
- **RFC 1122 section 3.2.2** "Every ICMP error message includes the Internet
  header and at least the first 8 data octets of the datagram that triggered
  the error".
- **Kind** Departs, on a link with an MTU below 96.
- **Why** Linux does the same: `__icmp_send` (net/ipv4/icmp.c) cuts the quote to
  the MTU and to 576 octets. Sections 3.2.2.1 and 3.3.2 ask for the messages.
- **Goes away** No.

## An ICMPv6 error that has no place, no first hop or no source is not sent

- **Does** The host owes no ICMPv6 error in three cases: every place for an
  owed ICMP message is taken, there is no first hop to the source of the packet,
  or the host holds no IPv6 address to send from. The first is no reason for a
  Time Exceeded about a reassembly, which waits for a place. A reassembly still
  ends at its deadline.
- **RFC 8200 section 4.5** "If the first fragment (i.e., the one with a
  Fragment Offset of zero) has been received, an ICMP Time Exceeded --
  Fragment Reassembly Time Exceeded message should be sent to the source of
  that fragment."
- **Kind** Adds a limit.
- **Why** The memory for owed messages is fixed, and a message with no first
  hop or no source address cannot be sent.
- **Goes away** No.

## A join is refused while too many reports of groups wait

- **Does** The report of a join or a leave goes at the next poll in which the
  device has room, made for the addresses held then. A later join or leave of
  the same group takes its place. The host is in at most 8 groups of a family,
  and has places for 16 reports of it. A join is refused when the groups joined
  and the groups left whose report has not gone already need all 16.
- **RFC 2236 section 3** "When a host joins a multicast group, it should
  immediately transmit an unsolicited Version 2 Membership Report for that
  group". RFC 3810 section 6.1 asks for a State Change Report.
- **Kind** Adds a limit.
- **Why** The memory for reports is fixed, and no report that is due is lost.
  Linux keeps one record for a group too (`igmpv3_del_delrec`,
  `mld_del_delrec`), makes the report when it sends it, and refuses a join past
  `igmp_max_memberships`; it allocates the record of a leave.
- **Goes away** No.

## A partial IPv4 fragment overlap discards the datagram

- **Does** A fragment that overlaps stored octets and also supplies new
  octets discards the incomplete datagram. An already covered range keeps
  its stored bytes.
- **RFC 791 section 3.2 and RFC 815 section 2** Describe IPv4 reassembly
  with overlapping fragments.
- **Kind** Adds a limit.
- **Why** Follow Linux and avoid choosing between conflicting copies of
  overlapping octets.
- **Goes away** No.

## An IPv4 fragment with no data ends its reassembly

- **Does** A fragment that carries no data is discarded, and so is the
  incomplete datagram it belongs to, if other fragments of it are on hand. No
  ICMP error goes out.
- **RFC 791 section 3.2** The example reassembly procedure would take such a
  fragment in. The example fragmentation procedure makes none: it cuts a
  datagram only when "the total length is" not "less than or equal the maximum
  transmission unit", so data is left for the second fragment.
- **Kind** Adds a limit.
- **Why** Linux does the same: `ip_frag_queue` (net/ipv4/ip_fragment.c) drops
  the queue when `end == offset`. Kept as the first fragment, it would also leave
  a Time Exceeded without the "at least the first 8 data octets of the datagram"
  that RFC 1122 section 3.2.2 asks for.
- **Goes away** No.

## Path MTU feedback from transports and IPv6 Echo Replies

- **Does** IP must lower an enabled IPv6 path MTU estimate when a valid
  ICMPv6 Packet Too Big reports a smaller MTU and quotes an Echo Reply
  whose source is an IPv6 address the host holds when the report arrives.
  The Echo Reply header must follow the IPv6 header directly or follow
  one Fragment header at offset zero. A quote with any other intervening
  header is not used, because the host sends no such reply. IP does not
  check whether the quoted reply went out. This applies to a report
  received whole or completed by reassembly.
  For Fragmentation Needed and other Packet Too Big messages, IP learns
  when a transport validates the error as matching a packet it sent
  (TCP: the quoted sequence number lies in the half-open
  sent-but-unacknowledged interval `[SND.UNA, SND.MAX)`; UDP: an open
  socket matches the quoted datagram) and passes it back to
  `Ip::path_too_big`. IPv4 estimates remain bounded below by 68 octets,
  IPv6 reports below 1280 octets are discarded, and feedback never
  increases an existing path estimate.
- **RFC 1191 sections 3 and 5, RFC 8201 section 4, RFC 5927 section 4.1**
  Describe updating Path MTU estimates from Fragmentation Needed and Packet
  Too Big messages and validating blind ICMP attacks at the transport layer.
- **Kind** Departs.
- **Why** Transport validation follows Linux (`tcp_v4_err`/`tcp_v6_err`
  before `tcp_v4_mtu_reduced`, `__udp4_lib_err` before
  `ipv4_sk_update_pmtu`). Linux also updates the path for ICMPv6 quotes in
  `icmpv6_err` without requiring a transport's validation. A forged report
  quoting an eligible Echo Reply can lower the shared IPv6 path estimate
  to 1280 octets, including for TCP and UDP on that path. It can occupy a
  cache bucket without any prior send or transport state. The existing
  bucket rule still applies when the table is full. IPv4 Echo Replies
  leave with Don't Fragment clear, so IPv4 routers can fragment them.
- **Goes away** No.

## IPv4 path MTU floor of 552

- **Does** A Fragmentation Needed a transport took that reports an IPv4
  MTU below 552 leaves the path's estimate at 552 (or where it was, if less),
  and holds the path there (`MIN_PMTU4`, `lower_pmtu4`). No estimate falls
  below the smaller of the link's MTU and 552. TCP uses
  `Want`, which sets DF except while the path is held. `Do` always sets DF
  and `Dont` always clears it. Datagrams with DF clear each get an
  Identification from the host counter (`ident4`) so routers can fragment
  them. TCP takes the same floor for its path MSS
  (`rfc/tcp/DEVIATIONS.md`, "Send MSS floor of 48").
- **RFC 1191 section 3** "The host may either reduce the size of the
  datagrams it is sending along the path, or cease setting the Don't
  Fragment bit in the headers of those datagrams"; it bounds the
  estimate below at 68 only. RFC 6864 section 4.1: a non-atomic datagram's
  Identification must be unique for its source, destination and protocol
  within the MSL.
- **Kind** Chooses (RFC 1191 lets the host cease setting DF), and adds a
  floor above RFC 1191's 68.
- **Why** Linux's `net.ipv4.route.min_pmtu` (default 552,
  `__ip_rt_update_pmtu`: a smaller report locks the route at 552 and its
  datagrams go without DF). Without it a forged or genuine report below
  88 octets either forces tiny TCP segments with high resource use or,
  with TCP's 48-octet MSS floor, stalls the connection
  while IP refuses every segment as too large.
- **Goes away** No. `Host.Ipv4PmtuAfterTooBig` states the floor and
  the path lock. `Host.Ipv4Built` selects DF by mode and lock state.

## Path MTU cache aging follows Linux renewal rules rather than last-report timing

- **Does** A learned IPv4 or IPv6 path MTU expires back to the first-hop link
  MTU once its configured expiry interval has elapsed since the entry's
  timestamp (`Config::path_mtu_expiry_ms`, defaulting to ten minutes for both
  families; `Ip::build` rejects IPv4 expiries below ten minutes and IPv6
  expiries below five minutes). For IPv4, a strictly lower report sets the
  timestamp, an equal report renews the timestamp only once at least half the
  expiry has elapsed, and a higher report leaves the entry unchanged. For IPv6,
  only a strictly lower report sets the timestamp; an equal or higher report
  leaves the entry and its timestamp unchanged. Because non-lowering reports
  do not reset the deadline (for IPv6, any equal or higher Packet Too Big; for
  IPv4, any higher Fragmentation Needed), a late non-lowering report arriving
  shortly before expiry can be followed by expiry back to the link MTU in less
  than five minutes (for example, lowering to 1330 at 100 ms, receiving an
  equal IPv6 or higher IPv4/IPv6 report at 599,100 ms, and expiring back to
  1500 at 600,100 ms, one second later).
- **RFC 1191 sections 3 and 6.3, RFC 8201 sections 4 and 5.3** RFC 1191
  section 3 and RFC 8201 section 4 prohibit attempting an increase less than
  five minutes after a Datagram Too Big or Packet Too Big message has been
  received for the destination or path; RFC 1191 section 6.3 describes
  decrease-triggered cache aging on the order of ten minutes, which is an
  aging heuristic rather than section 3's last-report interval.
- **Kind** Departs.
- **Why** Follow Linux (`__ip_rt_update_pmtu` half-life renewal for IPv4,
  `__ip6_rt_update_pmtu` strictly-lower renewal for IPv6) so repeated
  non-lowering feedback does not keep an IPv6 path pinned indefinitely and
  cache aging matches Linux's `ip_rt_mtu_expires` / `ip6_rt_mtu_expires`.
- **Goes away** No.

## On-link by the source's own masks, not by every connected net

- **Does** An IPv4 destination is on-link when it matches the source under
  the mask of an address entry of the source; an address held with two
  masks has both. A destination on the net of another address of the host,
  and one that only another entry's mask covers, goes through the gateway.
  Linux sends both straight to the link: it has a route for the net of every
  address entry, whatever the source.
- **RFC 1122 section 3.3.1.1** "To decide if the destination is on a
  connected network, the following algorithm MUST be used: ... (b) If the IP
  destination address bits extracted by the address mask match the IP
  source address bits extracted by the same mask, then the destination is
  on the corresponding connected network ... (c) If not, then the
  destination is accessible only through a gateway."
- **Kind** Departs from Linux, as the RFC asks.
- **Why** The algorithm of section 3.3.1.1 is a MUST, and Linux does not
  follow it here.
- **Goes away** No.

## An address on the link is reached directly, whatever routes there are

- **Does** A destination on the host's own network goes straight to it, also
  when a route the program gave has a longer prefix that covers it. With
  10.0.0.2/24 and a route to 10.0.0.128/25, a datagram to 10.0.0.177 does not
  go to the router. IPv6 does the same. Linux sends both to the router: the
  net of an address is one route among the others there, and the longest
  prefix counts.
- **RFC 1122 section 3.3.1.1** "To decide if the destination is on a
  connected network, the following algorithm MUST be used: ... (b) If the IP
  destination address bits extracted by the address mask match the IP
  source address bits extracted by the same mask, then the destination is
  on the corresponding connected network, and the datagram is to be
  transmitted directly to the destination host."
- **RFC 4861 section 5.2** "If the destination is on-link, the next-hop
  address is the same as the packet's destination address. Otherwise, the
  sender selects a router from the Default Router List".
- **Kind** Departs from Linux, as the RFCs ask.
- **Why** The algorithm of RFC 1122 section 3.3.1.1 is a MUST. The cases
  `route-prefix` and `route-prefix-v6` of `tools/difftest` show both hosts.
- **Goes away** No.

## An IPv4 address of the host is reached directly from any source

- **Does** An IPv4 address the host holds is its own first hop, whichever of
  the host's addresses is the source and whatever routers there are. So a
  message from 10.0.0.1/24 to 10.1.0.1/24, both the host's own, does not go to
  a router. A Redirect about such a path changes nothing.
- **RFC 1122 section 3.3.1.1** "To decide if the destination is on a
  connected network, the following algorithm MUST be used: ... (b) If the IP
  destination address bits extracted by the address mask match the IP
  source address bits extracted by the same mask, then the destination is
  on the corresponding connected network ... (c) If not, then the
  destination is accessible only through a gateway." The section does not say
  what a host does with a datagram to itself; by the letter of (c) one between
  two of its networks goes to a gateway.
- **Kind** Departs.
- **Why** Follow Linux: it finds an address of the host as a local route
  (`RTN_LOCAL`), which has no gateway (`ip_route_output_key_hash_rcu`). A
  datagram to the host itself needs no router, and is delivered when there is
  none.
- **Goes away** No.

## An IPv4 Redirect ends with its route

- **Does** The host follows a Redirect only while the path's own route still
  names the gateway in whose place the Redirect was taken. Once that route is
  taken away, or its lifetime is over, the path goes by the routes that are
  left, or nowhere if there is none.
- **RFC 1122 section 3.2.2.2** "A Redirect message SHOULD be silently discarded
  if ... the source of the Redirect is not the current first-hop gateway for the
  specified destination". It says when to take a Redirect, and not what becomes
  of one when its route ends. No RFC gives a host's route a lifetime.
- **Kind** Chooses. Linux keeps a Redirect in the next hop of its route, and
  frees it with that (`update_or_create_fnhe`, `free_nh_exceptions`).
- **Why** The Redirect corrects one route. Without that route, it would send the
  path to a gateway that no route of the host names.
- **Goes away** No.

## The host keeps one IPv4 Redirect

- **Does** A Redirect the host follows takes the place of the one before, for
  whatever path that was. The path of the one before goes by its own route
  again, or nowhere if it has none. A Redirect to a gateway whose link address
  the link gave up on is forgotten. The host keeps no list of failed gateways.
  Linux keeps a table of 2048 rows for each next hop, and drops the oldest entry
  of a row that has grown past a limit of five to nine (`FNHE_HASH_SIZE`,
  `FNHE_RECLAIM_DEPTH`, `update_or_create_fnhe`).
- **RFC 1122 section 3.3.1.3** "The cache needs to be large enough to include
  entries for the maximum number of destination hosts that may be in use at one
  time." and "A route cache entry may also include control information used to
  choose an entry for replacement." Both stand under IMPLEMENTATION.
- **RFC 1122 section 3.3.1.4** "The IP layer MUST be able to detect the failure
  of a "next-hop" gateway that is listed in its route cache and to choose an
  alternate gateway". A path whose entry is forgotten goes by its route.
- **Kind** Adds a limit.
- **Why** One Redirect fits a fixed place in the host. The rules say which
  entry stays (`Choices.oneRedirect4`), so what the host may do next follows from
  what came.
- **Goes away** No.

## The host stays with the default router it moved to

- **Does** Of several default routes the host uses the first live one. Once the
  link says that the router of the route in use did not answer, it uses the next
  live one, and after the last the first again. It stays with that one until its
  router does not answer either. Setting addresses or routes starts at the first
  again. A lookup the link ended before it could fail changes nothing.
- **RFC 1122 section 3.3.1.5** "If it is the current default that failed,
  the IP layer MUST select a different default gateway (assuming more than one
  default is known) for the failed route and for establishing new routes."
- **Kind** A choice the RFC leaves open.
- **Why** Ours: this host keeps one place in the list, and not which routers
  failed. Linux 6.12 goes through the default routes of the best priority from
  the first on for each choice, and takes the first whose router is not dead
  (`fib_select_default`, `fib_detect_death`). A router with no neighbour entry
  is alive. So is one whose entry is reachable, and one whose entry is valid in
  another state, unless its route is the one chosen last. So Linux goes back to
  an earlier router as soon as its failed entry is removed or is valid again.
  This host goes back only when every live default route after that one failed
  in its turn, or when addresses or routes are set.
- **Goes away** Yes, once the host remembers which routers failed.

## IPv6 zero Payload Length with a complete Hop-by-Hop header and no Jumbo Payload option

- **Does** For an IPv6 packet with Payload Length 0, Next Header 0, a complete
  Hop-by-Hop Options header, and no Jumbo Payload option, the host discards the
  packet and sends ICMPv6 Parameter Problem (code 0, pointer 4). When the
  Hop-by-Hop header is absent or cut short, the packet is discarded silently as
  an extension-header overrun.
- **RFC 2675 section 3** Requires nodes that understand the Jumbo Payload option
  to report Payload Length 0 with Next Header 0 and no Jumbo Payload option by
  sending ICMPv6 Parameter Problem (code 0, pointer 4).
- **Kind** Follows RFC 2675 section 3 (differs from Linux 7.2.6, which delivers
  the packet to the next header when a complete Hop-by-Hop header lacks a Jumbo
  Payload option).
- **Why** Keep RFC 2675 section 3's required error check while dropping absent
  or cut-short Hop-by-Hop headers silently.
- **Goes away** No.

## A full queue may drop an IPv6 Echo Reply to the host itself

- **Does** The host makes room in a full queue of owed ICMP messages by
  dropping those that stand first and are longer than the link's MTU or the
  path's estimate now allows. It does so too when such a message is for an
  address of the host itself, though it would cross no link. Only an IPv6 Echo
  Reply can be that long, and only when the size was learned after the reply was
  made. When the queue has room, the reply is delivered whatever its length.
- **RFC 4443 section 4.2** "Every node MUST implement an ICMPv6 Echo responder
  function that receives Echo Requests and originates corresponding Echo
  Replies." It does not say what to do when there is no room for the replies.
- **Kind** Adds a limit.
- **Why** The queue has a fixed number of places, and one check serves every
  message in it. Linux delivers the reply. No program can tell, for none is
  shown an Echo Reply.
- **Goes away** Not planned. It would show once a program can send an Echo
  Request and is shown the reply.

## A fragment that can't go takes the rest of its datagram with it

- **Does** An owed ICMP message in fragments keeps the next hop of its first
  fragment. When a fragment can't go, because the lookup of that hop failed,
  because it is now longer than its path carries, or because that hop is a
  router's address that has become a broadcast address of the host, the host
  drops it and the fragments behind it. A failed lookup is reported once for the
  message, not once for each fragment. A fragment that waits, for room in the
  device or for a lookup that still runs, has not failed: it goes later.
- **RFC 1122 section 3.3.6** "When a host sends a datagram to a link-layer
  broadcast address, the IP destination address MUST be a legal IP broadcast or
  IP multicast address." So the rest may not go to the router's address then,
  unless the destination has become a broadcast address too. For that case the
  RFC doesn't ask for the drop. The host drops the rest there as well, because a
  broadcast address is no router. Linux takes none as the gateway of a route
  (`fib_check_nh_v4_gw`, net/ipv4/fib_semantics.c).
- **RFC 8200 section 4.5** "If insufficient fragments are received to complete
  reassembly of a packet within 60 seconds of the reception of the
  first-arriving fragment of that packet, reassembly of that packet must be
  abandoned and all the fragments that have been received for that packet must
  be discarded." RFC 791 section 3.2 has the same for IPv4. Neither says what a
  sender does with the rest.
- **Kind** Departs from Linux. The RFCs leave open what becomes of the rest.
- **Why** No receiver can put the rest together. When a lookup fails, Linux too
  drops all the fragments that wait for it, though it reports each one
  (`neigh_invalidate`, net/core/neighbour.c). It differs in three cases. It cuts
  a datagram once and does not look at the path again, so a fragment that is
  too long by then still goes, and the rest with it (`ip6_fragment`,
  net/ipv6/ip6_output.c). And a fragment that comes to a neighbor whose lookup
  has already failed is handled alone: it starts another lookup, or is dropped
  if Linux is set to send no probes (`__neigh_event_send`, net/core/neighbour.c).
  And Linux gives all fragments their station together (`ip_finish_output2`,
  net/ipv4/ip_output.c), so once the first has left, the rest still goes to the
  router's own station when its address becomes a broadcast address. All this is
  read from the source of Linux v6.12, not seen in a run.
- **Goes away** No.

## On a link of fewer than 1280 octets no owed message is dropped to make room

- **Does** When an Echo Request in fragments finds every place for an owed
  message taken, the host drops the messages at the front that are now too long
  for their path. On a link of fewer than 1280 octets there are none: no path
  is taken to carry less than the link does, and a message longer than the link
  goes in fragments that fit it. So nothing is dropped, and the request gets no
  reply until a place is free.
- **RFC 8201 section 4** "A node must not reduce its estimate of the Path MTU
  below the IPv6 minimum link MTU on receipt of a Packet Too Big message."
  **RFC 8200 section 5** Requires an MTU of 1280 octets or more of every link
  that carries IPv6.
- **Kind** Adds a limit.
- **Why** Ours: the memory for owed messages is fixed. IPv4 can run on such a
  link; IPv6 cannot.
- **Goes away** No.

## An Echo Request longer than the link's MTU and than the host receives gets no reply

- **Does** An Echo Request that comes in one frame gets no reply when its
  datagram is longer than the link's MTU and has more data than the host
  receives: EMTU_R less the header for IPv4, what a reassembly holds for IPv6.
  With the memory for a link of 1500 octets, requests of 1500 and 1520 octets
  are answered with all their data, and one of 1521 octets is not answered. Its
  datagram is taken: one of that length for another protocol goes up to it.
- **RFC 1122 section 3.2.2.6** "Data received in an ICMP Echo Request MUST be
  entirely included in the resulting Echo Reply." **RFC 4443 section 4.2** "The
  data received in the ICMPv6 Echo Request message MUST be returned entirely
  and unmodified in the ICMPv6 Echo Reply message."
- **RFC 8200 section 5** "From each link to which a node is directly attached,
  the node must be able to accept packets as large as that link's MTU." **RFC
  1122 section 3.3.2** EMTU_R "SHOULD be greater than or equal to the MTU of the
  connected network(s)." Neither asks a host to take a longer one in one frame.
- **Kind** Adds a limit.
- **Why** Ours: the memory for owed messages is fixed. A place holds the reply
  to every request that the link's MTU allows and to every one that the host
  puts together from fragments.
- **Goes away** No.

## A host with as many ICMP messages owed as it keeps owes no more

- **Does** The host keeps at most as many ICMP messages that have not left yet
  as the program chose, 16 by default, 4 with the feature `small`, and 4 at
  least. Echo Replies and errors of both families count together. A message
  keeps its place while the link looks for the address of its next hop, up to 3
  seconds when that hop does not answer.
  An Echo Request that comes while every place is taken gets no reply, also when
  the requests before it came in the same poll, and an error about a packet is
  not sent. That holds for a packet of the host's own as well: the socket that
  sent a datagram to a port of this host that no socket has open is not told. Two
  kinds of message are not lost then: the Time Exceeded of a reassembly waits
  behind the others, in a place of its own, and is lost only when the allocator
  refuses its octets ("An ICMP message can be lost when the allocator refuses its
  octets"); the report of a group takes no place. While every place is taken and
  the device takes no frame, the error of a datagram that could not be sent waits
  for a poll in which the device takes one.
- **RFC 1122 section 3.2.2.6** "Every host MUST implement an ICMP Echo server
  function that receives Echo Requests and sends corresponding Echo Replies."
  **RFC 4443 section 4.2** "Every node MUST implement an ICMPv6 Echo responder
  function that receives Echo Requests and originates corresponding Echo
  Replies."
- **RFC 4861 section 7.2.2** "While waiting for address resolution to complete,
  the sender MUST, for each neighbor, retain a small queue of packets waiting
  for address resolution to complete. The queue MUST hold at least one packet,
  and MAY contain more." and "When a queue overflows, the new arrival SHOULD
  replace the oldest entry."
- **Kind** Adds a limit, and departs from Linux. Linux keeps a queue for each
  neighbor, by default of `SK_WMEM_DEFAULT` octets with the memory each packet
  takes (`unres_qlen_bytes`; 212,992 on usual 64-bit builds), and drops the
  oldest packet of a full one (`__neigh_event_send`).
- **Why** A network gets the memory for owed messages when it is made, without a
  heap too, and each place has room for the longest reply.
- **Goes away** No.

## Setting an IPv6 address on a link under 1280 octets refuses the whole list

- **Does** `set_ip_addrs` refuses any address list containing an IPv6 address
  on a link whose IP MTU is under 1280 octets, refusing the whole list
  (including any IPv4 addresses given in the same call) and keeping the
  previously held addresses.
- **RFC 8200 section 5** "IPv6 requires that every link in the Internet have
  an MTU of 1280 octets or greater."
- **Kind** Departs from Linux (Linux disables IPv6 on a device below
  `IPV6_MIN_MTU` in `ipv6_add_dev`, failing IPv6 address addition with `EINVAL`
  while allowing IPv4 addresses in separate calls; because `set_ip_addrs`
  replaces the list atomically, a mixed IPv4 and IPv6 list is refused whole).
- **Why** Keep `set_ip_addrs` atomic so a refused call never partially replaces
  the interface's address list.
- **Goes away** No.

## An interface holds at most four addresses of each family

- **Does** `set_ip_addrs` refuses any address list with more than four IPv4
  addresses or more than four IPv6 addresses (`ADDRESSES = 4`), leaving the
  previously held addresses unchanged.
- **RFC 1122 section 3.3.4.2 and RFC 4291 section 2.1** Permit multiple IPv4
  and IPv6 addresses on an interface without fixing a per-family cap.
- **Kind** Adds a limit.
- **Why** IP and the link store fixed-capacity tables of four addresses per
  family (`ADDRESSES = 4`); refusing excess entries at `set_ip_addrs` avoids
  silently dropping addresses beyond table capacity.
- **Goes away** No.

## IPv6 option count, consecutive padding, and PadN payload limits

- **Does** The IPv6 decoder silently discards any Hop-by-Hop Options or
  Destination Options header carrying more than eight non-padding options,
  more than seven consecutive octets of Pad1/PadN padding, or a PadN option
  whose data octets are not all zero (`ipv6::Error::OptionLimit`, dropped with
  no ICMPv6 error). An earlier option error in the same header still takes
  precedence; an unrecognized action-10 or action-11 option at or after the
  first limit violation (for example, as the ninth non-padding option) is
  dropped silently with no Parameter Problem.
- **RFC 8504 section 5.3, RFC 4942 section 2.1.9.5, RFC 8200 section 4.2**
  RFC 8504 section 5.3 allows hosts to cap non-padding options per header with
  a recommended default of eight; RFC 8200 section 4.2 specifies zero-valued
  PadN data; RFC 4942 section 2.1.9.5 recommends checking PadN data and
  limiting consecutive padding.
- **Kind** Follows RFC 8504 section 5.3, RFC 4942 section 2.1.9.5, and Linux
  v6.12 (adds a receive limit beyond RFC 8200 section 4.2).
- **Why** Follow Linux v6.12 (`net/ipv6/exthdrs.c` `ip6_parse_tlv`, lines
  136-170; `include/net/ipv6.h` lines 90-91: `IP6_DEFAULT_MAX_HBH_OPTS_CNT = 8`,
  `IP6_DEFAULT_MAX_DST_OPTS_CNT = 8`) so hostile option headers cannot force
  unbounded per-packet option processing or carry covert data in PadN. All three
  checks and their silent drop match Linux v6.12 `ip6_parse_tlv`:
  - consecutive padding over 7 octets (`IPV6_TLV_PAD1`: `padlen++; if (padlen > 7) goto bad;`;
    `IPV6_TLV_PADN`: `padlen += optlen; if (padlen > 7) goto bad;`),
  - nonzero PadN data (`for (i = 2; i < optlen; i++) { if (nh[off + i] != 0) goto bad; }`),
  - more than 8 non-padding options (`tlv_count++; if (tlv_count > max_count) goto bad;`
    before `switch (nh[off])` / `ip6_tlvopt_unknown`),
  - silent drop on `bad:` (`kfree_skb_reason(skb, SKB_DROP_REASON_IP_INHDR); return false;`),
    preserving earlier option errors while silently discarding violations at or
    after the limit.
- **Goes away** No.

## No Parameter Problem about an octet the 32-bit Pointer cannot name

- **Does** When the octet in error of an IPv6 jumbogram is 2^32 octets or more
  from the start of the packet, the host discards the packet and sends no
  ICMPv6 Parameter Problem. For an octet before that the message is sent as
  usual.
- **RFC 8200 section 4.4** "If Segments Left is non-zero, the node must discard
  the packet and send an ICMP Parameter Problem, Code 0, message to the packet's
  Source Address, pointing to the unrecognized Routing Type."
- **RFC 4443 section 3.4** The Pointer "Identifies the octet offset within the
  invoking packet where the error was detected." The figure gives it 32 bits.
- **Kind** Departs, where the RFCs ask for a message that cannot be written.
- **Why** A jumbogram has up to 2^32 + 39 octets (RFC 2675 section 2). The low
  32 bits of a later offset would point at an octet of the IPv6 header that is
  not in error.
- **Goes away** No.

## IPv4 Identification repeats once a counter wraps

- **Does** The host takes the Identification of each datagram it sends with
  DF clear from one of 64 counters. A keyed hash of the source, destination
  and protocol picks the counter. A counter steps by one per datagram while
  any Identification it gave may still be alive. It starts again at a keyed
  value only once all of them have outlived the maximum datagram lifetime.
  When more than 65,536 datagrams draw from one counter within one lifetime,
  the counter wraps and an Identification repeats while the earlier datagram
  may still be alive. A datagram with DF set carries Identification 0.
- **RFC 6864 sections 4.3 and 4.2, RFC 791 sections 2.3 and 3.2** The
  host breaks these four sentences past the wrap. RFC 6864 4.3: ">> Sources
  emitting non-atomic datagrams MUST NOT repeat IPv4 ID values within one MDL
  for a given source address/destination address/protocol tuple." RFC 6864
  4.2: ">> The IPv4 ID of non-atomic datagrams MUST NOT be reused when sending
  a copy of an earlier non-atomic datagram." (a copy draws a new
  Identification from its counter, which can be the earlier one's once the
  counter wraps). RFC 791 2.3: "The originating protocol module of an
  internet datagram sets the identification field to a value that must be
  unique for that source-destination pair and protocol for the time the
  datagram will be active in the internet system." RFC 791 3.2: "Thus, the
  sender must choose the Identifier to be unique for this source,
  destination pair and protocol for the time the datagram (or any fragment
  of it) could be alive in the internet."
- **Kind** Departs, past 65,536 datagrams from one counter within one
  lifetime.
- **Why** The owner's decision of 2026-12-22: the IPv4 Identification pause
  goes, and the Identification is chosen as Linux does. A send never waits
  for an Identification. Linux also picks a counter by a keyed hash of the
  tuple and never waits. Linux also adds a random step after a pause, below
  the pause's length in clock ticks (`ip_idents_reserve`). At 1,000 ticks a
  second these steps alone can take a counter round within one lifetime. A
  counter here takes no such step, so below the wrap no Identification
  repeats within one lifetime.
- **Goes away** No. `rfc/ip` keeps the rule as the RFC states it
  (`Ipv4IdentificationUniqueEach`). `Whole.wholeExceptIds4 breaks keeps` is
  the host rules with the rule `breaks` replaced by `keeps`, both written out
  where the spec is named, and every other rule as `Whole.whole` states it.
  The statements name `Whole.wholeExceptIds4 Ipv4IdentificationUniqueEach
  (Ipv4IdentificationCounted counter)`, with `counter` the host's own: IP's
  theorem (`IpLayerTop.ip_meets_rfc`), the stack's joins, and net's rules. The
  rules the whole stack is held to (`StackAccept.ipRules`) name the same two
  rules, the one broken and the one kept. The routed form of the stack theorem asks the
  same rule of the same record, read off the routed host's steps
  (`IpLayerTop.RoutedDraws4`). `Whole.HostStepAnyIds4` takes
  `Whole.HostStep` from the state with no IPv4 datagram sent, so the one rule
  that reads that list sees only what the step sends
  (`hostStep_iff_anyIds4`), and the same machine with
  `Ipv4IdentificationUniqueEach` is `Whole.whole`
  (`wholeWithIds4_uniqueEach`). `Ipv4IdentificationCounted` is what the host
  keeps, over the IDs it drew (`Whole.Draws4`, read off its steps, one draw
  for each message: a datagram draws as it leaves, an ICMP message as it
  becomes owed): two non-atomic datagrams with one identity, the later sent
  while the earlier may be alive, have at least 65,535 non-atomic draws of the
  same counter between their draws. `tools/lean/requirements` lists the four
  sentences as stated by `rfc/ip`, with a comment naming this entry.

## IPv6 Identification repeats once its counter wraps

- **Does** The host chooses the Identification of each IPv6 packet it sends in
  fragments from one counter for all destinations, to which it adds an offset
  that a keyed hash gives each source and destination. An Identification of a
  pair comes again after 2^32 packets the host sent in fragments, to any
  destination. If that many leave within one maximum packet lifetime, it
  repeats while the earlier packet may still be awaiting reassembly.
- **RFC 8200 section 4.5** "The Identification must be different than that of
  any other fragmented packet sent recently* with the same Source Address and
  Destination Address." Its footnote says how a source meets this: "However,
  it is not required that a source node knows the maximum packet lifetime.
  Rather, it is assumed that the requirement can be met by implementing an
  algorithm that results in a low identification reuse frequency."
- **Kind** Follows the footnote. Differs from Linux, which takes a random
  Identification for each packet (`__ipv6_select_ident`), so one can repeat
  after a few packets.
- **Why** No choice of a 32-bit value is unique past 2^32 packets of one pair.
  A counter gives the longest time before one repeats.
- **Goes away** No. `rfc/ip` keeps the first sentence as the RFC states it
  (`Ipv6IdentificationUnique`). The host rules ask `Ipv6IdentificationCounted`,
  which counts every packet the host sent in fragments.

## Identifications may repeat over a restart

- **Does** A host keeps no count of its Identifications over a restart. One
  that starts again with new keys takes its IPv4 counters and its IPv6 offsets
  at other values, which may by chance be ones it gave shortly before. One that
  starts again with its old keys gives each pair of addresses the same IPv6
  Identifications from the first on.
- **RFC 8200 section 4.5** "The Identification must be different than that of
  any other fragmented packet sent recently* with the same Source Address and
  Destination Address." RFC 6864 section 4.3 says the same of IPv4 for one
  protocol between two addresses, within one maximum datagram lifetime.
- **Kind** Departs, for fragments sent shortly before and after a restart.
- **Why** The host has no storage that outlives it, and sends at once.
  The documentation of `Secrets` asks for new keys at every start.
- **Goes away** No.

## No rate limit for IPv4 Identification uniqueness

- **Does** The host does not limit how fast it sends datagrams with DF clear.
- **RFC 6864 section 5.2** ">> Sources of non-atomic IPv4 datagrams MUST
  rate-limit their output to comply with the ID uniqueness requirements."
- **Kind** Departs.
- **Why** The owner's decision of 2026-12-22 (the IPv4 Identification pause
  goes; the Identification is chosen as Linux does). Linux does not limit the
  rate either: in Linux 6.12, `net/ipv4/route.c`, `__ip_select_ident` takes
  the Identification from `ip_idents_reserve`, which never waits or refuses;
  it adds to the counter and returns:
  `return atomic_add_return(segs + delta, p_id) - segs;`
- **Goes away** No. A limit would serve `Ipv4IdentificationUniqueEach`, and
  the statements name that rule as broken (`Whole.wholeExceptIds4`, the entry
  above); `tools/lean/requirements` lists the sentence with that rule, and a
  comment naming this entry.

## Fewer IPv4 Identification counters than Linux

- **Does** The host keeps 64 IPv4 Identification counters, in memory fixed
  at setup (648 octets). A keyed hash of the source, destination and
  protocol picks one, so tuples to different destinations can share a
  counter and wrap it together.
- **RFC 6864 section 4.3** ">> Sources emitting non-atomic datagrams MUST
  NOT repeat IPv4 ID values within one MDL for a given source
  address/destination address/protocol tuple."
- **Kind** Chooses within. Linux has more counters, so here more
  destinations share a counter. Linux 6.12, `net/ipv4/route.c`, `ip_rt_init`
  sizes its table by memory, one counter per 64 KB, at least 2048 and at
  most 262,144:
  `idents_hash = alloc_large_system_hash("IP idents", sizeof(*ip_idents) + sizeof(*ip_tstamps), 0, 16, /* one bucket per 64 KB */ HASH_ZERO, NULL, &ip_idents_mask, 2048, 256*1024);`
- **Why** The counters sit in the stack's state, which is held by value; 64
  keeps a debug build's stack within the default thread stack. This count is
  the coordinator's decision, not an owner ruling.
- **Goes away** No.

## No Identification counter of its own for a connected socket

- **Does** A datagram with DF set carries Identification 0. One with DF clear
  takes the next value of the hashed counter of its source, destination and
  protocol, whichever connection or socket sent it. Linux gives a connected
  socket a counter of its own (`inet_id`), which starts at a random value and
  numbers the socket's datagrams with DF set and with DF clear.
- **RFC 6864 section 4.1** ">> Originating sources MAY set the IPv4 ID field of
  atomic datagrams to any value." It allows both choices for a datagram with DF
  set. With DF clear the entries above hold.
- **Kind** Chooses within. In Linux 6.12, `include/net/ip.h`,
  `ip_select_ident_segs` takes the Identification from `inet_id` when the
  socket has a destination (`if (sk && inet_sk(sk)->inet_daddr)`). Only for
  other datagrams does it write 0 with DF set and call `__ip_select_ident`, the
  hashed counters, with DF clear.
- **Why** IP chooses the Identification and keeps nothing for each socket. The
  sockets that share a counter wrap it together, so it wraps sooner than a
  counter for each would. Below the wrap, two sockets with the same source,
  destination and protocol never give the same Identification within one
  lifetime; two Linux counters with random starts can.
- **Goes away** No.

## The IPv6 address policy table is fixed

- **Does** The host picks an IPv6 source address with the default policy
  table of RFC 6724. A program cannot change the table.
- **RFC 6724 section 2.1** "IPv6 implementations SHOULD support configurable
  address selection via a mechanism at least as powerful as the policy tables
  defined here." It also says that an implementation that is not configurable
  "SHOULD operate according to the algorithms specified here in conjunction
  with the following default policy table".
- **Kind** Departs from the first sentence, follows the second.
- **Why** Source selection has no setting. Linux has one
  (`net/ipv6/addrlabel.c`), and its default table has one more line,
  2001:10::/28.
- **Goes away** No.

## Under `any_ip`, a duplicate IPv6 address is neither source nor destination

- **Does** With `any_ip` enabled and a static route to one of the host's own
  IPv6 addresses, the host refuses to send from, and does not accept packets
  addressed to, a configured IPv6 address that Duplicate Address Detection
  found to be a duplicate. An address whose valid lifetime ended (`Invalid`)
  is not a duplicate and may still be taken in through such a route like any
  other unheld address. Linux does it the other way when nonlocal bind is
  enabled: `ip6_datagram_send_ctl` (`net/ipv6/datagram.c:829-835` in v6.12)
  skips the check that rejects a tentative or failed address when the socket
  may bind to nonlocal addresses.
- **RFC 4862 section 5.4.5** "A tentative address that is determined to be a
  duplicate as described above MUST NOT be assigned to an interface, and the
  node SHOULD log a system management error."
- **Kind** Follows the RFC.
- **Why** Another node on the link already uses the duplicate address, so
  taking it in or sending from it through a static route to the host itself
  would leave two nodes using one address on the link.
- **Goes away** No.
