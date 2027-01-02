# Where Fictionet's link layer departs from, or chooses within, the RFCs

The spec in `Link/Spec/` states the RFCs. This file lists every place the
implementation in `crates/layers/link` and `crates/protocols/link` knowingly does something
the RFC text does not require, or picks one reading of text that allows
several.

Each entry: what the implementation does, the RFC text, which kind of entry it
is, why, and whether it is meant to go away. Kinds are as in
`rfc/tcp/DEVIATIONS.md` (Departs, Adds a limit, Chooses, Reads).

## Router Advertisement Retrans Timer and Reachable Time floors

- **Does:** a Router Advertisement's nonzero Reachable Time and Retrans Timer
  are floored at 100 ms (`clamp_ms`, `nd::MIN_ADVERTISED_MS`), and Reachable
  Time is capped at 3,600,000 ms (`nd::MAX_REACHABLE_TIME_MS`, RFC 4861
  section 6.2.1); zero remains unspecified.
- **RFC 4861 section 6.3.4:** if Reachable Time is nonzero, BaseReachableTime
  is set to the advertised value; if Retrans Timer is nonzero, RetransTimer is
  set to the advertised value (no lower floor is stated; section 6.2.1 sets
  `MAX_REACHABLE_TIME` = 3,600,000 ms for routers).
- **Kind:** Adds a limit.
- **Why:** Linux (`ndisc_router_discovery`, `HZ / 10`, 100 ms); prevents a
  Router Advertisement with a 1 ms timer from making the host send Neighbor
  Solicitations every millisecond.
- **Goes away:** no.

## Priority-tagged frames: one tag of type 8100

- **Does:** a frame whose VLAN tag has number 0 is received as if it had no tag
  (`Eth.Frame.NoVlan`). Only one tag is read, and only a tag of type 8100. A
  frame with a second tag behind the first, or with a tag of type 88A8, is
  dropped, also when all its numbers are 0.
- **IEEE 802.1Q table 9-2:** a tag with VID 0 "contains only priority
  information; no VID is present in the frame". RFC 894, RFC 826 and RFC 2464
  do not speak about tags.
- **Kind:** Adds a limit.
- **Why:** taking the frame at all is what Linux v7.4 does
  (`__netif_receive_skb_core`, `net/core/dev.c`). The limit is our choice. Linux
  goes further: `eth_type_vlan` (`include/linux/if_vlan.h`) accepts the types
  8100 and 88A8, and up to 8 tags in a row (`VLAN_MAX_DEPTH`) are taken off
  while each number is 0.
- **Goes away:** no.

## Bounded ARP table: peer places give way first

- **Does:** the ARP table holds a configured maximum number of entries. A place
  created by a peer's ARP packet naming this host gives way, least recently
  updated first, to a new peer or to a lookup of this host's; a place this host
  resolved is never taken by a peer's packet and gives way only to another
  lookup of this host's, least recently updated first. When the cache lacks a
  target, an ARP request goes as soon as the one-per-second per-target spacing
  allows and a place is free for it. But for the case below, a lookup of this
  host's keeps its place until it has an answer, or until a second after its
  third request; then the failure is told to IP and the place is free at once. A
  poll ends a lookup before it reads the frames that wait, so a packet with the
  target's pair that is read at the very time of the failure counts as the
  answer, and its place is this host's. A place remembers one failure, for as
  long as its hold lasts ("Hold after a failed IPv4 lookup"), so with a hold of
  more than three seconds the next failure there is told only when that hold
  ends. A place also keeps the time of the last request for its target for a
  second. While every place is kept so, the request for one more target waits.

  A pair the program names (`learn_neighbour4`) replaces a held one at once
  ("Taught ARP pairs" below); one for a group or broadcast address is not
  taken. If its address has a place already (its pair in date or not, or its
  lookup under way), the pair goes there, and a place that was this host's
  stays this host's. Otherwise it takes a free place. With none free it takes
  the place of a lookup of this host's whose first request is not written yet,
  unless a request for that address went within the last second; a peer's
  packet never does this. That lookup starts again when its datagram is next
  tried. With no such lookup the pair takes the place of a peer's pair, least
  recently updated first. In a place it took from the free ones, a lookup or a
  peer, it counts as a peer's pair and gives way as one. With none of these
  places it is not kept. The call does not say whether the pair was kept.
- **RFC 826 (Packet Reception, Packet Generation):** assumes an unbounded
  translation table and states no rule against dropping an entry early (its
  "Related issue" section notes aging as optional). RFC 1122 section 2.3.2.1
  requires a mechanism to flush out-of-date entries and limits ARP requests to
  at most one per second per destination.
- **Kind:** Adds a limit.
- **Why:** Linux `neigh_forced_gc` (`net/core/neighbour.c`) evicts from its
  garbage-collection list, oldest first, when the table passes its threshold.
  Dropping a live entry early costs at most one extra request and breaks no
  RFC 826 or RFC 1122 rule, whereas holding back every ARP request for the full
  cache timeout stops outbound resolution under peer churn.
- **Goes away:** no.

## ARP senders with no address or with this host's

- **Does:** an ARP packet for this host whose sender protocol address is
  0.0.0.0 or one of this host's own IPv4 addresses takes no new place in the
  table. A request is answered all the same. A place the address has already
  takes the pair.
- **RFC 826 (Packet Reception):** "If Merge_flag is false, add the triplet
  <protocol type, sender protocol address, sender hardware address> to the
  translation table."
- **RFC 5227 section 2.1.1:** "The 'sender IP address' field MUST be set to all
  zeroes; this is to avoid polluting ARP caches in other hosts on the same link
  in the case where the address turns out to be already in use by another host."
- **Kind:** Departs.
- **Why:** Linux `arp_process` (`net/ipv4/arp.c`) makes no entry for a sender of
  zero or for one of its own addresses. Differs from Linux: Linux does not
  answer a request whose sender address is its own; this stack does, as RFC 826
  says.
- **Goes away:** no.

## ARP merge lock time with gratuitous-ARP override

- **Does:** within `LOCK_MS` (1,000 ms) of a held neighbor entry's last change,
  an ARP packet carrying a different hardware address does not replace the
  cached one, unless the packet is a gratuitous ARP (sender protocol address
  equal to target protocol address, and in a reply the two hardware addresses
  equal too) or a request for the host's own address. Any other packet of the
  entry's sender merges and restarts the entry's timeout
  (`Arp.receiveWithLock`). The entry changes when its hardware address does, and
  when a reply to this host first confirms that address (`Arp.Times`).
- **RFC 826 (Packet Reception):** "if an entry already exists for the
  `<protocol type, sender protocol address>` pair, then the new hardware
  address supersedes the old one" (no lock time).
- **Kind:** Departs.
- **Why:** stops two answers racing for one address from flipping the entry while
  still accepting failover announcements (VRRP, moved VMs) immediately. It is
  the lock of Linux `arp_process` (`net/ipv4/arp.c`: `override =
  time_after(jiffies, n->updated + locktime) || is_garp`, `arp_is_garp`,
  `neigh_event_ns`), with the time of the last change as `__neigh_update`
  (`net/core/neighbour.c`) keeps it. Three things differ from the kernels 5.10
  to 7.3:
  - Linux also starts the second when it uses a pair that no reply has confirmed
    (`__neigh_event_send`), and when its timers change the entry's state
    (`neigh_timer_handler`). Here only what is merged starts it, as the case
    `arp-reply-after-use` of `tools/difftest` shows.
  - Linux takes a reply as a confirmation when its frame was sent to this host's
    hardware address; here it is one when it names this host's protocol address.
  - `arp_is_garp` also wants the announced protocol address to be a unicast
    address that is not the host's own. Here the table holds no multicast or
    broadcast address, so none is replaced, but a gratuitous reply for the
    host's own address replaces a pair that was held before the host had that
    address.
- **Goes away:** no.

## Hold after a failed IPv4 lookup

- **Does:** once three ARP requests for an address, a second or more apart, go
  unanswered, the lookup has failed. For `unreachable_ms` after that (3,000 ms
  by default) a send to the address is refused and no request goes out for it.
  If IP has not been told of the failure by then, none goes out until it has.
  The hold ends early when the address's pair is learned, from an ARP packet or
  from the program (`learn_neighbour4`), and only that address's hold ends. It
  ends even when the table then has no place for the pair. A packet that does
  not name this host, or whose sender address is a group or broadcast address or
  fails the sender filter below, ends none.
- **RFC 1122 section 2.3.2.1:** "The recommended maximum rate is 1 per second
  per destination" for ARP requests. It says nothing of a hold after a failed
  lookup. RFC 826 has none either.
- **Kind:** Adds a limit.
- **Why:** an address that does not answer costs one failed lookup in each hold,
  not one after another. The length is this link's own choice: in Linux a send
  to a failed entry starts the next lookup at once (`__neigh_event_send` in
  `net/core/neighbour.c`). The early end is Linux's: it has one entry for an
  address, and `neigh_update` with a link address takes that entry out of
  `NUD_FAILED`, for a packet (`arp_process` in `net/ipv4/arp.c`) and for the
  user (`arp_req_set`) alike.
- **Goes away:** no.

## Taught ARP pairs

- **Does:** a user of the link can teach it an IPv4 pair (`Link::learn`). The
  pair is merged as one that an ARP reply confirms, but it replaces a held
  hardware address at once, within `LOCK_MS` of the entry's last change too
  (`Arp.learned`). Another hardware address, or the first confirmation of the
  one held, starts the lock time; the same confirmed pair again starts only the
  timeout again. "Bounded ARP table" (above) says which place it takes
  and when it has none. A pair for a multicast address, the limited broadcast
  address or a directed broadcast address of the interface is not taken. The
  sender filter below is not applied to it.
- **RFC 826:** the table gets its pairs from ARP packets; it names no other
  source and no group addresses.
- **Kind:** Chooses.
- **Why:** a DHCP server answers a client that cannot answer ARP yet at the
  hardware address the client gave (RFC 2131 section 4.1). Linux merges a pair
  that the user sets this way (v6.12, `arp_req_set` in `net/ipv4/arp.c` and
  `neigh_add` with a replace, which call `__neigh_update` in
  `net/core/neighbour.c` with `NEIGH_UPDATE_F_OVERRIDE` and
  `NEIGH_UPDATE_F_ADMIN`). A user's pair's rank in the bounded table is this
  link's own choice. Linux `arp_constructor` (`net/ipv4/arp.c`) gives a
  multicast or broadcast address its fixed hardware address and asks no ARP for
  it.
- **Goes away:** no.

## ARP sender hardware address filter

- **Does:** an Ethernet ARP packet whose sender hardware address is a group
  address (least significant bit of the first octet set, broadcast included),
  all zero, or this station's own hardware address is silently discarded —
  neither learned nor answered (`Arp.invalidSenderHw`, `Arp.receiveFiltered`).
- **RFC 826 (Packet Reception):** places no restriction on the sender hardware
  address value. RFC 1812 section 3.3.2 requires routers not to believe an ARP
  reply claiming a broadcast or multicast link-layer address.
- **Kind:** Adds a limit.
- **Why:** RFC 1812 section 3.3.2 for group addresses, and Linux `arp_rcv`
  (`net/ipv4/arp.c`, `PACKET_LOOPBACK`) for frames from the host's own address.
  Replying to a group sender address would transmit a reply to a group address,
  and learning one would turn subsequent frames to that neighbor into
  broadcasts.
- **Goes away:** no.

## ND MTU option up to the configured MTU

- **Does:** a Router Advertisement's MTU option is ignored only above the
  configured MTU when one is set, else above 1500 (`Nd.mustIgnoreConfigured`,
  `ndp::deliver_option` using `configured_mtu.unwrap_or(1500)`). A host still
  ignores values below 1280.
- **RFC 2464 section 2:** an MTU option "specifying an MTU larger than 1500,
  or larger than a manually configured value, ... must be otherwise ignored".
- **Kind:** Departs.
- **Why:** Linux `ndisc_router_discovery` (`net/ipv6/ndisc.c`) refuses only an
  MTU below the IPv6 minimum (1280) or above the device's MTU (`skb->dev->mtu`).
  Lets jumbo Ethernet links (such as a 9000-octet link) accept Router
  Advertisement MTU options up to the configured device MTU at no extra cost.
- **Goes away:** no.

## Solicited Neighbor Advertisements answered only with a known link address

- **Does:** a Neighbor Solicitation for an assigned address is answered at the
  all-nodes multicast address when the source is unspecified, else at its Source
  Link-Layer Address option when present (taking precedence over any cached link
  address), else at the link-layer address already held in the Neighbor Cache.
  With neither option nor resolved Neighbor Cache entry, the advertisement is
  dropped and no address resolution starts (`answerOnlyKnownNs`). A queued
  unicast advertisement retains the chosen link address if the cache entry is
  later evicted, and refreshes it when the cache later holds a resolved link
  address.
- **RFC 4861 section 7.2.4:** when a unicast Neighbor Solicitation carries no
  Source Link-Layer Address and the Neighbor Cache has no entry for the source,
  a node starts multicast address resolution to determine the neighbor's link
  address before sending the solicited Neighbor Advertisement.
- **Kind:** Departs.
- **Why:** Linux `ndisc_recv_ns` (`net/ipv6/ndisc.c`) answers only through a
  neighbor entry it holds and does not let an uncached peer solicitation trigger
  outbound address resolution or fill the reply queue with unresolved frames.
- **Goes away:** no.

## Bounded Neighbor Cache eviction by claim and router protection

- **Does:** when the Neighbor Cache is full, a new entry takes a place according
  to its claim (`nd::Claim`, `allowClaimEviction`): a peer's message or a send
  of this host's takes an empty place, else a failed resolution's, else the
  oldest idle `STALE` one; a send or message for a router on the
  Default Router List may take any non-router place (including `REACHABLE`,
  `DELAY`, `PROBE`, or a failed entry). The entry of a router on the
  Default Router List is never evicted by another neighbor, unless its lookup
  failed: then only the memory of the failure is in the place, and any claim may
  take it. The next packet for that router starts a new lookup, whose
  solicitations keep RetransTimer from the last one sent. Evicting an
  unresolved `INCOMPLETE` entry fails its resolution and queues one
  `AddressUnreachable` notice from the resolution reserve (refusing eviction if
  the reserve has no room).
  An ordinary send takes a REACHABLE place only when no place is empty or idle
  `STALE`: the one confirmed longest ago, never a listed router's
  (`.collect`). With no such place either, it takes the one in `DELAY` or
  `PROBE` confirmed longest ago. It never takes an `INCOMPLETE` place: while each
  place is in a lookup or a listed router's, the send waits until one lookup
  ends. It does not wait for a place to age.
  An eligible INCOMPLETE entry ranks ahead of a REACHABLE one for a router's
  claim, so granting that claim can terminate an unfinished resolution.
  Link keeps the times of the last eight neighbors that lost their place, since
  each may be solicited again only RetransTimer after its last solicitation.
  When more than eight were solicited and lost their place within one
  RetransTimer, a neighbor that gets an entry and is not among the eight kept
  waits for its first solicitation as if it were the one that fell out, for
  RetransTimer at most.
  A send that would take a known neighbor's place waits until the host has no
  other output. When the device is full, the first such IPv6 send takes its
  place all the same, at most once in ten seconds. No bound is proved on how
  long a neighbor then waits. While more neighbors are in use than there are
  places, some that answer may get nothing for as long as that lasts, and some
  are served at first and then no more. In a run of 15 minutes with IPv6, 8
  places, 16 neighbors that answer at once and one frame each 300 ms, two of the
  16 got no packet, five got none after the first 92 seconds or sooner, and nine
  were served to the end. In the other setups of 4,608 tried, a neighbor waited
  for 681 seconds at most. While many hosts that are not there ask for
  connections, each answer to them needs a place too, and with a full table the
  known neighbors can get much less than without them. A program avoids both
  with more places (`Limits::neighbors`), at least as many as there are neighbors
  in use.
- **RFC 4861 sections 5.3 and 7.2.2:** section 5.3 leaves Neighbor Cache
  replacement policy to the implementation; section 7.2.2 specifies failure after
  `MAX_MULTICAST_SOLICIT` unanswered solicitations without describing early
  eviction of an `INCOMPLETE` entry under cache pressure.
- **RFC 4861 section 7.3.3:** "Neighbor Solicitations are rate-limited on a
  per-neighbor basis. A node MUST NOT send Neighbor Solicitations to the same
  neighbor more frequently than once every RetransTimer milliseconds."
- **Kind:** Adds a limit.
- **Why:** keeps default router reachability intact under spoofed peer churn and
  matches Linux neighbor garbage collection freeing a destroyed neighbor's
  unresolved queue.
- **Goes away:** no.

## A neighbor lookup ends when no IPv6 address is left

- **Does.** A Neighbor Solicitation that could not go, because no IPv6
  address was assigned to send it from, is not counted. While an address is
  tested the lookup waits for the end of the test, up to
  `MAX_MULTICAST_SOLICIT * RetransTimer` (three `RetransTimer`s) from the last
  solicitation sent or from the start of the lookup. With no address assigned
  and none tested it ends when its next solicitation is due; once three
  `RetransTimer`s pass without a usable source it ends whether an address is
  tested or not. IP is told that a neighbor being resolved is unreachable; an
  entry in PROBE goes without a word, as after its last probe (section 7.3.3).
  No failure is remembered, so the next packet starts a new lookup with all
  three solicitations.
- **RFC 4861 section 7.2.2.** Ends a lookup after MAX_MULTICAST_SOLICIT
  solicitations. It does not say what happens when no address is left to send
  them from, and ending after three `RetransTimer`s while an address is tested
  tells IP the neighbor is unreachable even though fewer than
  `MAX_MULTICAST_SOLICIT` solicitations went on the wire.
- **Kind.** Fills a gap.
- **Linux v6.12.** Differs: it counts the tries that could not go
  (`neigh_probe`, `ndisc_send_ns`), and a lookup under way ends after its three
  tries (`neigh_timer_handler`), whether an address is left or not, telling IP
  at the same moment.
- **Goes away.** No.

## Jumbo Ethernet frames up to the device MTU

- **Does:** Ethernet typed frames, IPv4 datagrams, IPv6 packets, and Neighbor
  Discovery senders are bounded by the configured device MTU rather than
  stopping at 1500 octets (or the 1996-octet IEEE 802.3 envelope frame limit):
  `Eth.EncodesUpTo`, `Eth.Ipv4EncodesUpTo`, `Eth.SendsIpv4UpTo`,
  `Nd.Sender.WellFormedUpTo`, `Nd.EncodesUpTo`, `Nd.EncodesInEthernetUpTo`, and
  `Nd.Ipv6EncodesUpTo`. IEEE 802.3 length (LLC) frames still stop at 1500
  octets, and the canonical 1500-octet predicates stay unchanged. Receiving
  matches sending: the link decodes frames up to the 14-octet header and a
  datagram of the device MTU, and a frame with a tag of type 8100 up to four
  octets more, when that is past the envelope (`ethernet::decode_up_to`,
  `Link::longest_frame`: 9014 octets on a 9000-octet link, 9018 with the
  tag), and refuses longer ones; within the envelope nothing changes. The
  stack's IP reassembles datagrams of the MTU it takes.
- **RFC 9293 section 3.7.1 (MUST-67), RFC 1122 section 3.3.2:** the MSS TCP
  sends is at most MMS_R - 20, MMS_R being what IP receives and reassembles;
  EMTU_R is at least the link MTU. A host that offers the MSS of its device
  MTU receives segments of that size.
- **IEEE 802.3 clause 3.2.7, RFC 894, RFC 2464 section 2:** specify 1500 octets
  of MAC client data for standard IPv4 and IPv6 frames over Ethernet and a
  2000-octet maximum envelope frame size including FCS.
- **Kind:** Departs.
- **Why:** supports jumbo Ethernet links (such as 9000-octet links) when the
  device advertises a larger MTU while agreeing with the canonical 1500-octet
  rules whenever the configured device MTU is 1500. Linux takes frames up to
  the device MTU, its header and a VLAN tag (`is_skb_forwardable`), so a
  peer on the same jumbo link sends segments of the MSS offered.
- **Goes away:** no.

## Device MTU ceiling

- **Does:** `Link::new` rejects a device MTU above 65535 octets
  (`MAX_DEVICE_MTU`), and when the device MTU is below the IPv6 minimum link
  MTU of 1280 octets (RFC 8200 section 5), keeps IPv4 active while disabling
  IPv6 across ingress, egress, address installation, and Neighbor Discovery
  scheduling.
- **RFC 791 section 3.1, RFC 8200 section 5:** IPv4 Total Length is a 16-bit
  field (65535 octets maximum), and IPv6 requires every link to have an MTU of
  at least 1280 octets.
- **Kind:** Adds a limit.
- **Why:** matches the IP layer's 16-bit datagram length ceiling, guarantees
  emitted Ethernet frame sizes stay within `14 + 65535 = 65549` octets without
  32-bit `usize` overflow, and prevents IPv6 Neighbor Discovery from running on
  links unable to carry the minimum IPv6 packet size.
- **Goes away:** no.

## Bounded table of the interface's IPv6 addresses

- **Does:** the link holds a fixed number of IPv6 addresses (`Config::addresses6`, 4 by
  default), a duplicate that was not withdrawn included. With no place left,
  another address is not installed and nothing is reported. The caller is not
  told.
- **RFC 4862 section 5.4, RFC 4861 section 5.1:** name no limit on the addresses
  of an interface.
- **Kind:** Adds a limit.
- **Why:** the link's memory is fixed when it is made.
- **Goes away:** no.

## IPv6 addresses with a lifetime are not installed

- **Does:** a request to install an address with a preferred or a valid lifetime
  changes nothing.
- **RFC 4862 section 5.5.4:** an address with a lifetime is deprecated and then
  invalid when its lifetimes end.
- **Kind:** Adds a limit. It departs from Linux, which installs an address with
  the lifetimes the user gives (`inet6_addr_add`, `net/ipv6/addrconf.c`).
- **Why:** lifetimes come with stateless autoconfiguration, which the link does
  not do. The caller is not told that the address was not installed.
- **Goes away:** with stateless autoconfiguration.

## IP is not told of an address with 16 records waiting

- **Does:** the link tells IP that an address is assigned with a record in a
  queue (`Config::upward_notices`, 16 by default). When a request for an address
  that needs no test meets a full queue, the address is assigned and its record
  is dropped. What waited in the queue still waits. IP never learns that it has
  the address, so the host neither answers for it nor sends from it. A user who
  withdraws the address and installs it again, with room in the queue, is told.
- **RFC 4862 section 5.4:** an address that needs no test, or passed it, is
  assigned to the interface.
- **Kind:** Departs. It is a defect.
- **Why:** the link ignores that its queue took no record.
- **Goes away:** yes, once the link no longer drops the record.

## Enhanced duplicate address detection nonce reuse

- **Does.** The link draws one nonzero six-octet nonce when it installs a
  tentative IPv6 address and includes it in each Neighbor Solicitation for
  that test. An unspecified-source solicitation for the tentative address
  counts as loopback only after a probe was sent and its first Nonce option
  carries the matching value. This replaces the looped-back probe count
  in RFC 4862 section 5.4.3. Loopback does not schedule additional probes.
  If the dedicated entropy stream is exhausted, the link omits the option
  and applies the ordinary duplicate detection rules without loopback
  suppression.
- **RFC 7527 section 4.1.** Calls for a distinct random nonce per probe
  and additional probes with new nonces after loopback.
- **Kind.** Departs.
- **Why.** Matches Linux enhanced duplicate address detection. A bounded
  draw avoids an unbounded retry and the exhaustion fallback avoids
  publishing a constant that another exhausted node could match.
- **Goes away.** No.

## Duplicate address detection nonce length

- **Does.** The parser accepts valid option framing at any Nonce length.
  Loopback suppression recognizes only a nonzero six-octet body in the
  first Nonce option.
- **RFC 3971 section 5.3.2.** Allows a Nonce body of 6 + 8k octets.
- **Kind.** Adds a limit.
- **Why.** Matches the six-octet check in Linux while preserving recognition
  of valid option framing.
- **Goes away.** No.

## Anycast addresses are not used as IPv6 solicitation sources

- **Does:** Neighbor Solicitations and Router Solicitations select their source
  address only from assigned unicast addresses on the interface; assigned
  anycast addresses (such as subnet-router anycast addresses) are skipped. When
  the interface has no assigned unicast IPv6 address, solicitations wait while
  a unicast address is tentative or end the lookup once none is tentative.
- **RFC 4861 sections 4.1, 4.3, 7.2.2; RFC 4291 Appendix B:** RFC 4861 allows
  "an address assigned to the interface" as the solicitation source, and RFC
  4291 Appendix B removed the earlier prohibition on anycast source addresses;
  no RFC requires excluding anycast addresses here.
- **Kind:** Adds a limit.
- **Why:** follows Linux (`ipv6_get_lladdr`, `net/ipv6/addrconf.c`, reads only
  the interface's unicast address list `addr_list`, never `ac_list`, and
  `ndisc_send_ns` / `ndisc_send_rs` do not pick anycast addresses as
  solicitation sources).
- **Goes away:** no.
