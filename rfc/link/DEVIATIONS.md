# Where Fictionet's link layer departs from, or chooses within, the RFCs

The spec in `Link/Spec/` states the RFCs. This file lists every place the
implementation in `layers/link` and `protocols/link` knowingly does something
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

## Bounded ARP table: peer places give way first

- **Does:** the ARP table holds a configured maximum number of entries. A place
  created by a peer's ARP packet naming this host gives way, least recently
  updated first, to a new peer or to a lookup of this host's; a place this host
  resolved is never taken by a peer's packet and gives way only to another
  lookup of this host's, least recently updated first. When the cache lacks a
  target, an ARP request goes as soon as the one-per-second per-target spacing
  allows, with no global hold-back.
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

## ARP merge lock time with gratuitous-ARP override

- **Does:** within `LOCK_MS` (1,000 ms) of a held neighbor entry's last update,
  an ARP packet carrying a different hardware address does not replace the
  cached hardware address unless the packet is a gratuitous ARP (sender
  protocol address equal to target protocol address). After `LOCK_MS`, on a
  matching hardware address, or on a gratuitous ARP, the merge updates the
  entry and refreshes its timestamp (`Arp.receiveWithLock`).
- **RFC 826 (Packet Reception):** "if an entry already exists for the
  `<protocol type, sender protocol address>` pair, then the new hardware
  address supersedes the old one" (no lock time).
- **Kind:** Departs.
- **Why:** Linux `arp_process` (`net/ipv4/arp.c`:
  `override = time_after(jiffies, n->updated + locktime) || is_garp`). Stops
  two answers racing for one address from flipping the entry while still
  accepting failover announcements (VRRP, moved VMs) immediately.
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
