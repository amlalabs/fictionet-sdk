# Where the router departs from, or chooses within, the RFCs

`cargo xtask difftest --part router` gives a Linux router the same packets as
this one. Where the two differ, the reason is here.

## Nothing is sent back to or about addresses no machine may have

- **Does** The router drops an IPv4 packet from or to 0.0.0.0/8, 240.0.0.0/4
  or 169.254.0.0/16, one from a broadcast address of its networks, and an IPv6
  packet from or to `::`, and tells no one. It does answer an echo request to
  one of its own addresses from 169.254.0.0/16.
- **RFC 1812 section 5.3.7** "A router SHOULD NOT forward any packet that has
  an invalid IP source address or a source address on network 0." The same
  holds for destinations. Section 4.3.2.7: "An ICMP error message MUST NOT be
  sent as the result of receiving [...] A packet whose source address has a
  network prefix of zero or is an invalid source address".
- **RFC 3927 section 7** "A router MUST NOT forward a packet with an IPv4
  Link-Local source or destination address, irrespective of the router's
  default route configuration or routes obtained from dynamic routing
  protocols."
- **RFC 4291 section 2.5.2** "An IPv6 packet with a source address of
  unspecified must never be forwarded by an IPv6 router."
- **Kind** Follows the RFCs. Linux forwards packets from 0.0.0.0/8,
  240.0.0.0/4 and `::`, most from a broadcast address, answers with an error
  for such destinations, and sends errors to broadcast addresses.
- **Goes away** No.

## A network's address with zeros at its end is a broadcast address

- **Does** The router drops an IPv4 packet to the first address of one of its
  networks of more than two addresses, as it does one to the last.
- **RFC 1812 section 5.3.5** "{ <Network-prefix>, 0 } is an obsolete form of a
  network-prefix-directed broadcast address", and packets to it "SHOULD be
  silently discarded, but if they are not, they MUST be treated according to the
  same rules that apply to packets addressed to the non-obsolete forms".
- **Kind** Follows the RFC. Linux did too, and since 5.14 takes it for the
  address of a machine.
- **Goes away** No.

## Damaged options that Linux passes on

- **Does** The router answers a Timestamp option whose flag is not 0, 1 or 3 with
  a Parameter Problem. So it does one that is full and has counted fifteen more
  routers, also when its addresses were given, and a Timestamp, Record Route or
  source route whose pointer or end is not at the end of an entry, and a Router
  Alert longer than four octets.
- **RFC 791 section 3.1** defines the flags 0, 1 and 3, and says: "or the
  overflow count itself overflows, the original datagram is considered to be in
  error and is discarded."
- **RFC 2113 section 2.1** gives Router Alert the length 4.
- **Kind** Chooses. The check is that of the shared IPv4 decoder. Linux passes
  on all four. About a packet whose Timestamp ends in part of an entry it can
  fail to send an error at all; the router sends it.
- **Goes away** No.

## A frame for many with a packet for one machine is dropped

- **Does** The router drops an IPv4 or IPv6 packet for one address that came
  in a broadcast or multicast frame, also when the address is its own.
- **RFC 1812 section 5.3.4** "A router MUST NOT forward any packet that the
  router received as a Link Layer broadcast, unless it is directed to an IP
  Multicast address", and "SHOULD silently discard" it. No RFC says this of
  IPv6.
- **Kind** Chooses. Linux forwards none either, but answers an echo request to
  its own address.
- **Goes away** No.

## A packet from one of the router's own addresses is dropped

- **Does** The router drops an IPv6 packet that comes in with one of the
  router's addresses as its source, as it does an IPv4 one.
- **RFC 4291 section 2** A unicast address is "An identifier for a single
  interface", so no other machine sends from it.
- **Kind** Adds an ingress policy. Linux drops these for IPv4 alone.
- **Goes away** No.

## ARP is answered for a port's own addresses

- **Does** A port answers ARP for its own addresses, and not for those of the
  router's other ports. It also answers a request whose sender claims the
  address asked for.
- **RFC 826** "Am I the target protocol address?" says no more about a machine
  with several interfaces.
- **Kind** Chooses. Linux answers for each of its addresses on every link
  (`arp_ignore` 0), and not a request from its own address.
- **Goes away** No.

## Echo requests with options, in fragments, or too long need a `Net`

- **Does** The router itself answers a whole echo request without IPv4 options
  or IPv6 extension headers. All else that is for the router goes to the `Net`
  attached to it, and without one is dropped and counted. An IPv6 echo reply
  longer than the link it leaves by takes is dropped.
- **RFC 1812 section 4.3.3.6** "A router MUST be prepared to receive,
  reassemble and echo an ICMP Echo Request datagram at least as the maximum of
  576 and the MTUs of all the connected networks", and "If a Source Route
  option is received in an ICMP Echo Request, the return route MUST be
  reversed". A `Net` puts fragments together. It takes no packet with a source
  route (`rfc/ip/DEVIATIONS.md`).
- **Kind** Departs without a `Net`, and with one for source routes.
- **Why** The memory for fragments is the `Net`'s. A program that needs none
  does not pay for it.
- **Goes away** No.

## An echo request to a group is answered by whatever port leads back

- **Does** The router answers an IPv6 echo request to a group or an anycast
  address of its own from an address of the port it came in at, and sends the
  reply where its routes lead, also by another port.
- **RFC 4443 section 4.2** "the source address of the reply MUST be a unicast
  address belonging to the interface on which the Echo Request message was
  received."
- **Kind** Follows the RFC. Linux answers only if a route leads back by the
  port the request came in at.
- **Goes away** No.

## Errors carry no options, and do not follow a source route back

- **Does** An ICMP error has no IPv4 options and goes straight to the source
  of the packet it is about. It quotes the packet as it came in. A Redirect
  does too.
- **RFC 1812 section 4.3.2.6** "If the packet which provokes the sending of an
  ICMP error message contains a source route option, the ICMP error message
  SHOULD also contain a source route option of the same type". Section 4.3.2.3:
  "The returned IP header (and user data) MUST be identical to that which was
  received", but for changes a router makes in forwarding.
- **Kind** Departs from a SHOULD.
- **Why** The error needs no route but the router's own. Linux reverses the
  route, copies Record Route and Timestamp into the error, writes itself into
  the quoted options first, and quotes in a Redirect the packet with one hop
  less.
- **Goes away** No.

## A Timestamp takes the time since the router was made

- **Does** In the Internet Timestamp option the router writes the milliseconds
  of the program's clock, with the high-order bit set. The address it writes
  is that of the port the packet leaves by.
- **RFC 791 section 3.1** "If the time is not available in milliseconds or
  cannot be provided with respect to midnight UT then any time may be inserted
  as a timestamp provided the high order bit of the timestamp field is set to
  one to indicate the use of a non-standard value."
- **RFC 1812 section 4.2.2.2** "it MUST use the IP address of the logical
  interface on which the packet is being sent".
- **Kind** Chooses. Linux writes the time of day, and the address of the
  interface the packet came in at.
- **Goes away** No.

## What follows the End of Option List passes unchanged

- **Does** The router passes the octets after End of Option List on as they
  are. In every fragment but the first it puts No Operation in the place of an
  option that is not to be copied, also when it cuts a packet that is itself a
  later fragment.
- **RFC 791 section 3.1** says of the option that it "indicates the end of the
  option list" and nothing about what follows, and the copied flag of an option
  "indicates that this option is copied into all fragments on fragmentation".
- **Kind** Chooses. Linux writes zeros after the end, and leaves the options
  in later fragments of a later fragment.
- **Goes away** No.

## Source routes are followed

- **Does** The router follows Loose and Strict Source Routes. A rule of the
  program can refuse them.
- **RFC 1812 section 5.3.13.4** "A router MUST implement support for source
  route options in forwarded packets", and discarding them "MUST NOT be enabled
  by default".
- **Kind** Follows the RFC where Linux's default does not
  (`accept_source_route`). The comparison has it on in Linux.
- **Goes away** No.

## Hop-by-Hop options are not looked at

- **Does** The router passes an IPv6 packet with a Hop-by-Hop Options header on
  as any other, also when an option in it is not known or the header is
  damaged. It drops one that has this header and a Payload Length of zero, the
  form of a jumbogram.
- **RFC 8200 section 4** "it is now expected that nodes along a packet's
  delivery path only examine and process the Hop-by-Hop Options header if
  explicitly configured to do so."
- **Kind** Chooses. Linux looks at them.
- **Goes away** No.

## IPv6 errors come from the port they leave by

- **Does** The source of an ICMPv6 error is an address of the port it leaves
  by, if that has one.
- **RFC 4443 section 2.2** "The address SHOULD be chosen according to the rules
  that would be used to select the source address for any other packet
  originated by the node", and RFC 6724 section 5, rule 5, prefers "the
  interface that will be used to send to D".
- **Kind** Chooses. Linux sometimes takes the address of another interface.
- **Goes away** No.

## When a Redirect goes

- **Does** The router sends a Redirect for each packet it sends on that has a
  better first hop, within the rate of its errors. It names the target's
  hardware address, in IPv6, if the link knows it at that moment. It sends none
  for a packet that it answers with an error instead, none for one that carries
  an ICMPv6 error, and in IPv4 none to a machine that is not on the network of
  the next hop.
- **RFC 4861 section 8.2** "A router SHOULD send a redirect message, subject to
  rate limiting, whenever it forwards a packet that is not explicitly addressed
  to itself".
- **RFC 1812 section 5.2.7.2** asks for the source address to be "on the same
  Logical IP (sub)network as the next-hop IP address".
- **Kind** Chooses. Linux limits them for each machine by a rate of its own,
  sends one beside a Packet Too Big, and in older versions to machines on other
  networks.
- **Goes away** No.

## A packet waits in one of the program's slots, for one lookup

- **Does** A packet whose next hop is not known waits in a slot that the
  program gave. When every slot is taken, the oldest packet of the port with the
  most is dropped, and no one is told. So is a packet when each place for a
  neighbor on its link is taken by one being asked for.
- **RFC 1812 section 3.3.2** "it SHOULD queue up to a small number of datagrams
  breifly while performing the ARP request/reply sequence, and reply that the
  destination is unreachable to one of the queued datagrams only when this
  proves fruitless." RFC 4861 section 7.2.2 has a queue for each neighbor.
- **Kind** Adds a limit.
- **Why** The program's memory is all there is. Each packet that waited in vain
  is told, as in Linux.
- **Goes away** No.

## A fragment is dropped when a part of it would have no offset

- **Does** The router drops an IPv4 fragment that is too long for the next link
  when one of the parts it would cut starts past offset 8,191. No part of it is
  sent, no one is told, and it counts as too big.
- **RFC 791 section 3.1** gives the Fragment Offset 13 bits. In section 3.2 the
  rest of a datagram gets "FO <- OFO + NFB", which these bits then do not hold.
- **Kind** Fills a gap in the RFC. Linux sends the parts, with offsets that
  start over from zero and More Fragments set.
- **Goes away** No.

## Rules see fragments, not the packets they are parts of

- **Does** The router does not put fragments together. A rule that asks for the
  ports of any fragment but the first gets none, and by default drops it.
- **RFC 1812 section 5.2.6** "A router MUST NOT reassemble any datagram before
  forwarding it."
- **Kind** Follows the RFC. Linux puts them together when it translates addresses or
  tracks connections.
- **Goes away** No.
