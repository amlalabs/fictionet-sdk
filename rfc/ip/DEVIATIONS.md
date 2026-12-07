# Where the IP host departs from, or chooses within, the RFCs

## Reassembly uses fixed storage

- **Does** The host uses a fixed number of reassembly slots and a fixed
  amount of storage per slot. A fragment that needs a new slot is dropped
  when every slot is in use. An incoming fragment cannot evict another
  datagram from a live slot.
- **RFC 1122 section 3.3.2** Specifies the minimum datagram size a host
  must be able to reassemble and discusses memory used by reassembly.
- **Kind** Adds a limit.
- **Why** The configured storage bounds the memory used by incomplete
  datagrams.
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

## Path MTU lowers only on transport-validated feedback

- **Does** IP does not lower an IPv4 or IPv6 path MTU estimate when an ICMP
  Fragmentation Needed or ICMPv6 Packet Too Big arrives or when a held
  reassembled error is released. The error is handed up to the quoted
  transport, and IP lowers the path estimate only when a transport validates
  the error as matching a packet it sent (TCP: the quoted sequence number lies
  in the half-open sent-but-unacknowledged interval `[SND.UNA, SND.MAX)`;
  UDP: an open socket matches the quoted datagram) and passes the report back
  to `Ip::path_too_big`. IPv4 estimates remain bounded below by 68 octets,
  IPv6 reports below 1280 octets are discarded, and feedback never increases
  an existing path estimate.
- **RFC 1191 sections 3 and 5, RFC 8201 section 4, RFC 5927 section 4.1**
  Describe updating Path MTU estimates from Fragmentation Needed and Packet
  Too Big messages and validating blind ICMP attacks at the transport layer.
- **Kind** Departs.
- **Why** Follow Linux (`tcp_v4_err`/`tcp_v6_err` before
  `tcp_v4_mtu_reduced`, `__udp4_lib_err` before `ipv4_sk_update_pmtu`) so
  forged or unmatched ICMP errors cannot lower a host's path MTU.
- **Goes away** No.
