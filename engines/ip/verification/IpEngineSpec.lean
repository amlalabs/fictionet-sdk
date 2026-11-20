import Std
import IpProtoSpec
import StackBoundary
import Admission
import AddressesRoutes

/-!
# Host IP, ICMP and path MTU discovery

## MUST and MUST NOT index

This table covers the endpoint behavior and security service below, including
mandatory lowercase language in older RFCs. Names are in `IpSpec`. Wire
requirements are indexed in `IpProtoSpec`; existing local wire projections are
named here without replacing them. Router-only duties and the separate ARP,
address-configuration and Neighbor Discovery services retain the boundaries
described below. A contract names what must be proved, not a completed proof.

| RFC section | Mandatory requirement | Definition stating it |
| --- | --- | --- |
| 791 3.1, 3.2; 1122 3.2.1.1, 3.2.1.2 | Validate IPv4 version, header lengths and checksum; silently discard failures | `WellFormed4`, `Receive4.malformed` |
| 791 3.1; 1122 3.2.1.8 | Interpret option lengths and pointers; pass options to transports or ICMP | `optionFault`, `Clean4`, `Delivery.header`, `Control.header` |
| 791 3.1, 3.2 | IPv4 sends have the requested header, total length, payload and checksum | `Sendable4`, `Emits4` |
| 791 3.2; 1122 3.2.1.4, 3.3.2 | Implement reassembly; key by addresses/protocol/ID, cover every byte and free completed resources | `Key.v4`, `Complete`, `Reassembles`, `Receive4.finish`, `Config.Valid.slots` |
| 791 3.2 | The reassembled datagram has the offset-zero fragment's header with Total Length set for the whole datagram ("TL <- TDL+(IHL*4)"), More Fragments and Fragment Offset cleared | `reassembled4`, `Receive4.finish` |
| 3168 5.3; 8200 4.5 | Combine ECN from every fragment; preserve CE, reject CE with Not-ECT, and preserve identical codepoints; an IPv6 mix without CE takes the completing fragment's codepoint (left to the implementation) | `Fragment.ecn`, `ReassemblyEcn`, `LastEcn`, `reassembledEcn4`, `rebuildEcn6`, `Receive4.ecnConflict`, `Receive6.ecnConflict` |
| 791 3.2; 1122 3.3.2 | Support MTU 68 and reassembly 576 or the link MTU if larger | `Config.Valid.mtu4`, `Config.Valid.emtu4`, `limit4` |
| 791 3.2; 1122 3.3.3; 6864 4.3 | Never fragment DF packets or clear DF; use aligned offsets, MF and copied options on fragmentation | `Fragments4`, `Transition.sendFragments4`, `Sendable4`, `Emits4` |
| 1122 3.2.1.3 | Support subnet masks; zero-network sources only for initialization, assigned ordinary sources, no broadcast/multicast sources or external loopback | `Config.mask4`, `sameNet4`, `validSource4`, `Sendable4`, `Config.Valid.local4` |
| 1122 3.2.1.3 | Silently discard invalid sources and packets not destined for own addresses, valid broadcast or joined multicast | `Addressed4`, `Receive4.misaddressed` |
| 1122 3.2.1.3, 3.4 | Supply the specific-destination address and original options with deliveries | `SpecDest`, `Dispatch4`, `delivery4`, `control4` |
| 1122 3.2.1.5; 6864 4, 4.1-4.3 | ID is only reassembly identity; ignore atomic ID; never reuse non-atomic ID during lifetime, even for repeated data | `FreshId`, `remember`, `Receive4.whole`, `Config.Valid.mdl`, `Machine.tick` (releases an ID only after its lifetime), `identification_unique` |
| 1122 3.2.1.6 | Let the transport select TOS | `Send.tos`, `Emits4`, `Fragments4` |
| 1122 3.2.1.7 | No originated TTL zero; transport selects TTL and default is configurable | `Config.Valid.ttl`, `Send.hopLimit`, `Sendable4`, `Transition.setTtl`, `Transition.setTtlRefused` |
| 1122 3.2.1.7 | Never discard a locally destined packet solely for TTL below two | `WellFormed4`, `Addressed4`, `Receive4` (TTL is not a receive premise) |
| 1122 3.2.1.8 | Transport can specify options and receives all substantive options | `Send.options`, `Delivery.header`, `Control.header`, `options4` |
| 1122 3.2.1.8(b) | Silently ignore Stream Identifier | `Clean4`, `Dispatch4` (no state change based on Stream Identifier) |
| 1122 3.2.1.8(c) | Originate source routes, accept completed routes, reverse recorded routes correctly even with an initial source entry; never send multiple source routes | `Send.options`, `Sendable4`, `Clean4`, `returnRoute4`, `echoOptions4` |
| 1122 3.2.1.8(e) | Timestamp is implemented, so the destination adds its timestamp (if possible) before passing the option to the transport or ICMP | `stampHeader4`, `stampArea`, `reflectOption4`, `Dispatch4` (IPsec, ICMP and the transport get the stamped header); `echoOptions4` reflects the stamped option |
| 1122 3.2.1.8(e) | The originating host records a timestamp in a Timestamp option whose addresses are not pre-specified or whose first pre-specified address is its own | `originOptions4`, `stampArea` (options with pointer 5), `reflectOption4`, `Emits4`, `Fragments4` |
| 1122 3.2.1.8(e), 3.2.2.8 | A timestamp value follows the ICMP Timestamp rules | `reflectOption4` (the monotonic clock is not UT, so the value is the permitted nonstandard one with its high bit set, `FictionetSpec.Ip.TimestampValue none`) |
| 1122 3.2.2 | Silently discard unknown ICMP types; preserve quotes unchanged and use their protocol for transport delivery | `ValidIcmp`, `Dispatch4.icmpBad`, `quotedProtocol4`, `reportReceived`, `TransportError` |
| 1122 3.2.2 | No ICMP error about an error, broadcast/multicast, link broadcast, noninitial fragment or nonspecific source | `mayReport4`, `Machine.report`, `ErrorAction` |
| 1122 3.2.2.1, 3.2.2.4, 3.2.2.5 | Pass received Destination Unreachable, Time Exceeded and Parameter Problem to transport | `IcmpAction`, `reportReceived`, `TransportError` |
| 1122 3.2.2.1 | Report Port Unreachable to the transport, which must accept it even with its own mechanism (e.g. TCP); Net, Host and Bad Source Route unreachables are only a hint, never proof of a dead gateway (3.3.1) | `reportReceived` (every code reaches the quoted protocol as `TransportError`; its effect leaves `failed` unchanged), `Machine.markFailed` (reached only from `Transition.adviseNegative`) |
| 1122 3.2.2.2 | Accept host/network Redirects and update route cache after validation | `IcmpAction`, `RedirectValid`, `Machine.redirect`, `Transition.redirectBad` |
| 1122 3.2.2.6 | Implement Echo responder; select specific destination source, preserve ID, sequence and data, or truncate when IPv4 fragmentation is unavailable | `IcmpAction`, `echoReply4`, `SpecDest` |
| 1122 3.2.2.6 | Reverse source route in Echo Reply; pass Echo Reply to ICMP user | `returnRoute4`, `echoOptions4`, `IcmpAction` |
| 1122 3.2.2.8 | If Timestamp service is enabled, obey Timestamp reply duties | `IcmpAction` fixes this optional service off; the wire-side conditional duties are `FictionetSpec.Ip.TimestampReplyFor` |
| 1122 3.2.2.9 | Support configurable address-mask acquisition; only configured mask agents reply | `Config.mask4`, `IcmpAction` uses configured masks and sends no Address Mask Reply |
| 1122 3.3.1.1 | Use configured subnet masks and work with no gateway | `sameNet4`, `connected4`, `NextHop`, `Config.gateways4` |
| 1122 3.3.1.2, 3.3.1.3 | Cache destination next hops, support multiple defaults, choose a default for off-link destinations | `Route`, `Machine.route`, `NextHop`, `Config.Valid.gateways` |
| 1122 3.3.1.4 | Detect next-hop failure using delivery advice; do not continuously probe gateways or use unsolicited pings | `Transition.adviseNegative`, `Machine.markFailed`, `Transition.advisePositive` (no automatic probing) |
| 1122 3.3.1.5 | Select a different default after failure when one is usable | `Usable`, `Rerouted`, `NextHop` |
| 1122 3.3.1.6 | Configure masks and preferred default gateways, with manual configuration possible | `Config.mask4`, `Config.gateways4` (configuration supplied by the owner) |
| 1122 3.3.2 | Have a reassembly timeout, a fixed value between 60 and 120 seconds; discard partial data on expiry and send Time Exceeded if zero arrived and errors are permitted | `Config.Valid.timeout4`, `due`, `expiryReport`, `Machine.tick`, `IcmpDrain` |
| 1122 3.3.2, 3.3.3, 3.4 | Expose maximum receive/send sizes per source/destination/TOS; do not exceed send limit without fragmentation | `maxSizes`, `Transition.maxSizes`, `emtuS4`, `Sendable4`, `Transition.sendFragments4` |
| 1122 3.3.3 | Link MTU is configurable | `Config.mtu4`, `Config.Valid.mtu4` |
| 1122 3.3.4.2 | Application can name source; otherwise select a local source | `Send.source`, `SourceChoice`, `Transition.sourceFor` |
| 1122 3.3.6 | Accept legal broadcasts and send broadcast frames only for IP broadcast/multicast | `broadcastTo4`, `Addressed4`, `NextHop` (link addressing is the lower-layer contract) |
| 1122 3.4 | Expose all SEND/RECV parameters and ICMP transport notifications | `Send`, `Delivery`, `Control`, `TransportError`, `Message`, `Transition` |
| 6633 3, 8 | Never originate Source Quench; silently discard received Source Quench | `ValidIcmp`, `Dispatch4.icmpBad`, `errorMessage`, `ErrorAction` |
| 1191 3 | Lower PMTU on every Datagram Too Big that quotes an IPv4 header, in the sent history or not; support zero-MTU old routers; converge without ongoing oversize output | `receivedPmtu`, `legacyMtu`, `Config.Valid.oldMtu`, `emtuS4`, `Sendable4` |
| 1191 3 | PMTU never below 68 and never raised by a Too Big error | `PathMtuValid`, `receivedPmtu` |
| 1191 3 | Probe infrequently: at least five minutes after Too Big and one minute after an increase | `Config.Valid.probeInterval`, `ProbeAllowed`, `ProbeSucceeded` |
| 1191 3.1 | Do not exceed the receiver's reassembly capacity while discovering PMTU | `Send.receiverLimit`, `Sendable4`, `Transition.sendFragments4` |
| 1191 6.2 | Track paths by source/destination/TOS and notify every active packetization user when PMTU decreases | `PathMtu.on`, `receivedPmtu`, `Output.pathMtuChanged` |
| 1191 6.3 | Reconsider cached path properties after a route change | `pathsAfterRoutes`, `Machine.redirect`, `Output.routeChanged` |
| 1191 6.4 | Do not retransmit old datagrams merely because a Too Big arrived | `reportReceived`, `Output.pathMtuChanged` (size advice only) |
| 8200 3, 4 | Validate base lengths/version, process the header chain in order and keep local zero Hop Limit deliverable | `WellFormed6`, `walk`, `Receive6`, `Transition.malformed6` |
| 8200 4.1-4.4 | Hop-by-Hop is first; process options in order, recognize padding, follow unknown-option action bits; unknown routing types obey Segments Left | `walk`, `options`, `Receive6`, `problem6` |
| 8200 4.5 | Whole upper header is in fragment zero; fragments align and fit, matching identity and coverage govern reassembly | `firstHeaderEnd`, `headersIncluded`, `Aligned`, `Fits6`, `Key.v6`, `Finished`, `Receive6`, `Fragments6` |
| 8200 4.5 | Discard, and report at its Fragment Offset field, a fragment that would take the reassembled Payload Length past 65,535, counting the offset-zero fragment's Per-Fragment headers once it is held | `Queueable`, `Receive6.tooLong`, `Reassembly.TooLong`, `Receive6.tooLongHeld`, `Finished.payload_fits` |
| 8200 4, 4.2; 4443 3.4 | Discard a packet whose extension header or option runs past its end, and send Parameter Problem code 0 at the field that says so | `walk`, `options`, `Receive6.problem` |
| 8200 4.5 | Never create overlapping fragments; abandon a received overlap except optionally dropped exact duplicates | `Fragments6`, `Overlap`, `abandon`, `Receive6` |
| 8200 4.5 | A source repeats the Per-Fragment headers (through the last Routing header, else Hop-by-Hop) before the Fragment header, the last one's Next Header 44 | `perFragment6`, `split6`, `Fragments6`, `fragmentPlan6`, `Planned6`, `Fragmentable6` |
| 8200 4.5 | Abandon after sixty seconds from the first-arriving fragment; receipt of later fragments never restarts timer | `timeout`, `accumulate`, `due`, `Machine.tick` |
| 8200 4.5; 6946 3 | Process atomic fragments in isolation from other fragments | `Receive6` atomic branch, `walk` |
| 8200 4.7 | Stop at No Next Header and ignore trailing bytes | `walk`, `Receive6` |
| 8200 5 | Link MTU at least 1280; accept link-sized packets and reassemble at least 1500, with the fragment rows and state budget to hold them | `Config.Valid.mtu6`, `Config.Valid.emtu6`, `Fits6`, `Config.Valid.fragments`, `Config.Valid.budget`, `datagramBudget`, `deliver_1500_storage`, `slot_1500_storage`, `deliver_link_storage` |
| 8200 5; 8201 1 | Without discovery, keep every send at the minimum MTU, to on-link destinations too; only sources fragment and receiver limits still apply | `emtuS6`, `Sendable6`, `Transition.sendFragments6`, `Fragments6` |
| 8200 8.1; 4443 2.3 | Verify ICMPv6 checksum with the IPv6 pseudo-header | `Control.checksumBytes`, `ValidChecksum`, `ValidIcmp` |
| 8200 8.4 | Replies do not copy received IPv6 Routing headers automatically | `echoReply6`, `IcmpOutgoing.request`, `Emits6` |
| 4291 2.5.2, 2.5.3, 2.7 | Unspecified and loopback stay within their defined uses; no multicast source or scope-zero destination | `Config.Valid.own6`, `Addressed6`, `Assignable`, `Sendable6`, `scopeZero6` |
| 4291 2.7.1, 2.8 | Recognize local unicast/anycast, all-nodes and solicited-node groups | `Config.Valid.allNodes6`, `Config.Valid.solicitedNodes6`, `Addressed6` |
| 4443 2, 2.2 | Implement ICMPv6 and select an owned unicast reply source, preserving a unicast invoking destination | `Dispatch6`, `IcmpAction`, `EchoSource6`, `ErrorSource` |
| 4443 2.4(a), 2.4(b) | Deliver unknown ICMPv6 errors upward; discard unknown informational messages | `ValidIcmp`, `IcmpAction`, `quotedProtocol6`, `TransportError` |
| 4443 2.4(c), 2.4(d) | Quote as much as fits 1280 and deliver the whole quote unchanged, using only available upper-layer information | `ErrorAction`, `errorMessage`, `reportReceived`, `quotedUpper`, `TransportError` |
| 4443 2.4(e) | Never error about errors/Redirects or nonspecific sources; suppress group traffic except the specified option exception | `mayReport6`, `icmpErrorPacket`, `ErrorAction` |
| 4443 2.4(f) | Rate-limit errors, with configurable rate/burst and replenishment over time | `Config.errorRate`, `Config.errorBurst`, `Machine.tick`, `ErrorAction`, `Transition` encoder branches |
| 4443 3.1-3.4 | Notify upper layers of received errors; report absent ports and header problems with correct type/code/pointer; never generate congestion errors | `reportReceived`, `Transition.portUnreachable6`, `problem6`, `ErrorAction` (no congestion trigger) |
| 4443 4.1, 4.2 | Respond to unicast Echo, choose allowed source and preserve all data/ID/sequence; pass replies upward | `IcmpAction`, `echoReply6`, `EchoSource6`, `IcmpEncoded`, `Fragments6` |
| 8201 3, 4 | Discover even for apparent on-link neighbors; lower validated PMTU, discard sub-1280 reports, do not raise it on errors | `emtuS6`, `receivedPmtu`, `quoteMatches`, `PathMtuValid` |
| 8201 4 | Avoid ongoing oversize packets; upward probes are infrequent, with the five-minute/one-minute floors | `Sendable6`, `ProbeAllowed`, `ProbeSucceeded`, `pmtuAgeDue` |
| 8201 5.2 | Associate PMTU with paths and notify all their packetization users on decrease | `PathMtu.on`, `receivedPmtu`, `Output.pathMtuChanged` |
| 8201 5.4 | Probe packets are not fragmented to the current PMTU | `ProbeSendable`, `Transition` probe branches |
| 4861 4.6, 6.1, 7.1, 8.1 | Hand unfragmented ND to the link service that owns its receive checks | `Dispatch6.neighbor` |
| 4861 8.1 | Validate Redirect sender against current first hop; discard invalid Redirects | `RedirectValid`, `Transition.redirectBad` |
| 4861 8.3 | Hosts never originate Redirects | `ErrorAction`, `errorMessage` (no Redirect originator) |
| 6980 5 | Never fragment originated ND or Certification Path Solicitation, behind any extension headers; discard received ND carrying any Fragment header, including atomic | `neighborMessage6`, `Transition.sendFragments6`, `Dispatch6.neighborBad` |
| 4302 2.4; 4303 2.1 | Select an SA using SPI/protocol/destination, optionally source; discard missing SA | `IpsecSa.matches`, `IpsecSelect`, `IpsecReceive` |
| 4303 2.6 | Generate dummy packets with Next Header 59 and all mandatory ESP fields | `FictionetSpec.Ip.EspEncodes`, `FictionetSpec.Ip.EspPlaintextEncodes`, `IpsecServiceContract.sends_dummy`, `IpsecServiceContract.sends`, `IpsecSend` |
| 8200 4.2; 4302 3.3.3.1, 3.3.3.1.1.1, 3.3.3.1.1.2, 3.3.3.1.2.1, 3.3.3.1.2.2, A1 | AH verification treats every field that may change in transit as zero: the mutable IPv4 and IPv6 base fields, whole mutable IPv4 options and the data of IPv6 options that may change en route | `IpsecServiceContract.ah_zeroes_mutable`, `Delivery.ahZeroMutable`, `FictionetSpec.Ip.ahZeroMutable` |
| 4302 A2 | AH skips a Fragment header left in place by reassembly and takes its Next Header | `zero6of` (the header handed on stops before the Fragment header, with its Next Header field set to the Fragment header's), `Receive6.atomic`, `Dispatch6.ipsec` |
| 4302 3.3.3, 3.3.3.1, 3.3.3.1.1, 3.3.3.1.2 | The AH sender computes the ICV with every mutable IP header field zeroed and every mutable but predictable field set to its value at the receiver | `IpsecServiceContract.ah_seals_send_form` (sealing depends on the header only through `FictionetSpec.Ip.ahSendForm`), `IpsecTransforms.sealPacket` (takes the header), `IpsecSend`, `FictionetSpec.Ip.ahPredict4`, `FictionetSpec.Ip.ahPredict6`, `FictionetSpec.Ip.ahZeroMutable` |
| 4302 A2 (send side) | Before computing the ICV, AH removes (or skips over) an atomic Fragment header (offset 0, More Fragments 0) handed down by IP and takes its Next Header | `IpsecServiceContract.ah_seals_send_form`, `FictionetSpec.Ip.ahSendForm`, `FictionetSpec.Ip.skipAtomicFragment6` |
| 4303 2.6 | Discard received ESP dummy packets without indicating an error, including tunnel SAs | `IpsecOpenResult`, `IpsecReceive`, `IpsecCleartext.discard` |
| 4302 3.3.2; 4303 3.3.3 | Sequence starts at one; no wrap with replay enabled; replace SA before exhaustion; authenticate before fragmentation | `IpsecSa.Initial`, `IpsecSend`, `IpsecServiceContract` |
| 4302 3.4.1; 4303 3.4.1 | Reassemble before security; verify before releasing clear contents | `Dispatch4` (a reassembled datagram arrives with `reassembled4`, so AH sees its whole Total Length), `Dispatch6`, `IpsecReceive`, `IpsecCleartext` |
| 4302 3.4.3; 4303 3.4.3 | Replay window starts empty, supports at least 32 entries, defaults to 64; check sequence before acceptance and change window only on successful integrity | `IpsecSa.Valid`, `IpsecSa.Initial`, `IpsecSequenceFits`, `IpsecSa.record`, `IpsecReceive` |
| 4303 3.4.3 | Never enable ESP anti-replay unless integrity protection is enabled for the same SA | `IpsecSa.Valid` |
| 4302 3.4.4; 4303 3.4 | Reject failed authentication and resume ordinary IP/transport checks on accepted tunnel/transport contents | `IpsecReceive`, `IpsecOpenResult`, `IpsecServiceContract` |
| 6040 4.1 | A tunnel ingress leaves the inner ECN field as it is and copies it to the outer header (normal mode) | `IpsecSend`, `FictionetSpec.Ip.TunnelIngress` |
| 6040 4.2 | A tunnel egress sets the outgoing ECN field from the inner and outer fields; a mark never reaches a Not-ECT inner packet, and CE over Not-ECT is dropped | `IpsecOpenResult`, `IpsecReceive`, `FictionetSpec.Ip.tunnelEgress` |
| 4884 4.6, 5 | The engine appends no extension structure (a MAY), so its errors carry a zero length attribute; a received error reaches the transport whole, length attribute and extension structure included | `IcmpEncoded` (the unused octets, where the length attribute sits, are zero), `reportReceived`, `TransportError.control` (its `bytes` are the message `FictionetSpec.Ip.icmpMultipart` divides) |
| 8021 4 | Ignore a Packet Too Big reporting less than 1280 octets; generate no atomic fragments | `receivedPmtu`, `reportReceived`, `Transition.sendFragments6` (only a packet larger than EMTU_S is fragmented, and each fragment packet fits it, so none is the whole packet) |
| 8200 4.2 | Pad with PadN, not several Pad1 options: the one options header the engine writes itself, the Jumbo Payload Hop-by-Hop header, has no padding | `Emits6`; headers the layer above supplies are its own (`FictionetSpec.Ip.Ipv6PaddingPreferred`) |

This relation specifies an IPv4 and IPv6 endpoint: RFC 791 sections 3.1-3.2,
RFC 1122 sections 3.2.1-3.2.2, 3.3.1-3.3.4 and 3.4, RFC 815 reassembly,
RFC 6864 section 4 Identification, RFC 6633 Source Quench deprecation,
RFC 8200 sections 3-5 and 8.1, RFC 792, RFC 4443 sections 2-4, RFC 1191
and RFC 8201. Routing uses RFC 4861 section 5.2; Neighbor Discovery acceptance
also applies RFC 4861 and RFC 6980. Each legal execution starts in `Initial`,
which requires `Config.Valid`, and follows `Transition`.

## INTERFACE

Inputs are received IPv4/IPv6 packets and their link broadcast/multicast
metadata, an upper-layer send or Port Unreachable indication, milliseconds
advanced by `Message.tick`, transport delivery advice, source/size queries,
configuration operations and the codec driver operations described below.
For `packet6`, `linkMulticast` means the logical OR of link multicast and link
broadcast, since RFC 4443 section 2.4(e.4-e.5) treats both identically.

`Icmp4Message` and `Icmp6Message` are `FictionetSpec.Ip.Icmp4Message` and
`FictionetSpec.Ip.Icmp6Message` from
`protocols/ip/verification/spec/IpProtoSpec.lean`. `IcmpOutgoing` supplies these
messages and their IP metadata to those protocol encoders. `header4`,
`payload4`, `control4` and `delivery4` project the protocol's `Ipv4Header` and
`Ipv4Datagram`; `control6`, `delivery6` and the header-chain walk project its
`Ipv6Header` and `Ipv6Packet`. Original headers and error quotations remain
octets so every quoted octet can be delivered unchanged. The existing IP
acceptance projections remain local until the protocol-type import step;
ICMP generation uses semantic messages rather than another serializer.

Outputs are FIFO queues: `received` for datagrams, complete transport error
reports, diagnostic replies and protocol service messages; `icmpTransmitted`
for semantic ICMP messages awaiting the protocol encoder; and `transmitted`
for link frames with their chosen next hop. The codec driver must drain the
semantic queue with the constrained encoding operation, then the link drains
frames. The encoding operation preserves the semantic message and checksum,
uses the engine's route cache, and obeys the Identification and fragmentation
rules. No external ICMP layer decides whether to reply, suppress an error,
consume rate credit, notify a transport, or change PMTU: this relation does.

The interface configuration comes from address configuration, IGMP/MLD and
Neighbor Discovery: local addresses, known anycast addresses, joined groups,
IPv4 masks, link MTUs, on-link IPv6 prefixes and default routers. RFC 4861
neighbor resolution/unreachability and RFC 826 ARP operate below this engine;
their results arrive as delivery advice. RFC 6724 source address ranking and
RFC 4862 address lifetimes belong to address configuration, which supplies
usable addresses. Protocol handlers own the interpretation of options and
extension protocols they register. AH/ESP go only through `Output.ipsec` to the
security service specified by `IpsecServiceContract`, after reassembly. They
are never ordinary transport deliveries or Port Unreachable candidates. The
service verifies SA policy and integrity, maintains sequence/replay state, and
resumes IP processing of authenticated transport or tunnel contents.
ND/MLD receive their checked messages;
transport engines identify their own connection from `TransportError` and
report receiver-size assurance or successful PMTU probes when available.
Each upper-layer delivery also carries its invoking packet and fixed ICMP
suppression verdict. The transport completes that context with Port Unreachable
or `releaseDelivery`; the engine matches and consumes an outstanding delivery
instead of trusting caller-supplied replacement link metadata. Reassembly retains
the offset-zero fragment's link metadata for this purpose.

## Conventions and endpoint boundary

A MUST or MUST NOT is a premise or fixed result. SHOULD requirements are
required. MAY behavior and unspecified choices have permitted alternatives.
Time is milliseconds, moved only by tick. Packet admission consumes and drops
input when no ordinary result fits the storage budget. Upper requests can
return busy without consuming the request. A tick is never refused: when its
ordinary result does not fit, the clock moves and what is due is released
with no output (`Transition.tickFull`). An admitted ordinary input drains
all resulting internal ICMP work before it completes.
ICMPv6 error suppression and the configurable rate limit take precedence over
all requirements to originate errors (RFC 4443 section 2.4). IPv4 error
suppression has the same precedence (RFC 1122 section 3.2.2).

Forwarding, decrementing transit TTL/Hop Limit, acting as an intermediate
source-route hop, and originating Redirects are outside the endpoint role:
RFC 1122 section 3.1 selects non-gateway operation, section 3.3.5 distinguishes
forwarding source-route hosts, and RFC 4861 section 8.3 prohibits hosts from
sending IPv6 Redirects. A received packet with a low TTL/Hop Limit is still
locally delivered; it does not trigger a router's Time Exceeded response.
Router-only Packet Too Big generation (RFC 4443 section 3.2) is consequently
outside this role; receiving it and acting on it are included.
-/

namespace IpSpec

/-- How an IPv4 datagram's frame was addressed at the link layer: unicast,
multicast or broadcast (RFC 1812 3.2), from the shared boundary. -/
abbrev LinkCast := StackBoundary.LinkCast

/-! ## Octets, header fields and messages from the protocol spec

Octets, numbers, the Internet checksum, the IPv4 and IPv6 header fields and the
ICMP and ICMPv6 messages are the protocol spec's definitions. The protocol codec
owns checksum generation and encoding; an outgoing message below is a semantic
value, not another implementation of that codec. Received error quotations
remain octets because every quoted octet must reach the originating transport.
-/

open FictionetSpec.Ip (byteAt be16 be32 slice natBytes overwrite ChecksumVerifies
  toWire v4Ihl v4TotalLength v4Identification v4DF v4MF v4FragmentOffset v4Ttl
  v4Protocol v6PayloadLength Icmp4Message Icmp6Message)

/-- The semantic result of the protocol decoder at the existing octet receive
boundary. Validation remains `ValidIcmp`; this total interpretation cannot be
configured to refuse all messages. Code and unused fields are carried or ignored
as the protocol message types specify. -/
def icmp4Message (b : List UInt8) : Icmp4Message :=
  let c := BitVec.ofNat 8 (byteAt b 1)
  let id := BitVec.ofNat 16 (be16 b 4)
  let sq := BitVec.ofNat 16 (be16 b 6)
  match byteAt b 0 with
  | 0 => .echoReply c id sq (b.drop 8)
  | 3 => .destinationUnreachable c
      (if byteAt b 1 = 4 then some (BitVec.ofNat 16 (be16 b 6)) else none) (b.drop 8)
  | 4 => .sourceQuench c (b.drop 8)
  | 5 => .redirect c (BitVec.ofNat 32 (be32 b 4)) (b.drop 8)
  | 8 => .echo c id sq (b.drop 8)
  | 11 => .timeExceeded c (b.drop 8)
  | 12 => .parameterProblem c (BitVec.ofNat 8 (byteAt b 4)) (b.drop 8)
  | 13 => .timestamp c id sq (BitVec.ofNat 32 (be32 b 8))
      (BitVec.ofNat 32 (be32 b 12)) (BitVec.ofNat 32 (be32 b 16))
  | 14 => .timestampReply c id sq (BitVec.ofNat 32 (be32 b 8))
      (BitVec.ofNat 32 (be32 b 12)) (BitVec.ofNat 32 (be32 b 16))
  | 15 => .informationRequest c id sq
  | 16 => .informationReply c id sq
  | k => .unknown (BitVec.ofNat 8 k) c (b.drop 4)

def icmp6Message (b : List UInt8) : Icmp6Message :=
  let c := BitVec.ofNat 8 (byteAt b 1)
  let id := BitVec.ofNat 16 (be16 b 4)
  let sq := BitVec.ofNat 16 (be16 b 6)
  match byteAt b 0 with
  | 1 => .destinationUnreachable c (b.drop 8)
  | 2 => .packetTooBig (BitVec.ofNat 32 (be32 b 4)) (b.drop 8)
  | 3 => .timeExceeded c (b.drop 8)
  | 4 => .parameterProblem c (BitVec.ofNat 32 (be32 b 4)) (b.drop 8)
  | 128 => .echoRequest c id sq (b.drop 8)
  | 129 => .echoReply c id sq (b.drop 8)
  | k => if k < 128 then .otherError (BitVec.ofNat 8 k) c (b.drop 4)
      else .otherInformational (BitVec.ofNat 8 k) c (b.drop 4)

/-! ## Host configuration -/

/-- RFC 1191 5 and Table 7-1: the recommended old-router search. The BSD
correction subtracts the returned header length when Total Length is not below
the current estimate; the next estimate is the greatest smaller plateau.
These are protocol constants, not a list of permitted network interfaces. -/
def legacyMtu (current total headerOctets : Nat) : Nat :=
  let corrected := if current ≤ total then total - headerOctets else total
  ([65535, 32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296, 68].find?
    (fun n => n < min current corrected)).getD 68

/-- The host's addresses, protocols and limits. Address sets are `Bool`
functions so that transitions can branch on them. -/
structure Config where
  /-- RFC 1122 3.2.1.3: the host's own IPv4 addresses. The engine runs one
  interface (one `mtu4`, one `mtu6`), so each of them is "an IP address
  assigned to the physical interface on which the datagram arrived". -/
  local4 : List UInt8 → Bool
  /-- RFC 1122 3.2.1.3: the broadcast addresses valid for the connected
  networks (directed and subnet broadcasts), including the forms with 0 in
  place of -1 that RFC 1122 3.3.6 says a host SHOULD accept. -/
  broadcast4 : List UInt8 → Bool
  /-- RFC 1122 3.2.1.3 (3): IPv4 multicast groups joined on the interface. -/
  groups4 : List UInt8 → Bool
  /-- The host's own IPv6 unicast addresses. -/
  own6 : List UInt8 → Bool
  /-- Addresses known to be anycast, including this node's own anycast
  addresses (RFC 4443 2.2, 2.4(e.6), 4.2). -/
  anycast6 : List UInt8 → Bool
  /-- IPv6 multicast groups joined. -/
  groups6 : List UInt8 → Bool
  /-- Transport protocols present above IPv4, besides ICMP (1). -/
  upper4 : Nat → Bool
  /-- Upper-layer protocols present above IPv6, besides ICMPv6 (58). -/
  upper6 : Nat → Bool
  /-- Octets of an upper-layer header that a first fragment must hold
  (RFC 8200 4.5, "all headers through an Upper-Layer header"). -/
  upperHeader : Nat → Nat
  /-- IPv6 option types recognised besides Pad1 and PadN (RFC 8200 4.2). -/
  knownOption6 : Nat → Bool
  /-- RFC 1122 3.2.1.3 and 3.3.1.1: the configured address mask of each local
  IPv4 address. Masks need not have contiguous one bits. -/
  mask4 : List UInt8 → BitVec 32
  /-- IPv6 destinations Neighbor Discovery has found on-link (RFC 4861 5.2,
  6.3.4). Link-local destinations are on-link without it (`onLinkTo6`). -/
  onLink6 : List UInt8 → Bool
  /-- RFC 1122 3.3.1.2: "The IP layer MUST support multiple default
  gateways", and 3.3.1.6: "A list of default gateways, with a preference
  level" MUST be configurable. The list is in preference order. RFC 1122
  3.3.1.5 IMPLEMENTATION allows round-robin among them, so the order does not
  bind which usable gateway a new route takes. The list may be empty: the IP
  layer "MUST operate correctly ... when there are no gateways" (3.3.1.1). -/
  gateways4 : List (List UInt8)
  /-- The IPv6 Default Router List (RFC 4861 5.1, 6.3.6), kept by Neighbor
  Discovery. -/
  gateways6 : List (List UInt8)
  /-- Link MTUs. -/
  mtu4 : Nat
  mtu6 : Nat
  /-- EMTU_R for each family (RFC 1122 3.3.2; RFC 8200 5). -/
  emtu4 : Nat
  emtu6 : Nat
  /-- The IPv4 reassembly timeout in milliseconds (RFC 1122 3.3.2). -/
  timeout4 : Nat
  /-- How many datagrams may be in reassembly at once. -/
  slots : Nat
  /-- The maximum datagram lifetime (MDL) in milliseconds (RFC 6864 1, 4.3). -/
  mdl : Nat
  /-- TTL and Hop Limit used when a send names none (RFC 1122 3.2.1.7). -/
  defaultTtl : Nat
  defaultHopLimit : Nat
  /-- RFC 4443 2.4(f): configurable token bucket, in errors per second and
  whole error messages. Credits below are thousandths of a token. -/
  errorRate : Nat
  errorBurst : Nat
  /-- Successful upper-layer delivery is required before an upward probe is
  accepted. This is an advisory input from the originating transport. -/
  probeInterval : Nat
  /-- RFC 4443 3.1: sending Destination Unreachable can be disabled. -/
  unreachable6 : Bool
  /-- RFC 1191 and RFC 8201 discovery can be disabled independently; the
  conservative RFC 1122 and RFC 8200 limits then apply. -/
  discover4 : Bool
  discover6 : Bool
  /-- RFC 1191 3 requires support for routers reporting zero MTU. Section 5
  leaves the convergent search strategy open; its recommended plateau search
  is the default. Validity requires every alternative to converge at 68. -/
  oldMtu : Nat → Nat → Nat → Nat := legacyMtu
  /-- RFC 1191 sections 6.3/7.1 and RFC 8201 section 5.3 recommend aging stale
  estimates on the order of ten minutes. `none` configures infinity. Aging
  prompts an upward probe; it never raises the estimate without confirmation. -/
  pmtuAge : Option Nat := some 600000
  /-- Engine storage budget, counting retained records and octets. Packet
  admission may drop on exhaustion; upper requests return busy. Trusted
  configuration is stored separately and is not charged to this budget. -/
  stateBudget : Nat := 1048576
  /-- Row capacities of the engine's tables, checked with the budget when a
  step is admitted (`Machine.Fits`). An implementation keeps each list in a
  table of fixed size; a full table is a shortage of resources like a spent
  budget (RFC 1122 3.2.2.3, "a shortage of reassembly buffers or other
  resources"), and a packet dropped for it gets no ICMP error (RFC 4443 3.1).
  Reassembly slots are `slots`; `fragmentRows` counts the fragments of every
  reassembly together. -/
  receivedRows : Nat := 1024
  transmittedRows : Nat := 1024
  outgoingRows : Nat := 1024
  deliveredRows : Nat := 1024
  fragmentRows : Nat := 1024
  recentRows : Nat := 1024
  pathRows : Nat := 1024
  routeRows : Nat := 1024
  failedRows : Nat := 1024
  /-- How many sent packets are remembered for Path MTU reports. When the
  history is full the oldest is forgotten (`Machine.record`). An ICMPv6 Packet
  Too Big about a forgotten packet is not validated and is ignored, as RFC
  8201 4 allows for a report the node cannot check. An IPv4 Datagram Too Big
  about one still lowers the estimate (RFC 1191 3 has no such exception), for
  the path its quoted header names (`receivedPmtu`). -/
  historyRows : Nat := 1024

/-- The state a delivery takes: it is kept twice (`Machine.deliver`: the upper
queue and the outstanding deliveries), each a row plus the two addresses and
the specific destination (`address` octets each), header and payload (`size`
together) and the invoking datagram (`invoking`). -/
def deliveryBudget (address size invoking : Nat) : Nat :=
  2 * (1 + address + address + address + size + invoking)

/-- The state budget that holds one 576-octet IPv4 datagram (RFC 791 3.2,
RFC 1122 3.3.2), whole or in fragments, from an empty engine: its delivery,
with header and payload 576 together and an invoking datagram of at most 576,
2 * (1 + 4 + 4 + 4 + 576 + 576). Its reassembly before completion leaves less
(`slot_576_storage`). -/
def datagramBudget576 : Nat := deliveryBudget 4 576 576

/-- The state budget that holds one datagram of every size the RFCs require
this host to accept, from an empty engine.
* IPv4, RFC 791 3.2 and RFC 1122 3.3.2: a 576-octet datagram, whole or in
  fragments (`datagramBudget576`), and "EMTU_R ... SHOULD be greater than or
  equal to the MTU of the connected network(s)": a whole datagram of the
  link MTU.
* IPv6, RFC 8200 5: "A node must be able to accept a fragmented packet that,
  after reassembly, is as large as 1500 octets", whose invoking packet is its
  first fragment packet, at most 8 octets (the Fragment header) longer; and
  "From each link to which a node is directly attached, the node must be able
  to accept packets as large as that link's MTU".
The reassembly of the 1500-octet packet before completion leaves less
(`slot_1500_storage`). -/
def datagramBudget (cfg : Config) : Nat :=
  max (max datagramBudget576 (deliveryBudget 4 cfg.mtu4 cfg.mtu4))
    (max (deliveryBudget 16 1500 1508) (deliveryBudget 16 cfg.mtu6 cfg.mtu6))

/-- The limits the RFCs place on the configuration. -/
structure Config.Valid (cfg : Config) : Prop where
  /-- RFC 791 3.2: every internet module must forward 68 octets unfragmented. -/
  mtu4 : 68 ≤ cfg.mtu4
  /-- RFC 8200 5: every link has an MTU of at least 1280. -/
  mtu6 : 1280 ≤ cfg.mtu6
  /-- RFC 1122 3.3.2: "EMTU_R MUST be greater than or equal to 576" and
  "SHOULD be greater than or equal to the MTU of the connected network". -/
  emtu4 : 576 ≤ cfg.emtu4 ∧ cfg.mtu4 ≤ cfg.emtu4
  /-- RFC 8200 5: reassemble at least 1500 octets, and accept packets as large
  as the link MTU. -/
  emtu6 : 1500 ≤ cfg.emtu6 ∧ cfg.mtu6 ≤ cfg.emtu6
  /-- RFC 1122 3.3.2: "There MUST be a reassembly timeout. The reassembly
  timeout value SHOULD be a fixed value, not set from the remaining TTL. It is
  recommended that the value lie between 60 seconds and 120 seconds." A
  configured constant is fixed, and it lies in the recommended range
  (`FictionetSpec.Ip.Ipv4ReassemblyTimeoutRecommended`, in milliseconds
  here): a recommendation binds this engine as a SHOULD does. -/
  timeout4 : 60000 ≤ cfg.timeout4 ∧ cfg.timeout4 ≤ 120000
  /-- RFC 1122 3.2.1.4: every host supports reassembly. -/
  slots : 0 < cfg.slots
  /-- RFC 1122 3.2.1 and 3.2.2: the IP layer passes datagrams up to the
  transport, takes the transport's datagrams down and sends ICMP messages.
  A table with no row would refuse every one of them as a shortage of
  resources (3.2.2.3), so each of the four queues has a row. -/
  rows : 0 < cfg.receivedRows ∧ 0 < cfg.transmittedRows ∧ 0 < cfg.outgoingRows ∧
    0 < cfg.deliveredRows
  /-- RFC 8201 4: with discovery on, a node lowers its estimate on a Packet
  Too Big it can match to a packet it sent, and RFC 1191 3: an IPv4 report
  about a source-routed datagram names its path through the datagram as sent
  (`receivedPmtu`). A history of no rows matches nothing, so discovery keeps
  at least one row. -/
  history : (cfg.discover4 = true ∨ cfg.discover6 = true) → 0 < cfg.historyRows
  /-- RFC 1191 3 and RFC 8201 4: with discovery on, the lowered estimate is
  kept for the path. A path table of no rows keeps none, and every validated
  Packet Too Big would be a congested drop. -/
  paths : (cfg.discover4 = true ∨ cfg.discover6 = true) → 0 < cfg.pathRows
  /-- RFC 1122 3.2.1.4 and RFC 8200 4.5: every host reassembles. RFC 791
  3.2: "Every internet destination must be able to receive a datagram of 576
  octets either in one piece or in fragments to be reassembled", and RFC 1122
  3.3.2 repeats it for EMTU_R. Its 556 octets after a 20-octet header can
  arrive in 8-octet fragments, ceil(556 / 8) = 70 of them. RFC 8200 5: "A node
  must be able to accept a fragmented packet that, after reassembly, is as
  large as 1500 octets". Its 1460 octets after the IPv6 header can arrive in
  8-octet fragments, ceil(1460 / 8) = 183 of them, so the host keeps at least
  183 fragment rows. -/
  fragments : 183 ≤ cfg.fragmentRows
  /-- RFC 791 3.2, RFC 1122 3.3.2 and RFC 8200 5, as for `fragments`: the
  retained state holds each datagram the host must accept, from its first
  fragment to its delivery (`datagramBudget`; `deliver_576_storage`,
  `slot_576_storage`, `deliver_1500_storage`, `slot_1500_storage`,
  `deliver_link_storage`). -/
  budget : datagramBudget cfg ≤ cfg.stateBudget
  /-- RFC 791 3.2 and RFC 6864 4.3: a datagram sent with DF clear takes an
  Identification that is not reused for its tuple within one MDL
  (`remember`). With no row for it, every such send is refused. -/
  recent : 0 < cfg.recentRows
  /-- RFC 1122 3.3.1.2: the host "MUST keep a 'route cache'" and builds an
  entry when it picks a default gateway, so a table of no rows refuses every
  send through a gateway. RFC 1122 3.3.1.4: it "MUST be able to detect the
  failure of a 'next-hop' gateway ... and to choose an alternate gateway",
  which needs a row to mark the failed one. -/
  routes : 0 < cfg.routeRows ∧ 0 < cfg.failedRows
  /-- A default gateway is used as the next hop's IP address (RFC 1122
  3.3.1.2; RFC 4861 5.2: "determine the IP address of the appropriate next
  hop"), and an address has the length of its family: 32 bits for IPv4
  (RFC 791 3.1), 128 bits for IPv6 (RFC 4291 2, RFC 8200 3). -/
  gateways : (∀ g ∈ cfg.gateways4, g.length = 4) ∧ ∀ g ∈ cfg.gateways6, g.length = 16
  /-- RFC 6864 1: the MDL "is typically interpreted as two minutes", and RFC
  6864 3.2: "120 seconds is only an estimate on the MDL. It is related to the
  reassembly timeout as a lower bound". The configured positive MDL is at
  least this host's reassembly timeout, without fixing a two-minute minimum. -/
  mdl : 0 < cfg.mdl ∧ cfg.timeout4 ≤ cfg.mdl
  /-- RFC 1122 3.2.1.7: "A host MUST NOT send a datagram with a Time-to-Live
  (TTL) value of zero." TTL and Hop Limit are 8-bit fields. -/
  ttl : 0 < cfg.defaultTtl ∧ cfg.defaultTtl ≤ 255
  hopLimit : cfg.defaultHopLimit ≤ 255
  errorRate : 0 < cfg.errorRate
  errorBurst : 0 < cfg.errorBurst
  probeInterval : 60000 ≤ cfg.probeInterval
  pmtuAge : ∀ interval, cfg.pmtuAge = some interval → 300000 ≤ interval
  icmpHeader : cfg.upperHeader 58 = 8
  /-- RFC 8200 4.5, RFC 768 and RFC 9293 3.1: first fragments carry the
  complete upper-layer header; TCP's actual Data Offset is checked below. -/
  udpHeader : cfg.upperHeader 17 = 8
  tcpHeader : cfg.upperHeader 6 = 20
  /-- Configured addresses name real interface addresses. IPv6 requires a
  usable unicast source whenever the interface can receive IPv6 (RFC 4291
  2.8; RFC 4443 2.2 and 4.2). Anycast cannot satisfy that source obligation. -/
  local4 : ∀ a, cfg.local4 a = true → a.length = 4 ∧
    byteAt a 0 ≠ 0 ∧ byteAt a 0 ≠ 127 ∧ byteAt a 0 < 224 ∧ cfg.broadcast4 a = false
  own6 : ∀ a, cfg.own6 a = true → a.length = 16 ∧ byteAt a 0 ≠ 255 ∧
    a.all (· == 0) = false
  source6 : ∃ a, a.length = 16 ∧ cfg.own6 a = true ∧ byteAt a 0 ≠ 255 ∧
      cfg.anycast6 a = false ∧ a.all (· == 0) = false ∧ a ≠ List.replicate 15 0 ++ [1]
  oldMtu : ∀ current total headerOctets, 68 ≤ current →
    68 ≤ cfg.oldMtu current total headerOctets ∧
    cfg.oldMtu current total headerOctets ≤ current ∧
    (68 < current → cfg.oldMtu current total headerOctets < current)
  /-- RFC 4291 2.8: every host recognizes all-nodes multicast and the
  solicited-node group for each of its unicast or anycast addresses. -/
  allNodes6 : cfg.groups6 ([255, 1] ++ List.replicate 13 0 ++ [1]) = true ∧
    cfg.groups6 ([255, 2] ++ List.replicate 13 0 ++ [1]) = true
  solicitedNodes6 : ∀ a, cfg.own6 a = true → a.length = 16 →
    cfg.groups6 ([255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] ++ a.drop 13) = true

namespace Interface

/-- An IPv4 address as the protocol spec reads it. -/
def addr4 (a : List UInt8) : BitVec 32 := BitVec.ofNat 32 (FictionetSpec.Ip.beNat a 0 4)

/-- The protocol's IPv6 recognition profile is the engine's configured
option and upper-layer services, including their first-header sizes. -/
def protocolConfig6 (cfg : Config) : FictionetSpec.Ip.Ipv6Config :=
  { recognizesOption := cfg.knownOption6
    recognizesUpper := cfg.upper6
    upperHeaderLen := cfg.upperHeader }

end Interface

open Interface (addr4)

/-! ## IPv4 addresses (RFC 1122 3.2.1.3) -/

def multicast4 (a : List UInt8) : Bool := byteAt a 0 / 16 == 14
def classE4 (a : List UInt8) : Bool := byteAt a 0 / 16 == 15
def loopback4 (a : List UInt8) : Bool := byteAt a 0 == 127
def limited4 (a : List UInt8) : Bool := a == [255, 255, 255, 255]
def zero4 (a : List UInt8) : Bool := a == [0, 0, 0, 0]

/-- An IP broadcast destination. RFC 1122 3.2.1.3: the limited broadcast
{-1, -1} and the broadcasts of the connected networks (`broadcast4`). RFC 1122
3.3.6: "All hosts SHOULD recognize and accept any of these non-standard
broadcast addresses as the destination address of an incoming datagram", the
forms "substituting 0 for -1": {0, 0} here, and the network forms in
`broadcast4`. -/
def broadcastTo4 (cfg : Config) (a : List UInt8) : Bool :=
  limited4 a || zero4 a || cfg.broadcast4 a

/-- RFC 1122 3.2.1.3: a datagram is destined for the host if its destination
is one of the host's addresses, a broadcast address valid for the connected
network, or a multicast group the host has joined. A loopback destination
never arrives from a link: {127, any} "MUST NOT appear outside a host". -/
def destined4 (cfg : Config) (a : List UInt8) : Bool :=
  !loopback4 a &&
    (cfg.local4 a || broadcastTo4 cfg a || (multicast4 a && cfg.groups4 a))

/-- RFC 1122 3.2.1.3: broadcast addresses "MUST NOT be used as a source
address", loopback addresses "MUST NOT appear outside a host", and a source
is never multicast. `{0, 0}` stays valid: it is the source used while a host
learns its address. -/
def validSource4 (cfg : Config) (a : List UInt8) : Bool :=
  !limited4 a && !cfg.broadcast4 a && !multicast4 a && !loopback4 a && !classE4 a

/-- RFC 1122 3.2.2: a source that defines a single host (not zero, loopback,
broadcast, multicast or Class E). -/
def singleHost4 (cfg : Config) (a : List UInt8) : Bool :=
  byteAt a 0 != 0 && !loopback4 a && !limited4 a && !cfg.broadcast4 a &&
    !multicast4 a && !classE4 a

/-! ## IPv4 header (RFC 791 3.1) -/

def source4 (p : List UInt8) : List UInt8 := slice p 12 4
def destination4 (p : List UInt8) : List UInt8 := slice p 16 4
/-- The header with its options: IHL 32-bit words. -/
def header4 (p : List UInt8) : List UInt8 := p.take (v4Ihl p * 4)
/-- The data: from the end of the header up to Total Length. Octets past Total
Length are link padding and are not part of the datagram. -/
def payload4 (p : List UInt8) : List UInt8 :=
  slice p (v4Ihl p * 4) (v4TotalLength p - v4Ihl p * 4)
/-- The datagram as received, without link padding. -/
def datagram4 (p : List UInt8) : List UInt8 := p.take (v4TotalLength p)

/-- The receive checks whose failure means "silently discard".
* RFC 1122 3.2.1.1: "A datagram whose version number is not 4 MUST be silently
  discarded."
* RFC 791 3.1: "the minimum value for a correct header is 5" words; Total
  Length counts header and data.
* RFC 1122 3.2.1.2: "A host MUST verify the IP header checksum on every received
  datagram and silently discard every datagram that has a bad checksum."
Nothing here looks at the TTL: "A host MUST NOT discard a datagram just because
it was received with TTL less than 2" (RFC 1122 3.2.1.7). Nothing looks at the
reserved flag ("must be zero" binds the sender, RFC 791 3.1) or at Don't
Fragment, which only forbids fragmenting. -/
def WellFormed4 (p : List UInt8) : Prop :=
  20 ≤ p.length ∧ byteAt p 0 / 16 = 4 ∧ 5 ≤ v4Ihl p ∧ v4Ihl p * 4 ≤ v4TotalLength p ∧
  v4TotalLength p ≤ p.length ∧ ChecksumVerifies (header4 p)

/-- RFC 1122 3.2.1.3: "A host MUST silently discard an incoming datagram that
is not destined for the host" and one "containing an IP source address that is
invalid by the rules of this section." RFC 1122 3.3.6: "A host SHOULD
silently discard a datagram that is received via a link-layer broadcast (see
Section 2.4) but does not specify an IP multicast or broadcast destination
address." `link` says how the datagram arrived; only a link-layer broadcast
matters here, not a link-layer multicast. -/
def Addressed4 (cfg : Config) (p : List UInt8) (link : LinkCast) : Prop :=
  destined4 cfg (destination4 p) = true ∧ validSource4 cfg (source4 p) = true ∧
  (link = .broadcast →
    (broadcastTo4 cfg (destination4 p) || multicast4 (destination4 p)) = true)

/- RFC 791 3.1 (Options): an option is a single octet (End of Option List 0,
No Operation 1) or a type, a length counting type and length octets, and data.
End of Option List ends the list. The options with a pointer have a smallest
legal pointer: Loose and Strict Source Route (131, 137) and Record Route (7)
"the smallest legal value for the pointer is 4"; Timestamp (68) "The smallest
legal value is 5". The result is the offset of the first option that does not
fit or has an illegal pointer, if any. Timestamp areas with insufficient room
for a complete entry, or a full area whose overflow count would overflow,
are errors under RFC 791 section 3.1, Timestamp; the pointer identifies the
pointer field or overflow field respectively. -/
/-- RFC 791 section 3.1: framing and interpretation use the protocol's
validator, including incomplete route entries and misaligned pointers.
The fuel argument is retained for callers of the earlier interface. -/
def optionFault (_fuel : Nat) (area : List UInt8) (position : Nat) : Option Nat :=
  let framed := FictionetSpec.Ip.frameIpv4Options position area
  let error := match framed.error with
    | some e => some e
    | none => match FictionetSpec.Ip.interpretAll framed.items with
      | .error e => some e
      | .ok _ => none
  error.map fun e => match e.report with
    | .parameterProblem _ pointer => pointer
    | _ => position

def optionsFault4 (p : List UInt8) : Option Nat :=
  optionFault (v4Ihl p * 4) ((header4 p).drop 20) 20

/-- Passing the engine check is exactly successful shared framing and
interpretation; the engine has no second route-entry or pointer policy. -/
theorem optionFault_none_iff (fuel position : Nat) (area : List UInt8) :
    optionFault fuel area position = none ↔
      (FictionetSpec.Ip.frameIpv4Options position area).error = none ∧
      ∃ opts, FictionetSpec.Ip.interpretAll
        (FictionetSpec.Ip.frameIpv4Options position area).items = .ok opts := by
  unfold optionFault
  cases hf : (FictionetSpec.Ip.frameIpv4Options position area).error with
  | some e => simp [hf]
  | none =>
    cases hi : FictionetSpec.Ip.interpretAll
        (FictionetSpec.Ip.frameIpv4Options position area).items <;> simp [hf, hi]

example : optionFault 40 [7, 4, 4, 0] 20 = some 21 ∧
    optionFault 40 [7, 7, 5, 0, 0, 0, 0] 20 = some 22 ∧
    optionFault 40 [7, 7, 4, 0, 0, 0, 0] 20 = none := by decide +kernel

/-- The options of a list whose structure is sound, each as its octets (type,
length, data). No Operation and End of Option List carry nothing. -/
def optionList : Nat → List UInt8 → List (List UInt8)
  | _, [] => []
  | 0, _ :: _ => []
  | fuel + 1, kind :: rest =>
      if kind.toNat = 0 then []
      else if kind.toNat = 1 then optionList fuel rest
      else match rest with
        | [] => []
        | length :: data =>
            (kind :: length :: data.take (length.toNat - 2)) ::
              optionList fuel (data.drop (length.toNat - 2))

def options4 (p : List UInt8) : List (List UInt8) :=
  optionList (v4Ihl p * 4) ((header4 p).drop 20)

/-- RFC 791 3.1: Loose Source and Record Route (131) and Strict Source and
Record Route (137). -/
def sourceRoute (o : List UInt8) : Bool := byteAt o 0 == 131 || byteAt o 0 == 137

/-- The datagram carries a source route that is not complete. RFC 791 3.1:
"If the pointer is greater than the length, the source route is empty (and the
recorded route full)". RFC 1122 3.2.1.8(c): only a "completed source route
(i.e., the pointer points beyond the last field)" has reached its final
destination. The test is the protocol spec's
(`FictionetSpec.Ip.Ipv4Option.incompleteRoute`) on the options as the
protocol spec interprets them, so the two cannot differ. -/
def routeOpen4 (p : List UInt8) : Bool :=
  match FictionetSpec.Ip.interpretAll
      (FictionetSpec.Ip.frameIpv4Options 20 ((header4 p).drop 20)).items with
  | .ok opts => opts.any (fun o => o.2.incompleteRoute)
  | .error _ => false

/-- The options of a received datagram leave nothing for the IP layer to
report: their structure is sound (RFC 1122 3.2.2.5) and no source route is
incomplete (RFC 1122 3.3.5). -/
def Clean4 (p : List UInt8) : Prop := optionsFault4 p = none ∧ routeOpen4 p = false

/-! ## IPv6 header and addresses (RFC 8200 3) -/

/-- The protocol's bounded Jumbo Payload lookup (RFC 2675 sections 2-3).
The normal option walk still decides errors in their original order. -/
def jumboFieldFrom (p : List UInt8) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, position, finish =>
    if finish ≤ position then none
    else if byteAt p position = 0 then jumboFieldFrom p fuel (position + 1) finish
    else if position + 2 + byteAt p (position + 1) > finish then none
    else if byteAt p position = 194 then some (be32 p (position + 2))
    else jumboFieldFrom p fuel (position + 2 + byteAt p (position + 1)) finish

def jumboField6 (p : List UInt8) : Option Nat :=
  (FictionetSpec.Ip.v6JumboField p).map Prod.snd

/-- The Jumbo Payload length when it is valid, above 65,535 (RFC 2675 3). -/
def validJumbo6 (p : List UInt8) : Option Nat :=
  (FictionetSpec.Ip.v6ValidJumboField p).map Prod.snd

def payloadLength6 (p : List UInt8) : Nat :=
  FictionetSpec.Ip.v6PacketPayloadLength p
def source6 (p : List UInt8) : List UInt8 := slice p 8 16
def destination6 (p : List UInt8) : List UInt8 := slice p 24 16
def multicast6 (a : List UInt8) : Bool := byteAt a 0 == 255
def unspecified6 (a : List UInt8) : Bool := a.all (· == 0)

/-- RFC 8200 3: Version 6, and the Payload Length ("the rest of the packet
following this IPv6 header") fits in what arrived. Octets after it are not part
of the packet. The Hop Limit is not checked: "A node that is the destination of
a packet should not discard a packet with Hop Limit equal to zero". -/
def WellFormed6 (p : List UInt8) : Prop :=
  40 ≤ p.length ∧ byteAt p 0 / 16 = 6 ∧ 40 + payloadLength6 p ≤ p.length

/-- RFC 4291 2.5.3: the loopback address ::1. -/
def loopback6 (a : List UInt8) : Bool := a == List.replicate 15 0 ++ [1]

/-- RFC 4291 2.7: a multicast address whose 4-bit scop field (the low half of
its second octet) holds the reserved value 0. -/
def scopeZero6 (a : List UInt8) : Bool := multicast6 a && byteAt a 1 % 16 == 0

/-- The packet is for this node (RFC 8200 3, Destination Address), and its
source is not multicast (RFC 4291 2.7: "Multicast addresses must not be used as
source addresses in IPv6 packets"). RFC 4291 2.5.3 forbids a loopback source
outside the node and requires dropping loopback destinations arriving from
the network. RFC 4291 2.7: "Nodes must not originate a packet to a multicast
address whose scop field contains the reserved value 0; if such a packet is
received, it must be silently dropped", whatever groups are configured.
Mandatory multicast groups are enforced by `Config.Valid`. -/
def Addressed6 (cfg : Config) (p : List UInt8) : Prop :=
  loopback6 (destination6 p) = false ∧
  (cfg.own6 (destination6 p) || (multicast6 (destination6 p) && cfg.groups6 (destination6 p))) = true ∧
  multicast6 (source6 p) = false ∧ loopback6 (source6 p) = false ∧
  scopeZero6 (destination6 p) = false

/-! ## IPv6 extension headers (RFC 8200 4, 4.2-4.5, 4.7) -/

/-- What option processing decided (RFC 8200 4.2). -/
inductive OptionWalk where
  | ok
  | discard
  /-- Discard and send Parameter Problem code 2 pointing at `pointer`.
  `exempt` is set for action 10, sent even to a multicast destination. -/
  | problem (pointer : Nat) (exempt : Bool)
  | malformed (pointer : Nat)
  deriving DecidableEq

/-- RFC 8200 4.2: options are processed in order. Pad1 is one octet, PadN and
every other option is type, length, data. An unrecognised type acts on its two
high-order bits:
00 skip; 01 discard; 10 discard and send Parameter Problem code 2 "regardless of
whether or not the packet's Destination Address was a multicast address";
11 the same "only if the packet's Destination Address was not a multicast
address". An option running past its header cannot be processed: RFC 4443 3.4,
the node "MUST discard the packet and SHOULD originate an ICMPv6 Parameter
Problem message", Code 0, here pointing at the Opt Data Len, or at the Option
Type when the header ends before the length octet
(`FictionetSpec.Ip.Ipv6Error.optionOverrun`). -/
def options (cfg : Config) (p : List UInt8) (multicastDestination hopByHop : Bool) :
    Nat → Nat → Nat → OptionWalk
  | 0, position, finish => if finish ≤ position then .ok else .discard
  | fuel + 1, position, finish =>
      if finish ≤ position then .ok
      else if byteAt p position = 0 then options cfg p multicastDestination hopByHop fuel (position + 1) finish
      else if finish < position + 2 + byteAt p (position + 1) then
        .malformed (if finish < position + 2 then position else position + 1)
      else
        let kind := byteAt p position
        let next := position + 2 + byteAt p (position + 1)
        if kind = 5 ∧ hopByHop then
          if byteAt p (position + 1) ≠ 2 then .malformed (position + 1)
          else options cfg p multicastDestination hopByHop fuel next finish
        else if kind = 194 then
          if ¬ hopByHop then
            if multicastDestination then .discard else .problem position false
          else if byteAt p (position + 1) ≠ 4 then .malformed (position + 1)
          else if v6PayloadLength p ≠ 0 then .malformed position
          else if be32 p (position + 2) ≤ 65535 then .malformed (position + 2)
          else options cfg p multicastDestination hopByHop fuel next finish
        else if kind = 1 ∨ cfg.knownOption6 kind = true then
          options cfg p multicastDestination hopByHop fuel next finish
        else if kind / 64 = 0 then options cfg p multicastDestination hopByHop fuel next finish
        else if kind / 64 = 1 then .discard
        else if kind / 64 = 2 then .problem position true
        else if multicastDestination then .discard
        else .problem position false

/-- Where the extension-header walk ended. -/
inductive Walk where
  /-- An upper-layer header with this protocol starts at `position`. -/
  | upper (protocol position : Nat)
  /-- RFC 8200 4.7: Next Header 59, nothing follows. -/
  | noNext
  /-- A Fragment header at `position`. `nextHeaderField` is the offset of the
  Next Header octet that named it. -/
  | fragment (position nextHeaderField : Nat)
  /-- Discard and send Parameter Problem with this code and pointer. -/
  | problem (code pointer : Nat) (exempt : Bool)
  /-- Discard silently. -/
  | discard
  deriving DecidableEq

/-- RFC 8200 4: headers are processed strictly in order.
* Hop-by-Hop (0) is only allowed straight after the IPv6 header (4.1, 4.3). "The
  same action should be taken if a node encounters a Next Header value of zero in
  any header other than an IPv6 header": Parameter Problem code 1.
* Hop-by-Hop and Destination Options (60) carry options (4.2). Their length is
  8 + 8 * Hdr Ext Len octets.
* Routing (43): this host recognises no Routing Type. "If Segments Left is zero,
  the node must ignore the Routing header and proceed to process the next header";
  otherwise "discard the packet and send an ICMP Parameter Problem, Code 0 ...
  pointing to the unrecognized Routing Type" (4.4).
* Fragment (44): 8 octets, handled by reassembly (4.5).
* No Next Header (59): nothing follows (4.7).
* Anything else is an upper-layer header if the node has that protocol, and
  otherwise "unrecognized": "discard the packet and send an ICMP Parameter Problem
  message ... Code value of 1 ... Pointer field containing the offset of the
  unrecognized value within the original packet" (4).
* A first Hop-by-Hop header after a zero Payload Length, with no Jumbo option
  or with a Jumbo Payload Length of at most 65,535, is read from what arrived:
  the packet declares no valid length, and RFC 2675 3 wants Parameter Problem
  code 0 pointing at the Payload Length or at the invalid Jumbo Payload Length.
* A header that runs past the end of the packet cannot be processed. RFC 4443
  3.4: the node "MUST discard the packet and SHOULD originate an ICMPv6
  Parameter Problem message ... indicating the type and location of the
  problem", Code 0. The pointer is the protocol spec's
  (`FictionetSpec.Ip.Ipv6Error.extOverrun`): the header's Hdr Ext Len, or the
  Next Header field that named the header when not even two of its octets
  arrived, as for a Fragment header cut short.
Every extension header is at least 8 octets, so `limit + 1` steps reach a
result. -/
def walk (cfg : Config) (p : List UInt8) (limit : Nat) (multicastDestination : Bool) :
    Nat → Nat → Nat → Nat → Bool → Walk
  | 0, _, _, _, _ => .discard
  | fuel + 1, nh, position, field, first =>
      if nh = 59 then .noNext
      else if nh = 0 ∧ first = false then .problem 1 field false
      else if nh = 44 then
        if payloadLength6 p > 65535 then .problem 0 position false
        else if limit < position + 8 then .problem 0 field false
        else if be16 p (position + 2) / 8 = 0 ∧ byteAt p position = 0 then
          .problem 1 position false
        else .fragment position field
      else if nh = 0 ∨ nh = 60 ∨ nh = 43 then
        let length := 8 + 8 * byteAt p (position + 1)
        let missingJumbo := first && nh == 0 && v6PayloadLength p == 0 && (validJumbo6 p).isNone
        if (if missingJumbo then p.length else limit) < position + length then
          if missingJumbo then .problem 0 4 false
          else if limit < position + 2 then .problem 0 field false
          else .problem 0 (position + 1) false
        else if nh = 43 then
          if byteAt p (position + 3) = 0 then
            walk cfg p limit multicastDestination fuel (byteAt p position) (position + length) position false
          else .problem 0 (position + 2) false
        else
          match options cfg p multicastDestination (nh == 0) (length - 2) (position + 2) (position + length) with
          | .ok => if missingJumbo then .problem 0 4 false else
              walk cfg p limit multicastDestination fuel (byteAt p position) (position + length) position false
          | .discard => .discard
          | .problem pointer exempt => .problem 2 pointer exempt
          | .malformed pointer => .problem 0 pointer false
      else if nh = 50 ∨ nh = 51 ∨ nh = 58 ∨ cfg.upper6 nh = true then .upper nh position
      else .problem 1 field false

/-- The walk of a whole packet, from the IPv6 header's Next Header (offset 6). -/
def walkFrom (cfg : Config) (p : List UInt8) (limit nh position field : Nat) (first : Bool) : Walk :=
  walk cfg p limit (multicast6 (destination6 p)) (limit + 1) nh position field first

/-! ## The IPv6 Fragment header (RFC 8200 4.5) -/

-- Next Header, Reserved (ignored), Fragment Offset (13 bits, 8-octet units),
-- Res (ignored), M, Identification.
def fragNext (p : List UInt8) (position : Nat) : Nat := byteAt p position
def fragOffset (p : List UInt8) (position : Nat) : Nat := be16 p (position + 2) / 8
def fragMore (p : List UInt8) (position : Nat) : Bool := be16 p (position + 2) % 2 == 1
def fragId (p : List UInt8) (position : Nat) : Nat := be32 p (position + 4)

/-! ## Fragments and reassembly (RFC 791 3.2, RFC 815, RFC 1122 3.3.2, RFC 8200 4.5) -/

structure Fragment where
  start : Nat
  bytes : List UInt8
  more : Bool
  /-- ECN from this fragment's IP header (RFC 3168 section 5.3). -/
  ecn : Nat := 0
  deriving DecidableEq

def Fragment.finish (f : Fragment) : Nat := f.start + f.bytes.length

def Fragment.byteAt (f : Fragment) (position : Nat) : Option UInt8 :=
  if f.start ≤ position then f.bytes[position - f.start]? else none

/-- Duplicate fragment identity excludes mutable IP-header ECN metadata.
A discarded duplicate does not contribute bytes to the reassembly. -/
def SameFragment (a b : Fragment) : Prop :=
  a.start = b.start ∧ a.bytes = b.bytes ∧ a.more = b.more

/-- Two fragments overlap when some octet lies in both. Empty fragments hold no
octet and overlap nothing. -/
def Overlap (a b : Fragment) : Prop :=
  a.start < a.finish ∧ b.start < b.finish ∧ a.start < b.finish ∧ b.start < a.finish

/-- RFC 791 3.2 and RFC 8200 4.5: offsets count 8-octet units, and "Each complete
fragment, except possibly the last ("rightmost") one, is an integer multiple of 8
octets long." -/
def Aligned (f : Fragment) : Prop := f.more = true → f.bytes.length % 8 = 0

/-- The fragment agrees with the end already known: a last fragment ends there,
others do not pass it, and a last fragment does not end before data already
held. -/
def EndFits (fragments : List Fragment) (last : Option Nat) (f : Fragment) : Prop :=
  (∀ n, last = some n → f.finish ≤ n ∧ (f.more = false → f.finish = n)) ∧
  (f.more = false → ∀ old ∈ fragments, old.finish ≤ f.finish)

/-- RFC 791 3.2 example procedure step (10): the total data length comes from
the fragment with More Fragments clear. -/
def FinalEnd (last : Option Nat) (f : Fragment) : Option Nat :=
  if f.more then last else some f.finish

/-- RFC 815 3: the datagram is complete when no hole remains between octet 0 and
the end, in whatever order the fragments came. -/
def Complete (fragments : List Fragment) (last : Option Nat) : Prop :=
  ∃ n, last = some n ∧ ∀ position, position < n →
    ∃ f ∈ fragments, f.start ≤ position ∧ position < f.finish

/-- A fragment agrees with an original datagram's data. -/
def Agrees (original : List UInt8) (f : Fragment) : Prop :=
  ∀ position byte, f.byteAt position = some byte → original[position]? = some byte

/-- The reassembled data: `n` octets, each taken from a fragment that holds that
octet. Where IPv4 fragments overlap with different data, RFC 791's example "will
use the more recently arrived copy"; the procedure is an example, so any copy
is allowed. IPv6 fragments never overlap here, so the result is unique. -/
def Reassembles (fragments : List Fragment) (n : Nat) (output : List UInt8) : Prop :=
  output.length = n ∧
  ∀ position byte, output[position]? = some byte → ∃ f ∈ fragments, f.byteAt position = some byte

/-- The protocol's ECN rule over exactly the fragments retained by the engine.
Incompatible CE and Not-ECT fragments cannot yield any output codepoint. -/
def ReassemblyEcn (fragments : List Fragment) (code : Nat) : Prop :=
  FictionetSpec.Ip.EcnReassembly (fragments.map Fragment.ecn) code

theorem reassemblyEcn_available (fragments : List Fragment)
    (valid : ∀ f ∈ fragments, f.ecn < 4)
    (compatible : ¬ (0 ∈ fragments.map Fragment.ecn ∧ 3 ∈ fragments.map Fragment.ecn)) :
    ∃ code, ReassemblyEcn fragments code := by
  classical
  by_cases ce : 3 ∈ fragments.map Fragment.ecn
  · refine ⟨3, by decide, fun _ => ⟨fun zero => compatible ⟨zero, ce⟩, rfl⟩, ?_⟩
    intro code _ same
    exact same 3 ce
  · cases fragments with
    | nil => exact ⟨0, by simp [ReassemblyEcn, FictionetSpec.Ip.EcnReassembly]⟩
    | cons f fs =>
      refine ⟨f.ecn, valid f (by simp), fun h => False.elim (ce h), ?_⟩
      intro code _ same
      exact same f.ecn (by simp)

/-- The engine's codepoint for a rebuilt IPv6 packet. RFC 3168 5.3 leaves a
mix without CE (ECT(0) with ECT(1), say) to the implementation ("The RFC
leaves other mixed combinations unspecified"); this engine takes the
codepoint of the fragment that completed the packet, the last of
`accumulate`'s list. With CE among them `ReassemblyEcn` gives CE. The
choice matters to IPv6 because the rebuilt packet's Traffic Class is read
again by a Fragment header inside it (`piece6`). A received codepoint is
two bits (`piece6`); the rule speaks of those. -/
def LastEcn (fragments : List Fragment) (code : Nat) : Prop :=
  3 ∉ fragments.map Fragment.ecn → ∀ f, fragments.getLast? = some f → f.ecn < 4 → f.ecn = code

/-- A codepoint `ReassemblyEcn` allows can be the one `LastEcn` names. -/
theorem lastEcn_available (fragments : List Fragment) (code : Nat)
    (allowed : ReassemblyEcn fragments code) :
    ∃ code, ReassemblyEcn fragments code ∧ LastEcn fragments code := by
  classical
  by_cases ce : 3 ∈ fragments.map Fragment.ecn
  · exact ⟨code, allowed, fun no => absurd ce no⟩
  · cases hl : fragments.getLast? with
    | none => exact ⟨code, allowed, fun _ f h => by rw [hl] at h; cases h⟩
    | some g =>
      have mem : g ∈ fragments := by
        obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
        simp
      by_cases two : g.ecn < 4
      · refine ⟨g.ecn, ⟨two, fun h => absurd h ce, ?_⟩, ?_⟩
        · intro c _ same
          exact same g.ecn (List.mem_map.mpr ⟨g, mem, rfl⟩)
        · intro _ f h _
          rw [hl] at h
          cases h
          rfl
      · exact ⟨code, allowed, fun _ f h small => by rw [hl] at h; cases h; exact absurd small two⟩

/-- Reassembly identity. RFC 791 3.2: "source, destination, protocol, and
identifier". RFC 8200 4.5: "same Source Address, Destination Address, and
Fragment Identification"; Next Header is not part of it ("The Next Header values
... may differ"). -/
inductive Key where
  | v4 (source destination : List UInt8) (protocol identification : Nat)
  | v6 (source destination : List UInt8) (identification : Nat)
  deriving DecidableEq

/-- What the offset-zero fragment brings.
* `header`: RFC 791 3.2 step (11) keeps the first fragment's header. RFC 8200
  4.5 keeps "all headers up to, but not including, the Fragment header of the
  first fragment packet", with the last Next Header changed to the Fragment
  header's Next Header.
* `invoking` and `reportable`: RFC 1122 3.3.2 keeps "the first fragment header
  ... for inclusion in a possible ICMP Time Exceeded (Reassembly Timeout)
  message"; `reportable` records whether 3.2.2 or RFC 4443 2.4(e) allow an
  error about that fragment. -/
structure Zero where
  header : List UInt8
  nextHeaderField : Nat
  nextHeader : Nat
  invoking : List UInt8
  reportable : Bool
  /-- Link broadcast or multicast of the offset-zero fragment, retained for
  errors after reassembly (RFC 1122 3.2.2; RFC 4443 2.4(e)). -/
  linkGroup : Bool

/-- One datagram in reassembly. `first` is when its first fragment arrived; the
deadline is `first + timeout`. `abandoned` marks an IPv6 packet given up after an
overlap: RFC 5722 4 discards "the entire datagram (and any constituent
fragments, including those not yet received)". -/
structure Reassembly where
  first : Nat
  fragments : List Fragment
  last : Option Nat
  zero : Option Zero
  abandoned : Bool

/-- RFC 1122 3.3.2 for IPv4 (a fixed configured value). RFC 8200 4.5 for IPv6:
abandon "within 60 seconds of the reception of the first-arriving fragment". -/
def timeout (cfg : Config) : Key → Nat
  | .v4 .. => cfg.timeout4
  | .v6 .. => 60000

/-- Add a fragment to a reassembly, or start one at time `now`. -/
def accumulate (now : Nat) (old : Option Reassembly) (g : Fragment) (z : Option Zero) : Reassembly :=
  match old with
  | none => { first := now, fragments := [g], last := FinalEnd none g, zero := z, abandoned := false }
  | some r =>
      { r with fragments := r.fragments ++ [g], last := FinalEnd r.last g,
               zero := match z with | some z => some z | none => r.zero }

/-- Complete, with the offset-zero header in hand. -/
def Finished (r : Reassembly) (n : Nat) (z : Zero) : Prop :=
  r.last = some n ∧ Complete r.fragments r.last ∧ r.zero = some z

/-- How far the fragments held reach into the Fragmentable Part. -/
def Reassembly.reach (r : Reassembly) : Nat :=
  (r.fragments.map Fragment.finish).foldr max 0

theorem Reassembly.finish_le_reach (r : Reassembly) {g : Fragment} (held : g ∈ r.fragments) :
    g.finish ≤ r.reach := by
  have general : ∀ fragments : List Fragment, g ∈ fragments →
      g.finish ≤ (fragments.map Fragment.finish).foldr max 0 := by
    intro fragments
    induction fragments with
    | nil => intro held; cases held
    | cons a rest ih =>
        intro held
        rcases List.mem_cons.mp held with same | later
        · subst same; exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)
  exact general r.fragments held

/-- RFC 8200 4.5: "If the length and offset of a fragment are such that the
Payload Length of the packet reassembled from that fragment would exceed
65,535 octets, then that fragment must be discarded". The reassembled
packet's Payload Length is "computed from the length of the Per-Fragment
headers and the length and offset of the last fragment", and its Per-Fragment
headers are the offset-zero fragment's ("Only those headers in the Offset zero
fragment packet are retained in the reassembled packet"). So once that
fragment is held the length is known to pass 65,535 as soon as its extension
headers (its header less the 40-octet IPv6 header) and the furthest end held
do. Before it is held, a fragment's own headers say nothing (they "may
differ"), and only its offset and length count (`Queueable`). -/
def Reassembly.TooLong (r : Reassembly) : Prop :=
  ∃ z, r.zero = some z ∧ 65535 < z.header.length - 40 + r.reach

/-- A complete reassembly that is not `TooLong` has a Payload Length within
65,535: its end is the end of a fragment held. -/
theorem Finished.payload_fits {r : Reassembly} {n : Nat} {z : Zero} (done : Finished r n z)
    (short : ¬ r.TooLong) : z.header.length - 40 + n ≤ 65535 := by
  obtain ⟨last, complete, zero⟩ := done
  have bound : z.header.length - 40 + r.reach ≤ 65535 :=
    Nat.le_of_not_lt fun long => short ⟨z, zero, long⟩
  obtain ⟨m, same, covered⟩ := complete
  have eq : m = n := Option.some.inj (same.symm.trans last)
  subst eq
  cases m with
  | zero => omega
  | succ k =>
      obtain ⟨g, held, -, past⟩ := covered k (Nat.lt_succ_self k)
      have := r.finish_le_reach held
      omega

/-- RFC 5722 4 and RFC 8200 4.5: drop what was received and refuse the rest
until the deadline. -/
def abandon (r : Reassembly) : Reassembly :=
  { r with fragments := [], last := none, zero := none, abandoned := true }

/-! ## ICMP acceptance -/

/-- An ICMP or ICMPv6 message with the IP fields its checks need. -/
abbrev Control := StackBoundary.Control

namespace Control
export StackBoundary.Control (mk)
abbrev ipv6 (c : Control) := StackBoundary.Control.ipv6 c
abbrev source (c : Control) := StackBoundary.Control.source c
abbrev destination (c : Control) := StackBoundary.Control.destination c
abbrev hopLimit (c : Control) := StackBoundary.Control.hopLimit c
abbrev fragmentHeader (c : Control) := StackBoundary.Control.fragmentHeader c
abbrev header (c : Control) := StackBoundary.Control.header c
abbrev specDest (c : Control) := StackBoundary.Control.specDest c
abbrev bytes (c : Control) := StackBoundary.Control.bytes c
end Control

-- RFC 4443 2.3: the ICMPv6 checksum covers the IPv6 pseudo header (RFC 8200 8.1).
-- RFC 792: the ICMP checksum covers the message.
def Control.checksumBytes (c : Control) : List UInt8 :=
  if c.ipv6 then c.source ++ c.destination ++ natBytes 4 c.bytes.length ++
    [0, 0, 0, 58] ++ c.bytes else c.bytes

def ValidChecksum (c : Control) : Prop := ChecksumVerifies c.checksumBytes

/-- RFC 1122 3.2.2: the ICMP error messages. -/
def icmpError4 (kind : Nat) : Bool :=
  kind == 3 || kind == 4 || kind == 5 || kind == 11 || kind == 12

/-- ICMP messages accepted for the engine's internal ICMP processing.
IPv4 (RFC 1122 3.2.2): "If an ICMP message of unknown type is received, it MUST
be silently discarded." Source Quench (4) is discarded too: RFC 6633 3 updates
RFC 1122 3.2.2.3 ("the IP layer MAY silently discard it"), and RFC 6633 8 makes
it required: "Hosts, security gateways, and firewalls MUST silently discard
received ICMP Source Quench packets". The known types are the errors 3, 5, 11 and 12, Echo
(0, 8), Timestamp (13, 14) and Address Mask (17, 18). Information Request and
Reply (15, 16) are not known: "A host SHOULD NOT implement these messages"
(3.2.2.7). Every code of a known type goes up: Destination Unreachable codes 6-12
and Parameter Problem code 1 are defined in 3.2.2.1 and 3.2.2.5, and errors "MUST
be reported to the transport layer". An error must carry the original IP header,
since "the IP protocol number MUST be extracted from the original header", so it
holds at least 8 + 20 octets.
IPv6 (RFC 4443 2.4): "If an ICMPv6 error message of unknown type is received at
its destination, it MUST be passed to the upper-layer process", so every type
below 128 goes up if it holds the 40-octet invoking IPv6 header (2.4(d)). "If an
ICMPv6 informational message of unknown type is received, it MUST be silently
discarded": Echo (128, 129) and the MLD messages are known here (Multicast
Listener Query 130, Report 131 and Done 132, RFC 2710 3; Version 2 Report 143,
RFC 3810 4). Neighbor Discovery goes to the link service. -/
def ValidIcmp (c : Control) : Prop :=
  ValidChecksum c ∧ 8 ≤ c.bytes.length ∧
  let kind := byteAt c.bytes 0
  if c.ipv6 then
    kind < 128 ∨ kind = 128 ∨ kind = 129 ∨
    kind = 130 ∨ kind = 131 ∨ kind = 132 ∨ kind = 143
  else
    (icmpError4 kind = true ∧ kind ≠ 4) ∨ kind = 0 ∨ kind = 8 ∨
    ((kind = 13 ∨ kind = 14) ∧ 20 ≤ c.bytes.length) ∨
    ((kind = 17 ∨ kind = 18) ∧ 12 ≤ c.bytes.length)

/-! ## ICMP error reports -/

/-- An ICMP error due to the source of `invoking`. -/
structure Report where
  ipv6 : Bool
  kind : Nat
  code : Nat
  pointer : Nat
  invoking : List UInt8

/-- RFC 1122 3.2.2: "An ICMP error message MUST NOT be sent as the result of
receiving: an ICMP error message, or a datagram destined to an IP broadcast or IP
multicast address, or a datagram sent as a link-layer broadcast, or a non-initial
fragment, or a datagram whose source address does not define a single host".
This engine is a host: the router's further link-multicast rule (RFC 1812
4.3.2.7) is not its rule, and `link` is the actual link classification. -/
def mayReport4 (cfg : Config) (d : List UInt8) (link : LinkCast) : Bool :=
  !(v4Protocol d == 1 && icmpError4 (byteAt d (v4Ihl d * 4))) &&
  !broadcastTo4 cfg (destination4 d) &&
  !multicast4 (destination4 d) && link != .broadcast && v4FragmentOffset d == 0 &&
  singleHost4 cfg (source4 d)

def icmpErrorAt (p : List UInt8) : Walk → Bool
  | .upper protocol position => protocol == 58 && (byteAt p position < 128 || byteAt p position == 137)
  | _ => false

/-- A structural header-chain walk. This deliberately does not apply option or
routing-header receive checks: an earlier bad option does not permit an error
in response to an ICMPv6 error hidden later in the same header chain. The
result is also used on truncated quotations (RFC 4443 2.4(d)). AH can be
skipped by its length; ESP cannot be inspected without the IPsec handler. -/
def quotedUpper : Nat → List UInt8 → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, p, nh, pos =>
      if nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 51 then
        if pos + 2 ≤ p.length then
          let n := if nh = 51 then 4 * (byteAt p (pos + 1) + 2)
            else 8 * (byteAt p (pos + 1) + 1)
          if nh = 51 ∧ (n < 12 ∨ n % 8 ≠ 0) then none
          else if pos + n ≤ p.length then quotedUpper fuel p (byteAt p pos) (pos + n) else none
        else none
      else if nh = 44 then
        if pos + 8 ≤ p.length ∧ be16 p (pos + 2) / 8 = 0 then
          quotedUpper fuel p (byteAt p pos) (pos + 8)
        else none
      else if nh = 50 ∨ nh = 59 then none
      else some (nh, pos)

/-- The packet is an ICMPv6 error or Redirect, seen through its extension
headers and, for a first fragment, into the fragment. -/
def icmpErrorPacket (_cfg : Config) (p : List UInt8) (limit : Nat) : Bool :=
  match quotedUpper limit (p.take limit) (byteAt p 6) 40 with
  | some (nh, pos) => nh == 58 && pos < limit && (byteAt p pos < 128 || byteAt p pos == 137)
  | none => false

/-- With a zero base length and no valid Jumbo field (none, or one of at most
65,535), there is no declared payload bound. Preserve the received packet while diagnosing its Hop-by-Hop header
(RFC 2675 section 3), including the offending option and any ICMP error that
forbids a response (RFC 4443 sections 2.4(c), 2.4(e) and 3.4). -/
def errorLimit6 (p : List UInt8) (limit : Nat) : Nat :=
  if v6PayloadLength p = 0 ∧ byteAt p 6 = 0 ∧ validJumbo6 p = none then p.length else limit

/-- RFC 4443 2.4(e): no error about an ICMPv6 error or Redirect, a multicast
destination or link-group packet except the specified exceptions, or a source
that does not identify a single node. -/
def mayReport6 (cfg : Config) (p : List UInt8) (limit : Nat) (linkMulticast exempt : Bool) : Bool :=
  !icmpErrorPacket cfg p (errorLimit6 p limit) &&
  (exempt || (!multicast6 (destination6 p) && !linkMulticast)) &&
  !unspecified6 (source6 p) && !multicast6 (source6 p) && !cfg.anycast6 (source6 p)

def problem4 (d : List UInt8) (pointer : Nat) : Report :=
  { ipv6 := false, kind := 12, code := 0, pointer := pointer, invoking := d }

/-- RFC 1122 3.2.2.1: "A host SHOULD generate Destination Unreachable messages
with code: 2 (Protocol Unreachable), when the designated transport protocol is
not supported". -/
def unreachable4 (d : List UInt8) : Report :=
  { ipv6 := false, kind := 3, code := 2, pointer := 0, invoking := d }

/-- RFC 1122 3.3.5: "the host SHOULD return an ICMP Destination Unreachable
(code 5, Source Route Failed) message". -/
def routeFailed4 (d : List UInt8) : Report :=
  { ipv6 := false, kind := 3, code := 5, pointer := 0, invoking := d }

/-- RFC 4443 3.4: a Parameter Problem of `code`. The Pointer is a 32-bit field
of the message ("will point beyond the end of the ICMPv6 packet if the field
in error is beyond what can fit"), so the report keeps `pointer % 2 ^ 32`,
the value `errorMessage` writes; a walk pointer reaches 2 ^ 32 only past
octet 2 ^ 32 of a Jumbo packet (RFC 2675). -/
def problem6 (p : List UInt8) (limit code pointer : Nat) : Report :=
  { ipv6 := true, kind := 4, code := code, pointer := pointer % 2 ^ 32,
    invoking := p.take (errorLimit6 p limit) }

/-- RFC 1122 3.3.2 (ICMP Time Exceeded) and RFC 8200 4.5 ("ICMP Time Exceeded --
Fragment Reassembly Time Exceeded"): type 11 / type 3, code 1. -/
def timeExceeded (k : Key) (z : Zero) : Report :=
  match k with
  | .v4 .. => { ipv6 := false, kind := 11, code := 1, pointer := 0, invoking := z.invoking }
  | .v6 .. => { ipv6 := true, kind := 3, code := 1, pointer := 0, invoking := z.invoking }

/-! ## Machine -/

/-- A datagram for an upper layer. `header` holds the received IPv4 header with
its options (RFC 1122 3.2.1.8: options "MUST be passed to the transport layer";
3.2.1.6: received TOS SHOULD be passed up), or every IPv6 header before the
upper-layer header. -/
abbrev Delivery := StackBoundary.IpDelivery

namespace Delivery
export StackBoundary.IpDelivery (mk)
abbrev ipv6 (d : Delivery) := StackBoundary.IpDelivery.ipv6 d
abbrev source (d : Delivery) := StackBoundary.IpDelivery.source d
abbrev destination (d : Delivery) := StackBoundary.IpDelivery.destination d
abbrev protocol (d : Delivery) := StackBoundary.IpDelivery.protocol d
abbrev header (d : Delivery) := StackBoundary.IpDelivery.header d
abbrev specDest (d : Delivery) := StackBoundary.IpDelivery.specDest d
abbrev payload (d : Delivery) := StackBoundary.IpDelivery.payload d
abbrev invoking (d : Delivery) := StackBoundary.IpDelivery.invoking d
abbrev reportable (d : Delivery) := StackBoundary.IpDelivery.reportable d
end Delivery

/-- A datagram to send. RFC 1122 3.4: SEND(src, dst, prot, TOS, TTL, BufPTR,
len, Id, DF, opt), and the interface "MUST provide full access to all the
mechanisms of the IP layer, including options, Type-of-Service, and
Time-to-Live" (3.2.1.6, 3.2.1.7, 3.2.1.8). "Passing an Id parameter is
optional", so the IP layer picks the Identification (`FreshId`). `dontFragment`
is DF; IPv6 has no such flag and ignores it. IPv4 permits source fragmentation
when DF is clear; IPv6 source fragmentation is a separate permitted choice.
The source is required: a transport without one asks
GET_SRCADDR first (`Message.sourceFor`, RFC 1122 3.3.4.3). -/
abbrev Send := StackBoundary.IpSend

namespace Send
export StackBoundary.IpSend (mk)
abbrev ipv6 (r : Send) := StackBoundary.IpSend.ipv6 r
abbrev source (r : Send) := StackBoundary.IpSend.source r
abbrev destination (r : Send) := StackBoundary.IpSend.destination r
abbrev protocol (r : Send) := StackBoundary.IpSend.protocol r
abbrev tos (r : Send) := StackBoundary.IpSend.tos r
abbrev hopLimit (r : Send) := StackBoundary.IpSend.hopLimit r
abbrev dontFragment (r : Send) := StackBoundary.IpSend.dontFragment r
abbrev options (r : Send) := StackBoundary.IpSend.options r
abbrev payload (r : Send) := StackBoundary.IpSend.payload r
abbrev receiverLimit (r : Send) := StackBoundary.IpSend.receiverLimit r
abbrev initializing (r : Send) := StackBoundary.IpSend.initializing r
end Send

inductive IcmpMessage where
  | v4 (message : Icmp4Message)
  | v6 (message : Icmp6Message)
  deriving DecidableEq

/-- A concrete semantic message for the protocol encoders. `source`,
`destination`, `tos`, `hopLimit` and `options` map to Ipv4Header/Ipv6Header;
`message` maps to Icmp4Message/Icmp6Message exactly. The adapter applies
`Icmp4Encodes`/`Icmp6Encodes` and the IP encoder contract, then
uses `NextHop`. `fragment` requires the protocol fragmenter when the full
IPv6 Echo Reply exceeds the path MTU (RFC 4443 4.2; RFC 8200 4.5).
There is no ICMP serialization function in this engine relation. -/
structure IcmpOutgoing where
  source : List UInt8
  destination : List UInt8
  tos : Nat
  hopLimit : Nat
  options : List UInt8
  message : IcmpMessage
  fragment : Bool

/-- The whole received error, including every quoted octet, for RECV_ICMP
(RFC 1122 3.4; RFC 4443 2.4(d)). The protocol selects the receiving transport;
the transport identifies its own connection or endpoint from the quotation. -/
abbrev TransportError := StackBoundary.TransportError IcmpMessage

namespace TransportError
export StackBoundary.TransportError (mk)
abbrev control (e : TransportError) := StackBoundary.TransportError.control e
abbrev protocol (e : TransportError) := StackBoundary.TransportError.protocol e
abbrev originalHeader (e : TransportError) := StackBoundary.TransportError.originalHeader e
abbrev quoted (e : TransportError) := StackBoundary.TransportError.quoted e
abbrev message (e : TransportError) := StackBoundary.TransportError.message e
end TransportError

/-- Why a received packet was silently discarded. RFC 1122 3.1: a host "SHOULD
record the event in a statistics counter". -/
inductive Reason where
  | header | address | option | sourceRoute | protocol | icmp | neighbor | broadcastEcho
  | capacity | size | unaligned | conflict | overlap | duplicate | abandoned | fragment
  | expired | redirect
  deriving DecidableEq

inductive Output where
  /-- RFC 4302 section 3.4 and RFC 4303 section 3.4: a reassembled protected
  packet for the security service, not yet accepted upper-layer data. -/
  | ipsec (packet : Delivery)
  | deliver (d : Delivery)
  | icmp (c : Control)
  | icmpUser (c : Control) (message : IcmpMessage)
  | neighbor (c : Control)
  | error (r : Report)
  | transportError (error : TransportError)
  /-- Broadcast to every packetization-layer instance using this path, rather
  than only the protocol named in an error quote (RFC 1191 section 6.2;
  RFC 8201 section 5.2). This is size advice, never retransmission advice. -/
  | pathMtuChanged (ipv6 : Bool) (source destination : List UInt8) (tos mtu : Nat)
  /-- A stale estimate is due for a probe. The transport supplies fresh probe
  data through `Message.probe`; no old application data is retransmitted. -/
  | pathMtuProbeDue (ipv6 : Bool) (source destination : List UInt8) (tos mtu : Nat)
  /-- Notify users of cached path properties after an actual next-hop change
  (RFC 1191 section 6.3). The retained PMTU remains conservative until probed. -/
  | routeChanged (ipv6 : Bool) (destination : List UInt8) (tos : Nat) (gateway : List UInt8)
  | refused (request : Send)
  | refusedSetting (value : Nat)
  /-- RFC 1122 3.4: GET_MAXSIZES(local, remote, TOS) -> MMS_R, MMS_S. -/
  | sizes (receive send : Nat)
  /-- RFC 1122 3.4: GET_SRCADDR(remote, TOS) -> local. `none` only when the
  host has no address to give. -/
  | source (address : Option (List UInt8))

/-- A Path MTU estimate for one path. RFC 1191 6.2: "A path is identified by a
source address, a destination address and an IP type-of-service." RFC 8201
5.2 lets an implementation "use the destination address as the local
representation of a path"; keeping the source as well is finer and also
allowed. IPv6 paths carry `tos` 0 (`routeTos`), since RFC 8201 5.2 names no
traffic class in a path. -/
structure PathMtu where
  ipv6 : Bool
  source : List UInt8
  destination : List UInt8
  tos : Nat
  mtu : Nat
  lastError : Option Nat := none
  lastIncrease : Option Nat := none
  lastProbe : Option Nat := none
  probeMtu : Option Nat := none

/-- An actual emitted packet is retained for validating subsequent PMTU
errors (RFC 8201 5.2). Identification alone is insufficient; addresses and
quoted transport octets are checked as well. The packet is released at
`expires`, two maximum datagram lifetimes after it was sent: the packet is gone
from the internet after one (RFC 791 3.2, Time to Live; RFC 6864 1), and an
ICMP error quoting it is itself a datagram that lives at most one more. -/
structure SentPacket where
  ipv6 : Bool
  bytes : List UInt8
  expires : Nat

/-- A route cache entry (RFC 1122 3.3.1.2, 3.3.1.3): the next-hop gateway for a
destination host. "Field (3), the TOS, SHOULD be included", and the cache is
keyed on the host address. IPv6 entries are the Destination Cache of RFC 4861
5.1 and carry `tos` 0. -/
structure Route where
  ipv6 : Bool
  destination : List UInt8
  tos : Nat
  gateway : List UInt8
  deriving DecidableEq

/-- A datagram handed to the link layer, with the next hop the IP layer chose
for it. RFC 1122 3.3.1: "The IP layer chooses the correct next hop for each
datagram it sends"; the link layer resolves `nextHop` with ARP or Neighbor
Discovery. -/
abbrev Frame := StackBoundary.Frame

namespace Frame
export StackBoundary.Frame (mk)
abbrev nextHop (f : Frame) := StackBoundary.Frame.nextHop f
abbrev bytes (f : Frame) := StackBoundary.Frame.bytes f
end Frame

structure Machine where
  now : Nat
  /-- Reassemblies by key. `put` keeps at most one entry per key. -/
  slots : List (Key × Reassembly)
  received : List Output
  /-- Outstanding transport deliveries. A Port Unreachable callback consumes
  one matching context, so it cannot fabricate different link metadata. -/
  delivered : List Delivery
  transmitted : List Frame
  /-- Internal work is drained on the same transition that receives it. -/
  controls : List Control
  errors : List Report
  /-- Semantic output queue consumed by the protocol encoder and IP link
  adapter. Taking an entry consumes an already generated concrete message. -/
  icmpTransmitted : List IcmpOutgoing
  sent : List SentPacket
  /-- Thousandths of an error token, replenished on monotonic ticks. -/
  errorCredit : Nat
  /-- The link adapter has its own bucket so delayed queue draining cannot
  turn messages originated at different times into an unlimited wire burst. -/
  errorSendCredit : Nat
  ttl : Nat
  hopLimit : Nat
  /-- IPv4 identities sent with Don't Fragment clear, with the time each may
  not be repeated (RFC 6864 4.3: one MDL). -/
  recent : List (Key × Nat)
  /-- The engine's Path MTU estimates, at most one per path, updated by
  validated errors or confirmed upward probes (RFC 1191; RFC 8201). -/
  pathMtu : List PathMtu
  /-- The route cache, at most one entry per family, destination and TOS. -/
  routes : List Route
  /-- Gateways judged failed (RFC 1122 3.3.1.4), by family. -/
  failed : List (Bool × List UInt8)

/-! Storage accounting counts every retained list cell and its variable data.
Scalar fields occupy fixed slots in the Rust representation. In particular,
clock values and counters do not consume one slot per numeric unit. -/

def storageList {α : Type} (size : α → Nat) (xs : List α) : Nat :=
  Admission.charge (fun x => 1 + size x) xs

def storageAddress (a : Option (List UInt8)) : Nat := a.getD [] |>.length

def Key.storage : Key → Nat
  | .v4 src dst .. | .v6 src dst .. => src.length + dst.length

def Reassembly.storage (r : Reassembly) : Nat :=
  storageList (fun f => f.bytes.length) r.fragments +
    (match r.zero with | none => 0 | some z => z.header.length + z.invoking.length)

def Delivery.storage (d : Delivery) : Nat :=
  d.source.length + d.destination.length + d.header.length + storageAddress d.specDest +
    d.payload.length + d.invoking.length

def Control.storage (c : Control) : Nat :=
  c.source.length + c.destination.length + c.header.length + storageAddress c.specDest + c.bytes.length

def Send.storage (r : Send) : Nat :=
  r.source.length + r.destination.length + r.options.length + r.payload.length

def IcmpMessage.storage : IcmpMessage → Nat
  | .v4 (.echoReply _ _ _ b) | .v4 (.destinationUnreachable _ _ b)
  | .v4 (.sourceQuench _ b) | .v4 (.redirect _ _ b) | .v4 (.echo _ _ _ b)
  | .v4 (.timeExceeded _ b) | .v4 (.parameterProblem _ _ b) | .v4 (.unknown _ _ b) => b.length
  | .v4 _ => 0
  | .v6 (.destinationUnreachable _ b) | .v6 (.packetTooBig _ b)
  | .v6 (.timeExceeded _ b) | .v6 (.parameterProblem _ _ b)
  | .v6 (.echoRequest _ _ _ b) | .v6 (.echoReply _ _ _ b)
  | .v6 (.otherError _ _ b) | .v6 (.otherInformational _ _ b) => b.length

def IcmpOutgoing.storage (o : IcmpOutgoing) : Nat :=
  o.source.length + o.destination.length + o.options.length + o.message.storage

def Output.storage : Output → Nat
  | .ipsec d | .deliver d => d.storage
  | .icmp c | .neighbor c => c.storage
  | .icmpUser c m => c.storage + m.storage
  | .error r => r.invoking.length
  | .transportError e => Control.storage e.control + e.originalHeader.length + e.quoted.length + e.message.storage
  | .pathMtuChanged _ src dst .. | .pathMtuProbeDue _ src dst .. => src.length + dst.length
  | .routeChanged _ dst _ gateway => dst.length + gateway.length
  | .refused r => r.storage
  | .source a => storageAddress a
  | .refusedSetting _ | .sizes .. => 0

/-- All dynamically retained engine data, including queues, outstanding
delivery contexts, fragments, packet history and caches. -/
def Machine.storage (s : Machine) : Nat :=
  storageList (fun e => e.1.storage + e.2.storage) s.slots +
  storageList Output.storage s.received + storageList Delivery.storage s.delivered +
  storageList (fun f => f.nextHop.length + f.bytes.length) s.transmitted +
  storageList Control.storage s.controls + storageList (fun r => r.invoking.length) s.errors +
  storageList IcmpOutgoing.storage s.icmpTransmitted + storageList (fun p => p.bytes.length) s.sent +
  storageList (fun e => e.1.storage) s.recent +
  storageList (fun p => p.source.length + p.destination.length) s.pathMtu +
  storageList (fun r => r.destination.length + r.gateway.length) s.routes +
  storageList (fun e => e.2.length) s.failed

def Machine.lookup (s : Machine) (k : Key) : Option Reassembly :=
  (s.slots.find? (fun e => e.1 == k)).map (·.2)

/-- Replace or erase the reassembly under `k`: core's `Admission.eraseKey`,
then the new slot, if any, as the newest (`put_some_replaceKey`). -/
def Machine.put (s : Machine) (k : Key) (v : Option Reassembly) : Machine :=
  { s with slots := Admission.eraseKey Prod.fst k s.slots ++
      (match v with | some r => [(k, r)] | none => []) }

theorem Machine.put_eq (s : Machine) (k : Key) (v : Option Reassembly) :
    s.put k v = { s with slots := s.slots.filter (fun e => e.1 != k) ++
      (match v with | some r => [(k, r)] | none => []) } := rfl

/-- Storing a reassembly is core's keyed replacement. -/
theorem Machine.put_some_replaceKey (s : Machine) (k : Key) (r : Reassembly) :
    (s.put k (some r)).slots = Admission.replaceKey Prod.fst (k, r) s.slots := rfl

def Machine.emit (s : Machine) (o : Output) : Machine :=
  { s with received := s.received ++ [o] }

/-- RFC 1122 3.4 and RFC 4443 3.1: retain the exact context until the receiving
transport either reports an absent listener or releases the delivery. -/
def Machine.deliver (s : Machine) (d : Delivery) : Machine :=
  { s with received := s.received ++ [.deliver d], delivered := s.delivered ++ [d] }

/-- A delivery is charged twice: in the upper queue and among the
outstanding deliveries. -/
theorem storage_deliver (s : Machine) (d : Delivery) :
    (s.deliver d).storage = s.storage + 2 * (1 + d.storage) := by
  simp only [Machine.storage, Machine.deliver, storageList, Admission.charge_append,
    Admission.charge_singleton, Output.storage]
  omega

/-- A delivery from an empty engine is charged within `deliveryBudget` of
its sizes. -/
theorem deliver_storage_le (s : Machine) (empty : s.storage = 0) (d : Delivery)
    {address size invoking : Nat}
    (src : d.source.length ≤ address) (dst : d.destination.length ≤ address)
    (spec : storageAddress d.specDest ≤ address)
    (whole : d.header.length + d.payload.length ≤ size) (inv : d.invoking.length ≤ invoking) :
    (s.deliver d).storage ≤ deliveryBudget address size invoking := by
  rw [storage_deliver, empty]
  simp only [Delivery.storage, deliveryBudget]
  omega

/-- The delivery of an IPv4 datagram of at most 576 octets, whose invoking
datagram is at most 576 octets, fits `datagramBudget576`, and so every valid
budget, from an empty engine. -/
theorem deliver_576_storage (s : Machine) (empty : s.storage = 0) (d : Delivery)
    (src : d.source.length = 4) (dst : d.destination.length = 4)
    (whole : d.header.length + d.payload.length ≤ 576) (spec : storageAddress d.specDest ≤ 4)
    (inv : d.invoking.length ≤ 576) : (s.deliver d).storage ≤ datagramBudget576 :=
  deliver_storage_le s empty d (Nat.le_of_eq src) (Nat.le_of_eq dst) spec whole inv

theorem datagramBudget576_le (cfg : Config) : datagramBudget576 ≤ datagramBudget cfg :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)

/-- RFC 8200 5: the delivery of a reassembled IPv6 packet of at most 1500
octets, whose invoking packet (its first fragment packet) is at most 1508,
fits every valid budget from an empty engine. -/
theorem deliver_1500_storage (cfg : Config) (s : Machine) (empty : s.storage = 0) (d : Delivery)
    (src : d.source.length = 16) (dst : d.destination.length = 16)
    (whole : d.header.length + d.payload.length ≤ 1500) (spec : storageAddress d.specDest ≤ 16)
    (inv : d.invoking.length ≤ 1508) : (s.deliver d).storage ≤ datagramBudget cfg :=
  Nat.le_trans
    (deliver_storage_le s empty d (Nat.le_of_eq src) (Nat.le_of_eq dst) spec whole inv)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

/-- RFC 8200 5 and RFC 1122 3.3.2: the delivery of a whole packet no larger
than its family's link MTU, which is its own invoking packet, fits every
valid budget from an empty engine. -/
theorem deliver_link_storage (cfg : Config) (s : Machine) (empty : s.storage = 0) (d : Delivery)
    (addresses : if d.ipv6 then
        d.source.length = 16 ∧ d.destination.length = 16 ∧ storageAddress d.specDest ≤ 16
      else d.source.length = 4 ∧ d.destination.length = 4 ∧ storageAddress d.specDest ≤ 4)
    (whole : d.header.length + d.payload.length ≤ if d.ipv6 then cfg.mtu6 else cfg.mtu4)
    (inv : d.invoking.length ≤ if d.ipv6 then cfg.mtu6 else cfg.mtu4) :
    (s.deliver d).storage ≤ datagramBudget cfg := by
  cases family : d.ipv6 with
  | true =>
      simp only [family, ↓reduceIte] at addresses whole inv
      exact Nat.le_trans
        (deliver_storage_le s empty d (Nat.le_of_eq addresses.1) (Nat.le_of_eq addresses.2.1)
          addresses.2.2 whole inv)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | false =>
      simp only [family, Bool.false_eq_true, ↓reduceIte] at addresses whole inv
      exact Nat.le_trans
        (deliver_storage_le s empty d (Nat.le_of_eq addresses.1) (Nat.le_of_eq addresses.2.1)
          addresses.2.2 whole inv)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

/-- A reassembly slot of an IPv4 datagram of at most 576 octets before it
completes: at most 70 fragments (`Config.Valid.fragments`) of at most 556
data octets in all, a first header of at most 60 octets and an invoking first
fragment of at most 576. It is charged less than `datagramBudget576`. -/
theorem slot_576_storage (k : Key) (r : Reassembly) (key : k.storage ≤ 8)
    (rows : r.fragments.length ≤ 70) (data : (r.fragments.map (·.bytes.length)).sum ≤ 556)
    (zero : ∀ z, r.zero = some z → z.header.length ≤ 60 ∧ z.invoking.length ≤ 576) :
    storageList (fun e : Key × Reassembly => e.1.storage + e.2.storage) [(k, r)] <
      datagramBudget576 := by
  have frags : storageList (fun f : Fragment => f.bytes.length) r.fragments =
      r.fragments.length + (r.fragments.map (·.bytes.length)).sum := by
    simp only [storageList, Admission.charge]
    induction r.fragments with
    | nil => rfl
    | cons f fs ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
  have z : (match r.zero with | none => 0 | some z => z.header.length + z.invoking.length) ≤
      636 := by
    cases hz : r.zero with
    | none => simp
    | some z => have := zero z hz; simp only; omega
  simp only [storageList, Admission.charge_singleton, Reassembly.storage, datagramBudget576,
    deliveryBudget]
  simp only [storageList] at frags
  omega

/-- RFC 8200 5: a reassembly slot of an IPv6 packet of at most 1500 octets
before it completes: at most 183 fragments (`Config.Valid.fragments`) of at
most 1460 data octets in all, an offset-zero header of at most 1500 octets and
an invoking first fragment packet of at most 1508. It is charged less than
every valid budget. -/
theorem slot_1500_storage (cfg : Config) (k : Key) (r : Reassembly) (key : k.storage ≤ 32)
    (rows : r.fragments.length ≤ 183) (data : (r.fragments.map (·.bytes.length)).sum ≤ 1460)
    (zero : ∀ z, r.zero = some z → z.header.length ≤ 1500 ∧ z.invoking.length ≤ 1508) :
    storageList (fun e : Key × Reassembly => e.1.storage + e.2.storage) [(k, r)] <
      datagramBudget cfg := by
  have frags : storageList (fun f : Fragment => f.bytes.length) r.fragments =
      r.fragments.length + (r.fragments.map (·.bytes.length)).sum := by
    simp only [storageList, Admission.charge]
    induction r.fragments with
    | nil => rfl
    | cons f fs ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
  have z : (match r.zero with | none => 0 | some z => z.header.length + z.invoking.length) ≤
      3008 := by
    cases hz : r.zero with
    | none => simp
    | some z => have := zero z hz; simp only; omega
  have floor : deliveryBudget 16 1500 1508 ≤ datagramBudget cfg :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  simp only [deliveryBudget] at floor
  simp only [storageList, Admission.charge_singleton, Reassembly.storage]
  simp only [storageList] at frags
  omega

/-- Forget the delivery at position `i`. A release or a Port Unreachable names
one outstanding delivery; when several are equal, any one of them may go. -/
def Machine.forgetDelivery (s : Machine) (i : Nat) : Machine :=
  { s with delivered := s.delivered.eraseIdx i }

/-- The most octets of a sent packet an ICMP error can quote. An IPv4 error
is at most 576 octets with a 20-octet header (RFC 1812 4.3.2.3, the routers
that send Fragmentation Needed), so its quote is at most 548. An ICMPv6 error
fits the minimum MTU (RFC 4443 2.4(c)), so its quote is at most
1280 - 40 - 8 = 1232. -/
def quoteRoom (ipv6 : Bool) : Nat := if ipv6 then 1232 else 548

/-- The newest `n` entries of a list. -/
def keepNewest {α : Type} (n : Nat) (xs : List α) : List α := xs.drop (xs.length - n)

/-- The sent history after sending `packets` in one family. Only the octets
a quote can cover are kept, only while discovery is on for that family (the
history serves nothing else: `receivedPmtu`, `reportReceived`), and when more
than `historyRows` are held the oldest are forgotten. -/
def Machine.record (cfg : Config) (s : Machine) (ipv6 : Bool) (packets : List (List UInt8)) :
    List SentPacket :=
  if (if ipv6 then cfg.discover6 else cfg.discover4) then
    keepNewest cfg.historyRows
      (s.sent ++ packets.map (fun p => ⟨ipv6, p.take (quoteRoom ipv6), s.now + 2 * cfg.mdl⟩))
  else s.sent

/-- What `record` keeps: with discovery on for the family, a send of at most
`historyRows` packets has every one of them in the history, cut to the
quote room, until two datagram lifetimes from now. -/
theorem Machine.record_keeps {cfg : Config} {s : Machine} {ipv6 : Bool}
    {packets : List (List UInt8)}
    (on : (if ipv6 then cfg.discover6 else cfg.discover4) = true)
    (few : packets.length ≤ cfg.historyRows) {p : List UInt8} (mem : p ∈ packets) :
    (⟨ipv6, p.take (quoteRoom ipv6), s.now + 2 * cfg.mdl⟩ : SentPacket) ∈
      s.record cfg ipv6 packets := by
  unfold Machine.record keepNewest
  have short : (s.sent ++ packets.map (fun p => (⟨ipv6, p.take (quoteRoom ipv6),
      s.now + 2 * cfg.mdl⟩ : SentPacket))).length - cfg.historyRows ≤ s.sent.length := by
    simp only [List.length_append, List.length_map]
    omega
  simp only [on, ↓reduceIte]
  rw [List.drop_append_of_le_length short]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨p, mem, rfl⟩)

/-- Room for a result: the storage budget and every table's rows. -/
def Machine.Fits (cfg : Config) (s : Machine) : Prop :=
  s.storage ≤ cfg.stateBudget ∧ s.received.length ≤ cfg.receivedRows ∧
  s.transmitted.length ≤ cfg.transmittedRows ∧ s.icmpTransmitted.length ≤ cfg.outgoingRows ∧
  s.delivered.length ≤ cfg.deliveredRows ∧
  (s.slots.map (fun e => e.2.fragments.length)).sum ≤ cfg.fragmentRows ∧
  s.recent.length ≤ cfg.recentRows ∧ s.pathMtu.length ≤ cfg.pathRows ∧
  s.routes.length ≤ cfg.routeRows ∧ s.failed.length ≤ cfg.failedRows

instance (cfg : Config) (s : Machine) : Decidable (s.Fits cfg) := by
  unfold Machine.Fits; infer_instance

/-- Discarding does not retain untrusted packet bytes. Statistics, if
provided by the caller, need no per-packet history (RFC 1122 section 3.1). -/
def Machine.drop (s : Machine) (_reason : Reason) (_packet : List UInt8) : Machine := s

def Machine.report (s : Machine) (allowed : Bool) (r : Report) : Machine :=
  if allowed then { s with errors := s.errors ++ [r] } else s

/-- A new reassembly needs a free slot. When none is free the fragment is
dropped: RFC 1122 3.2.2.3 names "a shortage of reassembly buffers" as a reason a
host discards datagrams. -/
def Available (cfg : Config) (s : Machine) (k : Key) : Prop :=
  s.lookup k ≠ none ∨ s.slots.length < cfg.slots

def Initial (cfg : Config) (s : Machine) : Prop :=
  cfg.Valid ∧ s.slots = [] ∧ s.received = [] ∧ s.transmitted = [] ∧
  s.ttl = cfg.defaultTtl ∧ s.hopLimit = cfg.defaultHopLimit ∧ s.recent = [] ∧
  s.pathMtu = [] ∧ s.routes = [] ∧ s.failed = []
  ∧ s.controls = [] ∧ s.errors = [] ∧ s.icmpTransmitted = [] ∧ s.sent = []
  ∧ s.errorCredit = cfg.errorBurst * 1000
  ∧ s.errorSendCredit = cfg.errorBurst * 1000 ∧ s.delivered = []

/-- The specific-destination address of a received datagram (RFC 1122
3.2.1.3): "defined to be the destination address in the IP header unless the
header contains a broadcast or multicast address, in which case the
specific-destination is an IP address assigned to the physical interface on
which the datagram arrived." Any of the interface's addresses is allowed. A
host with no address yet (one still learning it) has none to give. IPv6 uses
the same rule with the node's unicast addresses, for a multicast destination. -/
def SpecDest (cfg : Config) (ipv6 : Bool) (destination : List UInt8)
    (spec : Option (List UInt8)) : Prop :=
  let mine := fun a => if ipv6 then cfg.own6 a else cfg.local4 a
  let group := if ipv6 then multicast6 destination
    else broadcastTo4 cfg destination || multicast4 destination
  if group = true then
    (∀ a, spec = some a → mine a = true) ∧ (spec = none → ∀ a, mine a = false)
  else spec = some destination

/-! ## Receiving IPv4 -/

/-- RFC 791 3.1: update one Record Route or Timestamp option at the host.
The monotonic clock is not UTC, so the permitted nonstandard timestamp has
its high bit set. Pre-specified timestamp addresses are updated only on a
match; full timestamp areas increment the overflow field. -/
def reflectOption4 (now : Nat) (source o : List UInt8) : List UInt8 :=
  let ptr := byteAt o 2
  let len := byteAt o 1
  if byteAt o 0 = 7 then
    if ptr + 3 ≤ len then
      overwrite (overwrite o (ptr - 1) source) 2 [UInt8.ofNat (ptr + 4)]
    else o
  else if byteAt o 0 = 68 then
    let flag := byteAt o 3 % 16
    let overflow := byteAt o 3 / 16
    let stamp := natBytes 4 (2 ^ 31 + now % 2 ^ 31)
    if len < ptr then
      if overflow < 15 then overwrite o 3 [UInt8.ofNat ((overflow + 1) * 16 + flag)] else o
    else if flag = 0 ∧ ptr + 3 ≤ len then
      overwrite (overwrite o (ptr - 1) stamp) 2 [UInt8.ofNat (ptr + 4)]
    else if flag = 1 ∧ ptr + 7 ≤ len then
      overwrite (overwrite o (ptr - 1) (source ++ stamp)) 2 [UInt8.ofNat (ptr + 8)]
    else if flag = 3 ∧ ptr + 7 ≤ len ∧ slice o (ptr - 1) (ptr + 3 - (ptr - 1)) = source then
      overwrite (overwrite o (ptr + 3) stamp) 2 [UInt8.ofNat (ptr + 8)]
    else o
  else o

/-- An IPv4 options area with Timestamp options stamped by this host
(`reflectOption4`) at time `now`, every octet otherwise kept. `me` is the
host's address on the interface; with none, only flag 0 options, which record
no address, can be stamped. With `fresh`, only options in which nothing is
recorded yet (pointer 5) are stamped. No Operation is one octet, and End of
Option List ends the options. -/
def stampArea (now : Nat) (me : Option (List UInt8)) (fresh : Bool) :
    Nat → List UInt8 → List UInt8
  | _, [] => []
  | 0, l => l
  | fuel + 1, kind :: rest =>
      if kind.toNat = 0 then kind :: rest
      else if kind.toNat = 1 then kind :: stampArea now me fresh fuel rest
      else match rest with
        | [] => [kind]
        | length :: data =>
            let o := kind :: length :: data.take (length.toNat - 2)
            (if kind.toNat = 68 ∧ (me.isSome ∨ byteAt o 3 % 16 = 0) ∧
                (fresh = false ∨ byteAt o 2 = 5) then
               reflectOption4 now (me.getD []) o
             else o) ++
              stampArea now me fresh fuel (data.drop (length.toNat - 2))

/-- A received IPv4 header as the destination passes it on. RFC 1122
3.2.1.8(e): "The destination host MUST (if possible) add the current
timestamp to a Timestamp option before passing the option to the transport
layer or to ICMP for processing." Every Timestamp option is stamped at `now`
with the specific destination `me` as this host's address (`stampArea`). A
full area increments the overflow count; one whose count is already 15 never
gets here, since `optionFault` rejects it (RFC 791 3.1). The time is the permitted
nonstandard value with its high bit set (RFC 791 3.1;
`FictionetSpec.Ip.TimestampValue none`). -/
def stampHeader4 (now : Nat) (me : Option (List UInt8)) (h : List UInt8) : List UInt8 :=
  h.take 20 ++ stampArea now me false h.length (h.drop 20)

def control4 (h payload : List UInt8) (fragmented : Bool) (spec : Option (List UInt8)) :
    Control :=
  { ipv6 := false, source := source4 h, destination := destination4 h, hopLimit := v4Ttl h,
    fragmentHeader := fragmented, header := h, specDest := spec, bytes := payload }

def delivery4 (h payload invoking : List UInt8) (reportable : Bool)
    (spec : Option (List UInt8)) : Delivery :=
  { ipv6 := false, source := source4 h, destination := destination4 h,
    protocol := v4Protocol h, header := h, specDest := spec, payload := payload,
    invoking := invoking, reportable := reportable }

/-- A whole or reassembled IPv4 datagram goes to its protocol. `h` is the header
(for a reassembled one, `reassembled4` of the offset-zero fragment's). What
reaches IPsec, ICMP or the transport carries the header with its Timestamp
options stamped (`stampHeader4`, RFC 1122 3.2.1.8(e)). -/
inductive Dispatch4 (cfg : Config) (h payload : List UInt8) (fragmented reportable : Bool)
    (invoking : List UInt8) : Machine → Machine → Prop where
  | ipsec (s spec) (security : v4Protocol h = 50 ∨ v4Protocol h = 51)
      (specific : SpecDest cfg false (destination4 h) spec) :
      Dispatch4 cfg h payload fragmented reportable invoking s
        (s.emit (.ipsec (delivery4 (stampHeader4 s.now spec h) payload invoking reportable spec)))
  | icmp (s spec) (protocol : v4Protocol h = 1) (specific : SpecDest cfg false (destination4 h) spec)
      (valid : ValidIcmp (control4 (stampHeader4 s.now spec h) payload fragmented spec)) :
      Dispatch4 cfg h payload fragmented reportable invoking s
        { s with controls := s.controls ++
            [control4 (stampHeader4 s.now spec h) payload fragmented spec] }
  /-- RFC 1122 3.2.2.6: "An ICMP Echo Request destined to an IP broadcast or IP
  multicast address MAY be silently discarded." -/
  | echoBroadcast (s) (protocol : v4Protocol h = 1) (echo : byteAt payload 0 = 8)
      (group : (broadcastTo4 cfg (destination4 h) || multicast4 (destination4 h)) = true) :
      Dispatch4 cfg h payload fragmented reportable invoking s
        (s.drop .broadcastEcho (h ++ payload))
  | icmpBad (s spec) (protocol : v4Protocol h = 1) (specific : SpecDest cfg false (destination4 h) spec)
      (bad : ¬ ValidIcmp (control4 (stampHeader4 s.now spec h) payload fragmented spec)) :
      Dispatch4 cfg h payload fragmented reportable invoking s (s.drop .icmp (h ++ payload))
  | upper (s spec) (protocol : v4Protocol h ≠ 1 ∧ v4Protocol h ≠ 50 ∧ v4Protocol h ≠ 51)
      (known : cfg.upper4 (v4Protocol h) = true)
      (specific : SpecDest cfg false (destination4 h) spec) :
      Dispatch4 cfg h payload fragmented reportable invoking s
        (s.deliver (delivery4 (stampHeader4 s.now spec h) payload invoking reportable spec))
  | unknown (s) (protocol : v4Protocol h ≠ 1 ∧ v4Protocol h ≠ 50 ∧ v4Protocol h ≠ 51)
      (unknown : cfg.upper4 (v4Protocol h) = false) :
      Dispatch4 cfg h payload fragmented reportable invoking s
        ((s.report reportable (unreachable4 invoking)).drop .protocol (h ++ payload))

def key4 (p : List UInt8) : Key :=
  .v4 (source4 p) (destination4 p) (v4Protocol p) (v4Identification p)

def piece4 (p : List UInt8) : Fragment :=
  { start := 8 * v4FragmentOffset p, bytes := payload4 p, more := v4MF p,
    ecn := byteAt p 1 % 4 }

def zero4of (cfg : Config) (p : List UInt8) (link : LinkCast) : Zero :=
  { header := header4 p, nextHeaderField := 9, nextHeader := v4Protocol p,
    invoking := datagram4 p, reportable := mayReport4 cfg (datagram4 p) link,
    linkGroup := link != .unicast }

def zeroIf4 (cfg : Config) (p : List UInt8) (link : LinkCast) (g : Fragment) : Option Zero :=
  if g.start = 0 then some (zero4of cfg p link) else none

/-- The header of a reassembled IPv4 datagram of `n` data octets, from the
offset-zero fragment's header `h`. RFC 791 3.2 reassembly: step (11) "put
header in header buffer", and on completion step (14) "TL <- TDL+(IHL*4)".
More Fragments and the Fragment Offset are cleared, so the header describes
the whole datagram (`FictionetSpec.Ip.Ipv4Reassembly`: "mf := false,
fragmentOffset := 0"); Don't Fragment and the reserved flag are kept. AH
covers Total Length (RFC 4302 3.3.3.1.1.1, immutable) and verifies the
reassembled datagram (3.4.1), so it sees this length. -/
def reassembled4 (h : List UInt8) (n : Nat) : List UInt8 :=
  let total := h.length + n
  (((h.set 2 (UInt8.ofNat (total / 256))).set 3 (UInt8.ofNat total)).set 6
    (UInt8.ofNat (byteAt h 6 / 64 * 64))).set 7 0

/-- Preserve the offset-zero DSCP and use the combined ECN codepoint. -/
def reassembledEcn4 (h : List UInt8) (n code : Nat) : List UInt8 :=
  (reassembled4 h n).set 1 (UInt8.ofNat (byteAt h 1 / 4 * 4 + code))

/-- Total Length is 16 bits (RFC 791 3.1), and EMTU_R bounds what is
reassembled (RFC 1122 3.3.2). -/
def limit4 (cfg : Config) : Nat := min cfg.emtu4 65535

def truncate8 (f : Fragment) : Fragment :=
  { f with bytes := f.bytes.take (f.bytes.length / 8 * 8) }

/-- An unaligned IPv4 fragment is either kept as it came or cut to a multiple of
8 octets: RFC 791 only binds the sender ("its data portion must be broken on 8
octet boundaries"). -/
def Shaped4 (f g : Fragment) : Prop := g = f ∨ (¬ Aligned f ∧ g = truncate8 f)

/-- RFC 791 3.2 and RFC 1122 3.3.2 leave the treatment of malformed alignment,
an impossible end, or a size exceeding the receive limit to the implementation.
Overlap alone is not a reason to discard IPv4 fragments: RFC 6864 4.2 preserves
the requirement to support overlapping fragments. `Reassembles` leaves the
choice of overlapping data open. Size is checked using the smallest possible
header here, and the offset-zero header once complete (`finishOversize`), since
nonzero fragments need not carry all the original options (RFC 815 6). -/
def Irregular4 (cfg : Config) (s : Machine) (p : List UInt8) : Prop :=
  ¬ Aligned (piece4 p) ∨ limit4 cfg < 20 + (piece4 p).finish ∨
  ∃ r, s.lookup (key4 p) = some r ∧ ¬ EndFits r.fragments r.last (piece4 p)

/-- One received IPv4 datagram (`b` says whether it came as a link-layer
broadcast). -/
inductive Receive4 (cfg : Config) : Machine → List UInt8 → LinkCast → Machine → Prop where
  | malformed (s p b) (bad : ¬ WellFormed4 p) :
      Receive4 cfg s p b (s.drop .header p)
  | misaddressed (s p b) (ok : WellFormed4 p) (bad : ¬ Addressed4 cfg p b) :
      Receive4 cfg s p b (s.drop .address p)
  /-- Malformed options. RFC 1122 3.2.2.5: "A host SHOULD generate Parameter
  Problem messages", with the pointer at the faulty option. The datagram is not
  passed on. -/
  | badOption (s p b k) (ok : WellFormed4 p) (addressed : Addressed4 cfg p b)
      (fault : optionsFault4 p = some k) :
      Receive4 cfg s p b
        ((s.report (mayReport4 cfg (datagram4 p) b) (problem4 (datagram4 p) k)).drop .option p)
  /-- An incomplete source route at a host that does not forward. RFC 1122
  3.3.5: "If a host receives a datagram with an incomplete source route but does
  not forward it for some reason, the host SHOULD return an ICMP Destination
  Unreachable (code 5, Source Route Failed) message, unless the datagram was
  itself an ICMP error message." `mayReport4` covers that exception and the
  other limits of 3.2.2. The datagram has not reached its final destination
  (3.2.1.8(c)), so it is not delivered. -/
  | sourceRouteFailed (s p b) (ok : WellFormed4 p) (addressed : Addressed4 cfg p b)
      (sound : optionsFault4 p = none) (unfinished : routeOpen4 p = true) :
      Receive4 cfg s p b
        ((s.report (mayReport4 cfg (datagram4 p) b) (routeFailed4 (datagram4 p))).drop .sourceRoute p)
  /-- RFC 791 3.2 permits releasing a reassembly when a whole non-atomic
  datagram with the same identity arrives. RFC 6864 4.1 requires ignoring the
  ID of an atomic datagram, so it cannot clear another datagram's fragments. -/
  | whole (s s1 s' p b) (ok : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p)
      (unfragmented : v4MF p = false ∧ v4FragmentOffset p = 0)
      (flush : s1 = s ∨ (v4DF p = false ∧ s1 = s.put (key4 p) none))
      (dispatch : Dispatch4 cfg (header4 p) (payload4 p) false
        (mayReport4 cfg (datagram4 p) b) (datagram4 p) s1 s') :
      Receive4 cfg s p b s'
  | full (s p b) (ok : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p)
      (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
      (absent : s.lookup (key4 p) = none) (occupied : cfg.slots ≤ s.slots.length) :
      Receive4 cfg s p b (s.drop .capacity p)
  | irregularDrop (s p b) (ok : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p)
      (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
      (irregular : Irregular4 cfg s p) :
      Receive4 cfg s p b (s.drop .fragment p)
  | irregularAbandon (s p b) (ok : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p)
      (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
      (irregular : Irregular4 cfg s p) :
      Receive4 cfg s p b ((s.put (key4 p) none).drop .fragment p)
  /-- The fragment joins its reassembly. It agrees with the end already known
  (`ends`): RFC 791 3.2 and RFC 1122 3.3.2 leave an impossible end to the
  implementation, and this host drops or abandons such a fragment
  (`irregularDrop`, `irregularAbandon`) and never keeps it, so every kept
  fragment ends at or before the datagram's end, as `Receive6.keep` has it.
  `ecnConflict`, `finish` and `finishOversize` take the same premise. -/
  | keep (s p b g) (ok : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p)
      (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
      (shape : Shaped4 (piece4 p) g) (fits : 20 + g.finish ≤ limit4 cfg)
      (room : Available cfg s (key4 p))
      (ends : ∀ r, s.lookup (key4 p) = some r → EndFits r.fragments r.last g)
      (incomplete : ∀ n z, ¬ Finished (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)) n z) :
      Receive4 cfg s p b
        (s.put (key4 p) (some (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g))))
  /-- The datagram is complete. RFC 791 3.2 step (15): "Submit datagram to next
  step"; step (16): free the reassembly resources. -/
  | ecnConflict (s p b g) (ok : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p)
      (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
      (shape : Shaped4 (piece4 p) g)
      (ends : ∀ r, s.lookup (key4 p) = some r → EndFits r.fragments r.last g)
      (conflict : ∀ code, ¬ ReassemblyEcn
        (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)).fragments code) :
      Receive4 cfg s p b ((s.put (key4 p) none).drop .conflict p)
  | finish (s s' p b g n z out code) (ok : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p)
      (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
      (shape : Shaped4 (piece4 p) g) (fits : 20 + g.finish ≤ limit4 cfg)
      (room : Available cfg s (key4 p))
      (ends : ∀ r, s.lookup (key4 p) = some r → EndFits r.fragments r.last g)
      (done : Finished (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)) n z)
      (sized : z.header.length + n ≤ limit4 cfg)
      (reassembled : Reassembles (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)).fragments n out)
      (ecn : ReassemblyEcn (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)).fragments code)
      (dispatch : Dispatch4 cfg (reassembledEcn4 z.header n code) out true z.reportable z.invoking
        (s.put (key4 p) none) s') :
      Receive4 cfg s p b s'
  /-- Complete, but the first fragment's header makes it too large. -/
  | finishOversize (s p b g n z) (ok : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p)
      (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
      (shape : Shaped4 (piece4 p) g) (fits : 20 + g.finish ≤ limit4 cfg)
      (room : Available cfg s (key4 p))
      (ends : ∀ r, s.lookup (key4 p) = some r → EndFits r.fragments r.last g)
      (done : Finished (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)) n z)
      (oversize : limit4 cfg < z.header.length + n) :
      Receive4 cfg s p b ((s.put (key4 p) none).drop .size p)

/-! ## Receiving IPv6 -/

def control6 (p : List UInt8) (limit position : Nat) (fragmented : Bool)
    (spec : Option (List UInt8)) : Control :=
  { ipv6 := true, source := source6 p, destination := destination6 p, hopLimit := byteAt p 7,
    fragmentHeader := fragmented, header := p.take position, specDest := spec,
    bytes := slice p position (limit - position) }

def delivery6 (cfg : Config) (p : List UInt8) (limit protocol position : Nat)
    (linkGroup : Bool) (spec : Option (List UInt8)) :
    Delivery :=
  { ipv6 := true, source := source6 p, destination := destination6 p, protocol := protocol,
    header := p.take position, specDest := spec, payload := slice p position (limit - position),
    invoking := p.take limit, reportable := mayReport6 cfg p limit linkGroup false }

/-- An upper-layer header reached by the walk. -/
inductive Dispatch6 (cfg : Config) (p : List UInt8) (limit protocol position : Nat)
    (fragmented linkGroup : Bool) : Machine → Machine → Prop where
  | ipsec (s spec) (security : protocol = 50 ∨ protocol = 51)
      (specific : SpecDest cfg true (destination6 p) spec) :
      Dispatch6 cfg p limit protocol position fragmented linkGroup s
        (s.emit (.ipsec (delivery6 cfg p limit protocol position linkGroup spec)))
  | neighbor (s spec) (icmp : protocol = 58)
      (kind : 133 ≤ byteAt (slice p position (limit - position)) 0 ∧
        byteAt (slice p position (limit - position)) 0 ≤ 137)
      (specific : SpecDest cfg true (destination6 p) spec)
      (unfragmented : fragmented = false) :
      Dispatch6 cfg p limit protocol position fragmented linkGroup s
        (s.emit (.neighbor (control6 p limit position fragmented spec)))
  | neighborBad (s spec) (icmp : protocol = 58)
      (kind : 133 ≤ byteAt (slice p position (limit - position)) 0 ∧
        byteAt (slice p position (limit - position)) 0 ≤ 137)
      (specific : SpecDest cfg true (destination6 p) spec)
      (hasFragment : fragmented = true) :
      Dispatch6 cfg p limit protocol position fragmented linkGroup s (s.drop .neighbor (p.take limit))
  | icmp (s spec) (icmp : protocol = 58)
      (kind : ¬ (133 ≤ byteAt (slice p position (limit - position)) 0 ∧
        byteAt (slice p position (limit - position)) 0 ≤ 137))
      (specific : SpecDest cfg true (destination6 p) spec)
      (valid : ValidIcmp (control6 p limit position fragmented spec)) :
      Dispatch6 cfg p limit protocol position fragmented linkGroup s
        { s with controls := s.controls ++ [control6 p limit position fragmented spec] }
  | icmpBad (s spec) (icmp : protocol = 58)
      (kind : ¬ (133 ≤ byteAt (slice p position (limit - position)) 0 ∧
        byteAt (slice p position (limit - position)) 0 ≤ 137))
      (specific : SpecDest cfg true (destination6 p) spec)
      (bad : ¬ ValidIcmp (control6 p limit position fragmented spec)) :
      Dispatch6 cfg p limit protocol position fragmented linkGroup s (s.drop .icmp (p.take limit))
  | upper (s spec) (other : protocol ≠ 58 ∧ protocol ≠ 50 ∧ protocol ≠ 51)
      (specific : SpecDest cfg true (destination6 p) spec) :
      Dispatch6 cfg p limit protocol position fragmented linkGroup s
        (s.deliver (delivery6 cfg p limit protocol position linkGroup spec))

def key6 (p : List UInt8) (position : Nat) : Key :=
  .v6 (source6 p) (destination6 p) (fragId p position)

/-- The data after a Fragment header: "The length of each fragment is computed by
subtracting from the packet's Payload Length the length of the headers between
the IPv6 header and fragment itself; its relative position in Fragmentable Part
is computed from its Fragment Offset value." -/
def piece6 (p : List UInt8) (limit position : Nat) : Fragment :=
  { start := 8 * fragOffset p position, bytes := slice p (position + 8) (limit - (position + 8)),
    more := fragMore p position, ecn := byteAt p 1 / 16 % 4 }

/-- The structural first-fragment walk continues through plaintext AH, while
normal delivery stops for security processing. ESP counts as an eight-octet
upper header (RFC 7112 section 5). Known header lengths cannot be overridden
by `Config.upperHeader` (RFC 8200 section 4.5; RFC 4302 section 2.2;
RFC 4303 section 2; RFC 9293 section 3.1; RFC 768). -/
def firstHeaderEnd (cfg : Config) (p : List UInt8) (limit : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, nh, position =>
    if position > limit then none
    else if nh = 59 then some position
    else if nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51 then
      let size := if nh = 44 then 8 else if nh = 51 then 4 * (byteAt p (position + 1) + 2)
        else 8 * (byteAt p (position + 1) + 1)
      if position + 2 > limit ∨ position + size > limit then none
      else if nh = 51 ∧ (size < 12 ∨ size % 8 ≠ 0) then none
      else firstHeaderEnd cfg p limit fuel (byteAt p position) (position + size)
    else
      let size := FictionetSpec.Ip.upperHeaderSize (Interface.protocolConfig6 cfg) nh
        (slice p position (limit - position))
      if position + size ≤ limit then some (position + size) else none

def headersIncluded (cfg : Config) (p : List UInt8) (limit position : Nat) : Bool :=
  (firstHeaderEnd cfg p limit (limit + 1) (fragNext p position) (position + 8)).isSome

def zero6of (cfg : Config) (p : List UInt8) (limit position field : Nat) (linkMulticast : Bool) : Zero :=
  { header := (p.take position).set field (UInt8.ofNat (fragNext p position)),
    nextHeaderField := field, nextHeader := fragNext p position,
    invoking := p.take limit, reportable := mayReport6 cfg p limit linkMulticast false,
    linkGroup := linkMulticast }

def zeroIf6 (cfg : Config) (p : List UInt8) (limit position field : Nat) (linkMulticast : Bool)
    (g : Fragment) : Option Zero :=
  if g.start = 0 then some (zero6of cfg p limit position field linkMulticast) else none

/-- RFC 8200 4.5: the reassembled packet is the offset-zero fragment's headers
and the fragmentable part, with "The Payload Length of the reassembled packet ...
computed from the length of the Per-Fragment headers and the length and offset of
the last fragment". The Fragment header is gone. -/
def rebuild (z : Zero) (out : List UInt8) : List UInt8 :=
  let b := z.header ++ out
  let length := b.length - 40
  (b.set 4 (UInt8.ofNat (length / 256))).set 5 (UInt8.ofNat length)

/-- ECN occupies the middle two bits of the second IPv6 header octet. -/
def rebuildEcn6 (z : Zero) (out : List UInt8) (code : Nat) : List UInt8 :=
  (rebuild z out).set 1
    (UInt8.ofNat (byteAt z.header 1 / 64 * 64 + code * 16 + byteAt z.header 1 % 16))

/-- The checks RFC 8200 4.5 makes on each fragment before queueing it, all
passed, and the fragment is not a whole packet. -/
def Queueable (cfg : Config) (p : List UInt8) (limit position : Nat) : Prop :=
  Aligned (piece6 p limit position) ∧
  (if fragOffset p position = 0 then position - 40 else 0) +
    (piece6 p limit position).finish ≤ 65535 ∧
  (fragOffset p position = 0 → headersIncluded cfg p limit position = true) ∧
  ¬ (fragOffset p position = 0 ∧ fragMore p position = false)

/-- The fragment can belong to a packet that fits EMTU_R (RFC 8200 5: "A node
must be able to accept a fragmented packet that, after reassembly, is as large
as 1500 octets", and "is permitted to accept" more). The reassembled packet
keeps "Only those headers in the Offset zero fragment packet" (RFC 8200 4.5),
and the headers before the Fragment header "may differ" between fragments, so a
fragment's own headers say nothing about the result. What every reassembled
packet has is the 40-octet IPv6 header and the fragmentable part up to this
fragment's end. The whole size is checked against EMTU_R when the packet is
complete (`finish` and `finishTooLong`), and against the 65,535-octet Payload
Length as soon as the offset-zero fragment is held (`tooLongHeld`). -/
def Fits6 (cfg : Config) (p : List UInt8) (limit position : Nat) : Prop :=
  40 + (piece6 p limit position).finish ≤ cfg.emtu6

/-- Processing an IPv6 packet `p` (of `limit` octets) from Next Header `nh` at
`position`. `first` is true only straight after the IPv6 header. `fragmented`
records a Fragment header seen. Reassembled packets continue here. -/
inductive Receive6 (cfg : Config) :
    Machine → List UInt8 → Nat → Nat → Nat → Nat → Bool → Bool → Bool → Machine → Prop where
  | upper (s s' p limit nh position field first lm fragmented protocol fp)
      (walked : walkFrom cfg p limit nh position field first = .upper protocol fp)
      (dispatch : Dispatch6 cfg p limit protocol fp fragmented lm s s') :
      Receive6 cfg s p limit nh position field first lm fragmented s'
  | noNext (s p limit nh position field first lm fragmented)
      (walked : walkFrom cfg p limit nh position field first = .noNext) :
      Receive6 cfg s p limit nh position field first lm fragmented s
  | discard (s p limit nh position field first lm fragmented)
      (walked : walkFrom cfg p limit nh position field first = .discard) :
      Receive6 cfg s p limit nh position field first lm fragmented (s.drop .header (p.take limit))
  | problem (s p limit nh position field first lm fragmented code pointer exempt)
      (walked : walkFrom cfg p limit nh position field first = .problem code pointer exempt) :
      Receive6 cfg s p limit nh position field first lm fragmented
        ((s.report (mayReport6 cfg p limit lm exempt) (problem6 p limit code pointer)).drop .header (p.take limit))
  /-- "If the length of a fragment ... is not a multiple of 8 octets and the M
  flag of that fragment is 1, then that fragment must be discarded and an ICMP
  Parameter Problem, Code 0, message should be sent ... pointing to the Payload
  Length field of the fragment packet." Only that fragment goes. -/
  | unaligned (s p limit nh position field first lm fragmented fp f)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (odd : ¬ Aligned (piece6 p limit fp)) :
      Receive6 cfg s p limit nh position field first lm fragmented
        ((s.report (mayReport6 cfg p limit lm false) (problem6 p limit 0 4)).drop .unaligned (p.take limit))
  /-- "If the length and offset of a fragment are such that the Payload Length of
  the packet reassembled from that fragment would exceed 65,535 octets, then that
  fragment must be discarded and an ICMP Parameter Problem, Code 0, message
  should be sent ... pointing to the Fragment Offset field". -/
  | tooLong (s p limit nh position field first lm fragmented fp f)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (aligned : Aligned (piece6 p limit fp))
      (long : 65535 < (if fragOffset p fp = 0 then fp - 40 else 0) +
        (piece6 p limit fp).finish) :
      Receive6 cfg s p limit nh position field first lm fragmented
        ((s.report (mayReport6 cfg p limit lm false) (problem6 p limit 0 (fp + 2))).drop .size (p.take limit))
  /-- "If the first fragment does not include all headers through an Upper-Layer
  header, then that fragment should be discarded and an ICMP Parameter Problem,
  Code 3, message should be sent ... with the Pointer field set to zero." -/
  | headless (s p limit nh position field first lm fragmented fp f)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (aligned : Aligned (piece6 p limit fp))
      (short : (if fragOffset p fp = 0 then fp - 40 else 0) +
        (piece6 p limit fp).finish ≤ 65535)
      (initial : fragOffset p fp = 0) (more : fragMore p fp = true)
      (missing : headersIncluded cfg p limit fp = false) :
      Receive6 cfg s p limit nh position field first lm fragmented
        ((s.report (mayReport6 cfg p limit lm false) (problem6 p limit 3 0)).drop .fragment (p.take limit))
  /-- "If the fragment is a whole datagram (that is, both the Fragment Offset
  field and the M flag are zero), then it does not need any further reassembly
  and should be processed as a fully reassembled packet ... Any other fragments
  that match this packet ... should be processed independently." Keep the
  received octets and advance past the Fragment header: ICMPv6 quotations and
  Parameter Problem pointers still refer to the invoking packet (RFC 4443
  sections 2.4(c) and 3.4). -/
  | atomic (s s' p limit nh position field first lm fragmented fp f)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (whole : fragOffset p fp = 0 ∧ fragMore p fp = false)
      (rest : Receive6 cfg s p limit (fragNext p fp) (fp + 8) fp false lm true s') :
      Receive6 cfg s p limit nh position field first lm fragmented s'
  /-- Larger than EMTU_R: drop the fragment, or give up the packet. -/
  | oversizeDrop (s p limit nh position field first lm fragmented fp f)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (queueable : Queueable cfg p limit fp) (big : ¬ Fits6 cfg p limit fp) :
      Receive6 cfg s p limit nh position field first lm fragmented (s.drop .size (p.take limit))
  | oversizeRemove (s p limit nh position field first lm fragmented fp f)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (queueable : Queueable cfg p limit fp) (big : ¬ Fits6 cfg p limit fp) :
      Receive6 cfg s p limit nh position field first lm fragmented
        ((s.put (key6 p fp) none).drop .size (p.take limit))
  | full (s p limit nh position field first lm fragmented fp f)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (queueable : Queueable cfg p limit fp) (fits : Fits6 cfg p limit fp)
      (absent : s.lookup (key6 p fp) = none) (occupied : cfg.slots ≤ s.slots.length) :
      Receive6 cfg s p limit nh position field first lm fragmented (s.drop .capacity (p.take limit))
  /-- RFC 5722 4: fragments of an abandoned packet, "including those not yet
  received", are silently discarded. -/
  | abandoned (s p limit nh position field first lm fragmented fp f r)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (queueable : Queueable cfg p limit fp) (fits : Fits6 cfg p limit fp)
      (found : s.lookup (key6 p fp) = some r) (gone : r.abandoned = true) :
      Receive6 cfg s p limit nh position field first lm fragmented (s.drop .abandoned (p.take limit))
  /-- "If any of the fragments being reassembled overlap with any other fragments
  being reassembled for the same packet, reassembly of that packet must be
  abandoned and all the fragments that have been received for that packet must
  be discarded, and no ICMP error messages should be sent." -/
  | overlap (s p limit nh position field first lm fragmented fp f r)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (queueable : Queueable cfg p limit fp) (fits : Fits6 cfg p limit fp)
      (found : s.lookup (key6 p fp) = some r) (live : r.abandoned = false)
      (collision : ∃ old ∈ r.fragments, Overlap old (piece6 p limit fp)) :
      Receive6 cfg s p limit nh position field first lm fragmented
        ((s.put (key6 p fp) (some (abandon r))).drop .overlap (p.take limit))
  /-- "an implementation may choose to detect this case and drop exact duplicate
  fragments while keeping the other fragments belonging to the same packet." -/
  | duplicate (s p limit nh position field first lm fragmented fp f r)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (queueable : Queueable cfg p limit fp) (fits : Fits6 cfg p limit fp)
      (found : s.lookup (key6 p fp) = some r) (live : r.abandoned = false)
      (same : ∃ old ∈ r.fragments, SameFragment old (piece6 p limit fp)) :
      Receive6 cfg s p limit nh position field first lm fragmented (s.drop .duplicate (p.take limit))
  /-- No overlap, but the end disagrees with what is held. RFC 8200 does not say
  what to do; dropping the fragment or giving up the packet are both allowed. -/
  | inconsistentDrop (s p limit nh position field first lm fragmented fp f r)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (queueable : Queueable cfg p limit fp) (fits : Fits6 cfg p limit fp)
      (found : s.lookup (key6 p fp) = some r) (live : r.abandoned = false)
      (disjoint : ∀ old ∈ r.fragments, ¬ Overlap old (piece6 p limit fp))
      (bad : ¬ EndFits r.fragments r.last (piece6 p limit fp)) :
      Receive6 cfg s p limit nh position field first lm fragmented (s.drop .conflict (p.take limit))
  | inconsistentRemove (s p limit nh position field first lm fragmented fp f r)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (queueable : Queueable cfg p limit fp) (fits : Fits6 cfg p limit fp)
      (found : s.lookup (key6 p fp) = some r) (live : r.abandoned = false)
      (disjoint : ∀ old ∈ r.fragments, ¬ Overlap old (piece6 p limit fp))
      (bad : ¬ EndFits r.fragments r.last (piece6 p limit fp)) :
      Receive6 cfg s p limit nh position field first lm fragmented
        ((s.put (key6 p fp) none).drop .conflict (p.take limit))
  /-- "If the length and offset of a fragment are such that the Payload Length of
  the packet reassembled from that fragment would exceed 65,535 octets, then that
  fragment must be discarded and an ICMP Parameter Problem, Code 0, message
  should be sent to the source of the fragment, pointing to the Fragment Offset
  field of the fragment packet." With the fragments already held, the
  offset-zero fragment's Per-Fragment headers among them or this fragment's
  own, the reassembled packet would pass 65,535 (`Reassembly.TooLong`): this
  fragment is discarded and reported, and what is held stays. -/
  | tooLongHeld (s p limit nh position field first lm fragmented fp f)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (queueable : Queueable cfg p limit fp) (fits : Fits6 cfg p limit fp)
      (room : Available cfg s (key6 p fp))
      (clean : ∀ r, s.lookup (key6 p fp) = some r → r.abandoned = false ∧
        (∀ old ∈ r.fragments, ¬ Overlap old (piece6 p limit fp)) ∧
        EndFits r.fragments r.last (piece6 p limit fp))
      (long : (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
        (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))).TooLong) :
      Receive6 cfg s p limit nh position field first lm fragmented
        ((s.report (mayReport6 cfg p limit lm false) (problem6 p limit 0 (fp + 2))).drop .size (p.take limit))
  | keep (s p limit nh position field first lm fragmented fp f)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (queueable : Queueable cfg p limit fp) (fits : Fits6 cfg p limit fp)
      (room : Available cfg s (key6 p fp))
      (clean : ∀ r, s.lookup (key6 p fp) = some r → r.abandoned = false ∧
        (∀ old ∈ r.fragments, ¬ Overlap old (piece6 p limit fp)) ∧
        EndFits r.fragments r.last (piece6 p limit fp))
      (short : ¬ (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
        (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))).TooLong)
      (incomplete : ∀ n z, ¬ Finished (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
        (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))) n z) :
      Receive6 cfg s p limit nh position field first lm fragmented
        (s.put (key6 p fp) (some (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
          (zeroIf6 cfg p limit fp f lm (piece6 p limit fp)))))
  /-- Complete: the reassembled packet is processed from the first header after
  the per-fragment headers, with the offset-zero fragment's Next Header. -/
  | ecnConflict (s p limit nh position field first lm fragmented fp f)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (queueable : Queueable cfg p limit fp) (fits : Fits6 cfg p limit fp)
      (short : ¬ (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
        (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))).TooLong)
      (conflict : ∀ code, ¬ ReassemblyEcn
        (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
          (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))).fragments code) :
      Receive6 cfg s p limit nh position field first lm fragmented
        ((s.put (key6 p fp) none).drop .conflict (p.take limit))
  | finish (s s' p limit nh position field first lm fragmented fp f n z out code)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (queueable : Queueable cfg p limit fp) (fits : Fits6 cfg p limit fp)
      (room : Available cfg s (key6 p fp))
      (clean : ∀ r, s.lookup (key6 p fp) = some r → r.abandoned = false ∧
        (∀ old ∈ r.fragments, ¬ Overlap old (piece6 p limit fp)) ∧
        EndFits r.fragments r.last (piece6 p limit fp))
      (done : Finished (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
        (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))) n z)
      (short : ¬ (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
        (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))).TooLong)
      (sized : z.header.length + n ≤ cfg.emtu6)
      (reassembled : Reassembles (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
        (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))).fragments n out)
      (ecn : ReassemblyEcn (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
        (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))).fragments code)
      (chosen : LastEcn (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
        (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))).fragments code)
      (rest : Receive6 cfg (s.put (key6 p fp) none) (rebuildEcn6 z out code) (z.header.length + n)
        z.nextHeader z.header.length z.nextHeaderField false z.linkGroup true s') :
      Receive6 cfg s p limit nh position field first lm fragmented s'
  /-- Complete, but the first fragment's headers push the packet past EMTU_R.
  Its Payload Length is within 65,535 (`Finished.payload_fits`): a fragment
  that would take it past was discarded on arrival (`tooLong`,
  `tooLongHeld`). -/
  | finishTooLong (s p limit nh position field first lm fragmented fp f n z)
      (walked : walkFrom cfg p limit nh position field first = .fragment fp f)
      (queueable : Queueable cfg p limit fp) (fits : Fits6 cfg p limit fp)
      (room : Available cfg s (key6 p fp))
      (clean : ∀ r, s.lookup (key6 p fp) = some r → r.abandoned = false ∧
        (∀ old ∈ r.fragments, ¬ Overlap old (piece6 p limit fp)) ∧
        EndFits r.fragments r.last (piece6 p limit fp))
      (done : Finished (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
        (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))) n z)
      (short : ¬ (accumulate s.now (s.lookup (key6 p fp)) (piece6 p limit fp)
        (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))).TooLong)
      (long : cfg.emtu6 < z.header.length + n) :
      Receive6 cfg s p limit nh position field first lm fragmented
        ((s.put (key6 p fp) none).drop .size (p.take limit))

/-! ## Timers -/

def due (cfg : Config) (now : Nat) (e : Key × Reassembly) : Bool :=
  decide (e.2.first + timeout cfg e.1 ≤ now)

/-- RFC 1122 3.3.2: "If this timeout expires, the partially-reassembled datagram
MUST be discarded and an ICMP Time Exceeded message sent to the source host (if
fragment zero has been received)." RFC 8200 4.5: "If the first fragment ... has
been received, an ICMP Time Exceeded -- Fragment Reassembly Time Exceeded message
should be sent to the source of that fragment." An abandoned IPv6 packet gets no
error: "no ICMP error messages should be sent". -/
def expiryReport (e : Key × Reassembly) : Option Report :=
  if e.2.abandoned then none
  else match e.2.zero with
    | some z => if z.reportable then some (timeExceeded e.1 z) else none
    | none => none

/-- Recommended aging policy, separate from the normative five-minute probe
floor. At most one notice per path is emitted on a tick, even if several aging
intervals elapsed. Disabled discovery and an infinite age produce no notice.
The timestamps of failed probes also delay the next notice. -/
def pmtuAgeDue (cfg : Config) (s : Machine) (now : Nat) (e : PathMtu) : Bool :=
  match cfg.pmtuAge with
  | none => false
  | some age =>
    let interval := max age (max cfg.probeInterval 300000)
    let base := max (e.lastError.getD 0) (max (e.lastIncrease.getD 0) (e.lastProbe.getD 0))
    (if e.ipv6 then cfg.discover6 else cfg.discover4) &&
      e.mtu < (if e.ipv6 then cfg.mtu6 else cfg.mtu4) &&
      (s.now - base) / interval < (now - base) / interval

/-- The clock moves to `now`. Every reassembly whose deadline has come is
removed at once. An Identification whose lifetime has passed is released: it
no longer restricts a send (`FreshId` ignores it; RFC 6864 4.3 binds only
"within one MDL"). A sent packet past `SentPacket.expires` is released too.
Without this the two histories only grow, and once they fill the storage
budget every later send and every Echo Reply (RFC 1122 3.2.2.6; RFC 4443 4.2)
is refused for good. -/
def Machine.tick (cfg : Config) (s : Machine) (now : Nat) : Machine :=
  { s with now := now,
           recent := Admission.keepLive Prod.snd now s.recent,
           sent := Admission.keepLive SentPacket.expires now s.sent,
           received := s.received ++ (s.pathMtu.filter (pmtuAgeDue cfg s now)).map (fun e =>
             .pathMtuProbeDue e.ipv6 e.source e.destination e.tos e.mtu),
           slots := s.slots.filter (fun e => !due cfg now e),
           errors := s.errors ++ (s.slots.filter (due cfg now)).filterMap expiryReport,
           errorCredit := min (cfg.errorBurst * 1000)
             (s.errorCredit + (now - s.now) * cfg.errorRate),
           errorSendCredit := min (cfg.errorBurst * 1000)
             (s.errorSendCredit + (now - s.now) * cfg.errorRate) }

/-- The clock moves to `now` and nothing is produced. Everything `Machine.tick`
releases is released: reassemblies whose deadline has come, Identifications
and sent packets whose lifetime is over; the error buckets are refilled. No
Path MTU aging notice and no Time Exceeded report is queued. -/
def Machine.expire (cfg : Config) (s : Machine) (now : Nat) : Machine :=
  { s with now := now,
           recent := Admission.keepLive Prod.snd now s.recent,
           sent := Admission.keepLive SentPacket.expires now s.sent,
           slots := s.slots.filter (fun e => !due cfg now e),
           errorCredit := min (cfg.errorBurst * 1000)
             (s.errorCredit + (now - s.now) * cfg.errorRate),
           errorSendCredit := min (cfg.errorBurst * 1000)
             (s.errorSendCredit + (now - s.now) * cfg.errorRate) }

theorem Machine.tick_eq (cfg : Config) (s : Machine) (now : Nat) :
    s.tick cfg now =
      { s with
           now := now,
           recent := s.recent.filter (fun e => decide (now < e.2)),
           sent := s.sent.filter (fun p => decide (now < p.expires)),
           received := s.received ++ (s.pathMtu.filter (pmtuAgeDue cfg s now)).map (fun e =>
             .pathMtuProbeDue e.ipv6 e.source e.destination e.tos e.mtu),
           slots := s.slots.filter (fun e => !due cfg now e),
           errors := s.errors ++ (s.slots.filter (due cfg now)).filterMap expiryReport,
           errorCredit := min (cfg.errorBurst * 1000)
             (s.errorCredit + (now - s.now) * cfg.errorRate),
           errorSendCredit := min (cfg.errorBurst * 1000)
             (s.errorSendCredit + (now - s.now) * cfg.errorRate) } := rfl

theorem Machine.expire_eq (cfg : Config) (s : Machine) (now : Nat) :
    s.expire cfg now =
      { s with
           now := now,
           recent := s.recent.filter (fun e => decide (now < e.2)),
           sent := s.sent.filter (fun p => decide (now < p.expires)),
           slots := s.slots.filter (fun e => !due cfg now e),
           errorCredit := min (cfg.errorBurst * 1000)
             (s.errorCredit + (now - s.now) * cfg.errorRate),
           errorSendCredit := min (cfg.errorBurst * 1000)
             (s.errorSendCredit + (now - s.now) * cfg.errorRate) } := rfl

theorem storageList_filter {α : Type} (size : α → Nat) (keep : α → Bool) (xs : List α) :
    storageList size (xs.filter keep) ≤ storageList size xs :=
  Admission.charge_filter_le _ keep xs

/-- Moving the clock without output never needs storage. -/
theorem expire_storage (cfg : Config) (s : Machine) (now : Nat) :
    (s.expire cfg now).storage ≤ s.storage := by
  have slots := storageList_filter (fun e : Key × Reassembly => e.1.storage + e.2.storage)
    (fun e => !due cfg now e) s.slots
  have recent := storageList_filter (fun e : Key × Nat => e.1.storage)
    (fun e => decide (now < e.2)) s.recent
  have sent := storageList_filter (fun p : SentPacket => p.bytes.length)
    (fun p => decide (now < p.expires)) s.sent
  simp only [Machine.storage, Machine.expire_eq]
  omega

theorem sum_map_filter_le {α : Type} (f : α → Nat) (keep : α → Bool) (xs : List α) :
    ((xs.filter keep).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : keep x = true
    · simp [h]; omega
    · simp [h]; omega

/-- Moving the clock without output never needs a table row either. -/
theorem expire_fits (cfg : Config) (s : Machine) (now : Nat) (fits : s.Fits cfg) :
    (s.expire cfg now).Fits cfg := by
  have storage := expire_storage cfg s now
  have fragments := sum_map_filter_le (fun e : Key × Reassembly => e.2.fragments.length)
    (fun e => !due cfg now e) s.slots
  have recent := List.length_filter_le (fun e : Key × Nat => decide (now < e.2)) s.recent
  unfold Machine.Fits at fits ⊢
  simp only [Machine.expire_eq] at storage ⊢
  omega

/-! ## Sending -/

/-- RFC 1122 3.2.1.3 (a), (b): {0, 0} and {0, Host-number} "MUST NOT be sent,
except as a source address as part of an initialization procedure by which the
host learns its own IP address". -/
def thisNetwork4 (a : List UInt8) : Bool := byteAt a 0 == 0

/-- RFC 1122 3.3.1.1 (a), (b): the address mask of the host's address `a`
selects "the network number and subnet number fields", and `b` is on that
network when its bits under the mask match. -/
def sameNet4 (cfg : Config) (a b : List UInt8) : Bool :=
  Nat.land (be32 b 0) (cfg.mask4 a).toNat == Nat.land (be32 a 0) (cfg.mask4 a).toNat

/-- RFC 1122 3.3.1.1 (b): "If the IP destination address bits extracted by the
address mask match the IP source address bits extracted by the same mask, then
the destination is on the corresponding connected network". The mask is the
one of the source, which must be one of the host's addresses. A broadcast
destination is on a connected network too: the limited broadcast "will not be
forwarded by any gateway" (RFC 1122 3.2.1.3 (c)), and `broadcast4` holds the
broadcasts of the connected networks. -/
def connected4 (cfg : Config) (source destination : List UInt8) : Bool :=
  (cfg.local4 source && sameNet4 cfg source destination) || broadcastTo4 cfg destination

/-- An IPv6 destination on the link: one Neighbor Discovery found on-link, a
link-local unicast address ("the link-local prefix" is on-link, RFC 4861 5.2;
fe80::/10, RFC 4291 2.4), or a multicast address of interface-local or
link-local scope (RFC 4291 2.7: scope 1 and 2). -/
def onLinkTo6 (cfg : Config) (a : List UInt8) : Bool :=
  cfg.onLink6 a || (byteAt a 0 == 254 && byteAt a 1 / 64 == 2) ||
    (multicast6 a && byteAt a 1 % 16 ≤ 2)

/-- The TOS a route or path is kept under. IPv4 keeps it: RFC 1122 3.3.1.3,
"Field (3), the TOS, SHOULD be included", and RFC 1191 6.2 names it in a path.
IPv6 keeps 0: the Destination Cache (RFC 4861 5.1) and a path (RFC 8201 5.2)
are named by addresses alone. -/
def routeTos (ipv6 : Bool) (tos : Nat) : Nat := if ipv6 then 0 else tos

def PathMtu.on (e : PathMtu) (ipv6 : Bool) (source destination : List UInt8) (tos : Nat) :
    Bool :=
  e.ipv6 == ipv6 && e.source == source && e.destination == destination &&
    e.tos == routeTos ipv6 tos

/-- The Path MTU estimate held for a path, if any. -/
def Machine.knownMtu (s : Machine) (ipv6 : Bool) (source destination : List UInt8)
    (tos : Nat) : Option Nat :=
  (s.pathMtu.find? (·.on ipv6 source destination tos)).map (·.mtu)

/-- EMTU_S for IPv4 (RFC 1122 3.3.3). With a Path MTU estimate, that estimate:
it is "actual knowledge of the minimum MTU along the path". Without one: "the
IP layer SHOULD use EMTU_S <= 576 whenever the destination address is not on a
connected network, and otherwise use the connected network's MTU". Active
RFC 1191 discovery instead begins at the first-hop MTU; the transport supplies
receiver assurance before sending a datagram larger than 576 (section 3.1). -/
def emtuS4 (cfg : Config) (s : Machine) (source destination : List UInt8) (tos : Nat) : Nat :=
  match s.knownMtu false source destination tos with
  | some v => v
  | none => if cfg.discover4 || connected4 cfg source destination then cfg.mtu4
      else min 576 cfg.mtu4

/-- The largest IPv6 packet the host may send to a destination (RFC 8200 5).
"It is strongly recommended that IPv6 nodes implement Path MTU Discovery
[RFC8201] ... However, a minimal IPv6 implementation ... may simply restrict
itself to sending packets no larger than 1280 octets". So with a Path MTU
estimate the bound is the estimate (RFC 8201 5.4: "it should not send segments
that would result in packets larger than the PMTU"). Active discovery starts
at the first-hop MTU for every destination (RFC 8201 3, 5.2), including
destinations apparently on-link through a proxy. With discovery disabled the
limit is 1280 for every destination, on-link ones included (RFC 8201 1: "Nodes
not implementing Path MTU Discovery must use the IPv6 minimum link MTU defined
in [RFC8200] as the maximum packet size"; RFC 8201 3: a destination that
appears to be on the link "might have a PMTU lower than the link MTU"). -/
def emtuS6 (cfg : Config) (s : Machine) (source destination : List UInt8) : Nat :=
  match s.knownMtu true source destination 0 with
  | some v => v
  | none => if cfg.discover6 then cfg.mtu6 else 1280

/-- RFC 1191 3: "a host MUST never reduce its estimate of the Path MTU below 68
octets", and no path MTU exceeds the first-hop MTU. RFC 8201 4: "A node must not
reduce its estimate of the Path MTU below the IPv6 minimum link MTU" (1280,
RFC 8200 5), and a Packet Too Big below it is discarded. -/
def PathMtuValid (cfg : Config) (ipv6 : Bool) (mtu : Nat) : Prop :=
  if ipv6 then 1280 ≤ mtu ∧ mtu ≤ cfg.mtu6 else 68 ≤ mtu ∧ mtu ≤ cfg.mtu4

/-- Record an estimate, replacing the path's earlier one. -/
def Machine.setPathMtu (s : Machine) (ipv6 : Bool) (source destination : List UInt8)
    (tos mtu : Nat) : Machine :=
  { s with pathMtu := s.pathMtu.filter (fun e => !e.on ipv6 source destination tos)
      ++ [⟨ipv6, source, destination, routeTos ipv6 tos, mtu, none, none, none, none⟩] }

/-- Largest upper-layer message with the minimum IPv6 headers. Jumbo sending
needs eight Hop-by-Hop octets; near the boundary an ordinary packet can carry
more upper-layer data than a Jumbo packet (RFC 2675 sections 2-3). -/
def maxMessage6 (budget : Nat) : Nat :=
  max (min 65535 (budget - 40)) (min (2^32 - 1) (budget - 40) - 8)

/-- RFC 1122 3.3.3 and 3.4: MMS_R = EMTU_R - <IP header size> and
MMS_S = EMTU_S - <IP header size>, for the {source, destination, TOS} triplet
of GET_MAXSIZES(local, remote, TOS). The header size here is the one without
options (20 for IPv4, 40 for IPv6); a transport that sends IPv4 options
subtracts their length as well. IPv4 remains bounded by 16-bit Total Length.
IPv6 includes the mandatory Jumbo Hop-by-Hop overhead when that gives the
larger message budget; callers subtract any further extensions they request.
Fragment reassembly still has the ordinary 65535-octet payload bound. -/
def maxSizes (cfg : Config) (s : Machine) (source destination : List UInt8) (tos : Nat)
    (ipv6 : Bool) : Output :=
  if ipv6 then .sizes (maxMessage6 cfg.emtu6) (maxMessage6 (emtuS6 cfg s source destination))
  else .sizes (limit4 cfg - 20) (min (emtuS4 cfg s source destination tos) 65535 - 20)

/-! ## Routing (RFC 1122 3.3.1; RFC 4861 5.2) -/

/-- The default gateways of a family (`Config.gateways4`, `Config.gateways6`). -/
def gateways (cfg : Config) (ipv6 : Bool) : List (List UInt8) :=
  if ipv6 then cfg.gateways6 else cfg.gateways4

def Route.on (r : Route) (ipv6 : Bool) (destination : List UInt8) (tos : Nat) : Bool :=
  r.ipv6 == ipv6 && r.destination == destination && r.tos == routeTos ipv6 tos

/-- The route cache's next-hop gateway for a destination, if any. -/
def Machine.route (s : Machine) (ipv6 : Bool) (destination : List UInt8) (tos : Nat) :
    Option (List UInt8) :=
  (s.routes.find? (·.on ipv6 destination tos)).map (·.gateway)

def Machine.failedGateway (s : Machine) (ipv6 : Bool) (g : List UInt8) : Bool :=
  s.failed.contains (ipv6, g)

/-- A default gateway a new route may take. RFC 1122 3.3.1.5: after the current
default fails "the IP layer MUST select a different default gateway (assuming
more than one default is known) for the failed route and for establishing new
routes". So a gateway judged failed is not used while another default has not
failed. When every default has failed, any of them may be tried. -/
def Usable (cfg : Config) (s : Machine) (ipv6 : Bool) (g : List UInt8) : Prop :=
  g ∈ gateways cfg ipv6 ∧
    (s.failedGateway ipv6 g = false ∨ ∀ g' ∈ gateways cfg ipv6, s.failedGateway ipv6 g' = true)

/-- An IPv4 destination sent straight to the link. RFC 3927 2.6.2:
"the sender MUST ARP for the destination address and then send its packet
directly to the destination on the same physical link". A link-local source
likewise requires direct delivery. RFC 1122 3.3.1.1 also sends connected
networks (`connected4`, including their directed broadcasts) directly, and
"For a limited broadcast or a multicast address, simply pass the datagram to
the link layer". -/
def direct4 (cfg : Config) (source destination : List UInt8) : Bool :=
  AddressesRoutes.MustSendDirect4 (addr4 source) (addr4 destination) ||
    limited4 destination || multicast4 destination || connected4 cfg source destination

/-- RFC 791 3.1 requires each Strict Source Route hop to be directly
reachable. RFC 3927 2.6.2 requires direct delivery when either endpoint is
link-local, independently of the configured connected networks. -/
def reachable4 (cfg : Config) (source destination : List UInt8) : Bool :=
  AddressesRoutes.MustSendDirect4 (addr4 source) (addr4 destination) ||
    connected4 cfg source destination

/-- An IPv6 destination sent straight to the link. RFC 4861 5.2: "If the
destination is on-link, the next-hop address is the same as the packet's
destination address" (`onLinkTo6`). A multicast packet goes to the link as it
is, as RFC 1122 3.3.1.1 says for IPv4; RFC 2464 7 maps it to a link-layer
multicast address. -/
def direct6 (cfg : Config) (destination : List UInt8) : Bool :=
  multicast6 destination || onLinkTo6 cfg destination

def direct (cfg : Config) (ipv6 : Bool) (source destination : List UInt8) : Bool :=
  if ipv6 then direct6 cfg destination else direct4 cfg source destination

/-- Next-hop choice and the route cache update it makes.
* A direct destination is its own next hop (RFC 1122 3.3.1.1 (b); RFC 4861 5.2).
* Otherwise the route cache entry's gateway, if there is one (RFC 1122 3.3.1.2:
  the host "MUST keep a 'route cache' of mappings to next-hop gateways"; RFC
  4861 5.2: "it first examines the Destination Cache").
* Otherwise "the IP layer MUST pick a gateway from its list of 'default'
  gateways" (3.3.1.2), and "It also builds a corresponding Route Cache entry"
  (3.3.1.2 (a); RFC 4861 5.2: "next-hop determination is invoked to create a
  Destination Cache entry"). Which usable default is picked is the host's
  choice. -/
inductive NextHop (cfg : Config) (s : Machine) (ipv6 : Bool) (source destination : List UInt8)
    (tos : Nat) : List UInt8 → List Route → Prop where
  | direct (here : direct cfg ipv6 source destination = true) :
      NextHop cfg s ipv6 source destination tos destination s.routes
  | cached (g) (remote : direct cfg ipv6 source destination = false)
      (found : s.route ipv6 destination tos = some g) :
      NextHop cfg s ipv6 source destination tos g s.routes
  | default (g) (remote : direct cfg ipv6 source destination = false)
      (absent : s.route ipv6 destination tos = none) (usable : Usable cfg s ipv6 g) :
      NextHop cfg s ipv6 source destination tos g
        (s.routes ++ [⟨ipv6, destination, routeTos ipv6 tos, g⟩])

theorem linkLocal_nextHop {cfg : Config} {s : Machine} {src dst hop : List UInt8}
    {t : Nat} {rs : List Route}
    (localEnd : AddressesRoutes.MustSendDirect4 (addr4 src) (addr4 dst) = true)
    (h : NextHop cfg s false src dst t hop rs) : hop = dst ∧ rs = s.routes := by
  have here : direct cfg false src dst = true := by simp [direct, direct4, localEnd]
  cases h <;> simp_all

#print axioms linkLocal_nextHop

/-- A next hop exists. With no gateway and no route, a remote destination
cannot be reached, and the send is refused. -/
def Routable (cfg : Config) (s : Machine) (ipv6 : Bool) (source destination : List UInt8)
    (tos : Nat) : Prop :=
  direct cfg ipv6 source destination = true ∨ s.route ipv6 destination tos ≠ none ∨
    gateways cfg ipv6 ≠ []

/-- The route cache entries a Redirect from `sender` about `destination` names:
those for that destination whose gateway is `sender`. `tos` is `none` for a
Host Redirect (every TOS) and `some t` for a Redirect for the TOS and Host
(RFC 792 codes 1 and 3); IPv6 Redirects carry `none`. -/
def Route.redirected (r : Route) (ipv6 : Bool) (sender destination : List UInt8)
    (tos : Option Nat) : Bool :=
  r.ipv6 == ipv6 && r.destination == destination && r.gateway == sender &&
    (match tos with | some t => r.tos == routeTos ipv6 t | none => true)

/-- RFC 1122 3.2.2.2: "A Redirect message SHOULD be silently discarded if the
new gateway address it specifies is not on the same connected (sub-) net
through which the Redirect arrived ..., or if the source of the Redirect is not
the current first-hop gateway for the specified destination". RFC 4861 8.1: "The
IP source address of the Redirect is the same as the current first-hop router
for the specified ICMP Destination Address"; the on-link rule for the IPv6
target is checked by the link service. Sending to a remote destination always
builds a route cache entry (`NextHop.default`), so the current first-hop
gateway of a destination is the gateway of its entry, and a destination with no
entry has none. The engine has one interface, possibly with several IPv4
networks; the network a Redirect arrived through is its sender's, so the new
gateway must share a network of one of the host's addresses with the sender
(that address's mask). The new gateway is an address of the destination's family: the
IPv4 Redirect's Gateway Internet Address is a 32-bit internet address (RFC 792),
the IPv6 Redirect's Target Address a 128-bit IPv6 address (RFC 4861 4.5, 8.1). -/
def RedirectValid (cfg : Config) (s : Machine) (ipv6 : Bool) (sender destination : List UInt8)
    (tos : Option Nat) (gateway : List UInt8) : Prop :=
  s.routes.any (·.redirected ipv6 sender destination tos) = true ∧
  (ipv6 = false → ∃ a, cfg.local4 a = true ∧ sameNet4 cfg a sender = true ∧
    sameNet4 cfg a gateway = true) ∧
  gateway.length = (if ipv6 then 16 else 4)

/-- A probe sent through an old gateway cannot confirm an increase for the
replacement route. Keep the conservative estimate and timing history, but
invalidate pending probe evidence when the next hop changes or disappears
(RFC 1191 section 6.3; RFC 8201 sections 4, 5.2-5.3). -/
def pathsAfterRoutes (paths : List PathMtu) (before after : List Route) : List PathMtu :=
  paths.map (fun e =>
    if before.any (fun r => r.on e.ipv6 e.destination e.tos &&
      !after.any (fun next => next.on e.ipv6 e.destination e.tos && next.gateway == r.gateway)) then
      { e with probeMtu := none }
    else e)

/-- RFC 1122 3.3.1.2 (c): "When it receives a Redirect, the host updates the
next-hop gateway in the appropriate route cache entry". RFC 4861 8.3: "A host
receiving a valid redirect SHOULD update its Destination Cache accordingly". -/
def Machine.redirect (s : Machine) (ipv6 : Bool) (sender destination : List UInt8)
    (tos : Option Nat) (gateway : List UInt8) : Machine :=
  let routes := s.routes.map (fun r =>
    if r.redirected ipv6 sender destination tos then { r with gateway := gateway } else r)
  { s with
    received := s.received ++ (s.routes.filter (fun r =>
      r.redirected ipv6 sender destination tos && r.gateway != gateway)).map (fun r =>
        .routeChanged ipv6 r.destination r.tos gateway),
    routes := routes,
    pathMtu := pathsAfterRoutes s.pathMtu s.routes routes,
    failed := s.failed.filter (· != (ipv6, sender)) }

/-- The gateway is judged failed (RFC 1122 3.3.1.4). -/
def Machine.markFailed (s : Machine) (ipv6 : Bool) (g : List UInt8) : Machine :=
  { s with failed := s.failed.filter (· != (ipv6, g)) ++ [(ipv6, g)] }

/-- One route cache entry after gateway `g` failed, with `s` the state that
already counts `g` as failed. RFC 1122 3.3.1.4 IMPLEMENTATION: "a new first-hop
gateway would be chosen for all cache entries pointing to the failed gateway",
and 3.3.1.5: "If the failed gateway is not the current default, the IP layer can
immediately switch to a default gateway. If it is the current default that
failed, the IP layer MUST select a different default gateway (assuming more than
one default is known) for the failed route". Entries through other gateways stay
as they are. With no other default known, the entry stays too. -/
def Rerouted (cfg : Config) (s : Machine) (ipv6 : Bool) (g : List UInt8) (r r' : Route) : Prop :=
  if r.ipv6 = ipv6 ∧ r.gateway = g ∧ ∃ g' ∈ gateways cfg ipv6, g' ≠ g then
    r'.ipv6 = r.ipv6 ∧ r'.destination = r.destination ∧ r'.tos = r.tos ∧ r'.gateway ≠ g ∧
      Usable cfg s ipv6 r'.gateway
  else r' = r

/-- RFC 1122 3.3.4.2 (3): when the application names no source, "the
networking software MUST choose a source address". It does so through
GET_SRCADDR(remote, TOS) (3.4, 3.3.4.3), whose rules 3.3.4.3 only suggests, so
any of the host's addresses that may be a source is allowed (3.2.1.3: one of
its own, not broadcast, multicast, loopback or {0, ...}). For IPv6, one of the
node's own unicast addresses (RFC 4291 2.5.2, 2.5.3, 2.7). -/
def Assignable (cfg : Config) (ipv6 : Bool) (a : List UInt8) : Prop :=
  if ipv6 then
    a.length = 16 ∧ cfg.own6 a = true ∧ multicast6 a = false ∧ loopback6 a = false ∧
      unspecified6 a = false
  else a.length = 4 ∧ cfg.local4 a = true ∧ validSource4 cfg a = true ∧ thisNetwork4 a = false

def SourceChoice (cfg : Config) (ipv6 : Bool) : Option (List UInt8) → Prop
  | some a => Assignable cfg ipv6 a
  | none => ∀ a, ¬ Assignable cfg ipv6 a

/-- The requested options zero padded to the 32-bit boundary IHL counts
(RFC 791 3.1: "The internet header padding is used to ensure that the internet
header ends on a 32 bit boundary. The padding is zero."). -/
@[simp] def paddedOptions4 (req : Send) : List UInt8 :=
  req.options ++ List.replicate (4 * ((req.options.length + 3) / 4) - req.options.length) 0

/-- RFC 1122 3.2.1.8(e): record the originating host's timestamp when the
requested option has an empty first slot. Already stamped reflected options
are sent as they stand. The stamping reads the padded area: an option ends
where its length octet says (RFC 791 3.1: "The option-length octet counts the
option-type octet and the option-length octet as well as the option-data
octets"), which may lie in the padding. -/
def originOptions4 (s : Machine) (req : Send) : List UInt8 :=
  stampArea s.now (some req.source) true (paddedOptions4 req).length (paddedOptions4 req)

/-- The option area actually emitted: the stamped padded area. -/
def wireOptions4 (s : Machine) (req : Send) : List UInt8 :=
  originOptions4 s req

/-- RFC 791 3.1: originate structurally valid options, with the assigned
Security levels and at most one instance of each unique option. Timestamp
overflow is checked in sender mode, because a full received option is still
valid to reflect (RFC 1122 3.2.1.8(e)). -/
def SendOptions4 (s : Machine) (req : Send) : Prop :=
  (wireOptions4 s req).length = 4 * ((req.options.length + 3) / 4) ∧
  (∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (wireOptions4 s req) e true) ∧
  ∀ o ∈ (FictionetSpec.Ip.frameIpv4Options 20 (wireOptions4 s req)).items.map
      (fun item => FictionetSpec.Ip.decodeIpv4Option item.2),
    match o with
    | .security level _ _ _ => FictionetSpec.Ip.Ipv4SecurityLevel level
    | .other 130 _ => False
    | _ => True

/-- RFC 1122 3.2.1.3: "When a host sends any datagram, the IP source address
MUST be one of its own IP addresses (but not a broadcast or multicast
address)". While it learns its address (DHCP, for one) the source may be
{0, 0} or {0, Host-number} instead: the IP layer cannot tell that procedure
from others, so such a source is an allowed choice of the sender. {0, any} is
never a destination, and {127, any} "MUST NOT appear outside a host", as
source or destination. RFC 1122 3.2.1.7: no TTL of zero. RFC 791 3.1: options
fill at most 40 octets (IHL is 4 bits), and each is well formed. RFC 1122
3.2.1.8(c): "An IP header containing more than one Source Route option MUST
NOT be sent". RFC 1122 3.2.1.8(b): the Stream Identifier option (136) "is
obsolete; it SHOULD NOT be sent". RFC 1122 3.3.3: without local fragmentation a
datagram is at most EMTU_S for its destination (`emtuS4`). A next hop must
exist (`Routable`). -/
def Sendable4 (cfg : Config) (s : Machine) (req : Send) : Prop :=
  req.ipv6 = false ∧ req.source.length = 4 ∧ req.destination.length = 4 ∧
  (cfg.local4 req.source || (req.initializing && thisNetwork4 req.source)) = true ∧
  validSource4 cfg req.source = true ∧
  (req.protocol = 1 → icmpError4 (byteAt req.payload 0) = false) ∧
  thisNetwork4 req.destination = false ∧ loopback4 req.destination = false ∧
  (∀ v, req.hopLimit = some v → 0 < v ∧ v ≤ 255) ∧ req.tos ≤ 255 ∧ req.protocol ≤ 255 ∧
  req.options.length ≤ 40 ∧ SendOptions4 s req ∧
  ((optionList 40 req.options).any (fun o => byteAt o 0 == 137) = true →
    reachable4 cfg req.source req.destination = true) ∧
  (optionList 40 req.options).all (fun o => byteAt o 0 != 136) = true ∧
  20 + 4 * ((req.options.length + 3) / 4) + req.payload.length ≤
    min (emtuS4 cfg s req.source req.destination req.tos) 65535 ∧
  (cfg.discover4 = true →
    20 + 4 * ((req.options.length + 3) / 4) + req.payload.length ≤ req.receiverLimit.getD 576) ∧
  Routable cfg s false req.source req.destination req.tos

/-- RFC 2675 sections 2-3: insert the minimum Hop-by-Hop Jumbo header for a
large upper-layer send unless the request already supplies Hop-by-Hop. -/
def sendPayloadLength6 (req : Send) : Nat :=
  req.payload.length + (if req.payload.length > 65535 ∧ req.protocol ≠ 0 then 8 else 0)

/-- The options of the Hop-by-Hop header a request brings, from `position`
to `finish`: `some` whether a Jumbo option is among them, when every option
lies within `finish` and a Jumbo option is one a sender may write (RFC 2675
2: Opt Data Len 4, alignment 4n+2, naming the payload length, which passes
65,535; at most one, as `Ipv6Encodes` asks); `none` otherwise. -/
def suppliedOptions6 (p : List UInt8) : Nat → Nat → Nat → Bool → Option Bool
  | 0, position, finish, seen => if finish ≤ position then some seen else none
  | fuel + 1, position, finish, seen =>
    if finish ≤ position then some seen
    else if byteAt p position = 0 then suppliedOptions6 p fuel (position + 1) finish seen
    else if finish < position + 2 + byteAt p (position + 1) then none
    else if byteAt p position = 194 then
      if seen = true ∨ byteAt p (position + 1) ≠ 4 ∨ position % 4 ≠ 2 ∨ p.length ≤ 65535 ∨
          be32 p (position + 2) ≠ p.length then none
      else suppliedOptions6 p fuel (position + 6) finish true
    else suppliedOptions6 p fuel (position + 2 + byteAt p (position + 1)) finish seen

/-- RFC 2675 2-3 at the send boundary, for a request that brings its own
Hop-by-Hop header (protocol 0). With a payload past 65,535 octets the header
lies whole in the payload, every option inside it, with one Jumbo option a
sender may write (`suppliedOptions6`). With a shorter payload the packet's
Payload Length is not zero, so the header has no Jumbo option a receiver
finds ("IPv6 Payload Length != 0 and Jumbo Payload option present" is an
error). A payload past 65,535 octets, whoever brings its Jumbo option, has no
Fragment header in its extension chain ("Fragment header present" is an
error). -/
def jumboOk6 (req : Send) : Bool :=
  (!(65535 < req.payload.length) || !FictionetSpec.Ip.chainHasFragment req.protocol req.payload) &&
  (req.protocol != 0 ||
    (if 65535 < req.payload.length then
      8 + 8 * byteAt req.payload 1 ≤ req.payload.length &&
        suppliedOptions6 req.payload req.payload.length 2 (8 + 8 * byteAt req.payload 1) false ==
          some true
     else (jumboFieldFrom req.payload req.payload.length 2 (8 + 8 * byteAt req.payload 1)).isNone))

/-- RFC 8200 3 and 5: a packet no larger than the path allows (`emtuS6`). The source is the
node's own unicast address, or unspecified while it has none: RFC 4291 2.5.2
names "the Source Address field of any IPv6 packets sent by an initializing
host before it has learned its own address", so every packet of a send marked
`initializing` may carry it (Duplicate Address Detection, RFC 4862 5.4.2; a
Router Solicitation, RFC 4861 4.1; a Multicast Listener Report, RFC 3810
5.2.13). The source is
never multicast (RFC 4291 2.7). The unspecified address is never a destination
(RFC 4291 2.5.2). The loopback address "must never be sent outside a single
node" (RFC 4291 2.5.3), as source or destination. "Nodes must not originate a
packet to a multicast address whose scop field contains the reserved value 0"
(RFC 4291 2.7). A next hop must exist (`Routable`). -/
def Sendable6 (cfg : Config) (s : Machine) (req : Send) : Prop :=
  req.ipv6 = true ∧ req.source.length = 16 ∧ req.destination.length = 16 ∧
  (cfg.own6 req.source || (req.initializing && unspecified6 req.source)) = true ∧
  multicast6 req.source = false ∧
  loopback6 req.source = false ∧ loopback6 req.destination = false ∧
  (req.protocol = 58 → 128 ≤ byteAt req.payload 0) ∧
  unspecified6 req.destination = false ∧
  (∀ v, req.hopLimit = some v → v ≤ 255) ∧ req.tos ≤ 255 ∧ req.protocol ≤ 255 ∧
  req.options = [] ∧ sendPayloadLength6 req < 2^32 ∧
  jumboOk6 req = true ∧
  40 + sendPayloadLength6 req ≤ emtuS6 cfg s req.source req.destination ∧
  Routable cfg s true req.source req.destination req.tos ∧
  scopeZero6 req.destination = false

/-- The IPv4 datagram on the wire (RFC 791 3.1). Version 4; IHL counts the
options padded with zeros to a 32-bit boundary; TOS, TTL (the request's, else the
configured one) and Protocol as asked; Total Length is the whole datagram; the
reserved flag is zero; Don't Fragment as asked (RFC 1122 3.4: SEND carries DF);
More Fragments and Fragment Offset are zero, since the host does not fragment;
the header checksum is valid. The Identification is the IP layer's choice within
`FreshId`. A sender computes the checksum with its field zeroed (RFC 791
3.1). Verification alone also accepts the all-ones representation of zero;
RFC 1624 section 3 explains why that is not a generated header checksum. -/
def Emits4 (s : Machine) (req : Send) (bytes : List UInt8) : Prop :=
  let words := (req.options.length + 3) / 4
  let length := 20 + 4 * words
  bytes.length = length + req.payload.length ∧ byteAt bytes 0 = 64 + 5 + words ∧
  byteAt bytes 1 = req.tos ∧ v4TotalLength bytes = bytes.length ∧ byteAt bytes 6 / 128 = 0 ∧
  v4DF bytes = req.dontFragment ∧ v4MF bytes = false ∧ v4FragmentOffset bytes = 0 ∧
  v4Ttl bytes = req.hopLimit.getD s.ttl ∧ v4Protocol bytes = req.protocol ∧
  source4 bytes = req.source ∧ destination4 bytes = req.destination ∧
  slice bytes 20 (length - 20) = wireOptions4 s req ∧
  ChecksumVerifies (bytes.take length) ∧
  bytes.take length = FictionetSpec.Ip.withChecksum (bytes.take length) 10 ∧
  bytes.drop length = req.payload

/-- Identification, as RFC 6864 (which updates RFC 791 3.2 and RFC 1122
3.2.1.5) states it. Every datagram this host sends has More Fragments and
Fragment Offset zero, so with Don't Fragment set it is atomic (RFC 6864 4:
"(DF==1)&&(MF==0)&&(frag_offset==0)"), and "Originating sources MAY set the
IPv4 ID field of atomic datagrams to any value" (4.1). Otherwise it is
non-atomic: "Sources emitting non-atomic datagrams MUST NOT repeat IPv4 ID
values within one MDL for a given source address/destination address/protocol
tuple" (4.3), and "The IPv4 ID of non-atomic datagrams MUST NOT be reused when
sending a copy of an earlier non-atomic datagram" (4.2), which replaces RFC
1122 3.2.1.5's "MAY optionally retain the same Identification field". -/
def FreshId (s : Machine) (req : Send) (bytes : List UInt8) : Prop :=
  v4DF bytes = true ∨
  ∀ e ∈ s.recent, e.1 = Key.v4 req.source req.destination req.protocol (v4Identification bytes) →
    e.2 ≤ s.now

/-- A non-atomic datagram's identity stays taken for one MDL. -/
def remember (cfg : Config) (s : Machine) (req : Send) (bytes : List UInt8) : List (Key × Nat) :=
  if v4DF bytes then s.recent
  else s.recent ++ [(Key.v4 req.source req.destination req.protocol (v4Identification bytes),
    s.now + cfg.mdl)]

/-- The IPv6 packet on the wire (RFC 8200 3): Version 6, Traffic Class from the
request, any Flow Label, Payload Length, Next Header, Hop Limit (the request's,
else the configured one), addresses, payload, and a Jumbo Hop-by-Hop header
when necessary (RFC 2675 sections 2-3). -/
def Emits6 (s : Machine) (req : Send) (bytes : List UInt8) : Prop :=
  bytes.length = 40 + sendPayloadLength6 req ∧ byteAt bytes 0 / 16 = 6 ∧
  byteAt bytes 0 % 16 * 16 + byteAt bytes 1 / 16 = req.tos ∧
  payloadLength6 bytes = sendPayloadLength6 req ∧
  v6PayloadLength bytes = (if req.payload.length > 65535 then 0 else req.payload.length) ∧
  byteAt bytes 7 = req.hopLimit.getD s.hopLimit ∧ source6 bytes = req.source ∧
  destination6 bytes = req.destination ∧
  (if req.payload.length > 65535 ∧ req.protocol ≠ 0 then
    byteAt bytes 6 = 0 ∧ byteAt bytes 40 = req.protocol ∧ byteAt bytes 41 = 0 ∧
    byteAt bytes 42 = 194 ∧ byteAt bytes 43 = 4 ∧ be32 bytes 44 = sendPayloadLength6 req ∧
    bytes.drop 48 = req.payload
   else byteAt bytes 6 = req.protocol ∧ bytes.drop 40 = req.payload)

/-! ## ICMP state transitions

The ordinary IP receiver has already checked the enclosing packet and the
ICMP checksum. It queues `Control` values, which are drained before the
external input transition completes. Generated reports are drained in the same
way. Neither queue can be consumed through the public receive interface.
-/

def routeAddresses (o : List UInt8) : List (List UInt8) :=
  (List.range ((o.length - 3) / 4)).map (fun i => slice o (3 + 4 * i) 4)

/-- Serialize a return source route after applying the protocol's
initial-source removal and reversal. The IP destination holds the first
return gateway; the option holds the remaining gateways and original source. -/
def returnRouteBytes4 (source : List UInt8) (kind : UInt8)
    (recorded : List (BitVec 32)) : List UInt8 × List (List UInt8) :=
  let sourceAddress := BitVec.ofNat 32 (be32 source 0)
  let gateways := if recorded.head? = some sourceAddress then recorded.drop 1 else recorded
  match gateways.reverse with
  | [] => (source, [[kind, 3, 4]])
  | first :: rest =>
      let data := (rest ++ [sourceAddress]).flatMap (fun a => natBytes 4 a.toNat)
      (natBytes 4 first.toNat, [[kind, UInt8.ofNat (3 + data.length), 4] ++ data])

/-- RFC 1122 3.2.1.8(c): derive the return route with the protocol's option
decoder, rather than interpreting recorded addresses a second time. -/
def returnRoute4 (c : Control) : List UInt8 × List (List UInt8) :=
  match (options4 c.header).find? sourceRoute with
  | none => (c.source, [])
  | some option =>
    match FictionetSpec.Ip.decodeIpv4Option
        (.tlv (byteAt option 0) (byteAt option 1) (option.drop 2)) with
    | .looseSourceRoute _ route => returnRouteBytes4 c.source 131 route
    | .strictSourceRoute _ route => returnRouteBytes4 c.source 137 route
    | _ => (c.source, [])

/-- RFC 1122 3.2.2.6: reflected Record Route and Timestamp options retain
their entire allocated area. No source route is copied without reversal.
Record Route is updated here (`reflectOption4`). A Timestamp option already
holds this host's stamp, added when the request arrived (`stampHeader4` in
`Dispatch4`, RFC 1122 3.2.1.8(e)), so it is reflected as it stands. A receiver
may accept duplicate options, but RFC 791 3.1 permits only one Record Route
and one Timestamp in an originated datagram. Reflect the first of each. -/
def echoOptions4 (s : Machine) (c : Control) (source : List UInt8) : List UInt8 :=
  let received := options4 c.header
  ((returnRoute4 c).2 ++
    ((received.find? (fun o => byteAt o 0 == 7)).toList ++
      (received.find? (fun o => byteAt o 0 == 68)).toList).map
      (fun o => if byteAt o 0 = 7 then reflectOption4 s.now source o else o)).flatten

def errorQuote (c : Control) : List UInt8 := c.bytes.drop 8

def quotedProtocol4 (q : List UInt8) : Option (Nat × Nat) :=
  if 20 ≤ q.length ∧ byteAt q 0 / 16 = 4 ∧ 5 ≤ v4Ihl q ∧ v4Ihl q * 4 ≤ q.length then
    some (v4Protocol q, v4Ihl q * 4)
  else none

def quotedProtocol6 (q : List UInt8) : Option (Nat × Nat) :=
  if 40 ≤ q.length ∧ byteAt q 0 / 16 = 6 then quotedUpper q.length q (byteAt q 6) 40 else none

/-- RFC 8201 4: validation uses immutable fields and quoted transport data.
The Version is one of them: a quote of the other version names nothing. TTL, Hop Limit, header checksum, ECN, mutable options, and atomic IPv4 IDs
are deliberately not compared. A truncated quote can still validate and
update IPv6 PMTU even when its upper-layer protocol cannot be recovered.
The history keeps the first `quoteRoom` octets of each packet (`record`), so
the quote is compared over those octets too: a quote longer than an error
should carry (RFC 1812 4.3.2.3, RFC 4443 2.4(c)) is compared on the part the
history holds, as a conforming one is. -/
def quoteMatches (ipv6 : Bool) (quote : List UInt8) (sent : SentPacket) : Bool :=
  let q := quote.take (quoteRoom ipv6)
  sent.ipv6 == ipv6 &&
  if ipv6 then
    40 ≤ q.length && byteAt q 0 / 16 == 6 &&
      source6 q == source6 sent.bytes && destination6 q == destination6 sent.bytes &&
      payloadLength6 q == payloadLength6 sent.bytes && byteAt q 6 == byteAt sent.bytes 6 &&
      (match quotedProtocol6 q, quotedProtocol6 sent.bytes with
       | some (p, pos), some (original, start) =>
           p == original && q.drop pos == (sent.bytes.drop start).take (q.length - pos)
       | _, _ => true)
  else
    20 ≤ q.length && 5 ≤ v4Ihl q && v4Ihl q * 4 ≤ q.length && byteAt q 0 / 16 == 4 &&
      source4 q == source4 sent.bytes &&
      (destination4 q == destination4 sent.bytes ||
        ((options4 sent.bytes).filter sourceRoute).any (fun o =>
          (routeAddresses o).contains (destination4 q))) &&
      v4Protocol q == v4Protocol sent.bytes &&
      (v4DF sent.bytes || v4Identification q == v4Identification sent.bytes) &&
      q.drop (v4Ihl q * 4) == (payload4 sent.bytes).take (q.length - v4Ihl q * 4)

def Machine.pathEntry (s : Machine) (ipv6 : Bool) (src dst : List UInt8) (tos initial : Nat) : PathMtu :=
  (s.pathMtu.find? (·.on ipv6 src dst tos)).getD
    ⟨ipv6, src, dst, routeTos ipv6 tos, initial, none, none, none, none⟩

def Machine.putPath (s : Machine) (e : PathMtu) : List PathMtu :=
  s.pathMtu.filter (fun p => !p.on e.ipv6 e.source e.destination e.tos) ++ [e]

/-- RFC 1191 3 and RFC 8201 4: no error increases an estimate. An old
IPv4 router's zero MTU invokes the configured convergent search, with the
RFC 1191 5 plateau strategy as default. A below-minimum IPv6 report is
discarded, never clamped.

Which reports count. IPv6: one whose quote names a packet in the sent history
(RFC 8201 4: "Nodes should appropriately validate the payload of ICMPv6 PTB
messages to ensure these are received in response to transmitted traffic").
IPv4: every one whose quote holds an IPv4 header. RFC 1191 3: "When a host
receives a Datagram Too Big message, it MUST reduce its estimate of the PMTU
for the relevant path", with no exception for a datagram the host no longer
remembers. The quoted header names the path (RFC 792: the message carries the
"Internet Header + 64 bits of Original Data Datagram"); a quote without one
names none. When the history still holds the quoted datagram, its
destination and TOS as sent are the path's: a source-routed datagram is quoted
with a hop in its destination field, and the TOS octet can change in transit
(RFC 3168 5). -/
def receivedPmtu (cfg : Config) (s : Machine) (c : Control) : List PathMtu :=
  let q := errorQuote c
  let sent := s.sent.find? (quoteMatches c.ipv6 q)
  let active := if c.ipv6 then cfg.discover6 else cfg.discover4
  let tooBig := if c.ipv6 then byteAt c.bytes 0 == 2
    else byteAt c.bytes 0 == 3 && byteAt c.bytes 1 == 4
  let named := if c.ipv6 then sent.isSome else (quotedProtocol4 q).isSome
  if active && tooBig && named then
    let src := if c.ipv6 then source6 q else source4 q
    let dst := if c.ipv6 then destination6 q
      else (sent.map (fun p => destination4 p.bytes)).getD (destination4 q)
    let tos := if c.ipv6 then 0 else (sent.map (fun p => byteAt p.bytes 1)).getD (byteAt q 1)
    let first := if c.ipv6 then cfg.mtu6 else cfg.mtu4
    let e := s.pathEntry c.ipv6 src dst tos first
    let reported := if c.ipv6 then be32 c.bytes 4 else be16 c.bytes 6
    if c.ipv6 && reported < 1280 then s.pathMtu
    else
      let reduced := if reported = 0 then cfg.oldMtu e.mtu (v4TotalLength q) (v4Ihl q * 4)
        else max (if c.ipv6 then 1280 else 68) (min e.mtu reported)
      s.putPath { e with mtu := reduced, lastError := some s.now, probeMtu := none }
  else s.pathMtu

/-- An ICMP input can change only the fields below. In particular it cannot
alter the clock or reassembly state while processing a quote. -/
structure IcmpEffect where
  output : List Output := []
  outgoing : List IcmpOutgoing := []
  paths : Option (List PathMtu) := none
  routes : Option (List Route) := none
  failed : Option (List (Bool × List UInt8)) := none
  credit : Option Nat := none

def IcmpEffect.apply (e : IcmpEffect) (s : Machine) : Machine :=
  { s with
    received := s.received ++ e.output,
    icmpTransmitted := s.icmpTransmitted ++ e.outgoing,
    pathMtu := e.paths.getD s.pathMtu, routes := e.routes.getD s.routes,
    failed := e.failed.getD s.failed, errorCredit := e.credit.getD s.errorCredit }

def reportReceived (cfg : Config) (s : Machine) (c : Control) : IcmpEffect :=
  let q := errorQuote c
  let parsed := if c.ipv6 then quotedProtocol6 q else quotedProtocol4 q
  if c.ipv6 && cfg.discover6 && byteAt c.bytes 0 == 2 &&
      (be32 c.bytes 4 < 1280 || !s.sent.any (quoteMatches true q)) then {}
  else {
    paths := some (receivedPmtu cfg s c)
    output := ((receivedPmtu cfg s c).filter (fun e =>
      e.mtu < (s.knownMtu e.ipv6 e.source e.destination e.tos).getD
        (if e.ipv6 then cfg.mtu6 else cfg.mtu4))).map (fun e =>
          .pathMtuChanged e.ipv6 e.source e.destination e.tos e.mtu) ++
      (match parsed with
      | none => []
      | some (p, position) =>
          [.transportError ⟨c, p, q.take position, q.drop position,
            if c.ipv6 then .v6 (icmp6Message c.bytes) else .v4 (icmp4Message c.bytes)⟩]) }

def EchoSource6 (cfg : Config) (c : Control) (source : List UInt8) : Prop :=
  if multicast6 c.destination || cfg.anycast6 c.destination then
    source.length = 16 ∧ cfg.own6 source = true ∧ multicast6 source = false ∧
      cfg.anycast6 source = false ∧ unspecified6 source = false ∧ loopback6 source = false
  else source = c.destination

/-- RFC 792 and RFC 1122 3.2.2.6: identifier and sequence are preserved and
code is zero. "Data received in an ICMP Echo Request MUST be entirely included
in the resulting Echo Reply"; truncation is allowed only to a host that does
not fragment, and this engine fragments its ICMPv4 output, so the reply may be
fragmented and keeps the data whole up to the 65535-octet datagram (RFC 791
3.1, Total Length), after the complete reflected options. IPv6 data is always
intact. -/
def echoReply4 (_cfg : Config) (s : Machine) (c : Control) (source : List UInt8)
    (id sq : BitVec 16) (data : List UInt8) : IcmpOutgoing :=
  let opts := echoOptions4 s c source
  let room := 65535 - (20 + 4 * ((opts.length + 3) / 4) + 8)
  ⟨source, (returnRoute4 c).1, 0, s.ttl, opts, .v4 (.echoReply 0 id sq (data.take room)), true⟩

def echoReply6 (s : Machine) (c : Control) (source : List UInt8)
    (id sq : BitVec 16) (data : List UInt8) : IcmpOutgoing :=
  ⟨source, c.source, 0, s.hopLimit, [], .v6 (.echoReply 0 id sq data), true⟩

/-- Every accepted ICMP error is delivered independently of whether PMTU
processing changes an estimate. Unknown IPv6 error types take this same path.
Echo Replies go to the user interface; ND/MLD processing remains a separate
protocol service receiving the complete control. Address masks use static
configuration, the mandatory method of RFC 1122 3.2.2.9: this host does not
originate Address Mask Requests or Replies and silently ignores received mask
messages. Timestamp service is an RFC 1122 3.2.2.8 MAY and is not enabled here. -/
inductive IcmpAction (cfg : Config) (s : Machine) (c : Control) : IcmpEffect → Prop where
  | echo4 (code id sq data source) (family : c.ipv6 = false)
      (message : icmp4Message c.bytes = .echo code id sq data)
      (specific : c.specDest = some source) (replyable : singleHost4 cfg c.source = true) :
      IcmpAction cfg s c { outgoing := [echoReply4 cfg s c source id sq data] }
  | echo4Group (code id sq data) (family : c.ipv6 = false)
      (message : icmp4Message c.bytes = .echo code id sq data)
      (group : (broadcastTo4 cfg c.destination || multicast4 c.destination) = true) :
      IcmpAction cfg s c {}
  | echo6 (code id sq data source) (family : c.ipv6 = true)
      (message : icmp6Message c.bytes = .echoRequest code id sq data)
      (sourceValid : EchoSource6 cfg c source)
      (replyable : unspecified6 c.source = false ∧ loopback6 c.source = false) :
      IcmpAction cfg s c { outgoing := [echoReply6 s c source id sq data] }
  | echo4NoDestination (code id sq data) (family : c.ipv6 = false)
      (message : icmp4Message c.bytes = .echo code id sq data)
      (invalid : singleHost4 cfg c.source = false) :
      IcmpAction cfg s c {}
  | echo6NoDestination (code id sq data) (family : c.ipv6 = true)
      (message : icmp6Message c.bytes = .echoRequest code id sq data)
      (invalid : unspecified6 c.source = true ∨ loopback6 c.source = true) :
      IcmpAction cfg s c {}
  | error4 (family : c.ipv6 = false)
      (kind : byteAt c.bytes 0 = 3 ∨ byteAt c.bytes 0 = 11 ∨ byteAt c.bytes 0 = 12) :
      IcmpAction cfg s c (reportReceived cfg s c)
  | error6 (family : c.ipv6 = true) (kind : byteAt c.bytes 0 < 128) :
      IcmpAction cfg s c (reportReceived cfg s c)
  | redirect4 (code gateway q) (family : c.ipv6 = false)
      (message : icmp4Message c.bytes = .redirect code gateway q)
      (known : code.toNat ≤ 3) (complete : quotedProtocol4 q ≠ none)
      (valid : RedirectValid cfg s false c.source (destination4 q)
        (if code.toNat ≥ 2 then some (byteAt q 1) else none) (natBytes 4 gateway.toNat)) :
      IcmpAction cfg s c
        { paths := some (s.redirect false c.source (destination4 q)
            (if code.toNat ≥ 2 then some (byteAt q 1) else none) (natBytes 4 gateway.toNat)).pathMtu
          output := (s.redirect false c.source (destination4 q)
            (if code.toNat ≥ 2 then some (byteAt q 1) else none) (natBytes 4 gateway.toNat)).received.drop
              s.received.length
          routes := some (s.redirect false c.source (destination4 q)
            (if code.toNat ≥ 2 then some (byteAt q 1) else none) (natBytes 4 gateway.toNat)).routes
          failed := some (s.failed.filter (· != (false, c.source))) }
  | redirect4Bad (code gateway q) (family : c.ipv6 = false)
      (message : icmp4Message c.bytes = .redirect code gateway q)
      (bad : 3 < code.toNat ∨ quotedProtocol4 q = none ∨
        ¬ RedirectValid cfg s false c.source (destination4 q)
          (if code.toNat ≥ 2 then some (byteAt q 1) else none) (natBytes 4 gateway.toNat)) :
      IcmpAction cfg s c {}
  | user4 (family : c.ipv6 = false) (kind : byteAt c.bytes 0 = 0 ∨ byteAt c.bytes 0 = 14) :
      IcmpAction cfg s c { output := [.icmpUser c (.v4 (icmp4Message c.bytes))] }
  | user6 (family : c.ipv6 = true) (kind : byteAt c.bytes 0 = 129) :
      IcmpAction cfg s c { output := [.icmpUser c (.v6 (icmp6Message c.bytes))] }
  | service4 (family : c.ipv6 = false) (kind : byteAt c.bytes 0 = 17 ∨ byteAt c.bytes 0 = 18) :
      IcmpAction cfg s c {}
  | service6 (family : c.ipv6 = true)
      (kind : byteAt c.bytes 0 = 130 ∨ byteAt c.bytes 0 = 131 ∨
        byteAt c.bytes 0 = 132 ∨ byteAt c.bytes 0 = 143) :
      IcmpAction cfg s c { output := [.icmp c] }
  | timestampDisabled (family : c.ipv6 = false) (kind : byteAt c.bytes 0 = 13) :
      IcmpAction cfg s c {}

def ErrorSource (cfg : Config) (r : Report) (source : List UInt8) : Prop :=
  if r.ipv6 then
    source.length = 16 ∧ cfg.own6 source = true ∧ multicast6 source = false ∧
      cfg.anycast6 source = false ∧ unspecified6 source = false ∧ loopback6 source = false ∧
      (cfg.own6 (destination6 r.invoking) = true ∧
        cfg.anycast6 (destination6 r.invoking) = false → source = destination6 r.invoking)
  else source.length = 4 ∧ cfg.local4 source = true ∧ singleHost4 cfg source = true

/-- The only error reports admitted here are produced by an IP cause or by
the transport Port Unreachable command below. IPv4 quotes the complete header
and at least the first eight available data octets; every choice of additional
available octets is permitted. IPv6 uses every octet fitting the minimum MTU.
Unused fields are not semantic fields and are zeroed by the protocol encoder. -/
def errorMessage (r : Report) (quote : List UInt8) : IcmpMessage :=
  if r.ipv6 then
    .v6 (match r.kind with
      | 1 => .destinationUnreachable (BitVec.ofNat 8 r.code) quote
      | 2 => .packetTooBig (BitVec.ofNat 32 r.pointer) quote
      | 3 => .timeExceeded (BitVec.ofNat 8 r.code) quote
      | _ => .parameterProblem (BitVec.ofNat 8 r.code) (BitVec.ofNat 32 r.pointer) quote)
  else
    .v4 (match r.kind with
      | 3 => .destinationUnreachable (BitVec.ofNat 8 r.code)
          (if r.code = 4 then some (BitVec.ofNat 16 r.pointer) else none) quote
      | 11 => .timeExceeded (BitVec.ofNat 8 r.code) quote
      | _ => .parameterProblem (BitVec.ofNat 8 r.code) (BitVec.ofNat 8 r.pointer) quote)

/-- The message of a `problem6` report: the Pointer field is the walk's
pointer in 32 bits (RFC 4443 3.4), whether or not the report reduced it. -/
theorem errorMessage_problem6 (p : List UInt8) (limit code pointer : Nat)
    (quote : List UInt8) :
    errorMessage (problem6 p limit code pointer) quote =
      .v6 (.parameterProblem (BitVec.ofNat 8 code) (BitVec.ofNat 32 pointer) quote) := by
  have h : BitVec.ofNat 32 (pointer % 2 ^ 32) = BitVec.ofNat 32 pointer :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [← h]
  rfl

inductive ErrorAction (cfg : Config) (s : Machine) (r : Report) : IcmpEffect → Prop where
  | send (source quote) (sourceValid : ErrorSource cfg r source)
      (enabled : r.ipv6 = true ∧ r.kind = 1 → cfg.unreachable6 = true)
      (credit : r.ipv6 = true → 1000 ≤ s.errorCredit)
      (quoted : if r.ipv6 then quote = r.invoking.take 1232 else
        quote <+: r.invoking ∧ min r.invoking.length (v4Ihl r.invoking * 4 + 8) ≤ quote.length)
      (bounded : if r.ipv6 then True else 20 + 8 + quote.length ≤ 65535) :
      ErrorAction cfg s r
        { outgoing := [⟨source, if r.ipv6 then source6 r.invoking else source4 r.invoking,
            0, if r.ipv6 then s.hopLimit else s.ttl, [], errorMessage r quote, !r.ipv6⟩]
          credit := if r.ipv6 then some (s.errorCredit - 1000) else none }
  | limited (family : r.ipv6 = true) (credit : s.errorCredit < 1000) :
      ErrorAction cfg s r {}
  | disabled (family : r.ipv6 = true) (kind : r.kind = 1) (disabled : cfg.unreachable6 = false) :
      ErrorAction cfg s r {}
  | noSource (absent : ∀ source, ¬ ErrorSource cfg r source) :
      ErrorAction cfg s r {}

inductive IcmpDrain (cfg : Config) : Machine → Machine → Prop where
  | done (s) (controls : s.controls = []) (errors : s.errors = []) : IcmpDrain cfg s s
  | control (s after c rest effect) (head : s.controls = c :: rest)
      (action : IcmpAction cfg s c effect)
      (drain : IcmpDrain cfg (effect.apply { s with controls := rest }) after) :
      IcmpDrain cfg s after
  | error (s after r rest effect) (head : s.errors = r :: rest)
      (action : ErrorAction cfg s r effect)
      (drain : IcmpDrain cfg (effect.apply { s with errors := rest }) after) :
      IcmpDrain cfg s after

/-! ## Protocol encoder adapter

`IcmpEncoded` is the semantic adapter contract at the retained octet boundary,
not a serializer. It uses the protocol message interpretations above, preserves
the complete semantic body, and fixes the checksum and sender-only reserved
fields as the protocol encoder contracts do. `emitIcmp` below consumes exactly
the head message and chooses a next hop through the ordinary route relation.
The driver must service this queue; it cannot turn successful origination into
a dropped report. A missing route produces an explicit delivery failure.
-/

def IcmpOutgoing.ipv6 (o : IcmpOutgoing) : Bool :=
  match o.message with | .v4 _ => false | .v6 _ => true

def IcmpOutgoing.error6 (o : IcmpOutgoing) : Bool :=
  match o.message with
  | .v6 (.destinationUnreachable ..) | .v6 (.packetTooBig ..) | .v6 (.timeExceeded ..)
  | .v6 (.parameterProblem ..) | .v6 (.otherError ..) => true
  | _ => false

/-- RFC 791 3.1: the first hop of a Strict Source Route is directly
reachable. Ordinary default routing cannot silently turn it into a loose
route. The recorded return route is subject to the same rule. -/
def IcmpRoute (cfg : Config) (s : Machine) (o : IcmpOutgoing)
    (hop : List UInt8) (routes : List Route) : Prop :=
  NextHop cfg s o.ipv6 o.source o.destination o.tos hop routes ∧
  (o.ipv6 = false ∧ (optionList 40 o.options).any (fun p => byteAt p 0 == 137) = true →
    reachable4 cfg o.source o.destination = true) ∧
  (o.ipv6 = false → thisNetwork4 o.destination = false ∧ loopback4 o.destination = false)

def IcmpOutgoing.request (o : IcmpOutgoing) (payload : List UInt8) : Send :=
  { ipv6 := o.ipv6, source := o.source, destination := o.destination
    protocol := if o.ipv6 then 58 else 1
    tos := o.tos, hopLimit := some o.hopLimit, dontFragment := false
    options := o.options, payload := payload, receiverLimit := some 65535 }

def IcmpEncoded (o : IcmpOutgoing) (payload : List UInt8) : Prop :=
  8 ≤ payload.length ∧
  (match o.message with
   | .v4 message => icmp4Message payload = message
   | .v6 message => icmp6Message payload = message) ∧
  let c : Control := ⟨o.ipv6, o.source, o.destination, o.hopLimit, false, [], none, payload⟩
  let zero : Control := { c with bytes := overwrite payload 2 [0, 0] }
  be16 payload 2 = Wire.internetChecksum (toWire zero.checksumBytes) ∧
  (if o.ipv6 then
    (byteAt payload 0 = 2 → byteAt payload 1 = 0) ∧
    (byteAt payload 0 = 1 ∨ byteAt payload 0 = 3 → be32 payload 4 = 0)
   else
    (byteAt payload 0 = 3 →
      if byteAt payload 1 = 4 then be16 payload 4 = 0 else be32 payload 4 = 0) ∧
    (byteAt payload 0 = 11 → be32 payload 4 = 0) ∧
    (byteAt payload 0 = 12 → slice payload 5 3 = [0, 0, 0]))

/-- RFC 791 3.1 and 3.2 source fragmentation: one fresh Identification,
Don't Fragment clear, eight-octet offsets, identical data, and only copied
options in noninitial fragments. This permits all valid partitions and
includes the case where a mandatory ICMP quote is larger than the path MTU.
Each header carries the checksum a sender computes, with the field zeroed
(RFC 791 3.1; RFC 1624 3: verification alone also accepts the all-ones
form of zero, which a sender does not generate), as `Emits4` asks of a whole
datagram. Each header's option area is one a sender may write, as
`SendOptions4` asks of a whole datagram's: RFC 791 3.1, an option is a type
octet alone or a type, a length and data, and "The padding is zero"; 3.2,
a fragment carries the original options or the copied ones. The options are
fixed as `optionList` reads them; this fixes the octets around them, not
where No Operation or padding go. -/
def Fragments4 (cfg : Config) (s : Machine) (req : Send) (id : Nat)
    (packets : List (List UInt8)) : Prop :=
  id < 65536 ∧ packets ≠ [] ∧
  (∀ e ∈ s.recent, e.1 = Key.v4 req.source req.destination req.protocol id → e.2 ≤ s.now) ∧
  (∀ p ∈ packets,
    WellFormed4 p ∧ p.length = v4TotalLength p ∧
    header4 p = FictionetSpec.Ip.withChecksum (header4 p) 10 ∧
    p.length ≤ emtuS4 cfg s req.source req.destination req.tos ∧
    source4 p = req.source ∧ destination4 p = req.destination ∧
    v4Protocol p = req.protocol ∧ byteAt p 1 = req.tos ∧
    v4Ttl p = req.hopLimit.getD s.ttl ∧ v4Identification p = id ∧
    v4DF p = false ∧ byteAt p 6 / 128 = 0 ∧
    (let original := optionList 40 (originOptions4 s req)
     options4 p = if v4FragmentOffset p = 0 then original
       else original.filter (fun o => byteAt o 0 / 128 == 1)) ∧
    (∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError ((header4 p).drop 20) e true) ∧
    let f := piece4 p
    f.finish ≤ req.payload.length ∧ (f.more = true ↔ f.finish < req.payload.length) ∧
    (f.more = true → f.bytes.length % 8 = 0) ∧ 0 < f.bytes.length) ∧
  packets.Pairwise (fun a b => (piece4 a).finish ≤ (piece4 b).start ∨
    (piece4 b).finish ≤ (piece4 a).start) ∧
  Reassembles (packets.map piece4) req.payload.length req.payload

/-- The fragments after the first of RFC 791 3.2's procedure, from `start`,
each as (header length, data start, data finish): the rest goes whole when
it fits in `lastRoom` octets after a later header of `later` octets, else a
piece of `step` octets (that room cut to a multiple of eight) is cut off and
the procedure repeats on the rest. -/
def planRest4 (later lastRoom step length start : Nat) : List (Nat × Nat × Nat) :=
  if _fits : length - start ≤ lastRoom then [(later, start, length)]
  else if _none : step = 0 then []
  else (later, start, start + step) :: planRest4 later lastRoom step length (start + step)
termination_by length - start

/-- RFC 791 3.2's fragmentation procedure for `length` data octets within
`emtu`, with a first header of `first` octets and later ones of `later`
octets, each fragment as (header length, data start, data finish): one
fragment when the data fits after the first header; else the first fills
that room cut to a multiple of eight ("NFB <- (MTU-IHL*4)/8", "Total Length
<- (IHL*4)+(NFB*8)") under the original header ("Copy the original internet
header"), and the rest is cut by `planRest4` under later headers. -/
def plan4 (emtu first later length : Nat) : List (Nat × Nat × Nat) :=
  if length ≤ emtu - first then [(first, 0, length)]
  else (first, 0, (emtu - first) / 8 * 8) ::
    planRest4 later (emtu - later) ((emtu - later) / 8 * 8) length ((emtu - first) / 8 * 8)

/-- The options a noninitial fragment carries: those of the first fragment
with the copied flag set, in order (RFC 791 3.1: "the copied flag indicates
that this option is copied into all fragments on fragmentation"). -/
def copiedOptions4 (s : Machine) (req : Send) : List UInt8 :=
  ((optionList 40 (originOptions4 s req)).filter (fun o => byteAt o 0 / 128 == 1)).flatten

/-- The fragments this host cuts a request's `length` data octets into: RFC
791 3.2's procedure (`plan4`) at EMTU_S, the first fragment's header the
original one with every option, the later ones with the copied options,
padded (RFC 791 3.1, 3.2: "Selectively copy the internet header (some
options are not copied, see option definitions)"). `Fragments4` admits every
valid partition and header; the engine's choice is this one. -/
def fragmentPlan4 (cfg : Config) (s : Machine) (req : Send) (length : Nat) :
    List (Nat × Nat × Nat) :=
  plan4 (emtuS4 cfg s req.source req.destination req.tos) (20 + (originOptions4 s req).length)
    (20 + 4 * (((copiedOptions4 s req).length + 3) / 4)) length

/-- The host can cut a request into `fragmentPlan4`'s fragments and queue
them: the room after the first and after a later header at EMTU_S holds at
least eight octets, the least a fragment that is not the last carries (RFC
791 3.2), and the plan has no more fragments than the transmit queue has
rows, so it fits once the queue drains. -/
def Plannable4 (cfg : Config) (s : Machine) (req : Send) : Prop :=
  8 ≤ (emtuS4 cfg s req.source req.destination req.tos - (20 + (originOptions4 s req).length)) /
    8 * 8 ∧
  8 ≤ (emtuS4 cfg s req.source req.destination req.tos -
    (20 + 4 * (((copiedOptions4 s req).length + 3) / 4))) / 8 * 8 ∧
  (fragmentPlan4 cfg s req req.payload.length).length ≤ cfg.transmittedRows

/-- A request the host can send in fragments (`Transition.sendFragments4`):
IPv4 with Don't Fragment clear, sendable but for its size (`Sendable4` with
the path's estimate at the largest datagram), and `Plannable4`. Such a
request is never refused (`Transition.refuse`): when its fragments do not
fit, it waits. One whose plan has more fragments than the transmit queue has
rows can never go and is refused (RFC 1122 3.4: SEND may return an error). -/
def Fragmentable4 (cfg : Config) (s : Machine) (req : Send) : Prop :=
  req.ipv6 = false ∧ req.dontFragment = false ∧
  Sendable4 cfg (s.setPathMtu false req.source req.destination req.tos 65535) req ∧
  Plannable4 cfg s req

/-- RFC 8200 4.5 at the source: the Per-Fragment headers a request brings at
the front of its payload, "all headers up to and including the Routing
header if present, else the Hop-by-Hop Options header if present, else no
extension headers". The walk from Next Header `nh` at payload offset `pos`
passes Hop-by-Hop (at offset 0 only), Destination Options and Routing headers, each
8 + 8 * Hdr Ext Len octets (4.3, 4.4, 4.6); `finish` is the offset after the
last Routing or Hop-by-Hop header met and `field` the offset of that header,
whose Next Header the fragments change to 44. `none` when a header runs past
the payload or a Hop-by-Hop header is not first (4.1). -/
def perFragment6 (p : List UInt8) : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, nh, pos, finish, field =>
    if nh = 0 ∧ pos ≠ 0 then none
    else if ¬ (nh = 0 ∨ nh = 43 ∨ nh = 60) then some (finish, field)
    else if p.length < pos + 2 then none
    else if p.length < pos + (8 + 8 * byteAt p (pos + 1)) then none
    else perFragment6 p fuel (byteAt p pos) (pos + (8 + 8 * byteAt p (pos + 1)))
      (if nh = 60 then finish else pos + (8 + 8 * byteAt p (pos + 1)))
      (if nh = 60 then field else pos)

/-- The Per-Fragment headers of a request: their length and the offset of
the last of them, both 0 when there are none. -/
def split6 (req : Send) : Option (Nat × Nat) :=
  perFragment6 req.payload (req.payload.length + 1) req.protocol 0 0 0

/-- RFC 6980 5: "Nodes MUST NOT employ IPv6 fragmentation for sending" a
Neighbor Solicitation, Neighbor Advertisement, Router Solicitation, Router
Advertisement, Redirect (types 133 to 137) or Certification Path
Solicitation (148), behind whatever extension headers the request brings. -/
def neighborMessage6 (req : Send) : Bool :=
  match quotedUpper (req.payload.length + 1) req.payload req.protocol 0 with
  | some (nh, pos) =>
    nh == 58 && ((133 ≤ byteAt req.payload pos && byteAt req.payload pos ≤ 137) ||
      byteAt req.payload pos == 148)
  | none => false

/-- RFC 8200 4.5: the engine's fragments of the `length` octets after
`headers` octets of Per-Fragment headers at EMTU_S `emtu`, as few as there
can be, as (start, finish) of each. A fragment that is not the last carries
the largest multiple of eight that fits after the IPv6 header, the
Per-Fragment headers and the Fragment header; the last carries the rest, up
to all that fits. -/
def fragmentPlan6 (emtu headers length : Nat) : List (Nat × Nat) :=
  let room := emtu - 48 - headers
  let chunk := room / 8 * 8
  let count := if length ≤ room then 1 else 1 + (length - room + (chunk - 1)) / chunk
  (List.range count).map (fun i => (i * chunk, if i + 1 = count then length else (i + 1) * chunk))

/-- A request the host can send in fragments (`Transition.sendFragments6`):
IPv6, too large for EMTU_S whole, sendable but for its size (`Sendable6`
with the path at 65,575 octets), no Neighbor Discovery message (RFC 6980 5),
over 1,500 octets only when the receiver takes it (RFC 8200 5), no Jumbo
option of its own, at most 65,535 octets and no Fragment header of its own
(`Fragments6`), and the engine's plan exists: its Per-Fragment headers
(`split6`), some octets after them, a fragment that is not the last holds
eight octets or more, the first fragment holds every header through the
upper-layer header (RFC 7112 5, the receiver's `firstHeaderEnd`), and the
plan has no more fragments than the transmit queue has rows. Such a request
is never refused (`Transition.refuse`): when its fragments do not fit, it
waits. -/
def Fragmentable6 (cfg : Config) (s : Machine) (req : Send) : Prop :=
  req.ipv6 = true ∧
  emtuS6 cfg s req.source req.destination < 40 + req.payload.length ∧
  Sendable6 cfg (s.setPathMtu true req.source req.destination req.tos 65575) req ∧
  neighborMessage6 req = false ∧
  (1500 < 40 + req.payload.length → 40 + req.payload.length ≤ req.receiverLimit.getD 1500) ∧
  (req.protocol = 0 → jumboFieldFrom req.payload req.payload.length 2
    (8 + 8 * byteAt req.payload 1) = none) ∧
  req.payload.length ≤ 65535 ∧
  FictionetSpec.Ip.chainHasFragment req.protocol req.payload = false ∧
  ∃ k f, split6 req = some (k, f) ∧
    48 + k < emtuS6 cfg s req.source req.destination ∧ k < req.payload.length ∧
    8 ≤ (emtuS6 cfg s req.source req.destination - 48 - k) / 8 * 8 ∧
    (firstHeaderEnd cfg req.payload
      (k + ((fragmentPlan6 (emtuS6 cfg s req.source req.destination) k
        (req.payload.length - k)).head?.map Prod.snd).getD 0)
      (k + ((fragmentPlan6 (emtuS6 cfg s req.source req.destination) k
        (req.payload.length - k)).head?.map Prod.snd).getD 0 + 1)
      (if k = 0 then req.protocol else byteAt req.payload f) k).isSome ∧
    (fragmentPlan6 (emtuS6 cfg s req.source req.destination) k
      (req.payload.length - k)).length ≤ cfg.transmittedRows

/-- The source fragmenter's contract (RFC 8200 4.5). The request's
Per-Fragment headers (`split6`, `k` octets, the last at `f`) repeat in every
fragment after the IPv6 header, "with the Next Header field of the last
header of the Per-Fragment headers changed to 44"; then the Fragment header,
naming the header that followed them, with the offset, the M flag and the
Identification; then the fragment's octets of what follows the Per-Fragment
headers. Offsets cover those octets without overlap, all fragments but the
last have a multiple of eight octets, every fragment fits EMTU_S, and the
first holds every header through the upper-layer header (RFC 7112 5, the
receiver's `headersIncluded`). The request has no Fragment header of its own.
Every fragment carries the same Flow Label: its Per-Fragment headers are the
original packet's, with only the Payload Length and the last Next Header
changed (RFC 8200 4.5), and one flow has one label (RFC 6437 2).
The same 32-bit Identification cannot be reused for the same source and
destination during the configured maximum lifetime. This relation permits
every legal choice of fragment sizes; the transitions name the engine's
(`fragmentPlan6`). -/
def Fragments6 (cfg : Config) (s : Machine) (req : Send) (id : Nat)
    (packets : List (List UInt8)) : Prop :=
  req.payload.length ≤ 65535 ∧
  (req.protocol = 0 → jumboFieldFrom req.payload req.payload.length 2
    (8 + 8 * byteAt req.payload 1) = none) ∧
  id < 2 ^ 32 ∧ packets ≠ [] ∧
  (∀ p ∈ packets, ∀ q ∈ packets,
    FictionetSpec.Ip.v6FlowLabel p = FictionetSpec.Ip.v6FlowLabel q) ∧
  (∀ e ∈ s.recent, e.1 = Key.v6 req.source req.destination id → e.2 ≤ s.now) ∧
  FictionetSpec.Ip.chainHasFragment req.protocol req.payload = false ∧
  ∃ k f, split6 req = some (k, f) ∧
  (∀ p ∈ packets,
    48 + k ≤ p.length ∧ p.length ≤ emtuS6 cfg s req.source req.destination ∧
    byteAt p 0 / 16 = 6 ∧ byteAt p 0 % 16 * 16 + byteAt p 1 / 16 = req.tos ∧
    source6 p = req.source ∧ destination6 p = req.destination ∧
    byteAt p 6 = (if k = 0 then 44 else req.protocol) ∧
    byteAt p 7 = req.hopLimit.getD s.hopLimit ∧
    slice p 40 k = (req.payload.take k).set f 44 ∧
    payloadLength6 p = p.length - 40 ∧
    fragNext p (40 + k) = (if k = 0 then req.protocol else byteAt req.payload f) ∧
    byteAt p (41 + k) = 0 ∧ be16 p (42 + k) % 8 / 2 = 0 ∧ fragId p (40 + k) = id ∧
    let g := piece6 p p.length (40 + k)
    g.finish ≤ req.payload.length - k ∧ (g.more = true ↔ g.finish < req.payload.length - k) ∧
    (g.more = true → g.bytes.length % 8 = 0) ∧ 0 < g.bytes.length ∧
    (g.start = 0 → headersIncluded cfg p p.length (40 + k) = true)) ∧
  packets.Pairwise (fun a b =>
    (piece6 a a.length (40 + k)).finish ≤ (piece6 b b.length (40 + k)).start ∨
    (piece6 b b.length (40 + k)).finish ≤ (piece6 a a.length (40 + k)).start) ∧
  Reassembles (packets.map (fun p => piece6 p p.length (40 + k))) (req.payload.length - k)
    (req.payload.drop k)

/-- The engine's choice among `Fragments6`: the fragments in `fragmentPlan6`'s
order and sizes (RFC 8200 4.5 gives the procedure; one plan, no search). -/
def Planned6 (cfg : Config) (s : Machine) (req : Send) (packets : List (List UInt8)) : Prop :=
  ∀ k f, split6 req = some (k, f) →
    packets.map (fun p => ((piece6 p p.length (40 + k)).start, (piece6 p p.length (40 + k)).finish)) =
      fragmentPlan6 (emtuS6 cfg s req.source req.destination) k (req.payload.length - k)

/-- PMTU probes are permitted choices. The mandatory lower bound is per
destination for IPv4 and per path for IPv6. The additional configured interval
keeps all attempts infrequent, including unsuccessful ones (RFC 1191 3;
RFC 8201 4). A confirmed success, not an arbitrary setting command, raises the
estimate. -/
def ProbeAllowed (cfg : Config) (s : Machine) (ipv6 : Bool) (src dst : List UInt8)
    (tos : Nat) : Prop :=
  (if ipv6 then cfg.discover6 else cfg.discover4) = true ∧
  ∀ e ∈ s.pathMtu,
    (if ipv6 then e.on true src dst tos = true else e.ipv6 = false ∧ e.destination = dst) →
    (∀ t, e.lastError = some t → t + 300000 ≤ s.now) ∧
    (∀ t, e.lastProbe = some t → t + cfg.probeInterval ≤ s.now) ∧
    (ipv6 = false → ∀ t, e.lastIncrease = some t → t + 60000 ≤ s.now)

def probeEntry (cfg : Config) (s : Machine) (req : Send) (mtu : Nat) : PathMtu :=
  let e := s.pathEntry req.ipv6 req.source req.destination req.tos
    (if req.ipv6 then cfg.mtu6 else cfg.mtu4)
  { e with lastProbe := some s.now, probeMtu := some mtu }

/-- A probe of size `mtu` is a packet of exactly `mtu` octets on the wire
(RFC 1191 3, RFC 8201 4), as `Emits4` and `Emits6` lay it out: for IPv6 that
counts the Jumbo Hop-by-Hop header a send inserts (RFC 2675 2-3,
`sendPayloadLength6`). -/
def ProbeSendable (cfg : Config) (s : Machine) (req : Send) (mtu : Nat) : Prop :=
  ProbeAllowed cfg s req.ipv6 req.source req.destination req.tos ∧
  mtu ≤ (if req.ipv6 then cfg.mtu6 else cfg.mtu4) ∧
  (s.pathEntry req.ipv6 req.source req.destination req.tos
    (if req.ipv6 then cfg.mtu6 else cfg.mtu4)).mtu < mtu ∧
  (if req.ipv6 then
    Sendable6 cfg (s.setPathMtu true req.source req.destination req.tos mtu) req ∧
      mtu = 40 + sendPayloadLength6 req
   else
    Sendable4 cfg (s.setPathMtu false req.source req.destination req.tos mtu) req ∧
      req.dontFragment = true ∧ mtu = 20 + 4 * ((req.options.length + 3) / 4) + req.payload.length)

def ProbeSucceeded (cfg : Config) (s : Machine) (ipv6 : Bool) (src dst : List UInt8)
    (tos mtu : Nat) : Prop :=
  PathMtuValid cfg ipv6 mtu ∧
  ∃ e ∈ s.pathMtu, e.on ipv6 src dst tos = true ∧ e.probeMtu = some mtu ∧
    e.mtu < mtu ∧ ProbeAllowed cfg { s with pathMtu := s.pathMtu.map (fun p =>
      if p.on ipv6 src dst tos then { p with lastProbe := none } else p) }
      ipv6 src dst tos

def Machine.probeSucceeded (s : Machine) (ipv6 : Bool) (src dst : List UInt8)
    (tos mtu : Nat) : Machine :=
  { s with
    received := s.received ++ [.pathMtuChanged ipv6 src dst (routeTos ipv6 tos) mtu]
    pathMtu := s.pathMtu.map (fun e =>
      if e.on ipv6 src dst tos then
        { e with mtu := mtu, lastIncrease := some s.now, probeMtu := none } else e) }

/-! ## The engine -/

inductive Message where
  | packet4 (bytes : List UInt8) (link : LinkCast)
  | packet6 (bytes : List UInt8) (linkMulticast : Bool)
  | linkFailure (report : StackBoundary.LinkFailure)
  | tick (now : Nat)
  | send (request : Send)
  /-- Send the oldest waiting ICMP message. The encoded body, the
  Identification and the fragment partition are the engine's choices, so
  they are not part of the request; the transitions bind them. -/
  | emitIcmp
  | probe (request : Send) (mtu : Nat)
  /-- The transport reports a port with no listener. The packet and link
  metadata are the original receive event, never a newly manufactured quote. -/
  | portUnreachable4 (packet : List UInt8) (link : LinkCast)
  | portUnreachable6 (packet : List UInt8) (linkGroup : Bool)
  /-- The transport consumed this delivery without an ICMP error. -/
  | releaseDelivery (delivery : Delivery)
  | setTtl (value : Nat)
  | setHopLimit (value : Nat)
  /-- RFC 1122 3.4: GET_MAXSIZES(local, remote, TOS), for either family. -/
  | maxSizes (source destination : List UInt8) (tos : Nat) (ipv6 : Bool)
  /-- Confirmed delivery of a previously emitted PMTU probe. The transport
  supplies positive delivery evidence; a Packet Too Big is never such evidence. -/
  | probeSucceeded (ipv6 : Bool) (source destination : List UInt8) (tos mtu : Nat)
  /-- RFC 1122 3.4: GET_SRCADDR(remote, TOS). -/
  | sourceFor (remote : List UInt8) (tos : Nat) (ipv6 : Bool)
  /-- A Redirect from a trusted protocol service, after that service's
  message validity checks (RFC 1122 3.2.2.2; RFC 4861 8.1). IPv4 ICMP receipt
  also processes Redirects directly through `IcmpAction.redirect4`. -/
  | redirect (ipv6 : Bool) (sender destination : List UInt8) (tos : Option Nat)
      (gateway : List UInt8)
  /-- RFC 1122 3.4: ADVISE_DELIVPROB(sense, local, remote, TOS), positive or
  negative advice about the path to `remote` (3.3.1.4). -/
  | advise (ipv6 positive : Bool) (localAddress remote : List UInt8) (tos : Nat)
  | takeReceived
  | takeTransmitted

inductive Transition (cfg : Config) : Machine → Message → Machine → Prop where
  | packet4 (s middle s' p b) (receive : Receive4 cfg s p b middle)
      (handled : IcmpDrain cfg middle s') :
      Transition cfg s (.packet4 p b) s'
  | malformed6 (s p lm) (bad : ¬ WellFormed6 p) :
      Transition cfg s (.packet6 p lm) (s.drop .header p)
  | misaddressed6 (s p lm) (ok : WellFormed6 p) (bad : ¬ Addressed6 cfg p) :
      Transition cfg s (.packet6 p lm) (s.drop .address p)
  | packet6 (s middle s' p lm) (ok : WellFormed6 p) (addressed : Addressed6 cfg p)
      (receive : Receive6 cfg s p (40 + payloadLength6 p) (byteAt p 6) 40 6 true lm false middle)
      (handled : IcmpDrain cfg middle s') :
      Transition cfg s (.packet6 p lm) s'
  /-- Time never runs backwards. -/
  | tick (s after now) (later : s.now ≤ now) (handled : IcmpDrain cfg (s.tick cfg now) after) :
      Transition cfg s (.tick now) after
  /-- Time is never refused. When no result of the ordinary tick fits the
  storage budget and the tables, the clock still moves and everything due is released, with
  no output (`Machine.expire`). Otherwise a full engine could never reach the
  moment at which its held state expires, and would stay full for good. What
  is not queued is a Time Exceeded report, which is never guaranteed ("there
  are still no guarantees that a datagram will be delivered or a control
  message will be returned", RFC 792; "should be sent", RFC 8200 4.5; RFC 1122
  3.2.2.3 names "a shortage of reassembly buffers or other resources"), and
  the Path MTU aging notice, a recommendation (RFC 1191 6.3). -/
  | tickFull (s now) (later : s.now ≤ now)
      (full : ¬ ∃ after, IcmpDrain cfg (s.tick cfg now) after ∧ after.Fits cfg) :
      Transition cfg s (.tick now) (s.expire cfg now)
  /-- A finished IPv4 datagram the host has no room for. Some reassembly the
  RFCs allow (`Reassembles`, `ReassemblyEcn`) has a result whose handling
  fits no budget or table, so the host discards the datagram and frees its
  reassembly resources: RFC 791 3.2 step (16) frees them, and RFC 1122
  3.2.2.3 names "a shortage of reassembly buffers or other resources" as a
  reason to discard. No ICMP error, as for `Receive4.full`. The successor
  only removes a reassembly, so it fits whenever the state before did. -/
  | finishFull4 (s middle p b g n z out code) (ok : WellFormed4 p)
      (addressed : Addressed4 cfg p b) (clean : Clean4 p)
      (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
      (shape : Shaped4 (piece4 p) g) (fits : 20 + g.finish ≤ limit4 cfg)
      (room : Available cfg s (key4 p))
      (ends : ∀ r, s.lookup (key4 p) = some r → EndFits r.fragments r.last g)
      (done : Finished (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)) n z)
      (sized : z.header.length + n ≤ limit4 cfg)
      (reassembled : Reassembles
        (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)).fragments n out)
      (ecn : ReassemblyEcn
        (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)).fragments code)
      (dispatch : Dispatch4 cfg (reassembledEcn4 z.header n code) out true z.reportable
        z.invoking (s.put (key4 p) none) middle)
      (full : ¬ ∃ after, IcmpDrain cfg middle after ∧ after.Fits cfg) :
      Transition cfg s (.packet4 p b) ((s.put (key4 p) none).drop .capacity p)
  | portUnreachable4 (s after p b d i) (valid : WellFormed4 p ∧ Addressed4 cfg p b)
      (context : s.delivered[i]? = some d ∧ d.ipv6 = false ∧ d.invoking = datagram4 p)
      (handled : IcmpDrain cfg
        ((s.forgetDelivery i).report d.reportable ⟨false, 3, 3, 0, d.invoking⟩) after) :
      Transition cfg s (.portUnreachable4 p b) after
  | portUnreachable6 (s after p lm d i) (valid : WellFormed6 p ∧ Addressed6 cfg p)
      (context : s.delivered[i]? = some d ∧ d.ipv6 = true ∧
        d.invoking = p.take (40 + payloadLength6 p))
      (handled : IcmpDrain cfg
        ((s.forgetDelivery i).report d.reportable ⟨true, 1, 4, 0, d.invoking⟩) after) :
      Transition cfg s (.portUnreachable6 p lm) after
  | releaseDelivery (s d i) (context : s.delivered[i]? = some d) :
      Transition cfg s (.releaseDelivery d) (s.forgetDelivery i)
  | send4 (s req bytes hop routes) (ok : Sendable4 cfg s req) (emits : Emits4 s req bytes)
      (fresh : FreshId s req bytes)
      (route : NextHop cfg s false req.source req.destination req.tos hop routes) :
      Transition cfg s (.send req)
        { s with transmitted := s.transmitted ++ [⟨hop, bytes⟩], recent := remember cfg s req bytes,
                 routes := routes, sent := s.record cfg false [bytes] }
  | send6 (s req bytes hop routes) (ok : Sendable6 cfg s req) (emits : Emits6 s req bytes)
      (route : NextHop cfg s true req.source req.destination req.tos hop routes) :
      Transition cfg s (.send req)
        { s with
          transmitted := s.transmitted ++ [⟨hop, bytes⟩], routes := routes,
          sent := s.record cfg true [bytes] }
  | emitIcmp4 (s o rest payload bytes hop routes)
      (head : s.icmpTransmitted = o :: rest) (family : o.ipv6 = false)
      (encoded : IcmpEncoded o payload) (emits : Emits4 s (o.request payload) bytes)
      (fits : bytes.length ≤ emtuS4 cfg s o.source o.destination o.tos)
      (fresh : FreshId s (o.request payload) bytes)
      (route : IcmpRoute cfg s o hop routes) :
      Transition cfg s .emitIcmp
        { s with
          transmitted := s.transmitted ++ [⟨hop, bytes⟩], icmpTransmitted := rest
          recent := remember cfg s (o.request payload) bytes, routes := routes
          sent := s.record cfg false [bytes] }
  | emitIcmp4Fragments (s o rest payload packets id hop routes)
      (head : s.icmpTransmitted = o :: rest) (family : o.ipv6 = false)
      (encoded : IcmpEncoded o payload) (fragment : o.fragment = true)
      (fragments : Fragments4 cfg s (o.request payload) id packets)
      (planned : packets.map (fun p => (v4Ihl p * 4, (piece4 p).start, (piece4 p).finish)) =
        fragmentPlan4 cfg s (o.request payload) payload.length)
      (route : IcmpRoute cfg s o hop routes) :
      Transition cfg s .emitIcmp
        { s with
          transmitted := s.transmitted ++ packets.map (fun p => ⟨hop, p⟩)
          icmpTransmitted := rest, routes := routes
          recent := s.recent ++ [(Key.v4 o.source o.destination 1 id, s.now + cfg.mdl)]
          sent := s.record cfg false packets }
  | emitIcmp6 (s o rest payload bytes hop routes)
      (head : s.icmpTransmitted = o :: rest) (family : o.ipv6 = true)
      (encoded : IcmpEncoded o payload) (emits : Emits6 s (o.request payload) bytes)
      (fits : bytes.length ≤ emtuS6 cfg s o.source o.destination)
      (credit : o.error6 = true → 1000 ≤ s.errorSendCredit)
      (route : IcmpRoute cfg s o hop routes) :
      Transition cfg s .emitIcmp
        { s with
          transmitted := s.transmitted ++ [⟨hop, bytes⟩], icmpTransmitted := rest
          routes := routes, sent := s.record cfg true [bytes]
          errorSendCredit := if o.error6 then s.errorSendCredit - 1000 else s.errorSendCredit }
  | emitIcmp6Fragments (s o rest payload packets id hop routes)
      (head : s.icmpTransmitted = o :: rest) (family : o.ipv6 = true)
      (encoded : IcmpEncoded o payload) (fragment : o.fragment = true)
      (large : emtuS6 cfg s o.source o.destination < 40 + payload.length)
      (fragments : Fragments6 cfg s (o.request payload) id packets)
      (planned : Planned6 cfg s (o.request payload) packets)
      (credit : o.error6 = true → 1000 ≤ s.errorSendCredit)
      (route : IcmpRoute cfg s o hop routes) :
      Transition cfg s .emitIcmp
        { s with
          transmitted := s.transmitted ++ packets.map (fun p => ⟨hop, p⟩)
          icmpTransmitted := rest, routes := routes
          recent := s.recent ++ [(Key.v6 o.source o.destination id, s.now + max cfg.mdl 60000)]
          sent := s.record cfg true packets
          errorSendCredit := if o.error6 then s.errorSendCredit - 1000 else s.errorSendCredit }
  /-- No next hop: the message goes back up refused, as the request it
  stands for, whose payload is the encoded message (`IcmpEncoded`), the
  octets the sending transitions would have sent (RFC 1122 3.4: SEND may
  return an error indication to the layer above). -/
  | emitIcmpNoRoute (s o rest payload)
      (head : s.icmpTransmitted = o :: rest)
      (encoded : IcmpEncoded o payload)
      (missing : ¬ ∃ hop routes, IcmpRoute cfg s o hop routes) :
      Transition cfg s .emitIcmp
        ({ s with icmpTransmitted := rest }.emit (.refused (o.request payload)))
  /-- An IPv4 message too large to go whole, marked to go in fragments, that
  this host cannot cut into `fragmentPlan4`'s fragments within its transmit
  queue (`Plannable4` fails), never goes. It goes back up refused, like a
  message with no route: a host may drop an ICMP message for "a shortage of
  ... resources" (RFC 1122 3.2.2.3), "there are still no guarantees that ...
  a control message will be returned" (RFC 792), and SEND may return an
  error indication to the layer above (RFC 1122 3.4). -/
  | emitIcmpTooMany (s o rest payload hop routes)
      (head : s.icmpTransmitted = o :: rest) (family : o.ipv6 = false)
      (encoded : IcmpEncoded o payload) (fragment : o.fragment = true)
      (route : IcmpRoute cfg s o hop routes)
      (large : emtuS4 cfg s o.source o.destination o.tos <
        20 + 4 * ((o.options.length + 3) / 4) + payload.length)
      (unplanned : ¬ Plannable4 cfg s (o.request payload)) :
      Transition cfg s .emitIcmp
        ({ s with icmpTransmitted := rest }.emit (.refused (o.request payload)))
  /-- An IPv4 message that does not fit EMTU_S whole and is not marked to go
  in fragments goes neither way: `emitIcmp4` needs it to fit, and
  `emitIcmp4Fragments` and `emitIcmpTooMany` need the mark. It goes back up
  refused, so the messages behind it are not held for it: a host may drop an
  ICMP message for "a shortage of ... resources" (RFC 1122 3.2.2.3), "there
  are still no guarantees that ... a control message will be returned"
  (RFC 792), and SEND may return an error indication to the layer above
  (RFC 1122 3.4). -/
  | emitIcmpTooLarge (s o rest payload hop routes)
      (head : s.icmpTransmitted = o :: rest) (family : o.ipv6 = false)
      (encoded : IcmpEncoded o payload) (whole : o.fragment = false)
      (route : IcmpRoute cfg s o hop routes)
      (large : emtuS4 cfg s o.source o.destination o.tos <
        20 + 4 * ((o.options.length + 3) / 4) + payload.length) :
      Transition cfg s .emitIcmp
        ({ s with icmpTransmitted := rest }.emit (.refused (o.request payload)))
  | probe4 (s req mtu bytes hop routes) (family : req.ipv6 = false)
      (allowed : ProbeSendable cfg s req mtu) (emits : Emits4 s req bytes)
      (fresh : FreshId s req bytes)
      (route : NextHop cfg s false req.source req.destination req.tos hop routes) :
      Transition cfg s (.probe req mtu)
        { s with
          transmitted := s.transmitted ++ [⟨hop, bytes⟩], routes := routes
          recent := remember cfg s req bytes, sent := s.record cfg false [bytes]
          pathMtu := s.putPath (probeEntry cfg s req mtu) }
  | probe6 (s req mtu bytes hop routes) (family : req.ipv6 = true)
      (allowed : ProbeSendable cfg s req mtu) (emits : Emits6 s req bytes)
      (route : NextHop cfg s true req.source req.destination req.tos hop routes) :
      Transition cfg s (.probe req mtu)
        { s with
          transmitted := s.transmitted ++ [⟨hop, bytes⟩], routes := routes
          sent := s.record cfg true [bytes], pathMtu := s.putPath (probeEntry cfg s req mtu) }
  | probeRefused (s req mtu) (bad : ¬ ProbeSendable cfg s req mtu) :
      Transition cfg s (.probe req mtu) (s.emit (.refused req))
  | sendFragments4 (s req id packets hop routes) (family : req.ipv6 = false)
      (enabled : req.dontFragment = false)
      (valid : Sendable4 cfg (s.setPathMtu false req.source req.destination req.tos 65535) req)
      (fragments : Fragments4 cfg s req id packets)
      (planned : packets.map (fun p => (v4Ihl p * 4, (piece4 p).start, (piece4 p).finish)) =
        fragmentPlan4 cfg s req req.payload.length)
      (route : NextHop cfg s false req.source req.destination req.tos hop routes) :
      Transition cfg s (.send req)
        { s with
          transmitted := s.transmitted ++ packets.map (fun p => ⟨hop, p⟩), routes := routes
          recent := s.recent ++ [(Key.v4 req.source req.destination req.protocol id, s.now + cfg.mdl)]
          sent := s.record cfg false packets }
  /-- RFC 8200 4.5: a source fragments "a packet that is too large to fit in
  the MTU of the path"; one that fits goes whole (`send6`). -/
  | sendFragments6 (s req id packets hop routes) (family : req.ipv6 = true)
      (large : emtuS6 cfg s req.source req.destination < 40 + req.payload.length)
      (valid : Sendable6 cfg (s.setPathMtu true req.source req.destination req.tos 65575) req)
      (nd : neighborMessage6 req = false)
      (assured : 1500 < 40 + req.payload.length →
        40 + req.payload.length ≤ req.receiverLimit.getD 1500)
      (fragments : Fragments6 cfg s req id packets) (planned : Planned6 cfg s req packets)
      (route : NextHop cfg s true req.source req.destination req.tos hop routes) :
      Transition cfg s (.send req)
        { s with
          transmitted := s.transmitted ++ packets.map (fun p => ⟨hop, p⟩), routes := routes
          recent := s.recent ++ [(Key.v6 req.source req.destination id, s.now + max cfg.mdl 60000)]
          sent := s.record cfg true packets }
  /-- A send that can go neither whole nor in fragments goes back refused (RFC
  1122 3.4: SEND may return an error indication). The host fragments locally
  (RFC 1122 3.3.3), so a request it can fragment (`Fragmentable4`, `Fragmentable6`) is never
  refused: when its fragments do not fit, it waits. -/
  | refuse (s req) (bad : ¬ Sendable4 cfg s req ∧ ¬ Sendable6 cfg s req)
      (whole : ¬ Fragmentable4 cfg s req) (whole6 : ¬ Fragmentable6 cfg s req) :
      Transition cfg s (.send req) (s.emit (.refused req))
  /-- RFC 1122 3.2.1.7: the TTL "MUST be configurable" and never zero. -/
  | setTtl (s v) (ok : 0 < v ∧ v ≤ 255) :
      Transition cfg s (.setTtl v) { s with ttl := v }
  | setTtlRefused (s v) (bad : ¬ (0 < v ∧ v ≤ 255)) :
      Transition cfg s (.setTtl v) (s.emit (.refusedSetting v))
  | setHopLimit (s v) (ok : v ≤ 255) :
      Transition cfg s (.setHopLimit v) { s with hopLimit := v }
  | setHopLimitRefused (s v) (bad : 255 < v) :
      Transition cfg s (.setHopLimit v) (s.emit (.refusedSetting v))
  /-- RFC 1122 3.3.3: "A host MUST implement a mechanism to allow the transport
  layer to learn MMS_S ... for a given {source, destination, TOS} triplet". -/
  | maxSizes (s l r t v) :
      Transition cfg s (.maxSizes l r t v) (s.emit (maxSizes cfg s l r t v))
  | probeSucceeded (s v src d t m) (ok : ProbeSucceeded cfg s v src d t m) :
      Transition cfg s (.probeSucceeded v src d t m) (s.probeSucceeded v src d t m)
  | probeSucceededRefused (s v src d t m) (bad : ¬ ProbeSucceeded cfg s v src d t m) :
      Transition cfg s (.probeSucceeded v src d t m) (s.emit (.refusedSetting m))
  /-- RFC 1122 3.3.4.2 (3) and 3.4: GET_SRCADDR. -/
  | sourceFor (s r t v o) (ok : SourceChoice cfg v o) :
      Transition cfg s (.sourceFor r t v) (s.emit (.source o))
  | redirect (s v sender d t g) (ok : RedirectValid cfg s v sender d t g) :
      Transition cfg s (.redirect v sender d t g) (s.redirect v sender d t g)
  /-- RFC 1122 3.2.2.2: otherwise the Redirect is "silently discarded". -/
  | redirectBad (s v sender d t g) (bad : ¬ RedirectValid cfg s v sender d t g) :
      Transition cfg s (.redirect v sender d t g) (s.drop .redirect [])
  /-- Advice about a destination sent directly, or with no route cache entry,
  names no gateway: nothing changes. -/
  | adviseDirect (s v sense l r t) (absent : s.route v r t = none) :
      Transition cfg s (.advise v sense l r t) s
  /-- Positive advice: the entry's gateway is working, so it is no longer
  counted as failed (RFC 1122 3.3.1.4: "TCP may give positive advice when (new)
  data is acknowledged"). -/
  | advisePositive (s v l r t g) (found : s.route v r t = some g) :
      Transition cfg s (.advise v true l r t)
        { s with failed := s.failed.filter (· != (v, g)) }
  /-- Negative advice: the IP layer detects the failure of the next-hop gateway
  (RFC 1122 3.3.1.4: "The IP layer MUST be able to detect the failure of a
  'next-hop' gateway that is listed in its route cache and to choose an
  alternate gateway"; advice comes "primarily from the transport and link
  layers", such as TCP's negative advice at its R1 threshold, RFC 1122
  4.2.3.5). Every entry through it moves (`Rerouted`). -/
  | adviseNegative (s v l r t g routes) (found : s.route v r t = some g)
      (moved : routes.length = s.routes.length ∧
        ∀ e ∈ s.routes.zip routes, Rerouted cfg (s.markFailed v g) v g e.1 e.2) :
      Transition cfg s (.advise v false l r t)
        { s.markFailed v g with
          received := s.received ++ (s.routes.zip routes).filterMap (fun e =>
            if e.1.gateway = e.2.gateway then none else
              some (.routeChanged e.2.ipv6 e.2.destination e.2.tos e.2.gateway))
          routes := routes
          pathMtu := pathsAfterRoutes s.pathMtu s.routes routes }
  | linkFailureStale (s) (failure : StackBoundary.LinkFailure)
      (stale : s.route failure.ipv6 failure.destination failure.tos ≠ some failure.nextHop) :
      Transition cfg s (.linkFailure failure) s
  | linkFailureCurrent (s) (failure : StackBoundary.LinkFailure) (routes)
      (current : s.route failure.ipv6 failure.destination failure.tos = some failure.nextHop)
      (moved : routes.length = s.routes.length ∧
        ∀ e ∈ s.routes.zip routes,
          Rerouted cfg (s.markFailed failure.ipv6 failure.nextHop) failure.ipv6 failure.nextHop e.1 e.2) :
      Transition cfg s (.linkFailure failure)
        { s.markFailed failure.ipv6 failure.nextHop with
          received := s.received ++ (s.routes.zip routes).filterMap (fun e =>
            if e.1.gateway = e.2.gateway then none else
              some (.routeChanged e.2.ipv6 e.2.destination e.2.tos e.2.gateway))
          routes := routes
          pathMtu := pathsAfterRoutes s.pathMtu s.routes routes }
  | receive (s o rest) (head : s.received = o :: rest) :
      Transition cfg s .takeReceived { s with received := rest }
  | transmitted (s d rest) (head : s.transmitted = d :: rest) :
      Transition cfg s .takeTransmitted { s with transmitted := rest }

/-- Only lower packet input can be consumed by a congestion drop. An upper
request that cannot reserve storage remains with its caller (busy). -/
def Message.lower : Message → Prop
  | .packet4 .. | .packet6 .. | .linkFailure .. => True
  | _ => False

/-- Admission at the packet and API boundaries. A successful ordinary action
reserves all resulting retained storage and table rows (`Machine.Fits`). If no result of an enabled lower
input fits, consume and release that input without adding an ICMP response.
RFC 1122 section 3.2.2.3 permits resource drops; RFC 4443 section 3.1 prohibits
Destination Unreachable for congestion. Successful protocol actions are the
unchanged `Transition` relation. -/
inductive Admitted (cfg : Config) : Machine → Message → Machine → Prop where
  | accept {s message after} (action : Transition cfg s message after)
      (room : after.Fits cfg) : Admitted cfg s message after
  | congested {s message} (lower : message.lower)
      (enabled : ∃ after, Transition cfg s message after)
      (full : ¬ ∃ after, Transition cfg s message after ∧ after.Fits cfg) :
      Admitted cfg s message s

theorem Admitted.storage {cfg : Config} {s after : Machine} {message : Message}
    (h : Admitted cfg s message after) (bounded : s.storage ≤ cfg.stateBudget) :
    after.storage ≤ cfg.stateBudget := by
  cases h with
  | accept _ room => exact room.1
  | congested => exact bounded

theorem Admitted.fits {cfg : Config} {s after : Machine} {message : Message}
    (h : Admitted cfg s message after) (bounded : s.Fits cfg) : after.Fits cfg := by
  cases h with
  | accept _ room => exact room
  | congested => exact bounded

theorem Admitted.upper {cfg : Config} {s after : Machine} {message : Message}
    (h : Admitted cfg s message after) (upper : ¬ message.lower) :
    Transition cfg s message after := by
  cases h with
  | accept action => exact action
  | congested lower => exact False.elim (upper lower)

/-- Every enabled lower input is serviced, even when none of its ordinary
results fits. There is no packet-validity assumption. -/
theorem admitted_lower {cfg : Config} {s : Machine} {message : Message}
    (lower : message.lower) (enabled : ∃ after, Transition cfg s message after) :
    ∃ after, Admitted cfg s message after := by
  classical
  by_cases room : ∃ after, Transition cfg s message after ∧ after.Fits cfg
  · obtain ⟨after, action, fits⟩ := room
    exact ⟨after, .accept action fits⟩
  · exact ⟨s, .congested lower enabled room⟩

theorem storage_received_le (s : Machine) : s.received.length ≤ s.storage := by
  have h : s.received.length ≤ storageList Output.storage s.received :=
    Admission.length_le_charge _ (fun _ _ => Nat.le_add_right 1 _)
  unfold Machine.storage
  omega

/-! ## Security association state at the host boundary

The IP engine invokes this service for every `Output.ipsec`. Cryptographic
transforms and key establishment are supplied by their own algorithm specs;
the following state rules cannot be delegated to an unconstrained success flag.

| Requirement | Definition | Source |
| --- | --- | --- |
| Longest matching SA; missing SA drops | `IpsecSelect`, `IpsecReceive` | RFC 4302 section 2.4; RFC 4303 section 2.1 |
| Replay state starts empty, minimum window 32, default 64 | `IpsecSa.Valid`, `IpsecSa.Initial` | RFC 4302 section 3.4.3; RFC 4303 section 3.4.3 |
| Replay check precedes acceptance; failed integrity changes no window | `IpsecReceive` | RFC 4302 sections 3.4.3-3.4.4; RFC 4303 section 3.4.3 |
| Per-SA sequence starts at one; no wrap when replay enabled | `IpsecSend` | RFC 4302 section 3.3.2; RFC 4303 section 3.3.3 |
| Only verified contents resume transport/tunnel processing | `IpsecReceive`, `IpsecCleartext` | RFC 4302 section 3.4; RFC 4303 section 3.4 |

`openPacket` verifies the SA's integrity/decryption and inbound selector policy
over the complete invoking IP packet, including AH's immutable/predictable IP
fields and received reserved bits (RFC 4302 section 3.3.3). It receives the full
sequence, so ESN high bits participate in integrity checking. `sealPacket`
computes the SA's outbound integrity/encryption and applies outbound policy.
These are cryptographic-provider interfaces, not ordinary IP parser callbacks.
-/

structure IpsecSa where
  id : Nat
  ipv6 : Bool
  protocol : Nat
  spi : Nat
  source : Option (List UInt8)
  destination : Option (List UInt8)
  tunnel : Bool
  esn : Bool
  integrity : Bool
  replay : Bool := true
  window : Nat := 64
  sent : Nat := 0
  highest : Nat := 0
  seen : List Nat := []
  inbound : Bool := true
  /-- RFC 4303 sections 2.3, 2.4 and 2.8: selected transform parameters. -/
  ivLength : Nat := 0
  blockSize : Nat := 4
  defaultPadding : Bool := true
  tagLength : Nat := 16
  deriving DecidableEq

def IpsecSa.Valid (a : IpsecSa) : Prop :=
  (a.protocol = 50 ∨ a.protocol = 51) ∧ 256 ≤ a.spi ∧ a.spi < 2^32 ∧
  (a.source.isSome = true → a.destination.isSome = true) ∧
  32 ≤ a.window ∧ (a.protocol = 51 → a.integrity = true) ∧
  (a.replay = true → a.integrity = true) ∧
  a.highest < (if a.esn then 2^64 else 2^32) ∧
  a.seen.Nodup ∧ (∀ n ∈ a.seen, 0 < n ∧ n ≤ a.highest ∧ a.highest < n + a.window) ∧
  (a.protocol = 50 → 0 < a.blockSize ∧
    (8 + a.ivLength) % (if a.ipv6 then 8 else 4) = 0) ∧
  (a.integrity = false → a.tagLength = 0)

def IpsecSa.Initial (a : IpsecSa) : Prop :=
  a.Valid ∧ a.sent = 0 ∧ a.highest = 0 ∧ a.seen = []

def IpsecSa.matches (a : IpsecSa) (d : Delivery) : Prop :=
  a.inbound = true ∧ a.ipv6 = d.ipv6 ∧ a.protocol = d.protocol ∧
  a.spi = be32 d.payload (if d.protocol = 51 then 4 else 0) ∧
  (∀ s, a.source = some s → s = d.source) ∧
  (∀ t, a.destination = some t → t = d.destination)

def IpsecSa.specificity (a : IpsecSa) : Nat :=
  (if a.source.isSome then 1 else 0) + (if a.destination.isSome then 1 else 0)

def IpsecSelect (sas : List IpsecSa) (d : Delivery) (a : IpsecSa) : Prop :=
  a ∈ sas ∧ a.matches d ∧ ∀ b ∈ sas, b.matches d → b.specificity ≤ a.specificity

inductive IpsecCleartext where
  /-- Resume the remaining extension-header/upper-layer chain in order. -/
  | transport (nextHeader : Nat) (payload : List UInt8)
  /-- Submit the complete inner IP datagram to that family's receive path. -/
  | tunnel (ipv6 : Bool) (packet : List UInt8)
  /-- Unknown SA, invalid integrity/policy, replay, malformed header or ESP dummy. -/
  | discard
  deriving DecidableEq

/-- `openPacket sa sequence d` verifies delivery `d` under the selected SA.
`sealPacket sa sequence nextHeader header payload` protects `payload` under the
complete selected SA: `header` is the IP header the sealed bytes will follow (the IPv4 header
with its options, or the IPv6 base header and the extension headers before
AH or ESP), as the sender emits it. -/
structure IpsecTransforms where
  openPacket : IpsecSa → Nat → Delivery → Option (Nat × List UInt8)
  /-- Encrypt/authenticate already framed ESP plaintext; the result includes
  the transform's explicit IV and integrity tag. -/
  protectEsp : IpsecSa → Nat → List UInt8 → Option (List UInt8)
  sealPacket : IpsecSa → Nat → Nat → List UInt8 → List UInt8 → Option (List UInt8)

/-- RFC 4303 sections 2.3 through 2.8: the fixed header and the exact
plaintext passed to the selected transform both satisfy the wire contracts.
Application data supplies neither the SPI nor the sequence. The provider's
output length includes exactly the configured IV, ciphertext and tag. -/
def EspSealing (crypto : IpsecTransforms) (a : IpsecSa) (sequence nh : Nat)
    (payload sealed : List UInt8) : Prop :=
  ∃ packet plain plaintext,
    FictionetSpec.Ip.EspEncodes packet sealed ∧
    plain.payload = payload ∧ plain.nextHeader.toNat = nh ∧
    FictionetSpec.Ip.EspPlaintextEncodes a.ipv6 a.ivLength a.blockSize
      a.defaultPadding plain plaintext ∧
    crypto.protectEsp a sequence plaintext = some packet.sealed ∧
    a.ivLength + plaintext.length + a.tagLength = packet.sealed.length

/-- A delivery as AH verifies it: in its header and its invoking datagram,
every field that may change in transit is zeros (RFC 4302 3.3.3.1). For IPv4,
the mutable base fields and every mutable option, whole (3.3.3.1.1); for IPv6,
the mutable base fields and the data of every option that may change en route
(3.3.3.1.2; RFC 8200 4.2). -/
def Delivery.ahZeroMutable (d : Delivery) : Delivery :=
  { d with header := FictionetSpec.Ip.ahZeroMutable d.ipv6 d.header,
           invoking := FictionetSpec.Ip.ahZeroMutable d.ipv6 d.invoking }

def IpsecSequenceFits (a : IpsecSa) (d : Delivery) (sequence : Nat) : Prop :=
  sequence < (if a.esn then 2^64 else 2^32) ∧
  sequence % 2^32 = be32 d.payload (if d.protocol = 51 then 8 else 4) ∧
  (a.replay = true → 0 < sequence ∧ a.highest < sequence + a.window ∧ sequence ∉ a.seen)

/-- Structural projection of the protocol's AH/ESP decoder. Received AH
reserved bits are ignored here and still passed intact to the ICV provider. -/
def IpsecStructure (d : Delivery) : Prop :=
  if d.protocol = 51 then
    let size := (byteAt d.payload 1 + 2) * 4
    12 ≤ size ∧ size ≤ d.payload.length ∧
      (d.ipv6 = true → size % 8 = 0) ∧ be32 d.payload 4 ≠ 0
  else d.protocol = 50 ∧ 8 ≤ d.payload.length ∧ be32 d.payload 0 ≠ 0

def IpsecSa.record (a : IpsecSa) (sequence : Nat) : IpsecSa :=
  if a.replay then
    { a with
      highest := max a.highest sequence
      seen := (a.seen ++ [sequence]).filter (fun n => max a.highest sequence < n + a.window) }
  else a

/-- What an accepted protected packet yields. `outerEcn` is the ECN field of
the outer IP header it arrived under. A tunnel SA's inner packet leaves the
tunnel as RFC 6040 4.2 requires of the egress
(`FictionetSpec.Ip.tunnelEgress`): its ECN field is set from the arriving
inner and outer fields, and CE over a Not-ECT inner packet "MUST drop the
packet". -/
def IpsecOpenResult (a : IpsecSa) (outerEcn nh : Nat) (payload : List UInt8) : IpsecCleartext :=
  if a.protocol = 50 ∧ nh = 59 then .discard
  else if a.tunnel then
    if nh = 4 then
      match FictionetSpec.Ip.tunnelEgress false outerEcn payload with
      | some inner => .tunnel false inner
      | none => .discard
    else if nh = 41 then
      match FictionetSpec.Ip.tunnelEgress true outerEcn payload with
      | some inner => .tunnel true inner
      | none => .discard
    else .discard
  else .transport nh payload

/-- A complete protected datagram, after outer reassembly. Failed verification
cannot consume replay numbers, which prevents an unauthenticated high sequence
from moving the receive window. Every input has a defined drop/accept result. -/
inductive IpsecReceive (crypto : IpsecTransforms) (sas : List IpsecSa) (d : Delivery) :
    List IpsecSa → IpsecCleartext → Prop where
  | accept (a sequence nh payload) (selected : IpsecSelect sas d a)
      (valid : a.Valid) (structureOk : IpsecStructure d)
      (sequenceOk : IpsecSequenceFits a d sequence)
      (verified : crypto.openPacket a sequence d = some (nh, payload))
      (ahContents : d.protocol = 51 → nh = byteAt d.payload 0 ∧
        payload = d.payload.drop ((byteAt d.payload 1 + 2) * 4)) :
      IpsecReceive crypto sas d
        (sas.map (fun b => if b.id = a.id then a.record sequence else b))
        (IpsecOpenResult a (FictionetSpec.Ip.ecnField d.ipv6 d.header) nh payload)
  | discard (failed : ¬ ∃ a sequence nh payload, IpsecSelect sas d a ∧ a.Valid ∧ IpsecStructure d ∧
      IpsecSequenceFits a d sequence ∧ crypto.openPacket a sequence d = some (nh, payload) ∧
      (d.protocol = 51 → nh = byteAt d.payload 0 ∧
        payload = d.payload.drop ((byteAt d.payload 1 + 2) * 4))) :
      IpsecReceive crypto sas d sas .discard

/-- The SA is replaced before the incremented sequence can be sent twice.
With replay disabled the low transmitted bits may cycle as the RFC permits.
Sealing is complete before the protected IP packet is fragmented (RFC 4302
section 3.3.4; RFC 4303 section 3.3.4). A tunnel SA carrying an inner IPv4 (4)
or IPv6 (41) packet is a tunnel ingress, and RFC 6040 4.1 binds it: the inner
packet goes in as it is, and "In normal mode, an encapsulator compliant with
this specification MUST construct the outer encapsulating IP header by copying
the two-bit ECN field of the incoming IP header". Normal mode is the one an
IPsec ingress implements (RFC 6040 4.3: it "only needs to implement the
required normal mode"). -/
def IpsecSend (crypto : IpsecTransforms) (before after : IpsecSa)
    (nh : Nat) (header payload sealed : List UInt8) : Prop :=
  before.Valid ∧ before.inbound = false ∧
  (before.replay = true → before.sent + 1 < (if before.esn then 2^64 else 2^32)) ∧
  crypto.sealPacket before (before.sent + 1) nh header payload = some sealed ∧
  be32 sealed (if before.protocol = 51 then 4 else 0) = before.spi ∧
  be32 sealed (if before.protocol = 51 then 8 else 4) = (before.sent + 1) % 2^32 ∧
  after = { before with sent := before.sent + 1 } ∧
  (before.protocol = 50 → EspSealing crypto before (before.sent + 1) nh payload sealed) ∧
  (before.tunnel = true → nh = 4 ∨ nh = 41 →
    FictionetSpec.Ip.TunnelIngress .normal (nh == 41) before.ipv6 payload payload header)

/-- Required of the service consuming every `Output.ipsec`, alongside
`RequiredRefinement` for IP itself. SA installation requires `IpsecSa.Initial`
and a fresh unique id; rekeying never resets a live SA in place. The result's
transport chain or tunnel receive path must be processed before delivery.
No result authorizes bypassing the ordinary IP/transport validity checks. -/
structure IpsecServiceContract (crypto : IpsecTransforms)
    (install : List IpsecSa → IpsecSa → Option (List IpsecSa))
    (receive : List IpsecSa → Delivery → List IpsecSa × IpsecCleartext)
    (send : IpsecSa → Nat → List UInt8 → List UInt8 → Option (IpsecSa × List UInt8)) : Prop where
  installs : ∀ sas a after, install sas a = some after →
    a.Initial ∧ (∀ b ∈ sas, b.id ≠ a.id) ∧ after = sas ++ [a]
  installs_when_new : ∀ sas a, a.Initial → (∀ b ∈ sas, b.id ≠ a.id) →
    install sas a = some (sas ++ [a])
  receives : ∀ sas d, IpsecReceive crypto sas d (receive sas d).1 (receive sas d).2
  sends : ∀ a nh header data after sealed, send a nh header data = some (after, sealed) →
    IpsecSend crypto a after nh header data sealed
  sends_when_possible : ∀ a nh header data,
    (∃ after sealed, IpsecSend crypto a after nh header data sealed) →
    ∃ result, send a nh header data = some result
  /-- RFC 4302 3.3.3.1: "If a field may be modified during transit, the value
  of the field is set to zero for purposes of the ICV computation": the IPv4
  DSCP, ECN, Flags, Fragment Offset, TTL and Header Checksum (3.3.3.1.1.1) and
  every mutable IPv4 option, whole (3.3.3.1.1.2, Appendix A); the IPv6 DSCP,
  ECN, Flow Label and Hop Limit (3.3.3.1.2.1); and, RFC 8200 4.2, "for any
  option whose data may change en route, its entire Option Data field must be
  treated as zero-valued octets when computing or verifying the packet's
  authenticating value" (RFC 4302 3.3.3.1.2.2). AH verification gives the
  result it gives with those fields zeroed, so it cannot depend on them.
  `ah_seals_send_form` is the sender's side. -/
  ah_zeroes_mutable : ∀ a sequence d, d.protocol = 51 →
    crypto.openPacket a sequence d = crypto.openPacket a sequence d.ahZeroMutable
  /-- The AH sender's ICV (RFC 4302 3.3.3, 3.3.3.1): "If a field may be
  modified during transit, the value of the field is set to zero for purposes
  of the ICV computation. If a field is mutable, but its value at the (IPsec)
  receiver is predictable, then that value is inserted into the field". And
  A2: given an atomic Fragment header, "before doing ICV processing, AH MUST
  first 'remove' (or skip over) this header and change the previous header's
  'Next Header' field to be the 'Next Header' field in the Fragmentation
  Extension Header". Sealing under an AH SA gives the result it gives for the
  header in that form (`FictionetSpec.Ip.ahSendForm`), so the ICV depends on
  the header only through it. -/
  ah_seals_send_form : ∀ (a : IpsecSa) sequence nh header payload, a.protocol = 51 →
    crypto.sealPacket a sequence nh header payload =
      crypto.sealPacket a sequence nh (FictionetSpec.Ip.ahSendForm a.ipv6 header) payload
  /-- RFC 4303 2.6: "A transmitter MUST be capable of generating dummy packets
  marked with this value in the next protocol field". Every outbound ESP SA that
  may still send seals a packet with Next Header 59; through `sends` it is an
  `IpsecSend`, so `crypto.sealPacket` returns it. -/
  sends_dummy : ∀ a, a.Valid → a.inbound = false → a.protocol = 50 →
    (a.replay = true → a.sent + 1 < (if a.esn then 2^64 else 2^32)) →
    ∃ header data result, send a 59 header data = some result

/-! ## Obligations for an implementation -/

/-- An implementation has a legal initial state, its reachable states are
closed under its admitted steps, and it answers every enabled admitted input.
An upper request with no storage reservation returns busy; lower input can
be consumed by the congestion rule. Initialization and closure prevent an
empty reachability predicate from making the contract vacuous. `takes` is
the implementation's input domain (`Interface.Engine.takes`): the inputs
its machine can hold. Progress is owed inside it. -/
def RequiredRefinement {RustState : Type} (cfg : Config)
    (rustStep : RustState → Message → Option RustState)
    (interpret : RustState → Machine) (reachable : RustState → Prop)
    (takes : RustState → Message → Prop)
    (crypto : IpsecTransforms) (installSecurity : List IpsecSa → IpsecSa → Option (List IpsecSa))
    (receiveSecurity : List IpsecSa → Delivery → List IpsecSa × IpsecCleartext)
    (sendSecurity : IpsecSa → Nat → List UInt8 → List UInt8 → Option (IpsecSa × List UInt8)) :
    Prop :=
  IpsecServiceContract crypto installSecurity receiveSecurity sendSecurity ∧
  cfg.Valid ∧ (∃ s, reachable s ∧ Initial cfg (interpret s)) ∧
  (∀ s message after, reachable s → rustStep s message = some after →
    reachable after ∧ Admitted cfg (interpret s) message (interpret after)) ∧
  (∀ s message, reachable s → takes s message →
    (∃ next, Admitted cfg (interpret s) message next) → rustStep s message ≠ none)

/-! ## Properties of the spec -/

/-- Account for Jumbo overhead without losing the last ordinary message size. -/
example : maxMessage6 65580 = 65535 ∧ maxMessage6 90000 = 89952 := by decide

/-- Aging requests a probe; the timer itself cannot raise a cached estimate. -/
example (cfg : Config) (s : Machine) (now : Nat) :
    (s.tick cfg now).pathMtu = s.pathMtu := by rfl

/-- Infinity disables the recommended aging timer. -/
example (cfg : Config) (s : Machine) (now : Nat) (e : PathMtu)
    (disabled : cfg.pmtuAge = none) : pmtuAgeDue cfg s now e = false := by
  simp [pmtuAgeDue, disabled]

/-- A gateway change keeps the conservative estimate but cancels a pending
probe through the old gateway. Its error timestamp is preserved. -/
example :
    let path : PathMtu :=
      { ipv6 := false, source := [192, 0, 2, 1], destination := [198, 51, 100, 1], tos := 0,
        mtu := 1400, lastError := some 0, probeMtu := some 1500 }
    let oldRoute : Route := ⟨false, [198, 51, 100, 1], 0, [192, 0, 2, 254]⟩
    let newRoute : Route := ⟨false, [198, 51, 100, 1], 0, [192, 0, 2, 253]⟩
    (pathsAfterRoutes [path] [oldRoute] [newRoute]).map
      (fun p => (p.mtu, p.probeMtu, p.lastError)) = [(1400, none, some 0)] := by decide

/-- Security handoff recognition cannot make an empty ESP fixed header
satisfy the first-fragment rule. -/
example (cfg : Config) : firstHeaderEnd cfg [] 0 1 50 0 = none := by rfl

/-- RFC 791 3.2 and RFC 815: when every fragment carries the original's octets,
the reassembled data of the original's length is the original. -/
theorem reassembles_original (original : List UInt8) (fragments : List Fragment)
    (output : List UInt8) (agree : ∀ f ∈ fragments, Agrees original f)
    (reassembled : Reassembles fragments original.length output) : output = original := by
  apply List.ext_getElem?
  intro i
  cases h : output[i]? with
  | none =>
      have hl : output.length ≤ i := List.getElem?_eq_none_iff.mp h
      have : original.length ≤ i := by rw [← reassembled.1]; exact hl
      exact (List.getElem?_eq_none_iff.mpr this).symm
  | some byte =>
      obtain ⟨f, hf, hb⟩ := reassembled.2 i byte h
      exact (agree f hf i byte hb).symm

/-- No reassembly has outlived its deadline, and none started in the future. -/
def Fresh (cfg : Config) (s : Machine) : Prop :=
  ∀ e ∈ s.slots, e.2.first ≤ s.now ∧ s.now < e.2.first + timeout cfg e.1

/-- The fixed header of a key's family: 20 octets for IPv4 (RFC 791 3.1),
40 for IPv6 (RFC 8200 3). -/
def headerOf : Key → Nat
  | .v4 .. => 20
  | .v6 .. => 40

/-- A reassembly's kept offset-zero fragment holds at least its fixed header
in the octets a Time Exceeded quotes (RFC 1122 3.3.2 keeps "the first
fragment header"; RFC 792 and RFC 4443 3.3 quote the invoking packet from
its header on). -/
def ZeroHasHeader (e : Key × Reassembly) : Prop :=
  ∀ z, e.2.zero = some z → headerOf e.1 ≤ z.invoking.length

/-- Every reassembly after a step was there before with the same start, or
started now; the clock did not move. -/
def Keeps (s s' : Machine) : Prop :=
  s'.now = s.now ∧
  ∀ e ∈ s'.slots, (∃ e0 ∈ s.slots, e0.1 = e.1 ∧ e0.2.first = e.2.first) ∨ e.2.first = s.now

theorem keeps_refl (s : Machine) : Keeps s s :=
  ⟨rfl, fun e he => Or.inl ⟨e, he, rfl, rfl⟩⟩

theorem keeps_trans {a b c : Machine} (hab : Keeps a b) (hbc : Keeps b c) : Keeps a c := by
  refine ⟨hbc.1.trans hab.1, fun e he => ?_⟩
  rcases hbc.2 e he with ⟨e1, he1, hk, hf⟩ | hnow
  · rcases hab.2 e1 he1 with ⟨e0, he0, hk0, hf0⟩ | hnow1
    · exact Or.inl ⟨e0, he0, hk0.trans hk, hf0.trans hf⟩
    · exact Or.inr (hf ▸ hnow1)
  · exact Or.inr (hnow.trans hab.1)

theorem keeps_of_slots {s s' : Machine} (hn : s'.now = s.now) (hs : s'.slots = s.slots) :
    Keeps s s' :=
  ⟨hn, fun e he => Or.inl ⟨e, hs ▸ he, rfl, rfl⟩⟩

/-- ICMP processing cannot restart a fragment timer (RFC 1122 3.3.2;
RFC 8200 4.5). -/
theorem icmpDrain_keeps {cfg : Config} {s s' : Machine}
    (h : IcmpDrain cfg s s') : Keeps s s' := by
  induction h with
  | done => exact keeps_refl _
  | control => rename_i ih; exact keeps_trans (keeps_of_slots rfl rfl) ih
  | error => rename_i ih; exact keeps_trans (keeps_of_slots rfl rfl) ih

@[simp] theorem emit_slots (s : Machine) (o : Output) : (s.emit o).slots = s.slots := rfl
@[simp] theorem emit_now (s : Machine) (o : Output) : (s.emit o).now = s.now := rfl
@[simp] theorem drop_slots (s : Machine) (r : Reason) (p : List UInt8) :
    (s.drop r p).slots = s.slots := rfl
@[simp] theorem drop_now (s : Machine) (r : Reason) (p : List UInt8) :
    (s.drop r p).now = s.now := rfl
@[simp] theorem report_slots (s : Machine) (a : Bool) (r : Report) :
    (s.report a r).slots = s.slots := by
  unfold Machine.report; split <;> rfl
@[simp] theorem report_now (s : Machine) (a : Bool) (r : Report) :
    (s.report a r).now = s.now := by
  unfold Machine.report; split <;> rfl
@[simp] theorem put_now (s : Machine) (k : Key) (v : Option Reassembly) :
    (s.put k v).now = s.now := rfl

theorem lookup_mem {s : Machine} {k : Key} {r : Reassembly} (h : s.lookup k = some r) :
    ∃ e0 ∈ s.slots, e0.1 = k ∧ e0.2 = r := by
  unfold Machine.lookup at h
  cases hf : s.slots.find? (fun e => e.1 == k) with
  | none => rw [hf] at h; cases h
  | some e =>
      rw [hf] at h
      simp only [Option.map_some] at h
      refine ⟨e, List.mem_of_find?_eq_some hf, ?_, Option.some.inj h⟩
      have := List.find?_some hf
      simpa using this

theorem keeps_put (s : Machine) (k : Key) (v : Option Reassembly)
    (h : ∀ r, v = some r → (∃ e0 ∈ s.slots, e0.1 = k ∧ e0.2.first = r.first) ∨ r.first = s.now) :
    Keeps s (s.put k v) := by
  refine ⟨rfl, fun e he => ?_⟩
  simp only [Machine.put_eq, List.mem_append, List.mem_filter] at he
  rcases he with ⟨he, _⟩ | he
  · exact Or.inl ⟨e, he, rfl, rfl⟩
  · cases v with
    | none => simp at he
    | some r =>
        simp only [List.mem_singleton] at he
        subst he
        rcases h r rfl with ⟨e0, he0, hk, hf⟩ | hn
        · exact Or.inl ⟨e0, he0, hk, hf⟩
        · exact Or.inr hn

theorem keeps_put_none (s : Machine) (k : Key) : Keeps s (s.put k none) :=
  keeps_put s k none (fun _ h => by cases h)

theorem accumulate_first (s : Machine) (k : Key) (g : Fragment) (z : Option Zero) :
    (∃ e0 ∈ s.slots, e0.1 = k ∧ e0.2.first = (accumulate s.now (s.lookup k) g z).first) ∨
      (accumulate s.now (s.lookup k) g z).first = s.now := by
  cases h : s.lookup k with
  | none => exact Or.inr rfl
  | some r =>
      obtain ⟨e0, he0, hk, hr⟩ := lookup_mem h
      exact Or.inl ⟨e0, he0, hk, by simp [accumulate, hr]⟩

theorem keeps_accumulate (s : Machine) (k : Key) (g : Fragment) (z : Option Zero) :
    Keeps s (s.put k (some (accumulate s.now (s.lookup k) g z))) :=
  keeps_put s k _ (fun r h => by cases h; exact accumulate_first s k g z)

theorem keeps_abandon (s : Machine) (k : Key) (r : Reassembly) (h : s.lookup k = some r) :
    Keeps s (s.put k (some (abandon r))) :=
  keeps_put s k _ (fun r' hr' => by
    cases hr'
    obtain ⟨e0, he0, hk, hr⟩ := lookup_mem h
    exact Or.inl ⟨e0, he0, hk, by simp [abandon, hr]⟩)

theorem keeps_drop {s s' : Machine} (h : Keeps s s') (r : Reason) (p : List UInt8) :
    Keeps s (s'.drop r p) :=
  keeps_trans h (keeps_of_slots rfl rfl)

theorem keeps_report {s s' : Machine} (h : Keeps s s') (a : Bool) (r : Report) :
    Keeps s (s'.report a r) :=
  keeps_trans h (keeps_of_slots (report_now s' a r) (report_slots s' a r))

theorem dispatch4_keeps {cfg h payload fr rp inv} {s s' : Machine}
    (d : Dispatch4 cfg h payload fr rp inv s s') : Keeps s s' := by
  cases d with
  | ipsec => exact keeps_of_slots rfl rfl
  | icmp => exact keeps_of_slots rfl rfl
  | echoBroadcast => exact keeps_of_slots rfl rfl
  | icmpBad => exact keeps_of_slots rfl rfl
  | upper => exact keeps_of_slots rfl rfl
  | unknown => exact keeps_drop (keeps_report (keeps_refl _) _ _) _ _

theorem dispatch6_keeps {cfg p limit protocol position fragmented linkGroup} {s s' : Machine}
    (d : Dispatch6 cfg p limit protocol position fragmented linkGroup s s') : Keeps s s' := by
  cases d <;> exact keeps_of_slots rfl rfl

theorem receive4_keeps {cfg : Config} {s s' : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b s') : Keeps s s' := by
  cases h with
  | malformed => exact keeps_of_slots rfl rfl
  | misaddressed => exact keeps_of_slots rfl rfl
  | badOption => exact keeps_drop (keeps_report (keeps_refl _) _ _) _ _
  | sourceRouteFailed => exact keeps_drop (keeps_report (keeps_refl _) _ _) _ _
  | whole =>
      rcases ‹_ = _ ∨ (_ ∧ _ = _)› with h1 | ⟨_, h1⟩
      · subst h1; exact dispatch4_keeps (by assumption)
      · subst h1; exact keeps_trans (keeps_put_none _ _) (dispatch4_keeps (by assumption))
  | full => exact keeps_of_slots rfl rfl
  | irregularDrop => exact keeps_of_slots rfl rfl
  | irregularAbandon => exact keeps_drop (keeps_put_none _ _) _ _
  | keep => exact keeps_accumulate _ _ _ _
  | ecnConflict => exact keeps_drop (keeps_put_none _ _) _ _
  | finish =>
      rename_i dispatch
      exact keeps_trans (keeps_put_none _ _) (dispatch4_keeps dispatch)
  | finishOversize => exact keeps_drop (keeps_put_none _ _) _ _

theorem receive6_keeps {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fragmented s') : Keeps s s' := by
  induction h with
  | upper => rename_i dispatch; exact dispatch6_keeps dispatch
  | noNext => exact keeps_refl _
  | discard => exact keeps_of_slots rfl rfl
  | problem => exact keeps_drop (keeps_report (keeps_refl _) _ _) _ _
  | unaligned => exact keeps_drop (keeps_report (keeps_refl _) _ _) _ _
  | tooLong => exact keeps_drop (keeps_report (keeps_refl _) _ _) _ _
  | tooLongHeld => exact keeps_drop (keeps_report (keeps_refl _) _ _) _ _
  | headless => exact keeps_drop (keeps_report (keeps_refl _) _ _) _ _
  | atomic => rename_i ih; exact ih
  | oversizeDrop => exact keeps_of_slots rfl rfl
  | oversizeRemove => exact keeps_drop (keeps_put_none _ _) _ _
  | full => exact keeps_of_slots rfl rfl
  | abandoned => exact keeps_of_slots rfl rfl
  | overlap =>
      rename_i found _ _
      exact keeps_drop (keeps_abandon _ _ _ found) _ _
  | duplicate => exact keeps_of_slots rfl rfl
  | inconsistentDrop => exact keeps_of_slots rfl rfl
  | inconsistentRemove => exact keeps_drop (keeps_put_none _ _) _ _
  | keep => exact keeps_accumulate _ _ _ _
  | ecnConflict => exact keeps_drop (keeps_put_none _ _) _ _
  | finish =>
      rename_i ih
      exact keeps_trans (keeps_put_none _ _) ih
  | finishTooLong => exact keeps_drop (keeps_put_none _ _) _ _

theorem timeout_pos (cfg : Config) (valid : cfg.Valid) (k : Key) : 0 < timeout cfg k := by
  cases k with
  | v4 => simp only [timeout]; exact Nat.lt_of_lt_of_le (by decide) valid.timeout4.1
  | v6 => simp [timeout]

theorem fresh_of_keeps {cfg : Config} (valid : cfg.Valid) {s s' : Machine}
    (fresh : Fresh cfg s) (h : Keeps s s') : Fresh cfg s' := by
  intro e he
  rw [h.1]
  rcases h.2 e he with ⟨e0, he0, hk, hf⟩ | hn
  · have := fresh e0 he0
    rw [← hk, ← hf]; exact this
  · rw [hn]; have := timeout_pos cfg valid e.1; omega

theorem fresh_tick {cfg : Config} {s : Machine} {now : Nat} (fresh : Fresh cfg s)
    (later : s.now ≤ now) : Fresh cfg (s.tick cfg now) := by
  intro e he
  simp only [Machine.tick_eq, List.mem_filter, due, Bool.not_eq_true', decide_eq_false_iff_not] at he
  obtain ⟨he, hnot⟩ := he
  have := fresh e he
  simp only [Machine.tick_eq]
  exact ⟨by omega, by omega⟩

theorem fresh_expire {cfg : Config} {s : Machine} {now : Nat} (fresh : Fresh cfg s)
    (later : s.now ≤ now) : Fresh cfg (s.expire cfg now) := by
  intro e he
  simp only [Machine.expire_eq, List.mem_filter, due, Bool.not_eq_true', decide_eq_false_iff_not] at he
  obtain ⟨he, hnot⟩ := he
  have := fresh e he
  simp only [Machine.expire_eq]
  exact ⟨by omega, by omega⟩

/-- The clock never runs backwards. -/
theorem transition_now {cfg : Config} {s s' : Machine} {m : Message}
    (h : Transition cfg s m s') : s.now ≤ s'.now := by
  cases h with
  | packet4 =>
      rename_i r handled
      exact Nat.le_of_eq (keeps_trans (receive4_keeps r) (icmpDrain_keeps handled)).1.symm
  | packet6 =>
      rename_i r handled
      exact Nat.le_of_eq (keeps_trans (receive6_keeps r) (icmpDrain_keeps handled)).1.symm
  | tick =>
      rename_i later handled
      simpa only [(icmpDrain_keeps handled).1, Machine.tick_eq] using later
  | tickFull =>
      rename_i later _
      exact later
  | portUnreachable4 =>
      rename_i handled
      simpa only [(icmpDrain_keeps handled).1, report_now, Machine.forgetDelivery] using Nat.le_refl s.now
  | portUnreachable6 =>
      rename_i handled
      simpa only [(icmpDrain_keeps handled).1, report_now, Machine.forgetDelivery] using Nat.le_refl s.now
  | _ => exact Nat.le_refl _

/-- Every step keeps every reassembly within its deadline. -/
theorem transition_fresh {cfg : Config} (valid : cfg.Valid) {s s' : Machine} {m : Message}
    (h : Transition cfg s m s') (fresh : Fresh cfg s) : Fresh cfg s' := by
  cases h with
  | packet4 =>
      rename_i r handled
      exact fresh_of_keeps valid fresh (keeps_trans (receive4_keeps r) (icmpDrain_keeps handled))
  | packet6 =>
      rename_i r handled
      exact fresh_of_keeps valid fresh (keeps_trans (receive6_keeps r) (icmpDrain_keeps handled))
  | tick =>
      rename_i later handled
      exact fresh_of_keeps valid (fresh_tick fresh later) (icmpDrain_keeps handled)
  | tickFull =>
      rename_i later _
      exact fresh_expire fresh later
  | finishFull4 => exact fresh_of_keeps valid fresh (keeps_drop (keeps_put_none _ _) _ _)
  | portUnreachable4 =>
      rename_i p b d i validity context handled
      have base : Keeps s ((s.forgetDelivery i).report d.reportable
          ⟨false, 3, 3, 0, d.invoking⟩) :=
        keeps_of_slots (by simp [Machine.forgetDelivery]) (by simp [Machine.forgetDelivery])
      exact fresh_of_keeps valid fresh
        (keeps_trans base (icmpDrain_keeps handled))
  | portUnreachable6 =>
      rename_i p lm d i validity context handled
      have base : Keeps s ((s.forgetDelivery i).report d.reportable
          ⟨true, 1, 4, 0, d.invoking⟩) :=
        keeps_of_slots (by simp [Machine.forgetDelivery]) (by simp [Machine.forgetDelivery])
      exact fresh_of_keeps valid fresh
        (keeps_trans base (icmpDrain_keeps handled))
  | _ => exact fresh_of_keeps valid fresh (keeps_of_slots rfl rfl)

/-- RFC 1122 3.3.2 ("MUST be discarded") and RFC 8200 4.5 ("must be abandoned"):
once the clock reaches a reassembly's deadline it is gone. -/
theorem expired_absent {cfg : Config} {s : Machine} (fresh : Fresh cfg s)
    (e : Key × Reassembly) (late : e.2.first + timeout cfg e.1 ≤ s.now) : e ∉ s.slots := by
  intro he
  have := (fresh e he).2
  omega

/-- The eventual form. The fairness assumption is that the world's clock passes
every bound: time passes in the environment, and nothing in the engine can stop
it. Then every reassembly is removed for good, at the latest when the clock
reaches its deadline. -/
theorem reassembly_ends (cfg : Config) (valid : cfg.Valid) (σ : Nat → Machine)
    (messages : Nat → Message) (run : ∀ i, Transition cfg (σ i) (messages i) (σ (i + 1)))
    (start : Fresh cfg (σ 0)) (clock : ∀ T, ∃ i, T ≤ (σ i).now) :
    ∀ i e, e ∈ (σ i).slots → ∃ j, i ≤ j ∧ ∀ k, j ≤ k → e ∉ (σ k).slots := by
  have fresh : ∀ i, Fresh cfg (σ i) := by
    intro i
    induction i with
    | zero => exact start
    | succ n ih => exact transition_fresh valid (run n) ih
  have mono : ∀ a b, a ≤ b → (σ a).now ≤ (σ b).now := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.le_trans (ih (Nat.le_add_right _ _)) (transition_now (run (a + n)))
  intro i e _
  obtain ⟨i0, hi0⟩ := clock (e.2.first + timeout cfg e.1)
  refine ⟨max i i0, Nat.le_max_left _ _, fun k hk => ?_⟩
  apply expired_absent (fresh k) e
  exact Nat.le_trans hi0 (mono i0 k (Nat.le_trans (Nat.le_max_right _ _) hk))

/-! ## One reassembly per key (RFC 791 3.2; RFC 8200 4.5)

RFC 791 3.2 keeps one reassembly buffer per buffer identifier, and RFC 8200
4.5 one per (Source, Destination, Fragment Identification). Slots change only
by `Machine.put` (erase the key, then append at most one entry under it) and
by the filters of `Machine.tick` and `Machine.expire`, so no step makes two
slots with one key. -/

/-- The slot keys are distinct. -/
def SlotsDistinct (s : Machine) : Prop := (s.slots.map Prod.fst).Nodup

theorem distinct_of_slots {s s' : Machine} (hs : s'.slots = s.slots)
    (d : SlotsDistinct s) : SlotsDistinct s' := by
  unfold SlotsDistinct; rw [hs]; exact d

theorem distinct_filter {s s' : Machine} (p : Key × Reassembly → Bool)
    (hs : s'.slots = s.slots.filter p) (d : SlotsDistinct s) : SlotsDistinct s' := by
  unfold SlotsDistinct at d ⊢
  rw [hs]
  exact d.sublist ((List.filter_sublist).map _)

theorem distinct_put (s : Machine) (k : Key) (v : Option Reassembly)
    (d : SlotsDistinct s) : SlotsDistinct (s.put k v) := by
  unfold SlotsDistinct at d ⊢
  have rest : ((s.slots.filter (fun e => e.1 != k)).map Prod.fst).Nodup :=
    d.sublist ((List.filter_sublist).map _)
  rw [Machine.put_eq]
  cases v with
  | none => simpa using rest
  | some r =>
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨rest, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at ha
    simp only [List.mem_singleton] at hb
    obtain ⟨e, ⟨_, hk⟩, rfl⟩ := ha
    rw [hb]; exact hk

theorem icmpDrain_slots {cfg : Config} {s s' : Machine} (h : IcmpDrain cfg s s') :
    s'.slots = s.slots := by
  induction h with
  | done => rfl
  | control => rename_i ih; exact ih
  | error => rename_i ih; exact ih

theorem dispatch4_slots {cfg h payload fr rp inv} {s s' : Machine}
    (d : Dispatch4 cfg h payload fr rp inv s s') : s'.slots = s.slots := by
  cases d <;> first | rfl | (simp only [Machine.report, Machine.drop]; split <;> rfl)

theorem dispatch6_slots {cfg p limit protocol position fragmented linkGroup} {s s' : Machine}
    (d : Dispatch6 cfg p limit protocol position fragmented linkGroup s s') :
    s'.slots = s.slots := by
  cases d <;> rfl

theorem receive4_distinct {cfg : Config} {s s' : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b s') (d : SlotsDistinct s) : SlotsDistinct s' := by
  cases h with
  | whole =>
      rename_i dispatch
      rcases ‹_ = _ ∨ (_ ∧ _ = _)› with h1 | ⟨_, h1⟩
      · subst h1; exact distinct_of_slots (dispatch4_slots dispatch) d
      · subst h1
        exact distinct_of_slots (dispatch4_slots dispatch) (distinct_put _ _ _ d)
  | finish =>
      rename_i dispatch
      exact distinct_of_slots (dispatch4_slots dispatch) (distinct_put _ _ _ d)
  | keep => exact distinct_put _ _ _ d
  | irregularAbandon | ecnConflict | finishOversize =>
      exact distinct_of_slots rfl (distinct_put _ _ _ d)
  | badOption | sourceRouteFailed =>
      exact distinct_of_slots (by simp only [Machine.report, Machine.drop]; split <;> rfl) d
  | _ => exact distinct_of_slots rfl d

theorem receive6_distinct {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fragmented s')
    (d : SlotsDistinct s) : SlotsDistinct s' := by
  induction h with
  | upper => rename_i dispatch; exact distinct_of_slots (dispatch6_slots dispatch) d
  | atomic => rename_i ih; exact ih d
  | finish => rename_i ih; exact ih (distinct_put _ _ _ d)
  | keep => exact distinct_put _ _ _ d
  | overlap | oversizeRemove | inconsistentRemove | ecnConflict | finishTooLong =>
      exact distinct_of_slots rfl (distinct_put _ _ _ d)
  | problem | unaligned | tooLong | tooLongHeld | headless =>
      exact distinct_of_slots (by simp only [Machine.report, Machine.drop]; split <;> rfl) d
  | _ => exact d

/-- Every step keeps the slot keys distinct. -/
theorem transition_distinct {cfg : Config} {s s' : Machine} {m : Message}
    (h : Transition cfg s m s') (d : SlotsDistinct s) : SlotsDistinct s' := by
  cases h with
  | packet4 =>
      rename_i r handled
      exact distinct_of_slots (icmpDrain_slots handled) (receive4_distinct r d)
  | packet6 =>
      rename_i r handled
      exact distinct_of_slots (icmpDrain_slots handled) (receive6_distinct r d)
  | tick =>
      rename_i handled
      rw [SlotsDistinct, icmpDrain_slots handled]
      exact distinct_filter (fun e => !due cfg _ e) rfl d
  | tickFull => exact distinct_filter (fun e => !due cfg _ e) rfl d
  | finishFull4 => exact distinct_of_slots rfl (distinct_put _ _ _ d)
  | portUnreachable4 =>
      rename_i handled
      exact distinct_of_slots ((icmpDrain_slots handled).trans
        (by simp [Machine.forgetDelivery])) d
  | portUnreachable6 =>
      rename_i handled
      exact distinct_of_slots ((icmpDrain_slots handled).trans
        (by simp [Machine.forgetDelivery])) d
  | _ => exact distinct_of_slots rfl d

/-- An admitted step keeps the slot keys distinct; a congested one changes
nothing. -/
theorem admitted_distinct {cfg : Config} {s s' : Machine} {m : Message}
    (h : Admitted cfg s m s') (d : SlotsDistinct s) : SlotsDistinct s' := by
  cases h with
  | accept action => exact transition_distinct action d
  | congested => exact d

/-! ## Identification over a run (RFC 6864 4.3; RFC 8200 4.5)

`recent` holds each Identification this host used for a fragmentable datagram
with the time it becomes free. Receiving and ICMP processing never touch it.
A tick releases only entries whose time has come. So an Identification stays
taken from the send that used it until its lifetime is over, whatever the
engine does in between, and no rule can send it again before then.
-/

@[simp] theorem emit_recent (s : Machine) (o : Output) : (s.emit o).recent = s.recent := rfl
@[simp] theorem drop_recent (s : Machine) (r : Reason) (p : List UInt8) :
    (s.drop r p).recent = s.recent := rfl
@[simp] theorem report_recent (s : Machine) (a : Bool) (r : Report) :
    (s.report a r).recent = s.recent := by
  unfold Machine.report; split <;> rfl
@[simp] theorem put_recent (s : Machine) (k : Key) (v : Option Reassembly) :
    (s.put k v).recent = s.recent := rfl
@[simp] theorem deliver_recent (s : Machine) (d : Delivery) :
    (s.deliver d).recent = s.recent := rfl

theorem dispatch4_recent {cfg h payload fr rp inv} {s s' : Machine}
    (d : Dispatch4 cfg h payload fr rp inv s s') : s'.recent = s.recent := by
  cases d <;> simp

theorem dispatch6_recent {cfg p limit protocol position fragmented linkGroup} {s s' : Machine}
    (d : Dispatch6 cfg p limit protocol position fragmented linkGroup s s') :
    s'.recent = s.recent := by
  cases d <;> simp

theorem receive4_recent {cfg : Config} {s s' : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b s') : s'.recent = s.recent := by
  cases h with
  | whole =>
      rcases ‹_ = _ ∨ (_ ∧ _ = _)› with h1 | ⟨_, h1⟩
      · subst h1; exact dispatch4_recent (by assumption)
      · subst h1; exact (dispatch4_recent (by assumption)).trans (put_recent _ _ _)
  | finish =>
      rename_i dispatch
      exact (dispatch4_recent dispatch).trans (put_recent _ _ _)
  | _ => simp

theorem receive6_recent {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fragmented s') :
    s'.recent = s.recent := by
  induction h with
  | upper => rename_i dispatch; exact dispatch6_recent dispatch
  | atomic => rename_i ih; exact ih
  | finish => rename_i ih; exact ih.trans (put_recent _ _ _)
  | _ => simp

theorem icmpDrain_recent {cfg : Config} {s s' : Machine}
    (h : IcmpDrain cfg s s') : s'.recent = s.recent := by
  induction h with
  | done => rfl
  | control => rename_i ih; exact ih
  | error => rename_i ih; exact ih

/-- A step releases an Identification only when its lifetime is over. -/
theorem transition_recent {cfg : Config} {s s' : Machine} {m : Message}
    (h : Transition cfg s m s') (e : Key × Nat) (he : e ∈ s.recent) (live : s'.now < e.2) :
    e ∈ s'.recent := by
  cases h with
  | packet4 =>
      rename_i r handled
      rw [icmpDrain_recent handled, receive4_recent r]; exact he
  | packet6 =>
      rename_i r handled
      rw [icmpDrain_recent handled, receive6_recent r]; exact he
  | tick =>
      rename_i later handled
      have hn := (icmpDrain_keeps handled).1
      simp only [Machine.tick_eq] at hn
      rw [hn] at live
      rw [icmpDrain_recent handled]
      simp only [Machine.tick_eq, List.mem_filter, decide_eq_true_eq]
      exact ⟨he, live⟩
  | tickFull =>
      simp only [Machine.expire_eq, List.mem_filter, decide_eq_true_eq]
      exact ⟨he, live⟩
  | portUnreachable4 =>
      rename_i handled
      rw [icmpDrain_recent handled]; simpa [Machine.forgetDelivery] using he
  | portUnreachable6 =>
      rename_i handled
      rw [icmpDrain_recent handled]; simpa [Machine.forgetDelivery] using he
  | send4 => simp only [remember]; split <;> simp [he]
  | emitIcmp4 => simp only [remember]; split <;> simp [he]
  | probe4 => simp only [remember]; split <;> simp [he]
  | emitIcmp4Fragments => exact List.mem_append_left _ he
  | emitIcmp6Fragments => exact List.mem_append_left _ he
  | sendFragments4 => exact List.mem_append_left _ he
  | sendFragments6 => exact List.mem_append_left _ he
  | _ => exact he

/-- The engine reaches the second state from the first by its transitions. -/
abbrev Run (cfg : Config) (s : Machine) : Machine → Prop := Admission.Steps (Transition cfg) s

theorem run_recent {cfg : Config} {s s' : Machine} (run : Run cfg s s')
    (e : Key × Nat) (he : e ∈ s.recent) (live : s'.now < e.2) : e ∈ s'.recent := by
  induction run with
  | refl => exact he
  | step m first next ih =>
      exact transition_recent next e
        (ih (Nat.lt_of_le_of_lt (transition_now next) live)) live

/-- A send of a fragmentable IPv4 datagram takes its Identification for one
maximum datagram lifetime. -/
theorem remember_taken (cfg : Config) (s : Machine) (req : Send) (bytes : List UInt8)
    (fragmentable : v4DF bytes = false) :
    (Key.v4 req.source req.destination req.protocol (v4Identification bytes), s.now + cfg.mdl) ∈
      remember cfg s req bytes := by
  simp [remember, fragmentable]

/-- RFC 6864 4.3: "Sources emitting non-atomic datagrams MUST NOT repeat IPv4
ID values within one MDL for a given source address/destination
address/protocol tuple". RFC 8200 4.5: the Identification "must be different
than that of any other fragmented packet sent recently with the same Source
Address and Destination Address". Once an identity is taken, then through
every run of the engine, until its lifetime is over, no whole datagram that
may be fragmented and no set of fragments can be sent with it. Only an atomic
IPv4 datagram (Don't Fragment set) may carry the same value, since its
Identification means nothing (RFC 6864 4.1). -/
theorem identification_unique {cfg : Config} {s s' : Machine} (run : Run cfg s s')
    (k : Key) (free : Nat) (taken : (k, free) ∈ s.recent) (live : s'.now < free) :
    (∀ req bytes, k = Key.v4 req.source req.destination req.protocol (v4Identification bytes) →
      FreshId s' req bytes → v4DF bytes = true) ∧
    (∀ req id packets, k = Key.v4 req.source req.destination req.protocol id →
      ¬ Fragments4 cfg s' req id packets) ∧
    (∀ req id packets, k = Key.v6 req.source req.destination id →
      ¬ Fragments6 cfg s' req id packets) := by
  have held := run_recent run (k, free) taken live
  refine ⟨?_, ?_, ?_⟩
  · intro req bytes key fresh
    rcases fresh with atomic | unused
    · exact atomic
    · exact absurd (unused (k, free) held key) (Nat.not_le_of_lt live)
  · intro req id packets key fragments
    exact Nat.not_le_of_lt live (fragments.2.2.1 (k, free) held key)
  · intro req id packets key fragments
    exact Nat.not_le_of_lt live (fragments.2.2.2.2.2.1 (k, free) held key)

/-! ## The ICMPv6 error rate limit (RFC 4443 2.4(f))

"an IPv6 node MUST limit the rate of ICMPv6 error messages it originates". The
bucket holds at most `errorBurst` whole errors, a tick adds `errorRate` per
second and never more than the time that passed allows, and every ICMPv6 error
the engine originates takes one whole token that must be there.
-/

theorem error6_spends_credit {cfg : Config} {s : Machine} {r : Report} {effect : IcmpEffect}
    (h : ErrorAction cfg s r effect) (v6 : r.ipv6 = true) (originated : effect.outgoing ≠ []) :
    1000 ≤ s.errorCredit ∧ effect.credit = some (s.errorCredit - 1000) := by
  cases h with
  | send source quote sourceValid enabled credit =>
      exact ⟨credit v6, by simp [v6]⟩
  | limited => exact absurd rfl originated
  | disabled => exact absurd rfl originated
  | noSource => exact absurd rfl originated

theorem tick_credit (cfg : Config) (s : Machine) (now : Nat) :
    (s.tick cfg now).errorCredit ≤ cfg.errorBurst * 1000 ∧
    (s.tick cfg now).errorCredit ≤ s.errorCredit + (now - s.now) * cfg.errorRate :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-! ## RFC scenarios and rejection checks

These are checks of the existing endpoint relation. The wire examples are
imported from the protocol spec rather than copied into this package.
-/

namespace RfcExamples

open FictionetSpec.Ip.RfcExamples

set_option maxRecDepth 4096

/-- RFC 4303 section 2.6: dummy discard precedes both transport and
tunnel interpretation, with no error result. -/
example (a : IpsecSa) (payload : List UInt8) :
    IpsecOpenResult { a with protocol := 50 } 3 59 payload = .discard := by
  simp [IpsecOpenResult]

/-- RFC 6040 4.2 at an IPsec tunnel egress: an inner IPv6 packet that is
Not-ECT under an outer header marked CE is dropped; one that is ECT(0) under
the same outer header leaves the tunnel marked CE. -/
example (a : IpsecSa) (tunnel : a.tunnel = true) (ah : a.protocol = 51) :
    IpsecOpenResult a 3 41 ([0x60, 0x00] ++ List.replicate 38 0) = .discard ∧
    IpsecOpenResult a 3 41 ([0x60, 0x20] ++ List.replicate 38 0) =
      .tunnel true ([0x60, 0x30] ++ List.replicate 38 0) := by
  constructor <;> simp only [IpsecOpenResult, ah, tunnel] <;> decide

/-- RFC 6633 sections 3 and 8: a received IPv4 Source Quench is never valid
ICMP here, so `Dispatch4.icmpBad` discards it at the IP layer. -/
example (c : Control) (v4 : c.ipv6 = false) (quench : byteAt c.bytes 0 = 4) :
    ¬ ValidIcmp c := by
  simp [ValidIcmp, v4, quench, icmpError4]

/-- RFC 4303 section 3.4.3: replay without integrity is an invalid SA
configuration even before a packet can update its window. -/
example (a : IpsecSa) :
    ¬ IpsecSa.Valid { a with protocol := 50, replay := true, integrity := false } := by
  simp [IpsecSa.Valid]

/-- RFC 4303 section 2.6: under the service contract, the transform seals a
dummy packet (Next Header 59) for every outbound ESP SA that may still send,
with the SA's SPI and next sequence number. -/
example (crypto : IpsecTransforms) install receive send
    (contract : IpsecServiceContract crypto install receive send) (a : IpsecSa)
    (valid : a.Valid) (outbound : a.inbound = false) (esp : a.protocol = 50)
    (room : a.replay = true → a.sent + 1 < (if a.esn then 2^64 else 2^32)) :
    ∃ header data sealed, crypto.sealPacket a (a.sent + 1) 59 header data = some sealed ∧
      be32 sealed 4 = (a.sent + 1) % 2^32 := by
  obtain ⟨header, data, ⟨after, sealed⟩, sent⟩ := contract.sends_dummy a valid outbound esp room
  obtain ⟨-, -, -, sealedOk, -, sequenceOk, -⟩ :=
    contract.sends a 59 header data after sealed sent
  exact ⟨header, data, sealed, sealedOk, by simpa [esp] using sequenceOk⟩

/-- RFC 4302 3.3.3.1, A2: under the service contract, two headers with the
same form for the ICV (`FictionetSpec.Ip.ahSendForm`), for example ones that
differ only in TTL, seal to the same result under an AH SA. -/
example (crypto : IpsecTransforms) install receive send
    (contract : IpsecServiceContract crypto install receive send) (a : IpsecSa)
    (ah : a.protocol = 51) (sequence nh : Nat) (h1 h2 payload : List UInt8)
    (same : FictionetSpec.Ip.ahSendForm a.ipv6 h1 = FictionetSpec.Ip.ahSendForm a.ipv6 h2) :
    crypto.sealPacket a sequence nh h1 payload = crypto.sealPacket a sequence nh h2 payload := by
  rw [contract.ah_seals_send_form a sequence nh h1 payload ah, same,
    ← contract.ah_seals_send_form a sequence nh h2 payload ah]

/-- RFC 1122 3.2.1.8(e), destination: a received header whose flag 0
Timestamp option has one free slot is passed on with this host's nonstandard
timestamp (high bit set) in the slot and the pointer at 9. -/
def stampBase4 : List UInt8 :=
  [0x47, 0, 0, 28, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 10, 0, 0, 1]

example : stampHeader4 5 (some [10, 0, 0, 1]) (stampBase4 ++ [68, 8, 5, 0, 0, 0, 0, 0]) =
    stampBase4 ++ [68, 8, 9, 0, 128, 0, 0, 5] := by
  decide +kernel

/-- RFC 1122 3.2.1.8(e), origination: a requested Timestamp option in which
nothing is recorded gets this host's timestamp; one already stamped, such as
one reflected in an Echo Reply, is sent as it stands. -/
example (s : Machine) (req : Send) (now : s.now = 5) (source : req.source = [10, 0, 0, 1]) :
    (req.options = [68, 8, 5, 0, 0, 0, 0, 0] →
      originOptions4 s req = [68, 8, 9, 0, 128, 0, 0, 5]) ∧
    (req.options = [68, 8, 9, 0, 128, 0, 0, 2] →
      originOptions4 s req = [68, 8, 9, 0, 128, 0, 0, 2]) := by
  constructor <;> intro options <;> rw [originOptions4, paddedOptions4, now, source, options] <;>
    decide +kernel

/-- RFC 791 3.2 step (14), "TL <- TDL+(IHL*4)": the offset-zero fragment's
header (Total Length 28, Don't Fragment clear, More Fragments set) for a
datagram of 100 data octets becomes a header with Total Length 120 and More
Fragments and Fragment Offset clear. -/
example : reassembled4 [0x45, 0, 0, 28, 0, 1, 0x20, 0, 64, 51, 0xAB, 0xCD,
      192, 0, 2, 1, 10, 0, 0, 1] 100 =
    [0x45, 0, 0, 120, 0, 1, 0, 0, 64, 51, 0xAB, 0xCD, 192, 0, 2, 1, 10, 0, 0, 1] := by
  decide +kernel

/-- RFC 1122 section 3.2.2.1: a received Destination Unreachable, whatever its
code, is never proof of a dead gateway. Reporting it leaves the failed-gateway
list as it was; negative delivery advice can add to it. -/
example (cfg : Config) (s : Machine) (c : Control) :
    ((reportReceived cfg s c).apply s).failed = s.failed := by
  simp only [reportReceived]
  split <;> simp [IcmpEffect.apply]

/-- RFC 1122 section 3.2.2.1: a Port Unreachable whose quote names its
protocol reaches the transport as a `TransportError`. -/
example (cfg : Config) (s : Machine) (c : Control) (p position : Nat)
    (v4 : c.ipv6 = false) (quoted : quotedProtocol4 (errorQuote c) = some (p, position)) :
    .transportError ⟨c, p, (errorQuote c).take position, (errorQuote c).drop position,
      .v4 (icmp4Message c.bytes)⟩ ∈ (reportReceived cfg s c).output := by
  simp [reportReceived, v4, quoted]

def local6 : List UInt8 := [32, 1, 13, 184, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def config : Config :=
  { local4 := fun a => a == [198, 51, 100, 2]
    broadcast4 := fun _ => false
    groups4 := fun _ => false
    own6 := fun a => a == local6
    anycast6 := fun _ => false
    groups6 := fun _ => true
    upper4 := fun n => n == 6
    upper6 := fun n => n == 6
    upperHeader := fun n => if n = 6 then 20 else 8
    knownOption6 := fun _ => false
    mask4 := fun _ => 0xffffff00
    onLink6 := fun _ => false
    gateways4 := [[198, 51, 100, 254]]
    gateways6 := []
    mtu4 := 1500, mtu6 := 1500, emtu4 := 1500, emtu6 := 1500
    timeout4 := 60000, slots := 4, mdl := 120000
    defaultTtl := 64, defaultHopLimit := 64
    errorRate := 10, errorBurst := 10, probeInterval := 60000
    unreachable6 := true, discover4 := true, discover6 := true
    oldMtu := fun current _ _ => if 68 < current then 68 else current }

theorem config_valid : config.Valid := by
  refine
    { mtu4 := by decide, mtu6 := by decide
      emtu4 := by decide, emtu6 := by decide
      timeout4 := by decide, slots := by decide, mdl := by decide
      rows := by decide, history := fun _ => by decide, paths := fun _ => by decide
      fragments := by decide, budget := by decide, recent := by decide, routes := by decide
      gateways := ⟨by decide, by decide⟩
      ttl := by decide, hopLimit := by decide
      errorRate := by decide, errorBurst := by decide
      probeInterval := by decide, pmtuAge := ?_
      icmpHeader := by decide, udpHeader := by decide, tcpHeader := by decide
      local4 := ?_, own6 := ?_, source6 := ?_, oldMtu := ?_
      allNodes6 := by decide, solicitedNodes6 := ?_ }
  · intro interval h
    have eq : interval = 600000 := by simpa [config] using h.symm
    omega
  · intro a h
    have eq : a = [198, 51, 100, 2] := by simpa [config] using h
    subst a
    decide
  · intro a h
    have eq : a = local6 := by simpa [config] using h
    subst a
    decide
  · exact ⟨local6, by decide⟩
  · intro current total headerOctets h
    dsimp [config]
    split <;> omega
  · intro a _ _
    rfl

def start : Machine :=
  { now := 0, slots := [], received := [], delivered := [], transmitted := []
    controls := [], errors := [], icmpTransmitted := [], sent := []
    errorCredit := 10000, errorSendCredit := 10000
    ttl := 64, hopLimit := 64, recent := [], pathMtu := [], routes := [], failed := [] }

example : Initial config start := by
  exact ⟨config_valid, by decide⟩

def receivedOriginal : Machine :=
  start.deliver (delivery4 (header4 original) (payload4 original) (datagram4 original)
    (mayReport4 config (datagram4 original) .unicast) (some [198, 51, 100, 2]))

/-- RFC 791 Appendix A, example two: the whole original is locally delivered
to TCP. This is a complete named transition from a valid initial machine. -/
theorem original_received : Transition config start (.packet4 original .unicast) receivedOriginal := by
  apply Transition.packet4 start receivedOriginal receivedOriginal original .unicast
  · apply Receive4.whole start start receivedOriginal original .unicast
    · unfold WellFormed4 ChecksumVerifies
      decide +kernel
    · unfold Addressed4
      decide +kernel
    · unfold Clean4
      decide +kernel
    · decide +kernel
    · exact Or.inl rfl
    · apply Dispatch4.upper start (some [198, 51, 100, 2])
      · decide +kernel
      · decide +kernel
      · unfold SpecDest
        change some [198, 51, 100, 2] = some (destination4 (header4 original))
        decide +kernel
  · apply IcmpDrain.done <;> rfl

example : receivedOriginal.received = [.deliver
    ⟨false, [192, 0, 2, 1], [198, 51, 100, 2], 6, header4 original,
      some [198, 51, 100, 2], List.replicate 452 42, datagram4 original, true⟩] := by
  change [Output.deliver (delivery4 (header4 original) (payload4 original) (datagram4 original)
    (mayReport4 config (datagram4 original) .unicast) (some [198, 51, 100, 2]))] = _
  congr 2

/-- A named bad run: setting TTL zero cannot succeed silently
(RFC 1122 section 3.2.1.7). The legal refusal is also witnessed. -/
def zeroTtlRun : Machine := { start with ttl := 0 }

example : ¬ Transition config start (.setTtl 0) zeroTtlRun := by
  intro h
  cases h
  simp_all

example : Transition config start (.setTtl 0) (start.emit (.refusedSetting 0)) := by
  exact Transition.setTtlRefused start 0 (by decide)

/-- RFC 1191 section 5, the recommended plateau search, including old
routers that quote a total length with an extra header included. -/
example : legacyMtu 2002 1500 20 = 1492 ∧ legacyMtu 1500 1500 20 = 1006 ∧
    legacyMtu 1492 1500 20 = 1006 ∧
    legacyMtu 1006 1006 20 = 508 ∧ legacyMtu 296 296 20 = 68 := by decide

/-- RFC 1191 section 3 and RFC 8201 section 4: minima and probe floors. -/
example : PathMtuValid config false 68 ∧ ¬ PathMtuValid config false 67 ∧
    PathMtuValid config true 1280 ∧ ¬ PathMtuValid config true 1279 := by
  unfold PathMtuValid
  decide

def smallPath : PathMtu :=
  { ipv6 := false, source := [198, 51, 100, 2], destination := [192, 0, 2, 1],
    tos := 0, mtu := 1400, lastError := some 0, lastIncrease := some 0 }

example : ¬ ProbeAllowed config { start with now := 299999, pathMtu := [smallPath] }
    false [198, 51, 100, 2] [192, 0, 2, 1] 0 ∧
    ProbeAllowed config { start with now := 300000, pathMtu := [smallPath] }
      false [198, 51, 100, 2] [192, 0, 2, 1] 0 := by
  simp [ProbeAllowed, config, smallPath]

/-- RFC 8200 section 4.5: a later fragment keeps the first-arrival time,
and the sixty-second deadline is exact. -/
def pending : Reassembly := ⟨0, [⟨0, [1, 2, 3, 4, 5, 6, 7, 8], true, 0⟩], none, none, false⟩
def fragmentKey : Key := .v6 local6 local6 111
def holding : Machine := { start with slots := [(fragmentKey, pending)] }

example : (accumulate 59000 (some pending) ⟨8, [9], false, 0⟩ none).first = 0 ∧
    due config 59999 (fragmentKey, pending) = false ∧
    due config 60000 (fragmentKey, pending) = true := by decide

example : (holding.tick config 59999).slots = [(fragmentKey, pending)] ∧
    (holding.tick config 60000).slots = [] := by
  have before : due config 59999 (fragmentKey, pending) = false := by decide
  have after : due config 60000 (fragmentKey, pending) = true := by decide
  constructor
  · simp [Machine.tick_eq, holding, before]
  · simp [Machine.tick_eq, holding, after]

/-- An Identification and a sent packet are held to the last millisecond of
their lifetime and released on the tick that reaches it. -/
example :
    let busy : Machine :=
      { start with recent := [(fragmentKey, 120000)], sent := [⟨true, [], 240000⟩] }
    (busy.tick config 119999).recent = [(fragmentKey, 120000)] ∧
    (busy.tick config 120000).recent = [] ∧
    (busy.tick config 239999).sent.length = 1 ∧
    (busy.tick config 240000).sent.length = 0 ∧
    (busy.tick config 240000).storage = 0 := by decide +kernel

example : Transition config holding (.tick 60000) (holding.tick config 60000) := by
  apply Transition.tick holding (holding.tick config 60000) 60000 (by decide)
  apply IcmpDrain.done
  · rfl
  · simp [Machine.tick_eq, holding, start, expiryReport, pending]

/-- RFC 4291 2.7: a packet to a multicast address with scop 0 is dropped even
when that group is configured as joined, and is never sent. -/
example (cfg : Config) (p : List UInt8)
    (reserved : destination6 p = [255, 0] ++ List.replicate 13 0 ++ [1]) :
    ¬ Addressed6 cfg p := by
  intro addressed
  have scope := addressed.2.2.2.2
  rw [reserved] at scope
  exact absurd scope (by decide)

example (cfg : Config) (s : Machine) (req : Send)
    (reserved : req.destination = [255, 0] ++ List.replicate 13 0 ++ [1]) :
    ¬ Sendable6 cfg s req := by
  intro sendable
  have scope : scopeZero6 req.destination = false := by
    unfold Sendable6 at sendable
    exact sendable.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [reserved] at scope
  exact absurd scope (by decide)

/-- Rejection list: bad IPv4 version/checksum, loopback and multicast
sources, malformed ND options and fragmented Neighbor Discovery. -/
example : ¬ WellFormed4 (FictionetSpec.Ip.overwrite minimal 0 [0x65]) ∧
    ¬ WellFormed4 (FictionetSpec.Ip.overwrite minimal 10 [0, 0]) := by
  unfold WellFormed4 ChecksumVerifies
  decide +kernel



end RfcExamples

/-! ## Implementation interface

One engine serves one configured interface. The world owns the link, clock,
address assignment, transport delivery evidence and cryptographic provider.
`Config`, `Send`, `Message`, `Output` and `Frame` above are its concrete API
values. Lists of octets can be represented by caller-owned slices or spans;
the interpretation function must preserve their contents and order.

The Rust API is the `Api` record returned by `Engine.api`; it exposes no raw
transition operation. Its `submit` operation consumes one
message. `some` means it took that input. `none` means the input was not taken:
an internal take message is refused by the public entry point; other messages
have no enabled transition, for example a backwards clock or a stale delivery
callback. A rejected send or setting is consumed and
queues the existing refusal output. Packet inputs include every malformed byte
string. Implementations cannot use packet validity as a precondition.

There is one way to take a queued item. `Engine.receive` and
`Engine.transmit` read the head with `peekReceived` or `peekTransmitted`, then
step `takeReceived` or `takeTransmitted` (the `Transition.receive` and
`Transition.transmitted` rules). Callers use these two functions.
`Engine.step` is the internal transition primitive, used by those wrappers;
it is not an additional Rust entry point. `Engine.submit` rejects both take
messages, so the public message operation cannot silently lose a queue item.

ICMP work belongs to the engine. `pendingIcmp` observes its head without
transferring responsibility for the queue to the caller. The internal
`emitIcmp` transition checks both an encoded body (`IcmpEncoded`) and complete
IP packets or fragments (`Emits4`, `Emits6`, `Fragments4`, `Fragments6`).
`icmpEncoded_of_icmp4` and `icmpEncoded_of_icmp6` relate successful codec body
encodings to the body check, with the latter's explicit address and length
premises. They do not establish encodability of every queued message or
packet emission progress. There is currently no complete proved codec-to-engine
adapter for this work; the previously described external driver workflow is
not a guaranteed Rust API. All produced link frames go through
`Engine.transmit`; the link resolves each frame's selected next hop.

The engine's receive path does not call the codec. `wellFormed4_iff` proves
that its silent-discard check is exactly the protocol's five IPv4 header
rules. `optionFault_none_iff` connects option acceptance to the shared protocol
validator; `shortRecordRoute_not_delivered` rejects the old counterexample.
Two of the protocol's host contracts follow from `Obligations` by theorems
below. Host acceptance, in both directions: `addressed4_iff` and
`addressed6_iff` prove that the engine takes a datagram as addressed to it
exactly when the protocol's `Ipv4DestinedForHost`, `Ipv4SourceInvalid`,
`Ipv6DestinedForNode` and `Ipv6SourceInvalid` say so; `routeOpen4_iff` proves
its incomplete-source-route test is the protocol's
`Ipv4IncompleteSourceRoute`; `hostDelivery4_accept`, `hostDelivery4_discard`
and `hostDelivery6` conclude the protocol's `Ipv4HostDelivery` and
`Ipv6HostDelivery` for what the engine delivers and for what it discards; and
`receive4_unaddressed` and `packet6_unaddressed` prove a discard has no
effect. Identification
uniqueness: `Obligations.identification` proves, for every implementation and
every sequence of its steps, that a used Identification stays taken for its
lifetime and cannot be sent again (RFC 6864 4.3; RFC 8200 4.5).

The other protocol contracts are joined in their own modules, which import
this one:
* `IpRateLimit`: `Icmp6RateLimited` over every trace and for every
  implementation (`trace_limited`, `Obligations.rate_limited`).
* `IpReassembly4`: what `Receive4.finish` dispatches is the protocol's
  `Ipv4Reassembly` of the fragments received, within the timeout
  (`reassembly_sound`), and a complete aligned set of at most 576 octets is
  delivered (`delivers_576`).
* `IpReassembly6`: what `Receive6.finish` continues with is the protocol's
  `Ipv6Reassembly` of the fragments received (`finish_reassembly`), with the
  timeout and overlap reports (`timeout_report`, `overlap_report`).
* `IpIcmpResponder`: received ICMP and ICMPv6 messages get an action
  `Icmp4AllowedAction` and `Icmp6AllowedAction` allow, and originated errors
  meet `Icmp4ErrorForbidden`, `Icmp4Quote`, `Icmp6ErrorForbidden`,
  `Icmp6Quote`, `Icmp6SourceAddress` and `Icmp6NotForCongestion`.
* `IpSpecDone`: the memory bound and the absence of deadlock.

Not yet joined: instances of `Ipv4ReassemblyContract`,
`Ipv4TimedReassemblyContract` and `Ipv6ReassemblyContract` for a function
defined from the engine; `EchoReplyFor` and `Icmp6EchoReplyFor` on the encoded
reply; `Icmp4ErrorFor` and `Icmp6ErrorFor`. Each module's header says exactly
what it leaves open.
-/

namespace Interface

/-- Link demultiplexing has already selected the family and stripped the link
header. The IPv4 link classification and the IPv6 group flag are the actual
link indication, not an inference from the IP destination. IPv4 link padding may remain in `bytes`.
ARP is processed by the link. Transmission failures retain the attempted hop. -/
abbrev LinkInput := StackBoundary.IpInput (List UInt8)

namespace LinkInput
@[match_pattern] abbrev ipv4 (bytes : List UInt8) (link : LinkCast) : LinkInput :=
  StackBoundary.IpInput.ipv4 bytes link
@[match_pattern] abbrev ipv6 (bytes : List UInt8) (multicast : Bool) : LinkInput :=
  StackBoundary.IpInput.ipv6 bytes multicast
end LinkInput

def LinkInput.message : LinkInput → Message
  | .ipv4 bytes link => .packet4 bytes link
  | .ipv6 bytes multicast => .packet6 bytes multicast
  | .failure report => .linkFailure report

/-- The queue item is exactly the value handed above, and only that item is
removed. `Delivery` retains headers, options, specific destination and the
original error context; `transportError` retains the entire quotation. -/
def ProducesUpper (before : Machine) (output : Output) (after : Machine) : Prop :=
  ∃ rest, before.received = output :: rest ∧ after = { before with received := rest }

/-- Link output contains the complete IP packet and the route-selected next
hop. Link address resolution and physical transmission remain below IP. -/
def ProducesLower (before : Machine) (frame : Frame) (after : Machine) : Prop :=
  ∃ rest, before.transmitted = frame :: rest ∧ after = { before with transmitted := rest }

/-- Every ordinary action obeys the engine relation, including its address
checks, reassembly, error suppression, routing and PMTU behavior. Resource
drops are explicit, and cannot consume an upper request. -/
def Guarantees (cfg : Config) (before : Machine) (input : Message) (after : Machine) : Prop :=
  Admitted cfg before input after

/-- The adapter can select the Ethernet protocol without a second family tag.
It reads the wire version, leaving unsupported values explicit. -/
def etherType (frame : Frame) : Option Nat :=
  if byteAt frame.bytes 0 / 16 = 4 then some 0x0800
  else if byteAt frame.bytes 0 / 16 = 6 then some 0x86dd else none

/-- A constructive initial state for any valid configuration and initial
millisecond clock. This witnesses that initialization is not an empty duty. -/
def start (cfg : Config) (now : Nat) : Machine :=
  { now := now, slots := [], received := [], delivered := [], transmitted := []
    controls := [], errors := [], icmpTransmitted := [], sent := []
    errorCredit := cfg.errorBurst * 1000, errorSendCredit := cfg.errorBurst * 1000
    ttl := cfg.defaultTtl, hopLimit := cfg.defaultHopLimit
    recent := [], pathMtu := [], routes := [], failed := [] }

theorem start_initial (cfg : Config) (valid : cfg.Valid) (now : Nat) :
    Initial cfg (start cfg now) := by
  exact ⟨valid, by simp [start]⟩

theorem start_storage (cfg : Config) (now : Nat) : (start cfg now).storage = 0 := by
  simp [start, Machine.storage, storageList]

theorem start_fits (cfg : Config) (now : Nat) : (start cfg now).Fits cfg := by
  simp [Machine.Fits, start, Machine.storage, storageList]

theorem storage_receive (s : Machine) (o : Output) (rest : List Output)
    (head : s.received = o :: rest) :
    ({ s with received := rest } : Machine).storage ≤ s.storage := by
  simp only [Machine.storage, head, storageList, Admission.charge_cons]
  omega

theorem storage_transmit (s : Machine) (f : Frame) (rest : List Frame)
    (head : s.transmitted = f :: rest) :
    ({ s with transmitted := rest } : Machine).storage ≤ s.storage := by
  simp only [Machine.storage, head, storageList, Admission.charge_cons]
  omega

theorem fits_receive {cfg : Config} (s : Machine) (o : Output) (rest : List Output)
    (head : s.received = o :: rest) (fits : s.Fits cfg) :
    ({ s with received := rest } : Machine).Fits cfg := by
  have h := storage_receive s o rest head
  unfold Machine.Fits at fits ⊢
  simp only [head, List.length_cons] at fits ⊢
  omega

theorem fits_transmit {cfg : Config} (s : Machine) (f : Frame) (rest : List Frame)
    (head : s.transmitted = f :: rest) (fits : s.Fits cfg) :
    ({ s with transmitted := rest } : Machine).Fits cfg := by
  have h := storage_transmit s f rest head
  unfold Machine.Fits at fits ⊢
  simp only [head, List.length_cons] at fits ⊢
  omega

/-- The security service has its own association state. These are the exact
operations of `IpsecServiceContract`, not an unchecked accept/reject callback. -/
structure Security where
  crypto : IpsecTransforms
  install : List IpsecSa → IpsecSa → Option (List IpsecSa)
  receive : List IpsecSa → Delivery → List IpsecSa × IpsecCleartext
  send : IpsecSa → Nat → List UInt8 → List UInt8 → Option (IpsecSa × List UInt8)

/-- `view` only converts representation; it must not validate, repair, encode
or filter data. All protocol decisions belong to the implementation's calls.
The public observers let a Rust caller consume outputs without reading state.

`supports`, `clock` and `takes` are what the implementation's machine can
hold: the configurations it can be built for, the clock values it can start
at, and the messages it can be handed in a state. They hold only real
machine limits (a clock or counter below 2^64, a length that fits in memory
and in a machine word), never a protocol limit. `Obligations` owes
construction and progress inside them, and soundness everywhere: a call that
succeeds is a spec step whatever it was handed, so an input outside the
domain is refused with the state as it was or is taken as the spec takes
it. -/
structure Engine (State : Type) where
  supports : Config → Prop
  clock : Nat → Prop
  takes : State → Message → Prop
  new : Config → Nat → Option State
  /-- Internal transition primitive; the public message operation is `submit`. -/
  step : State → Message → Option State
  peekReceived : State → Option Output
  peekTransmitted : State → Option Frame
  pendingIcmp : State → Option IcmpOutgoing
  view : State → Machine
  codec : FictionetSpec.Ip.Interface.Codec
  security : Security

/-- Public message entry point. Queue items can be removed only through the
operations that return them to the caller. -/
def Engine.submit {State : Type} (e : Engine State) (s : State) : Message → Option State
  | .takeReceived | .takeTransmitted => none
  | message => e.step s message

/-- The link has stripped its header and supplied the actual link group flag
and family. No assumption on the IP bytes is required, including validity or
agreement with the stateless codec. -/
def Engine.input {State : Type} (e : Engine State) (s : State) (input : LinkInput) : Option State :=
  e.submit s input.message

theorem Engine.submit_takeReceived {State : Type} (e : Engine State) (s : State) :
    e.submit s .takeReceived = none := rfl

theorem Engine.submit_takeTransmitted {State : Type} (e : Engine State) (s : State) :
    e.submit s .takeTransmitted = none := rfl

/-- Hand the head of the receive queue to the transport or service above:
read it, then step `takeReceived`. This is the only drain of that queue. -/
def Engine.receive {State : Type} (e : Engine State) (s : State) : Option (Output × State) :=
  match e.peekReceived s with
  | none => none
  | some output => (e.step s .takeReceived).map (fun after => (output, after))

/-- Hand the head of the link queue to the link: read it, then step
`takeTransmitted`. This is the only drain of that queue. -/
def Engine.transmit {State : Type} (e : Engine State) (s : State) : Option (Frame × State) :=
  match e.peekTransmitted s with
  | none => none
  | some frame => (e.step s .takeTransmitted).map (fun after => (frame, after))

/-- The Rust engine API. The transition primitive is a refinement-model
operation and is absent from this record. Both output operations return the
value and the successor state together. -/
structure Api (State : Type) where
  new : Config → Nat → Option State
  input : State → LinkInput → Option State
  submit : State → Message → Option State
  receive : State → Option (Output × State)
  transmit : State → Option (Frame × State)

def Engine.api {State : Type} (e : Engine State) : Api State :=
  ⟨e.new, e.input, e.submit, e.receive, e.transmit⟩

theorem Engine.api_take_refused {State : Type} (e : Engine State) (s : State) :
    e.api.submit s .takeReceived = none ∧ e.api.submit s .takeTransmitted = none :=
  ⟨rfl, rfl⟩

/-- Reachability is generated by actual successful calls; queue drains are
steps. An implementation cannot choose an empty invariant for these duties. -/
inductive Engine.Reachable {State : Type} (e : Engine State) (cfg : Config) : State → Prop where
  | initial (now s) (valid : cfg.Valid) (created : e.new cfg now = some s) : e.Reachable cfg s
  | step (s after message) (before : e.Reachable cfg s)
      (stepped : e.step s message = some after) : e.Reachable cfg after

example (bytes : List UInt8) (link : LinkCast) :
    (LinkInput.ipv4 bytes link).message = .packet4 bytes link := rfl

example : etherType ⟨[192, 0, 2, 1], [0x45]⟩ = some 0x0800 ∧
    etherType ⟨[], [0x60]⟩ = some 0x86dd ∧ etherType ⟨[], []⟩ = none := by decide

/-- The spec-owned implementation duties cover every input at every reachable
state. Progress depends on admitted actions, and lower packet admission can
always consume an enabled input even when its ordinary result cannot fit.
The storage bound includes every dynamic field of the projected machine.
These fields include the initialization, safety, closure and enabled-input
progress required by `RequiredRefinement`, plus concrete queue observations.
The protocol contracts listed at the top of this section are not among
them. -/
structure Obligations {State : Type} (e : Engine State) : Prop where
  initializes : ∀ cfg now, cfg.Valid → e.supports cfg → e.clock now →
    ∃ s, e.new cfg now = some s
  initial : ∀ cfg now s, cfg.Valid → e.new cfg now = some s →
    Initial cfg (e.view s) ∧ (e.view s).now = now
  step_sound : ∀ cfg s message after, e.Reachable cfg s →
    e.step s message = some after → Guarantees cfg (e.view s) message (e.view after)
  step_progress : ∀ cfg s message, e.Reachable cfg s → e.takes s message →
    (∃ after, Admitted cfg (e.view s) message after) →
    ∃ after, e.step s message = some after
  /-- The two queue drains carry no value from the caller, so every
  reachable state takes them. -/
  drains : ∀ cfg s, e.Reachable cfg s → e.takes s .takeReceived ∧ e.takes s .takeTransmitted
  capacity : ∀ cfg s, e.Reachable cfg s → (e.view s).Fits cfg
  peekReceived : ∀ cfg s, e.Reachable cfg s → e.peekReceived s = (e.view s).received.head?
  peekTransmitted : ∀ cfg s, e.Reachable cfg s →
    e.peekTransmitted s = (e.view s).transmitted.head?
  pendingIcmp : ∀ cfg s, e.Reachable cfg s →
    e.pendingIcmp s = (e.view s).icmpTransmitted.head?
  codec : FictionetSpec.Ip.Interface.Obligations e.codec
  security : IpsecServiceContract e.security.crypto e.security.install e.security.receive e.security.send

/-- Successful public messages obey the same transition duties and stay
reachable. Internal queue messages cannot succeed through this operation. -/
theorem Obligations.submit_sound {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s after : State} (r : e.Reachable cfg s) (message : Message)
    (taken : e.submit s message = some after) :
    Guarantees cfg (e.view s) message (e.view after) ∧ e.Reachable cfg after := by
  have primitive : e.step s message = some after := by
    cases message <;> simp_all [Engine.submit]
  exact ⟨o.step_sound cfg s message after r primitive, .step s after message r primitive⟩

/-- Every enabled public message makes progress. The two internal take
messages are serviced exclusively by the value-returning queue operations. -/
theorem Obligations.submit_progress {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s : State} (r : e.Reachable cfg s) (message : Message)
    (receive : message ≠ .takeReceived) (transmit : message ≠ .takeTransmitted)
    (taken : e.takes s message)
    (enabled : ∃ after, Admitted cfg (e.view s) message after) :
    ∃ after, e.submit s message = some after := by
  have call : e.submit s message = e.step s message := by
    cases message <;> simp_all [Engine.submit]
  rw [call]
  exact o.step_progress cfg s message r taken enabled

/-- The lower boundary is an actual operation covered by the implementation
duties. Its result is exactly a transition on the supplied family, bytes and
link indication; every enabled packet input the engine can hold must be
consumed. -/
theorem Obligations.input {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s : State} (r : e.Reachable cfg s) (input : LinkInput) :
    (∀ after, e.input s input = some after →
      Guarantees cfg (e.view s) input.message (e.view after) ∧ e.Reachable cfg after) ∧
    (e.takes s input.message → (∃ after, Admitted cfg (e.view s) input.message after) →
      ∃ after, e.input s input = some after) := by
  have call : e.input s input = e.step s input.message := by
    cases input <;> rfl
  rw [call]
  exact ⟨fun after h => ⟨o.step_sound cfg s _ after r h, .step s after _ r h⟩,
    o.step_progress cfg s _ r⟩

/-- Resource exhaustion never blocks an otherwise enabled lower input. It
is either processed normally or consumed by the explicit congestion rule. -/
theorem Obligations.lower_progress {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s : State} (r : e.Reachable cfg s) (input : LinkInput)
    (taken : e.takes s input.message)
    (enabled : ∃ after, Transition cfg (e.view s) input.message after) :
    ∃ after, e.input s input = some after := by
  apply (o.input cfg r input).2 taken
  apply admitted_lower _ enabled
  cases input <;> trivial

/-- `Engine.receive` hands over exactly the head of the receive queue and
removes only it; it fails only on an empty queue. -/
theorem Obligations.receive {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s : State} (r : e.Reachable cfg s) :
    match (e.view s).received with
    | [] => e.receive s = none
    | output :: _ => ∃ after, e.receive s = some (output, after) ∧
        ProducesUpper (e.view s) output (e.view after) ∧ e.Reachable cfg after := by
  have peek := o.peekReceived cfg s r
  split
  · rename_i empty
    simp [Engine.receive, peek, empty]
  · rename_i output rest head
    obtain ⟨after, stepped⟩ :=
      o.step_progress cfg s .takeReceived r (o.drains cfg s r).1
        ⟨_, .accept (.receive _ output rest head)
          (fits_receive _ _ _ head (o.capacity cfg s r))⟩
    refine ⟨after, by simp [Engine.receive, peek, head, stepped], ?_, .step s after _ r stepped⟩
    have sound : Transition cfg (e.view s) .takeReceived (e.view after) :=
      (o.step_sound cfg s _ after r stepped).upper (by simp [Message.lower])
    generalize e.view after = m' at sound ⊢
    generalize e.view s = m at sound head ⊢
    cases sound with
    | receive o' rest' head' => rw [head] at head'; cases head'; exact ⟨rest, head, rfl⟩

/-- `Engine.transmit` hands over exactly the head of the link queue and
removes only it; it fails only on an empty queue. -/
theorem Obligations.transmit {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s : State} (r : e.Reachable cfg s) :
    match (e.view s).transmitted with
    | [] => e.transmit s = none
    | frame :: _ => ∃ after, e.transmit s = some (frame, after) ∧
        ProducesLower (e.view s) frame (e.view after) ∧ e.Reachable cfg after := by
  have peek := o.peekTransmitted cfg s r
  split
  · rename_i empty
    simp [Engine.transmit, peek, empty]
  · rename_i frame rest head
    obtain ⟨after, stepped⟩ :=
      o.step_progress cfg s .takeTransmitted r (o.drains cfg s r).2
        ⟨_, .accept (.transmitted _ frame rest head)
          (fits_transmit _ _ _ head (o.capacity cfg s r))⟩
    refine ⟨after, by simp [Engine.transmit, peek, head, stepped], ?_, .step s after _ r stepped⟩
    have sound : Transition cfg (e.view s) .takeTransmitted (e.view after) :=
      (o.step_sound cfg s _ after r stepped).upper (by simp [Message.lower])
    generalize e.view after = m' at sound ⊢
    generalize e.view s = m at sound head ⊢
    cases sound with
    | transmitted f' rest' head' => rw [head] at head'; cases head'; exact ⟨rest, head, rfl⟩

/-- The interface obligations meet the original `RequiredRefinement` for every
valid configuration the engine supports, started at a clock it can hold,
with reachability generated by the engine's own calls. -/
theorem Obligations.refines {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) (valid : cfg.Valid) (supported : e.supports cfg) (now : Nat)
    (clock : e.clock now) :
    RequiredRefinement cfg e.step e.view (e.Reachable cfg) e.takes
      e.security.crypto e.security.install e.security.receive e.security.send := by
  refine ⟨o.security, valid, ?_, ?_, ?_⟩
  · obtain ⟨s, created⟩ := o.initializes cfg now valid supported clock
    exact ⟨s, .initial now s valid created, (o.initial cfg now s valid created).1⟩
  · intro s message after reachable stepped
    exact ⟨.step s after message reachable stepped,
      o.step_sound cfg s message after reachable stepped⟩
  · intro s message reachable taken enabled
    obtain ⟨after, stepped⟩ := o.step_progress cfg s message reachable taken enabled
    simp [stepped]

/-! ### Codec and engine agreement

Facts relating the engine's octet checks to the protocol codec. They import
no translation and are about the two specs only. -/

section Agreement

open FictionetSpec.Ip (Icmp4Encodes Icmp6Encodes icmp4Meaning icmp6Meaning icmpType icmpCode
  withChecksum pseudoHeader6 Icmp4HasError icmp4MinLength icmp4UnusedOctets)

theorem byteAt_append_left (a b : List UInt8) (i : Nat) (h : i < a.length) :
    byteAt (a ++ b) i = byteAt a i := by
  simp only [byteAt, List.getElem?_append_left h]

theorem byteAt_append_right (a b : List UInt8) (i : Nat) (h : a.length ≤ i) :
    byteAt (a ++ b) i = byteAt b (i - a.length) := by
  simp only [byteAt, List.getElem?_append_right h]

theorem be16_eq (b : List UInt8) (i : Nat) : be16 b i = byteAt b i * 256 + byteAt b (i + 1) := by
  simp [be16, FictionetSpec.Ip.beNat, List.range_succ]

/-- The 16-bit field a sender writes reads back as the value written. -/
theorem be16_overwrite (z : List UInt8) (off v : Nat) (room : off + 2 ≤ z.length)
    (small : v < 65536) : be16 (overwrite z off (natBytes 2 v)) off = v := by
  have take_len : (z.take off).length = off := by simp; omega
  have at_k (k : Nat) (hk : k < 2) :
      byteAt (overwrite z off (natBytes 2 v)) (off + k) = byteAt (natBytes 2 v) k := by
    rw [overwrite, List.append_assoc, byteAt_append_right _ _ _ (by omega), take_len,
      show off + k - off = k by omega, byteAt_append_left _ _ _ (by simp [natBytes]; omega)]
  have e0 := at_k 0 (by omega)
  rw [Nat.add_zero] at e0
  rw [be16_eq, e0, at_k 1 (by omega)]
  simp [byteAt, natBytes, List.range_succ]
  omega

theorem withChecksum_be16 (m : List UInt8) (off : Nat) (room : off + 2 ≤ m.length) :
    be16 (withChecksum m off) off =
      Wire.internetChecksum (toWire (overwrite m off [0, 0])) := by
  unfold withChecksum
  apply be16_overwrite
  · simp [overwrite]; omega
  · unfold Wire.internetChecksum; omega

theorem icmp4Message_of_meaning {m : List UInt8} {x : Icmp4Message}
    (h : icmp4Meaning m = some x) : icmp4Message m = x := by
  unfold icmp4Meaning at h
  unfold icmp4Message
  simp only [icmpType, icmpCode] at h
  obtain ⟨t, ht⟩ : ∃ t, byteAt m 0 = t := ⟨_, rfl⟩
  simp only [ht] at h ⊢
  clear ht
  split <;> (simp at h; first | exact h.2 | simp_all)

theorem icmp6Message_of_meaning {m : List UInt8} {x : Icmp6Message}
    (h : icmp6Meaning m = some x) : icmp6Message m = x := by
  unfold icmp6Meaning at h
  unfold icmp6Message
  simp only [icmpType, icmpCode] at h
  obtain ⟨t, ht⟩ : ∃ t, byteAt m 0 = t := ⟨_, rfl⟩
  simp only [ht] at h ⊢
  clear ht
  split <;> (simp at h; first | exact h.2 | (split <;> simp_all))

theorem be32_eq (b : List UInt8) (i : Nat) : be32 b i =
    ((byteAt b i * 256 + byteAt b (i + 1)) * 256 + byteAt b (i + 2)) * 256 + byteAt b (i + 3) := by
  simp [be32, FictionetSpec.Ip.beNat, List.range_succ]

theorem overwrite_append_right (a b v : List UInt8) (off : Nat) :
    overwrite (a ++ b) (a.length + off) v = a ++ overwrite b off v := by
  simp [overwrite, List.take_append, List.drop_append, Nat.add_assoc]

theorem overwrite_length (b v : List UInt8) (off : Nat) (room : off + v.length ≤ b.length) :
    (overwrite b off v).length = b.length := by
  simp [overwrite]; omega

/-- A codec ICMP encoding passes the engine's own body check, so `emitIcmp4`
and `emitIcmp4Fragments` accept the payload the protocol encoder returns. -/
theorem icmpEncoded_of_icmp4 (o : IcmpOutgoing) (x : Icmp4Message) (b : List UInt8)
    (msg : o.message = .v4 x) (enc : Icmp4Encodes x b) : IcmpEncoded o b := by
  obtain ⟨noErr, meaning, sum, unused, -, origin⟩ := enc
  have v4 : o.ipv6 = false := by simp [IcmpOutgoing.ipv6, msg]
  have long : 8 ≤ b.length := by
    have notShort := noErr .truncated
    simp only [Icmp4HasError, Nat.not_lt] at notShort
    by_cases known : icmpType b = 0 ∨ icmpType b = 3 ∨ icmpType b = 4 ∨ icmpType b = 5 ∨
        icmpType b = 8 ∨ icmpType b = 11 ∨ icmpType b = 12 ∨ icmpType b = 13 ∨
        icmpType b = 14 ∨ icmpType b = 15 ∨ icmpType b = 16
    · unfold icmp4MinLength at notShort
      rcases known with k | k | k | k | k | k | k | k | k | k | k <;> rw [k] at notShort <;>
        simp at notShort <;> omega
    · exfalso
      simp only [not_or] at known
      obtain ⟨k0, k3, k4, k5, k8, k11, k12, k13, k14, k15, k16⟩ := known
      unfold icmp4Meaning at meaning
      simp only [k0, k3, k4, k5, k8, k11, k12, k13, k14, k15, k16, ite_false] at meaning
      split at meaning
      · cases meaning
      · cases meaning
        exact origin
  refine ⟨long, ?_, ?_⟩
  · rw [msg]; exact icmp4Message_of_meaning meaning
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [v4, Control.checksumBytes, Control.ipv6, Control.bytes, Bool.false_eq_true, ite_false]
    have := congrArg (fun m => be16 m 2) sum
    rw [this, withChecksum_be16 b 2 (by omega)]
  · rw [v4]
    simp only [Bool.false_eq_true, ite_false]
    simp only [icmp4UnusedOctets, icmpType, icmpCode] at unused
    refine ⟨fun t3 => ?_, fun t11 => ?_, fun t12 => ?_⟩
    · simp only [t3, ite_true] at unused
      split
      · rename_i c4
        simp only [c4, ite_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at unused
        simp [be16_eq, unused.1, unused.2]
      · rename_i c4
        simp only [c4, ite_false, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at unused
        simp [be32_eq, unused.1, unused.2.1, unused.2.2.1, unused.2.2.2]
    · simp only [t11, show (11 : Nat) ≠ 3 by decide, ite_false, or_true, ite_true,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at unused
      simp [be32_eq, unused.1, unused.2.1, unused.2.2.1, unused.2.2.2]
    · simp only [t12, show (12 : Nat) ≠ 3 by decide, show (12 : Nat) ≠ 4 by decide,
        show (12 : Nat) ≠ 11 by decide, ite_false, ite_true,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at unused
      obtain ⟨z5, z6, z7⟩ := unused
      match b, long with
      | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, _ =>
        simp [byteAt] at z5 z6 z7
        simp only [slice, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
          List.take_zero, List.cons.injEq, and_true]
        exact ⟨UInt8.toNat_inj.mp z5, UInt8.toNat_inj.mp z6, UInt8.toNat_inj.mp z7⟩

/-- An Echo Reply body (RFC 792): identifier 1, sequence 2, one data octet. -/
def echoReplyBody : List UInt8 := withChecksum [0, 0, 0, 0, 0, 1, 0, 2, 42] 2

/-- The bridge is not vacuous: the codec may return this body for an Echo
Reply, and the engine's check accepts it. -/
theorem echoReplyBody_encodes : Icmp4Encodes (.echoReply 0 1 2 [42]) echoReplyBody := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, trivial, trivial⟩
  intro e
  cases e <;> unfold Icmp4HasError <;> (try unfold ChecksumVerifies) <;> decide +kernel

example : Icmp4Encodes (.echoReply 0 1 2 [42]) echoReplyBody ∧
    IcmpEncoded ⟨[192, 0, 2, 1], [192, 0, 2, 2], 0, 64, [], .v4 (.echoReply 0 1 2 [42]), false⟩
      echoReplyBody := by
  have enc := echoReplyBody_encodes
  exact ⟨enc, icmpEncoded_of_icmp4 _ _ _ rfl enc⟩

/-- The 128-bit value of a 16-octet IPv6 address, as the protocol codec takes it. -/
def addr6 (a : List UInt8) : BitVec 128 := BitVec.ofNat 128 (FictionetSpec.Ip.beNat a 0 16)

theorem natBytes_addr6 (a : List UInt8) (h : a.length = 16) : natBytes 16 (addr6 a).toNat = a := by
  match a, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    have b0 := a0.toNat_lt; have b1 := a1.toNat_lt; have b2 := a2.toNat_lt
    have b3 := a3.toNat_lt; have b4 := a4.toNat_lt; have b5 := a5.toNat_lt
    have b6 := a6.toNat_lt; have b7 := a7.toNat_lt; have b8 := a8.toNat_lt
    have b9 := a9.toNat_lt; have b10 := a10.toNat_lt; have b11 := a11.toNat_lt
    have b12 := a12.toNat_lt; have b13 := a13.toNat_lt; have b14 := a14.toNat_lt
    have b15 := a15.toNat_lt
    simp only [addr6, FictionetSpec.Ip.beNat, natBytes, List.range_succ, List.range_zero,
      List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, byteAt, BitVec.toNat_ofNat] at *
    simp only [Nat.add_zero, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Nat.reducePow, Nat.reduceSub, Nat.zero_mul, Nat.zero_add,
      Option.getD_some, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega)

theorem be16_append_right (a b : List UInt8) (i : Nat) :
    be16 (a ++ b) (a.length + i) = be16 b i := by
  rw [be16_eq, be16_eq, byteAt_append_right _ _ _ (by omega),
    byteAt_append_right _ _ _ (by omega)]
  simp only [Nat.add_sub_cancel_left, Nat.add_assoc]

/-- The ICMPv6 counterpart of `icmpEncoded_of_icmp4`: with the outgoing
addresses converted by `addr6`, the codec's pseudo-header is the engine's. -/
theorem icmpEncoded_of_icmp6 (o : IcmpOutgoing) (x : Icmp6Message) (b : List UInt8)
    (msg : o.message = .v6 x) (src : o.source.length = 16) (dst : o.destination.length = 16)
    (long : 8 ≤ b.length)
    (enc : Icmp6Encodes (addr6 o.source) (addr6 o.destination) x b) : IcmpEncoded o b := by
  obtain ⟨-, meaning, sum, unused, ptbCode, -, -, -⟩ := enc
  have v6 : o.ipv6 = true := by simp [IcmpOutgoing.ipv6, msg]
  refine ⟨long, by rw [msg]; exact icmp6Message_of_meaning meaning, ?_⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [v6, Control.checksumBytes, ite_true]
    have ph : pseudoHeader6 (addr6 o.source) (addr6 o.destination) b.length
        FictionetSpec.Ip.nhIcmpv6 =
        o.source ++ o.destination ++ natBytes 4 b.length ++ [0, 0, 0, 58] := by
      simp only [pseudoHeader6, natBytes_addr6 _ src, natBytes_addr6 _ dst,
        FictionetSpec.Ip.nhIcmpv6]
      rfl
    have phLen : (o.source ++ o.destination ++ natBytes 4 b.length ++ [0, 0, 0, 58]).length = 40 := by
      simp [natBytes, src, dst]
    rw [ph] at sum
    have read := congrArg (fun m => be16 m 42) sum
    rw [show 42 = (o.source ++ o.destination ++ natBytes 4 b.length ++ [0, 0, 0, 58]).length + 2
      by rw [phLen], be16_append_right, withChecksum_be16 _ _ (by simp [natBytes, src, dst]; omega),
      overwrite_append_right] at read
    rw [read, overwrite_length _ _ _ (by simp; omega)]
  · simp only [v6, ite_true]
    exact ⟨ptbCode, unused⟩

/-- Encode the semantic body with the protocol codec. IPv6 addresses are
checked before constructing its checksum pseudo-header. This operation does
not remove the pending message or claim that its IP packets have been sent. -/
def encodeIcmp (codec : FictionetSpec.Ip.Interface.Codec) (o : IcmpOutgoing) :
    Option (List UInt8) :=
  match o.message with
  | .v4 message => codec.encodeIcmp4 message
  | .v6 message =>
    if o.source.length = 16 ∧ o.destination.length = 16 then
      (codec.encodeIcmp6 (addr6 o.source) (addr6 o.destination) message).filter
        (fun bytes => decide (8 ≤ bytes.length))
    else none

/-- A successful body encoding satisfies the engine's exact checksum,
semantic-message and reserved-field checks. -/
theorem encodeIcmp_sound (codec : FictionetSpec.Ip.Interface.Codec)
    (contract : FictionetSpec.Ip.Interface.Obligations codec)
    (o : IcmpOutgoing) (bytes : List UInt8) (encoded : encodeIcmp codec o = some bytes) :
    IcmpEncoded o bytes := by
  unfold encodeIcmp at encoded
  split at encoded
  · rename_i message meaning
    exact icmpEncoded_of_icmp4 o message bytes meaning (contract.sendIcmp4.1 _ _ encoded)
  · rename_i message meaning
    split at encoded
    · rename_i addresses
      obtain ⟨encoded, long⟩ := Option.filter_eq_some_iff.mp encoded
      exact icmpEncoded_of_icmp6 o message bytes meaning addresses.1 addresses.2
        (of_decide_eq_true long) (contract.sendIcmp6.1 _ _ _ _ encoded)
    · cases encoded

/-- Every representable IPv4 body is available through the same operation
that supplies the engine check, rather than through an unrelated codec call. -/
theorem encodeIcmp_complete4 (codec : FictionetSpec.Ip.Interface.Codec)
    (contract : FictionetSpec.Ip.Interface.Obligations codec)
    (o : IcmpOutgoing) (message : Icmp4Message) (meaning : o.message = .v4 message)
    (representable : ∃ bytes, Icmp4Encodes message bytes) :
    ∃ bytes, encodeIcmp codec o = some bytes ∧ IcmpEncoded o bytes := by
  obtain ⟨bytes, encoded⟩ := contract.sendIcmp4.2 message representable
  have taken : encodeIcmp codec o = some bytes := by simp [encodeIcmp, meaning, encoded]
  exact ⟨bytes, taken, encodeIcmp_sound codec contract o bytes taken⟩

/-- The standard error and Echo bodies have the complete eight-octet ICMPv6
header. This follows from their protocol meaning, including for empty data. -/
theorem icmp6_standard_length (message : Icmp6Message) (bytes : List UInt8)
    (standard : match message with
      | .otherError .. | .otherInformational .. => False
      | _ => True)
    (meaning : icmp6Meaning bytes = some message) : 8 ≤ bytes.length := by
  by_cases known : FictionetSpec.Ip.icmp6IsKnown (icmpType bytes) = true
  · by_contra short
    have length : bytes.length < 8 := by omega
    simp [icmp6Meaning, known, length] at meaning
  · have types : icmpType bytes ≠ 1 ∧ icmpType bytes ≠ 2 ∧
        icmpType bytes ≠ 3 ∧ icmpType bytes ≠ 4 ∧
        icmpType bytes ≠ 128 ∧ icmpType bytes ≠ 129 := by
      simpa [FictionetSpec.Ip.icmp6IsKnown] using known
    obtain ⟨t1, t2, t3, t4, t128, t129⟩ := types
    by_cases short : bytes.length < 4
    · simp [icmp6Meaning, known, short] at meaning
    · simp [icmp6Meaning, known, short, t1, t2, t3, t4, t128, t129] at meaning
      split at meaning <;> cases message <;> simp_all

/-- The standard IPv6 error and Echo bodies are available through the same
operation, using the actual source and destination in the pseudo-header. -/
theorem encodeIcmp_complete6 (codec : FictionetSpec.Ip.Interface.Codec)
    (contract : FictionetSpec.Ip.Interface.Obligations codec)
    (o : IcmpOutgoing) (message : Icmp6Message)
    (standard : match message with
      | .otherError .. | .otherInformational .. => False
      | _ => True)
    (meaning : o.message = .v6 message)
    (source : o.source.length = 16) (destination : o.destination.length = 16)
    (representable : ∃ bytes, Icmp6Encodes (addr6 o.source) (addr6 o.destination) message bytes) :
    ∃ bytes, encodeIcmp codec o = some bytes ∧ IcmpEncoded o bytes := by
  obtain ⟨bytes, encoded⟩ := contract.sendIcmp6.2 _ _ message representable
  have wire := contract.sendIcmp6.1 _ _ _ _ encoded
  have long := icmp6_standard_length message bytes standard wire.2.1
  have taken : encodeIcmp codec o = some bytes := by
    simp [encodeIcmp, meaning, source, destination, encoded, long]
  exact ⟨bytes, taken, encodeIcmp_sound codec contract o bytes taken⟩

/-- Encode the head body without transferring ownership of the queued
response. The engine still owns packet construction and link emission. -/
def Engine.encodePendingIcmp {State : Type} (e : Engine State) (s : State) :
    Option (List UInt8) :=
  (e.pendingIcmp s).bind (encodeIcmp e.codec)

/-- The body belongs to the actual queued message. Encoding observes the
queue; only the later emission transition may remove its head. -/
theorem Obligations.encodePendingIcmp {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) (s : State) (reachable : e.Reachable cfg s) (bytes : List UInt8)
    (encoded : e.encodePendingIcmp s = some bytes) :
    ∃ pending rest, (e.view s).icmpTransmitted = pending :: rest ∧ IcmpEncoded pending bytes := by
  unfold Engine.encodePendingIcmp at encoded
  rw [o.pendingIcmp cfg s reachable] at encoded
  cases head : (e.view s).icmpTransmitted with
  | nil => simp [head] at encoded
  | cons pending rest =>
    refine ⟨pending, rest, rfl, encodeIcmp_sound e.codec o.codec pending bytes ?_⟩
    simpa [head] using encoded

#print axioms Obligations.encodePendingIcmp
#print axioms encodeIcmp_sound
#print axioms encodeIcmp_complete4
#print axioms icmp6_standard_length
#print axioms encodeIcmp_complete6

open FictionetSpec.Ip (Ipv4HasError Ipv4MustReject ipv4Meaning Ipv4Error v4HeaderLen) in
/-- The engine's silent-discard check is exactly the protocol's five
header-level receive rules (RFC 791 3.1; RFC 1122 3.2.1.1, 3.2.1.2). -/
theorem wellFormed4_iff (p : List UInt8) :
    WellFormed4 p ↔ ¬ Ipv4HasError p .truncated ∧ ¬ Ipv4HasError p .badVersion ∧
      ¬ Ipv4HasError p .badIhl ∧ ¬ Ipv4HasError p .badChecksum ∧
      ¬ Ipv4HasError p .badTotalLength := by
  simp only [WellFormed4, Ipv4HasError, FictionetSpec.Ip.V4HeaderTrusted, header4, v4HeaderLen,
    FictionetSpec.Ip.v4Version]
  constructor
  · rintro ⟨len, ver, ihl, tl, tlLen, sum⟩
    exact ⟨by omega, by omega, by omega, fun h => h.2.2.2 sum, fun h => by omega⟩
  · intro ⟨tr, ver, ihl, bad, total⟩
    have len : 20 ≤ p.length := by omega
    have v : byteAt p 0 / 16 = 4 := by omega
    have i : 5 ≤ FictionetSpec.Ip.v4Ihl p := by omega
    have hl : FictionetSpec.Ip.v4Ihl p * 4 ≤ p.length := by omega
    have sum : ChecksumVerifies (p.take (FictionetSpec.Ip.v4Ihl p * 4)) :=
      Classical.byContradiction fun no => bad ⟨len, i, hl, no⟩
    exact ⟨len, v, i, Nat.not_lt.mp fun lt => total ⟨⟨len, v, i, hl, sum⟩, lt⟩, by omega, sum⟩

/-- A 24-octet datagram whose only option is a Record Route of length four
with pointer four: one octet of route data, which holds no address. -/
def shortRecordRoute : List UInt8 :=
  withChecksum [0x46, 0, 0, 24, 0, 0, 0, 0, 64, 17, 0, 0,
    192, 0, 2, 1, 192, 0, 2, 2, 7, 4, 4, 0] 10

open FictionetSpec.Ip (Ipv4HasError Ipv4MustReject ipv4Meaning Ipv4OptionsError) in
/-- The formerly delivered incomplete route entry is now rejected by both
specifications (RFC 791 section 3.1, Record Route). -/
theorem shortRecordRoute_rejected :
    WellFormed4 shortRecordRoute ∧ ¬ Clean4 shortRecordRoute ∧
      Ipv4MustReject shortRecordRoute ∧ ipv4Meaning shortRecordRoute = none := by
  refine ⟨by unfold WellFormed4 ChecksumVerifies; decide +kernel, by unfold Clean4; decide +kernel,
    ⟨.optionBadLength 21, ?_, rfl⟩, by decide +kernel⟩
  refine ⟨by unfold FictionetSpec.Ip.V4HeaderTrusted ChecksumVerifies; decide +kernel, ?_⟩
  exact Or.inr (Or.inl ⟨20, .tlv 7 4 [4, 0], by decide +kernel, by decide +kernel⟩)

/-- An ordinary host configuration owning the destination of the option
counterexample. It retains both IP families and their ordinary transports. -/
def shortRecordRouteConfig : Config :=
  { RfcExamples.config with
    local4 := fun a => a == [192, 0, 2, 2]
    upper4 := fun p => p == 17 || RfcExamples.config.upper4 p }

theorem shortRecordRouteConfig_valid : shortRecordRouteConfig.Valid := by
  refine { RfcExamples.config_valid with local4 := ?_ }
  intro a h
  have same : a = [192, 0, 2, 2] := by simpa [shortRecordRouteConfig] using h
  subst a
  decide +kernel

def shortRecordRouteDelivered (s : Machine) : Machine :=
  s.deliver (delivery4 (stampHeader4 s.now (some [192, 0, 2, 2]) (header4 shortRecordRoute))
    (payload4 shortRecordRoute) (datagram4 shortRecordRoute)
    (mayReport4 shortRecordRouteConfig (datagram4 shortRecordRoute) .unicast)
    (some [192, 0, 2, 2]))

/-- Every conforming codec rejects the incomplete route entry. -/
theorem shortRecordRoute_codec_rejected (c : FictionetSpec.Ip.Interface.Codec)
    (o : FictionetSpec.Ip.Interface.Obligations c) :
    ∃ error, c.decode4 shortRecordRoute = .error error :=
  o.receive4.rejects_when_required _ shortRecordRoute_rejected.2.2.1

/-- Draining already empty internal work queues cannot change the machine. -/
theorem icmpDrain_empty {cfg : Config} {s after : Machine}
    (controls : s.controls = []) (errors : s.errors = [])
    (drain : IcmpDrain cfg s after) : after = s := by
  cases drain <;> simp_all

/-- Error origination cannot manufacture transport deliveries. -/
theorem icmpDrain_errors_received {cfg : Config} {s after : Machine}
    (controls : s.controls = []) (drain : IcmpDrain cfg s after) :
    after.received = s.received := by
  induction drain with
  | done => rfl
  | control s after c rest effect head action drain ih => simp_all
  | error s after r rest effect head action drain ih =>
    cases action <;> simpa [IcmpEffect.apply] using ih controls

/-- The corrected receive transition cannot deliver the incomplete route
entry, including while it originates the permitted Parameter Problem. -/
theorem shortRecordRoute_not_delivered {after : Machine}
    (taken : Transition shortRecordRouteConfig (start shortRecordRouteConfig 0)
      (.packet4 shortRecordRoute .unicast) after) : after.received = [] := by
  have ok := shortRecordRoute_rejected.1
  have dirty := shortRecordRoute_rejected.2.1
  have fault : optionsFault4 shortRecordRoute = some 21 := by decide +kernel
  have addressed : Addressed4 shortRecordRouteConfig shortRecordRoute .unicast := by
    unfold Addressed4
    decide +kernel
  cases taken
  case finishFull4 => exact absurd ‹Clean4 shortRecordRoute› dirty
  rename_i middle received drained
  cases received <;> try contradiction
  all_goals try
    (have sound := ‹optionsFault4 shortRecordRoute = none›
     rw [fault] at sound
     cases sound)
  have allowed : mayReport4 shortRecordRouteConfig (datagram4 shortRecordRoute) .unicast = true := by
    decide +kernel
  simpa [Machine.report, Machine.drop, start, allowed] using icmpDrain_errors_received rfl drained

/-- A necessary part of using the protocol codec as the receive boundary:
every IPv4 datagram handed to the transport has a codec interpretation. -/
def CodecAgrees4 {State : Type} (e : Engine State) : Prop :=
  ∀ cfg s delivery, e.Reachable cfg s →
    Output.deliver delivery ∈ (e.view s).received → delivery.ipv6 = false →
    ∃ packet, e.codec.decode4 delivery.invoking = .ok packet

theorem initial_eq_start {cfg : Config} {s : Machine} (h : Initial cfg s) :
    s = start cfg s.now := by
  cases s
  simp_all [Initial, start]

#print axioms shortRecordRoute_rejected
#print axioms shortRecordRoute_codec_rejected
#print axioms shortRecordRoute_not_delivered
#print axioms Obligations.submit_sound
#print axioms Obligations.submit_progress
#print axioms Obligations.input

/-! ### Host contracts of the protocol spec

The protocol spec states what a host does with a decoded datagram
(`FictionetSpec.Ip.Ipv4DestinedForHost`, `Ipv4SourceInvalid`,
`Ipv6DestinedForNode`, `Ipv6SourceInvalid`; RFC 1122 3.2.1.3 and RFC 4291
2.5.2, 2.5.3, 2.7, 2.8) and when an Identification may be used again (RFC 6864
4.3). The engine states its rules on octets. The theorems below join the two:
what the engine accepts as addressed to it, the protocol spec's host contract
accepts, and every implementation that meets `Obligations` keeps a used
Identification taken for its whole lifetime.
-/

theorem natBytes_addr4 (a : List UInt8) (h : a.length = 4) : natBytes 4 (addr4 a).toNat = a := by
  match a, h with
  | [a0, a1, a2, a3], _ =>
    have b0 := a0.toNat_lt; have b1 := a1.toNat_lt; have b2 := a2.toNat_lt
    have b3 := a3.toNat_lt
    simp only [addr4, FictionetSpec.Ip.beNat, natBytes, List.range_succ, List.range_zero,
      List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, byteAt, BitVec.toNat_ofNat] at *
    simp only [Nat.add_zero, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Nat.reducePow, Nat.reduceSub, Nat.zero_mul, Nat.zero_add, Option.getD_some,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega)

/-- The first octet is the high-order octet of the address. -/
theorem addr4_head (a : List UInt8) (h : a.length = 4) :
    (addr4 a).toNat / 2 ^ 24 = byteAt a 0 := by
  match a, h with
  | [a0, a1, a2, a3], _ =>
    have b0 := a0.toNat_lt; have b1 := a1.toNat_lt; have b2 := a2.toNat_lt
    have b3 := a3.toNat_lt
    simp only [addr4, FictionetSpec.Ip.beNat, List.range_succ, List.range_zero,
      List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, byteAt,
      BitVec.toNat_ofNat] at *
    simp only [Nat.add_zero, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Nat.reducePow, Nat.zero_mul, Nat.zero_add, Option.getD_some]
    omega

/-- The first two octets are the two high-order octets of the address. -/
theorem addr6_head (a : List UInt8) (h : a.length = 16) :
    (addr6 a).toNat / 2 ^ 120 = byteAt a 0 ∧ (addr6 a).toNat / 2 ^ 112 % 256 = byteAt a 1 := by
  match a, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    have b0 := a0.toNat_lt; have b1 := a1.toNat_lt; have b2 := a2.toNat_lt
    have b3 := a3.toNat_lt; have b4 := a4.toNat_lt; have b5 := a5.toNat_lt
    have b6 := a6.toNat_lt; have b7 := a7.toNat_lt; have b8 := a8.toNat_lt
    have b9 := a9.toNat_lt; have b10 := a10.toNat_lt; have b11 := a11.toNat_lt
    have b12 := a12.toNat_lt; have b13 := a13.toNat_lt; have b14 := a14.toNat_lt
    have b15 := a15.toNat_lt
    simp only [addr6, FictionetSpec.Ip.beNat, List.range_succ, List.range_zero,
      List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, byteAt,
      BitVec.toNat_ofNat] at *
    simp only [Nat.add_zero, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Nat.reducePow, Nat.zero_mul, Nat.zero_add, Option.getD_some]
    omega

/-- The host's IPv4 addressing as the protocol spec's host contracts read it. -/
def hostAddresses (cfg : Config) : FictionetSpec.Ip.Ipv4HostConfig where
  ownAddress a := cfg.local4 (natBytes 4 a.toNat) = true
  directedBroadcast a := cfg.broadcast4 (natBytes 4 a.toNat) = true
  memberOf a := cfg.groups4 (natBytes 4 a.toNat) = true

/-- The node's IPv6 addresses as the protocol spec's host contracts read them. -/
def nodeAddresses (cfg : Config) : FictionetSpec.Ip.Ipv6NodeAddresses where
  ownUnicast a := cfg.own6 (natBytes 16 a.toNat) = true
  ownUnicastOnIface a := cfg.own6 (natBytes 16 a.toNat) = true
  ownAnycast a := cfg.anycast6 (natBytes 16 a.toNat) = true
  memberOf a := cfg.groups6 (natBytes 16 a.toNat) = true

section HostAcceptance

open FictionetSpec.Ip (Ipv4DestinedForHost Ipv4SourceInvalid Ipv4HostAccepts Ipv4HostDelivery
  Ipv4IncompleteSourceRoute ipv4Meaning v4IsLimitedBroadcast v4IsZeroBroadcast v4IsMulticast
  v4IsLoopback v4IsClassE Ipv6DestinedForNode Ipv6SourceInvalid Ipv6HostDelivery)

theorem own4_iff (cfg : Config) (a : List UInt8) (h : a.length = 4) :
    (hostAddresses cfg).ownAddress (addr4 a) ↔ cfg.local4 a = true := by
  show cfg.local4 (natBytes 4 (addr4 a).toNat) = true ↔ _
  rw [natBytes_addr4 a h]

theorem directed4_iff (cfg : Config) (a : List UInt8) (h : a.length = 4) :
    (hostAddresses cfg).directedBroadcast (addr4 a) ↔ cfg.broadcast4 a = true := by
  show cfg.broadcast4 (natBytes 4 (addr4 a).toNat) = true ↔ _
  rw [natBytes_addr4 a h]

theorem member4_iff (cfg : Config) (a : List UInt8) (h : a.length = 4) :
    (hostAddresses cfg).memberOf (addr4 a) ↔ cfg.groups4 a = true := by
  show cfg.groups4 (natBytes 4 (addr4 a).toNat) = true ↔ _
  rw [natBytes_addr4 a h]

theorem limited4_iff (a : List UInt8) (h : a.length = 4) :
    v4IsLimitedBroadcast (addr4 a) ↔ limited4 a = true := by
  simp only [v4IsLimitedBroadcast]
  constructor
  · intro all
    have bytes : a = [255, 255, 255, 255] := by rw [← natBytes_addr4 a h, all]; decide
    subst bytes; decide
  · intro all
    have bytes : a = [255, 255, 255, 255] := by simpa [limited4] using all
    subst bytes; decide

theorem zero4_iff (a : List UInt8) (h : a.length = 4) :
    v4IsZeroBroadcast (addr4 a) ↔ zero4 a = true := by
  simp only [v4IsZeroBroadcast]
  constructor
  · intro all
    have bytes : a = [0, 0, 0, 0] := by rw [← natBytes_addr4 a h, all]; decide
    subst bytes; decide
  · intro all
    have bytes : a = [0, 0, 0, 0] := by simpa [zero4] using all
    subst bytes; decide

theorem multicast4_iff (a : List UInt8) (h : a.length = 4) :
    v4IsMulticast (addr4 a) ↔ multicast4 a = true := by
  have head := addr4_head a h
  simp only [v4IsMulticast, multicast4, beq_iff_eq]
  omega

theorem loopback4_iff (a : List UInt8) (h : a.length = 4) :
    v4IsLoopback (addr4 a) ↔ loopback4 a = true := by
  have head := addr4_head a h
  simp only [v4IsLoopback, loopback4, beq_iff_eq]
  omega

theorem classE4_iff (a : List UInt8) (h : a.length = 4) :
    v4IsClassE (addr4 a) ↔ (classE4 a = true ∧ limited4 a = false) := by
  have head := addr4_head a h
  simp only [v4IsClassE, limited4_iff a h, classE4, beq_iff_eq, Bool.not_eq_true]
  constructor <;> rintro ⟨high, other⟩ <;> exact ⟨by omega, other⟩

/-- RFC 1122 3.2.1.3 and 3.3.6: the engine takes a datagram as addressed to
this host exactly when the protocol spec's host contract says it is destined
for the host, its source is valid, and it did not arrive as a link-layer
broadcast for a destination that is neither broadcast nor multicast. -/
theorem addressed4_iff (cfg : Config) (p : List UInt8) (b : LinkCast) (long : 20 ≤ p.length) :
    Addressed4 cfg p b ↔
      Ipv4DestinedForHost (hostAddresses cfg) true (addr4 (destination4 p)) ∧
      ¬ Ipv4SourceInvalid (hostAddresses cfg) true (addr4 (source4 p)) ∧
      (b = .broadcast →
        v4IsLimitedBroadcast (addr4 (destination4 p)) ∨
        v4IsZeroBroadcast (addr4 (destination4 p)) ∨
        (hostAddresses cfg).directedBroadcast (addr4 (destination4 p)) ∨
        v4IsMulticast (addr4 (destination4 p))) := by
  have dl : (destination4 p).length = 4 := by
    simp only [destination4, slice, List.length_take, List.length_drop]; omega
  have sl : (source4 p).length = 4 := by
    simp only [source4, slice, List.length_take, List.length_drop]; omega
  unfold Addressed4
  generalize destination4 p = d at *
  generalize source4 p = src at *
  simp only [destined4, broadcastTo4, validSource4, Ipv4DestinedForHost,
    Ipv4SourceInvalid, own4_iff cfg d dl, directed4_iff cfg d dl, member4_iff cfg d dl,
    limited4_iff d dl, zero4_iff d dl, multicast4_iff d dl, loopback4_iff d dl,
    directed4_iff cfg src sl, limited4_iff src sl, multicast4_iff src sl, loopback4_iff src sl,
    classE4_iff src sl, true_and]
  refine and_congr ?_ (and_congr ?_ ?_)
  · cases cfg.local4 d <;> cases limited4 d <;> cases zero4 d <;> cases cfg.broadcast4 d <;>
      cases multicast4 d <;> cases cfg.groups4 d <;> cases loopback4 d <;> simp
  · cases limited4 src <;> cases cfg.broadcast4 src <;> cases multicast4 src <;>
      cases loopback4 src <;> cases classE4 src <;> simp
  · cases b <;> cases limited4 d <;> cases zero4 d <;> cases cfg.broadcast4 d <;>
      cases multicast4 d <;> simp

theorem beNat_slice4 (p : List UInt8) (off : Nat) :
    FictionetSpec.Ip.beNat (slice p off 4) 0 4 = be32 p off := by
  simp [FictionetSpec.Ip.be32, FictionetSpec.Ip.beNat, List.range_succ, byteAt, slice,
    List.getElem?_take, List.getElem?_drop]

theorem options_area (p : List UInt8) :
    (header4 p).drop 20 = slice p 20 (FictionetSpec.Ip.v4HeaderLen p - 20) := by
  simp [header4, slice, FictionetSpec.Ip.v4HeaderLen, List.drop_take]

/-- A datagram that passes the engine's header and option checks has the
protocol spec's meaning, with these addresses and options. -/
theorem meaning4 (p : List UInt8) (ok : WellFormed4 p) (sound : optionsFault4 p = none) :
    ∃ d opts, ipv4Meaning p = some d ∧
      FictionetSpec.Ip.interpretAll
        (FictionetSpec.Ip.frameIpv4Options 20 ((header4 p).drop 20)).items = .ok opts ∧
      d.header.options = opts.map Prod.snd ∧
      d.header.dst = addr4 (destination4 p) ∧ d.header.src = addr4 (source4 p) := by
  obtain ⟨framed, opts, interpreted⟩ := (optionFault_none_iff _ 20 _).mp sound
  obtain ⟨len, _, ihl, total, fits, _⟩ := ok
  have known := interpreted
  rw [options_area] at framed interpreted
  have meaning : ∃ d, ipv4Meaning p = some d ∧ d.header.options = opts.map Prod.snd ∧
      d.header.dst = BitVec.ofNat 32 (FictionetSpec.Ip.v4Dst p) ∧
      d.header.src = BitVec.ofNat 32 (FictionetSpec.Ip.v4Src p) := by
    have cond : p.length ≥ 20 ∧ v4Ihl p ≥ 5 ∧
        FictionetSpec.Ip.v4HeaderLen p ≤ v4TotalLength p ∧ v4TotalLength p ≤ p.length ∧
        (FictionetSpec.Ip.frameIpv4Options 20
          (slice p 20 (FictionetSpec.Ip.v4HeaderLen p - 20))).error = none :=
      ⟨len, ihl, total, fits, framed⟩
    unfold ipv4Meaning
    simp only [cond, and_self, ite_true, interpreted]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨d, meaning, options, dst, src⟩ := meaning
  refine ⟨d, opts, meaning, known, options, ?_, ?_⟩
  · rw [dst]; simp only [addr4, destination4, beNat_slice4, FictionetSpec.Ip.v4Dst]
  · rw [src]; simp only [addr4, source4, beNat_slice4, FictionetSpec.Ip.v4Src]

/-- The engine's incomplete-source-route test is the protocol spec's. -/
theorem routeOpen4_iff (p : List UInt8) (ok : WellFormed4 p) (sound : optionsFault4 p = none)
    (d : FictionetSpec.Ip.Ipv4Datagram) (meaning : ipv4Meaning p = some d) :
    routeOpen4 p = true ↔ Ipv4IncompleteSourceRoute d := by
  obtain ⟨d', opts, meaning', interpreted, options, _, _⟩ := meaning4 p ok sound
  have same : d' = d := Option.some.inj (meaning'.symm.trans meaning)
  subst same
  simp only [routeOpen4, interpreted, Ipv4IncompleteSourceRoute, options, List.any_eq_true,
    List.mem_map]
  constructor
  · rintro ⟨o, member, open'⟩
    exact ⟨o.2, ⟨o, member, rfl⟩, open'⟩
  · rintro ⟨_, ⟨o, member, rfl⟩, open'⟩
    exact ⟨o, member, open'⟩

/-- RFC 1122 3.2.1.3, 3.2.1.8(c) and 3.3.6: every datagram the engine passes
on for local delivery (`Receive4.whole` and the fragment rules all require
these three premises) is one the protocol spec's `Ipv4HostDelivery` allows
delivering. -/
theorem hostDelivery4_accept (cfg : Config) (p : List UInt8) (b : LinkCast)
    (ok : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p) :
    ∃ d, ipv4Meaning p = some d ∧
      Ipv4HostDelivery (hostAddresses cfg) true (b == .broadcast) d true := by
  obtain ⟨d, opts, meaning, _, _, dst, src⟩ := meaning4 p ok clean.1
  obtain ⟨destined, valid, _⟩ := (addressed4_iff cfg p b ok.1).mp addressed
  refine ⟨d, meaning, ?_⟩
  simp only [Ipv4HostDelivery, ite_true, Ipv4HostAccepts, dst, src]
  refine ⟨destined, valid, fun open' => ?_⟩
  have := (routeOpen4_iff p ok clean.1 d meaning).mpr open'
  rw [clean.2] at this; cases this

/-- The other direction: every datagram the engine discards for its addresses
(`Receive4.misaddressed`) or for an incomplete source route
(`Receive4.sourceRouteFailed`) is one the protocol spec's `Ipv4HostDelivery`
allows discarding. With `hostDelivery4_accept`, the engine delivers exactly
what the protocol contract accepts, less the link-layer broadcasts RFC 1122
3.3.6 says a host SHOULD discard. -/
theorem hostDelivery4_discard (cfg : Config) (p : List UInt8) (b : LinkCast)
    (ok : WellFormed4 p) (sound : optionsFault4 p = none)
    (bad : ¬ Addressed4 cfg p b ∨ routeOpen4 p = true) :
    ∃ d, ipv4Meaning p = some d ∧
      Ipv4HostDelivery (hostAddresses cfg) true (b == .broadcast) d false := by
  obtain ⟨d, opts, meaning, _, _, dst, src⟩ := meaning4 p ok sound
  refine ⟨d, meaning, ?_⟩
  simp only [Ipv4HostDelivery, Bool.false_eq_true, ite_false, Ipv4HostAccepts, dst, src]
  classical
  rcases bad with unaddressed | open'
  · rw [addressed4_iff cfg p b ok.1] at unaddressed
    by_cases accepted : Ipv4DestinedForHost (hostAddresses cfg) true (addr4 (destination4 p)) ∧
        ¬ Ipv4SourceInvalid (hostAddresses cfg) true (addr4 (source4 p))
    · right
      have link : ¬ (b = .broadcast → _) := fun h => unaddressed ⟨accepted.1, accepted.2, h⟩
      cases b with
      | unicast => exact absurd (fun h => by cases h) link
      | multicast => exact absurd (fun h => by cases h) link
      | broadcast => exact ⟨rfl, fun group => link fun _ => group⟩
    · left
      exact fun h => accepted ⟨h.1, h.2.1⟩
  · left
    exact fun h => h.2.2 ((routeOpen4_iff p ok sound d meaning).mp open')

theorem solicited_bytes (n : Nat) :
    natBytes 16 (FictionetSpec.Ip.v6SolicitedNode n) =
      [255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] ++ (natBytes 16 n).drop 13 := by
  simp only [FictionetSpec.Ip.v6SolicitedNode, natBytes, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.drop_succ_cons,
    List.drop_zero, Nat.reducePow, Nat.reduceSub, Nat.reduceMul, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat', UInt8.toNat_ofNat]; omega)

/-- RFC 4291 2.5.2, 2.5.3, 2.7 and 2.8: the engine takes a packet as addressed
to this node exactly when the protocol spec's contract says it is for this
node (one of its unicast addresses or joined groups, with All-Nodes and its
Solicited-Node groups always among them; never unspecified, loopback from the
network or a scope-zero group) and its source breaks no sender rule. -/
theorem addressed6_iff (cfg : Config) (valid : cfg.Valid) (p : List UInt8)
    (long : 40 ≤ p.length) :
    Addressed6 cfg p ↔
      Ipv6DestinedForNode (nodeAddresses cfg) true (addr6 (destination6 p)) ∧
      ¬ Ipv6SourceInvalid true (addr6 (source6 p)) := by
  have dl : (destination6 p).length = 16 := by
    simp only [destination6, slice, List.length_take, List.length_drop]; omega
  have sl : (source6 p).length = 16 := by
    simp only [source6, slice, List.length_take, List.length_drop]; omega
  unfold Addressed6
  generalize destination6 p = d at *
  generalize source6 p = src at *
  have dround := natBytes_addr6 d dl
  have sround := natBytes_addr6 src sl
  obtain ⟨dhead, dsecond⟩ := addr6_head d dl
  obtain ⟨shead, _⟩ := addr6_head src sl
  have own : (nodeAddresses cfg).ownUnicast (addr6 d) ↔ cfg.own6 d = true := by
    show cfg.own6 (natBytes 16 (addr6 d).toNat) = true ↔ _
    rw [dround]
  have member : (nodeAddresses cfg).memberOf (addr6 d) ↔ cfg.groups6 d = true := by
    show cfg.groups6 (natBytes 16 (addr6 d).toNat) = true ↔ _
    rw [dround]
  have loopD : (addr6 d).toNat = 1 ↔ loopback6 d = true := by
    constructor
    · intro one
      have bytes : d = List.replicate 15 0 ++ [1] := by rw [← dround, one]; decide
      subst bytes; decide
    · intro loop
      have bytes : d = List.replicate 15 0 ++ [1] := by simpa [loopback6] using loop
      subst bytes; decide
  have loopS : (addr6 src).toNat = 1 ↔ loopback6 src = true := by
    constructor
    · intro one
      have bytes : src = List.replicate 15 0 ++ [1] := by rw [← sround, one]; decide
      subst bytes; decide
    · intro loop
      have bytes : src = List.replicate 15 0 ++ [1] := by simpa [loopback6] using loop
      subst bytes; decide
  have groupD : (addr6 d).toNat / 2 ^ 120 = 255 ↔ multicast6 d = true := by
    simp only [multicast6, beq_iff_eq]; omega
  have groupS : (addr6 src).toNat / 2 ^ 120 = 255 ↔ multicast6 src = true := by
    simp only [multicast6, beq_iff_eq]; omega
  have scope : (multicast6 d = true ∧ (addr6 d).toNat / 2 ^ 112 % 16 = 0) ↔
      scopeZero6 d = true := by
    simp only [scopeZero6, multicast6, Bool.and_eq_true, beq_iff_eq]; omega
  unfold Ipv6DestinedForNode Ipv6SourceInvalid
  simp only [FictionetSpec.Ip.v6Unspecified, FictionetSpec.Ip.v6Loopback,
    FictionetSpec.Ip.v6IsMulticast, FictionetSpec.Ip.v6MulticastScope, decide_eq_true_eq,
    true_and, own, member, loopD, loopS, groupD, groupS, scope, Bool.or_eq_true,
    Bool.and_eq_true]
  constructor
  · rintro ⟨notLoop, mine, srcGroup, srcLoop, notReserved⟩
    refine ⟨⟨?_, by simp [notLoop], by simp [notReserved], ?_⟩, by simp [srcGroup, srcLoop]⟩
    · intro zero
      have bytes : d = List.replicate 16 0 := by rw [← dround, zero]; decide
      rcases mine with mine | ⟨group, _⟩
      · have nonzero := (valid.own6 d mine).2.2
        rw [bytes] at nonzero; exact absurd nonzero (by decide)
      · rw [bytes] at group; exact absurd group (by decide)
    · rcases mine with mine | ⟨group, joined⟩
      · exact Or.inl mine
      · exact Or.inr (Or.inr ⟨group, Or.inl joined⟩)
  · rintro ⟨⟨_, notLoop, notReserved, mine⟩, source⟩
    refine ⟨by simpa using notLoop, ?_, by simpa using fun h => source (Or.inl h),
      by simpa using fun h => source (Or.inr h), by simpa using notReserved⟩
    rcases mine with mine | loop | ⟨group, joined | nodes | ⟨u, uOwn, solicited⟩⟩
    · exact Or.inl mine
    · exact absurd loop notLoop
    · exact Or.inr ⟨group, joined⟩
    · refine Or.inr ⟨group, ?_⟩
      rcases nodes with one | two
      · have bytes : d = [255, 1] ++ List.replicate 13 0 ++ [1] := by
          rw [← dround, one]; decide
        rw [bytes]; exact valid.allNodes6.1
      · have bytes : d = [255, 2] ++ List.replicate 13 0 ++ [1] := by
          rw [← dround, two]; decide
        rw [bytes]; exact valid.allNodes6.2
    · refine Or.inr ⟨group, ?_⟩
      have uOwn' : cfg.own6 (natBytes 16 u.toNat) = true := uOwn
      have bytes : d = [255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] ++
          (natBytes 16 u.toNat).drop 13 := by
        rw [← dround, solicited, solicited_bytes]
      rw [bytes]
      exact valid.solicitedNodes6 _ uOwn' (valid.own6 _ uOwn').1

/-- RFC 8200 4 with RFC 4291: the engine processes a packet exactly when the
protocol spec's `Ipv6HostDelivery` allows processing it, and drops it exactly
when that contract allows dropping it. -/
theorem hostDelivery6 (cfg : Config) (valid : cfg.Valid) (p : List UInt8) (long : 40 ≤ p.length)
    (h : FictionetSpec.Ip.Ipv6Header) (dst : h.dst = addr6 (destination6 p))
    (src : h.src = addr6 (source6 p)) :
    (Addressed6 cfg p → Ipv6HostDelivery (nodeAddresses cfg) true h true) ∧
    (¬ Addressed6 cfg p → Ipv6HostDelivery (nodeAddresses cfg) true h false) := by
  rw [addressed6_iff cfg valid p long]
  simp only [Ipv6HostDelivery, ite_true, Bool.false_eq_true, ite_false, dst, src]
  classical
  refine ⟨fun h => h.1, fun h => ?_⟩
  by_cases destined : Ipv6DestinedForNode (nodeAddresses cfg) true (addr6 (destination6 p))
  · exact Or.inr (Classical.byContradiction fun valid => h ⟨destined, valid⟩)
  · exact Or.inl destined

end HostAcceptance

/-- RFC 1122 3.2.1.3: "A host MUST silently discard an incoming datagram that
is not destined for the host" or whose source is invalid. Nothing is kept,
queued or reported. -/
theorem receive4_unaddressed {cfg : Config} {s after : Machine} {p : List UInt8} {b : LinkCast}
    (received : Receive4 cfg s p b after) (bad : ¬ Addressed4 cfg p b) : after = s := by
  cases received <;> first | rfl | contradiction

/-- RFC 8200 4: only the node the Destination Address identifies processes
the packet. RFC 4291 2.5.3 and 2.7: packets to loopback or a scope-zero group
are dropped. Nothing is kept, queued or reported. -/
theorem packet6_unaddressed {cfg : Config} {s after : Machine} {p : List UInt8} {lm : Bool}
    (stepped : Transition cfg s (.packet6 p lm) after) (bad : ¬ Addressed6 cfg p) :
    after = s := by
  cases stepped <;> first | rfl | contradiction

/-- Zero or more steps of an implementation. -/
abbrev Engine.Steps {State : Type} (e : Engine State) (s : State) : State → Prop :=
  Admission.Steps (fun mid message after => e.step mid message = some after) s

theorem Engine.Steps.reachable {State : Type} {e : Engine State} {cfg : Config} {s after : State}
    (steps : e.Steps s after) (reachable : e.Reachable cfg s) : e.Reachable cfg after := by
  induction steps with
  | refl => exact reachable
  | step message _ stepped ih => exact .step _ _ message ih stepped

/-- Every step an implementation takes is a transition of the engine relation
or a congestion drop, which changes nothing. So what holds over every `Run`
holds over everything an implementation does. -/
theorem Obligations.run {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s after : State} (reachable : e.Reachable cfg s) (steps : e.Steps s after) :
    Run cfg (e.view s) (e.view after) := by
  induction steps with
  | refl => exact .refl
  | step message first stepped ih =>
      rename_i mid after
      have admitted : Admitted cfg (e.view mid) message (e.view after) :=
        o.step_sound cfg mid message after (Engine.Steps.reachable first reachable) stepped
      generalize e.view after = target at admitted ⊢
      cases admitted with
      | accept action => exact .step message ih action
      | congested => exact ih

/-- RFC 6864 4.3 and RFC 8200 4.5 for every implementation: once it has used
an Identification for a fragmentable datagram, then whatever it is given next,
until the lifetime of that Identification is over the Identification stays
taken, and no fragmentable datagram and no set of fragments can be sent with
it again. -/
theorem Obligations.identification {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s after : State} (reachable : e.Reachable cfg s) (steps : e.Steps s after)
    (k : Key) (free : Nat) (taken : (k, free) ∈ (e.view s).recent)
    (live : (e.view after).now < free) :
    (k, free) ∈ (e.view after).recent ∧
    (∀ req bytes, k = Key.v4 req.source req.destination req.protocol (v4Identification bytes) →
      FreshId (e.view after) req bytes → v4DF bytes = true) ∧
    (∀ req id packets, k = Key.v4 req.source req.destination req.protocol id →
      ¬ Fragments4 cfg (e.view after) req id packets) ∧
    (∀ req id packets, k = Key.v6 req.source req.destination id →
      ¬ Fragments6 cfg (e.view after) req id packets) :=
  ⟨run_recent (o.run cfg reachable steps) (k, free) taken live,
    identification_unique (o.run cfg reachable steps) k free taken live⟩

#print axioms addressed4_iff
#print axioms addressed6_iff
#print axioms hostDelivery4_accept
#print axioms hostDelivery4_discard
#print axioms hostDelivery6
#print axioms Obligations.run
#print axioms Obligations.identification
#print axioms receive4_unaddressed
#print axioms packet6_unaddressed

end Agreement

/-- An empty IPv6 packet can only take the malformed-header branch. -/
theorem malformed6_forced {cfg : Config} {s after : Machine}
    (taken : Transition cfg s (.packet6 [] false) after) :
    after = s.drop .header [] := by
  have malformed : ¬ WellFormed6 [] := by simp [WellFormed6]
  cases taken <;> simp_all

inductive MalformedInputs {State : Type} (e : Engine State) : Nat → State → State → Prop where
  | zero (s) : MalformedInputs e 0 s s
  | next (s middle after count)
      (taken : e.input s (.ipv6 [] false) = some middle)
      (rest : MalformedInputs e count middle after) : MalformedInputs e (count + 1) s after

/-- Every length of the formerly allocating input schedule is a real sequence
of successful calls, with exactly the starting projected machine at its end.
`holds`: the engine can be handed the empty packet in every state. -/
theorem malformed6_no_growth {State : Type} {e : Engine State} (o : Obligations e)
    (holds : ∀ s, e.takes s (.packet6 [] false))
    (cfg : Config) {s : State} (reachable : e.Reachable cfg s) (count : Nat) :
    ∃ after, MalformedInputs e count s after ∧ e.Reachable cfg after ∧
      e.view after = e.view s := by
  induction count generalizing s with
  | zero => exact ⟨s, .zero s, reachable, rfl⟩
  | succ count ih =>
    obtain ⟨middle, taken⟩ := o.step_progress cfg s (.packet6 [] false) reachable (holds s)
      (admitted_lower trivial ⟨_, .malformed6 _ [] false (by simp [WellFormed6])⟩)
    have same : e.view middle = e.view s := by
      have action := o.step_sound cfg s _ middle reachable taken
      generalize e.view middle = after at action ⊢
      cases action with
      | accept raw => exact malformed6_forced raw
      | congested => rfl
    obtain ⟨after, rest, reachableAfter, view⟩ := ih (.step s middle _ reachable taken)
    exact ⟨after, .next s middle after count taken rest, reachableAfter, view.trans same⟩

#print axioms malformed6_forced
#print axioms malformed6_no_growth

namespace EcnExamples

/-- ECT(0) at offset zero and CE on a later fragment. The old header-only
reassembly loses congestion; both current completion rules require ECN from
all retained fragments under RFC 3168 section 5.3. -/
def header : List UInt8 :=
  [0x45, 0xAA, 0, 28, 0, 1, 0x20, 0, 64, 17, 0, 0,
    192, 0, 2, 1, 198, 51, 100, 2]

def fragments : List Fragment := [⟨0, [42, 42, 42, 42, 42, 42, 42, 42], true, 2⟩,
  ⟨8, [42], false, 3⟩]

theorem old_header_loses_ce :
    ¬ ReassemblyEcn fragments (byteAt (reassembled4 header 9) 1 % 4) := by
  change ¬ ReassemblyEcn fragments 2
  simp [ReassemblyEcn, FictionetSpec.Ip.EcnReassembly, fragments]

theorem combined_header_preserves_ce :
    ReassemblyEcn fragments (byteAt (reassembledEcn4 header 9 3) 1 % 4) ∧
    byteAt (reassembledEcn4 header 9 3) 1 / 4 = byteAt header 1 / 4 := by
  change ReassemblyEcn fragments 3 ∧ 42 = 42
  simp [ReassemblyEcn, FictionetSpec.Ip.EcnReassembly, fragments]

theorem completion_rejects_old_code : ¬ ReassemblyEcn fragments 2 := by
  simp [ReassemblyEcn, FictionetSpec.Ip.EcnReassembly, fragments]

theorem ce_notect_rejected (code : Nat) :
    ¬ ReassemblyEcn [⟨0, [42], true, 0⟩, ⟨8, [42], false, 3⟩] code := by
  simp [ReassemblyEcn, FictionetSpec.Ip.EcnReassembly]

def zero6 : Zero :=
  ⟨[0x6A, 0xA5, 0, 0, 0, 0, 17, 64] ++ List.replicate 16 1 ++ List.replicate 16 2,
    6, 17, [], false, false⟩

theorem old_ipv6_loses_ce :
    ¬ ReassemblyEcn fragments (byteAt (rebuild zero6 [42]) 1 / 16 % 4) := by
  change ¬ ReassemblyEcn fragments 2
  simp [ReassemblyEcn, FictionetSpec.Ip.EcnReassembly, fragments]

theorem combined_ipv6_preserves_ce :
    ReassemblyEcn fragments (byteAt (rebuildEcn6 zero6 [42] 3) 1 / 16 % 4) ∧
    byteAt (rebuildEcn6 zero6 [42] 3) 1 / 64 = byteAt zero6.header 1 / 64 ∧
    byteAt (rebuildEcn6 zero6 [42] 3) 1 % 16 = byteAt zero6.header 1 % 16 := by
  change ReassemblyEcn fragments 3 ∧ 2 = 2 ∧ 5 = 5
  simp [ReassemblyEcn, FictionetSpec.Ip.EcnReassembly, fragments]

def firstPacket : List UInt8 :=
  FictionetSpec.Ip.withChecksum (header.set 9 6) 10 ++ List.replicate 8 42

def lastPacket : List UInt8 :=
  FictionetSpec.Ip.withChecksum
    (((((header.set 9 6).set 1 0xAB).set 3 21).set 6 0).set 7 1) 10 ++ [42]

def firstZero : Zero := zero4of RfcExamples.config firstPacket .unicast
def firstHeld : Reassembly :=
  accumulate 0 none (piece4 firstPacket) (some firstZero)
def holding : Machine := RfcExamples.start.put (key4 firstPacket) (some firstHeld)
def combined : Reassembly :=
  accumulate 0 (some firstHeld) (piece4 lastPacket) none
def output : List UInt8 := List.replicate 9 42

theorem first_held : Transition RfcExamples.config RfcExamples.start
    (.packet4 firstPacket .unicast) holding := by
  apply Transition.packet4 RfcExamples.start holding holding firstPacket .unicast
  · apply Receive4.keep _ _ _ (piece4 firstPacket)
    · unfold WellFormed4 ChecksumVerifies; decide +kernel
    · unfold Addressed4; decide +kernel
    · unfold Clean4; decide +kernel
    · decide +kernel
    · exact Or.inl rfl
    · decide +kernel
    · exact Or.inr (by decide +kernel)
    · intro r found
      have none_ : RfcExamples.start.lookup (key4 firstPacket) = none := by decide +kernel
      rw [none_] at found
      cases found
    · intro n z finished
      have last :
          (accumulate RfcExamples.start.now (RfcExamples.start.lookup (key4 firstPacket))
            (piece4 firstPacket) (zeroIf4 RfcExamples.config firstPacket .unicast (piece4 firstPacket))).last =
            none := by decide +kernel
      have impossible := finished.1
      rw [last] at impossible
      cases impossible
  · apply IcmpDrain.done <;> rfl

theorem combined_finished : Finished combined 9 firstZero := by
  refine ⟨by decide +kernel, ⟨9, by decide +kernel, ?_⟩, rfl⟩
  intro position below
  by_cases first : position < 8
  · exact ⟨piece4 firstPacket, by decide +kernel,
      by change 0 ≤ position; omega, by change position < 8; omega⟩
  · exact ⟨piece4 lastPacket, by decide +kernel,
      by change 8 ≤ position; omega, by change position < 9; omega⟩

theorem combined_bytes : Reassembles combined.fragments 9 output := by
  refine ⟨rfl, ?_⟩
  intro position byte read
  have below : position < 9 := (List.getElem?_eq_some_iff.mp read).1
  have value : byte = 42 := by
    change (List.replicate 9 (42 : UInt8))[position]? = some byte at read
    rw [List.getElem?_replicate_of_lt below] at read
    exact (Option.some.inj read).symm
  subst value
  by_cases first : position < 8
  · refine ⟨piece4 firstPacket, by decide +kernel, ?_⟩
    change (if 0 ≤ position then (List.replicate 8 (42 : UInt8))[position - 0]? else none) = some 42
    simp only [Nat.zero_le, ite_true, Nat.sub_zero]
    exact List.getElem?_replicate_of_lt first
  · have last : position = 8 := by omega
    subst last
    exact ⟨piece4 lastPacket, by decide +kernel, by decide +kernel⟩

def received : Machine :=
  (holding.put (key4 lastPacket) none).deliver
    (delivery4 (reassembledEcn4 firstZero.header 9 3) output firstZero.invoking
      firstZero.reportable (some [198, 51, 100, 2]))

/-- A complete two-input reassembly path preserves the later CE mark in the
datagram handed to transport. Neither input is an error or a resource drop. -/
theorem last_delivered : Transition RfcExamples.config holding (.packet4 lastPacket .unicast) received := by
  have accumulated : accumulate holding.now (holding.lookup (key4 lastPacket))
      (piece4 lastPacket) (zeroIf4 RfcExamples.config lastPacket .unicast (piece4 lastPacket)) =
      combined := rfl
  apply Transition.packet4 holding received received lastPacket .unicast
  · apply Receive4.finish _ _ _ _ (piece4 lastPacket) 9 firstZero output 3
    · unfold WellFormed4 ChecksumVerifies; decide +kernel
    · unfold Addressed4; decide +kernel
    · unfold Clean4; decide +kernel
    · decide +kernel
    · exact Or.inl rfl
    · decide +kernel
    · exact Or.inl (by decide +kernel)
    · intro r found
      obtain ⟨e0, mem0, -, rfl⟩ := lookup_mem found
      have slots : holding.slots = [(key4 firstPacket, firstHeld)] := rfl
      rw [slots, List.mem_singleton] at mem0
      subst mem0
      show EndFits firstHeld.fragments firstHeld.last (piece4 lastPacket)
      refine ⟨fun n last => ?_, fun _ old mem => ?_⟩
      · have open_ : firstHeld.last = none := by decide +kernel
        rw [open_] at last
        cases last
      · have single : firstHeld.fragments = [piece4 firstPacket] := rfl
        rw [single, List.mem_singleton] at mem
        subst mem
        decide +kernel
    · rw [accumulated]; exact combined_finished
    · decide +kernel
    · rw [accumulated]; exact combined_bytes
    · rw [accumulated]
      change ReassemblyEcn fragments 3
      simp [ReassemblyEcn, FictionetSpec.Ip.EcnReassembly, fragments]
    · apply Dispatch4.upper _ (some [198, 51, 100, 2])
      · decide +kernel
      · decide +kernel
      · unfold SpecDest
        change some [198, 51, 100, 2] =
          some (destination4 (reassembledEcn4 firstZero.header 9 3))
        decide +kernel
  · apply IcmpDrain.done <;> rfl

theorem received_ce :
    ∃ d, received.received = [.deliver d] ∧ byteAt d.header 1 % 4 = 3 := by
  refine ⟨_, rfl, ?_⟩
  decide +kernel

end EcnExamples

#print axioms reassemblyEcn_available
#print axioms EcnExamples.old_header_loses_ce
#print axioms EcnExamples.combined_header_preserves_ce
#print axioms EcnExamples.completion_rejects_old_code
#print axioms EcnExamples.ce_notect_rejected
#print axioms EcnExamples.old_ipv6_loses_ce
#print axioms EcnExamples.combined_ipv6_preserves_ce
#print axioms EcnExamples.first_held
#print axioms EcnExamples.last_delivered
#print axioms EcnExamples.received_ce
#print axioms transition_recent
#print axioms identification_unique
#print axioms error6_spends_credit

end Interface

end IpSpec
