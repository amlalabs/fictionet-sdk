import WirePrelude
import StackBoundary

/-!
# IPv4, IPv6, ICMP and ICMPv6: the wire format and its rules

## MUST and MUST NOT index

The table indexes mandatory requirements, including lowercase requirements in
the older RFCs. Sender duties do not become mandatory receive errors. Names
are in `FictionetSpec.Ip`, except those prefixed with `Host.`, which are in
`FictionetSpec.Ip.Host`: the host rules on octets in `IpHostRules.lean` and the
host's routing, Path MTU and SEND rules in `IpHostPaths.lean`.
The scope and exclusions below still apply. A named contract is an obligation,
not a claim that an implementation has proved it.

| RFC section | Mandatory requirement | Definition stating it |
| --- | --- | --- |
| 791 3.1 | Version, IHL, total length and every header field have their specified wire meaning | `Ipv4HasError`, `ipv4Meaning`, `Ipv4Encodes` |
| 791 3.1 | Reserved flag and header padding are zero on send | `Ipv4HasError`, `Ipv4OptionsError`, `Ipv4Encodes` |
| 791 3.1, 3.2 | Verify header checksum; recompute it after header changes | `ChecksumVerifies`, `Ipv4HasError`, `Ipv4Encodes` |
| 791 3.1, 3.2 | Parse options, including their length, pointer, at-most-once and copy rules | `frameIpv4Options`, `ipv4OptionErrors`, `Ipv4OptionsError`, `ipv4OptionCopied` |
| 791 3.1 | Security option uses the assigned level encodings | `Ipv4SecurityLevel`, `Ipv4Encodes` |
| 791 3.1 | Source routes replace the destination, record the outgoing address and advance the pointer; strict routes use a directly connected next hop | `SourceRouteStep`, `StrictNextHopReachable`, `Ipv4IncompleteRouteAllowed` |
| 791 3.1 | Record Route starts with zero data, records an address if room remains and advances its pointer | `OriginatedRecordRoute`, `RecordRouteStep` |
| 791 3.1 | Timestamp data starts empty; use the specified clock encoding, pointer, flag and overflow behavior | `OriginatedTimestamp`, `TimestampValue`, `TimestampStep`, `ipv4OptionErrors` |
| 791 3.1, 3.2 | Destroy expired transit datagrams; decrement TTL at least once and account for residence time | `Ipv4TtlForward`, `Ipv4TtlExpires` |
| 791 3.1, 3.2 | Accept at least 576 octets whole or reassembled; forward at least 68 without fragmentation | `ipv4MinReassembly`, `Ipv4ReassemblyContract`, `ipv4MinMtu` |
| 791 3.2 | Never fragment DF packets; fragment on eight-octet boundaries with correct offsets, MF, copied options and payload | `Ipv4MustNotFragment`, `Ipv4Fragmentation` |
| 791 3.2 | Reassemble by source, destination, protocol and ID; preserve covered data and the offset-zero header | `SameIpv4Datagram`, `Ipv4FragmentsComplete`, `Ipv4Reassembly` |
| 791 3.2 | Accept interpretable datagrams; sender-only violations do not require rejection | `Ipv4Error.mandatory`, `Ipv4ReceiverContract` |
| 791 Appendix B | Transmit multioctet integers most significant octet first | `beNat`, `natBytes` |
| 1122 3.2.1.1 | Silently discard versions other than four | `Ipv4HasError`, `Ipv4Error.AllowedReport` |
| 1122 3.2.1.2 | Check every received header checksum; silently discard failures | `Ipv4HasError`, `Ipv4Error.AllowedReport` |
| 1122 3.2.1.3 | Zero-network addresses are initialization sources only; broadcasts, multicast and Class E are not sources; loopback never appears outside a host | `Ipv4HostMaySend`, `Ipv4SourceInvalid`, `Ipv4DestinedForHost` |
| 1122 3.2.1.3 | Discard invalid sources and destinations not belonging to the host, its broadcasts or joined groups | `Ipv4HostDelivery`, `Ipv4HostAccepts` |
| 1122 3.2.1.3 | Support subnet masks and use an assigned source address | `Host.HostConfig.mask4`, `Host.sameNet4`, `Ipv4HostMaySend`, `Host.Ipv4Built` |
| 1122 3.2.1.4 | Implement reassembly | `Ipv4ReassemblyContract`, `Ipv4TimedReassemblyContract` |
| 1122 3.2.1.5; 6864 4.2, 4.3 | Non-atomic sends, including retransmitted copies, do not reuse IDs within one maximum datagram lifetime | `Ipv4IdentificationUnique` |
| 1122 3.2.1.6 | Let transports select TOS | `Ipv4Header.tos`, `Host.Send.tos`, `Host.Ipv4Built` (the sent TOS octet is the transport's) |
| 1122 3.2.1.7 | Never originate TTL zero; support transport selection and a configurable default; do not reject local delivery merely for low TTL | `Ipv4HostMaySend`, `Ipv4HostAccepts`, `Host.Ipv4Built` (the transport's TTL, else the default), `Host.DefaultTtlSet` |
| 1122 3.2.1.8 | Let transports supply options; pass all but NOP/EOL upward and interpret options relevant to IP | `ipv4OptionsPassedUp`, `Ipv4DestinationOptions`, `Host.Send.options`, `Host.requestOptions4`, `Host.Ipv4Built`, `Ipv4ForwardedOptions` |
| 1122 3.2.1.8(b) | Ignore received Stream Identifier | `decodeIpv4Option`, `Host.Clean4` (no behavioral effect) |
| 1122 3.2.1.8(c) | Originate and terminate source routes; pass completed routes upward; correctly reverse even a route recording the source; never send multiple source routes | `OriginatedSourceRoute`, `Ipv4HostAccepts`, `ipv4OptionsPassedUp`, `ReturnSourceRoute`, `Ipv4Encodes` |
| 1122 3.2.1.8(e) | When Timestamp is implemented, the originating host records a timestamp in a Timestamp option whose addresses are not pre-specified or whose first pre-specified address is its interface address | `Ipv4OriginatedOptions` (one `TimestampStamped` step on every option with pointer 5), `TimestampStep`, `TimestampValue` |
| 1122 3.2.1.8(e) | When Timestamp is implemented, the destination host adds the current timestamp (if possible) before passing the option to the transport or to ICMP | `Ipv4DestinationOptions` (one `TimestampStamped` step whenever a step exists, then `ipv4OptionsPassedUp`'s filter), `TimestampStep`, `TimestampValue` |
| 1122 3.2.1.8(e) | A timestamp value follows the ICMP Timestamp rules of 3.2.2.8 | `StandardTime`, required by `Ipv4OriginatedOptions`, `Ipv4DestinationOptions` and `Ipv4ForwardedOptions` (of `ctx.timestampTime` against `ctx.clockMs`), `TimestampValue` |
| 1122 3.2.2 | Discard unknown ICMP types; preserve received quotation bytes and demultiplex errors using the quoted protocol | `Icmp4AllowedAction`, `quotedProtocol`, `icmp4Meaning` |
| 1122 3.2.2 | Never send an ICMP error about another error, broadcast/multicast traffic, link broadcast, noninitial fragment or nonspecific source | `Icmp4ErrorForbidden`, `Icmp4ErrorResponse` |
| 1812 3.2, 4.3.2.7 | A router never sends an ICMP error about a packet sent as a link-layer multicast; the arrival carries the link classification | `Ipv4Arrival.linkLayerMulticast`, `Icmp4ErrorSuppressed`, `Icmp4ErrorResponse` |
| 1122 3.2.2.1, 3.2.2.4, 3.2.2.5 | Deliver Destination Unreachable, Time Exceeded and Parameter Problem to the originating transport | `Icmp4AllowedAction` |
| 1122 3.2.2.1 | Report a received Destination Unreachable, Port Unreachable included, to the transport (which must accept Port Unreachable even with its own mechanism, e.g. TCP); codes 0, 1 and 5 are only a hint, never proof of a dead gateway | `Icmp4AllowedAction` (every code goes to the quoted protocol), `Host.UnreachableReceived4` (no code but 4 changes routing state, so none marks a gateway failed), `Host.GatewayAdvice` (only advice does) |
| 1122 3.2.2.2 | Accept Host and Network Redirects and update routing state; silently discard a Redirect naming a gateway off the arrival net or not sent by the current first hop (SHOULD) | `Icmp4AllowedAction`, `Host.RedirectReceived4`, `Host.Redirected`, `Host.RedirectAcceptable4`, `Host.RedirectDiscardsUnacceptable` |
| 1122 3.2.2.6 | Implement Echo server; reply from the specific destination; preserve data, ID and sequence, truncating only without fragmentation support | `Icmp4AllowedAction`, `EchoReplyFor` |
| 1122 3.2.2.6 | Pass Echo Reply to the ICMP user; reverse a request's source route for its reply | `Icmp4AllowedAction`, `ReturnRouteRule` |
| 1122 3.2.2.8 | If Timestamp service is supported, reply with specific source, reversed route and timestamps; pass replies to the user | `TimestampReplyFor`, `Icmp4AllowedAction`, `TimestampValue` |
| 1122 3.2.2.8(a), (b) | A standard value updates at least fifteen times per second (at most six undefined low-order bits) and approximates operator-set clock accuracy | `StandardTimestamp`, `StandardTime`, required by `Ipv4OriginatedOptions` and `Ipv4DestinationOptions` (of their time against `clockMs`), by `Ipv4ForwardedOptions` (of `Ipv4SourceRouteContext.timestampTime` against `clockMs`) and by `TimestampReplyFor` (of `receivedAt` and `transmittedAt` against `receivedClock` and `transmittedClock`) |
| 1122 3.3.2 | Positive finite reassembly timeout; discard expired data and report timeout if fragment zero arrived, subject to ICMP suppression | `Ipv4ReassemblyContract`, `Ipv4TimedReassemblyContract`, `Ipv4ReassemblyTimeoutReport` |
| 1122 3.3.3, 3.4 | Let transports control DF and query receive/send limits; never send beyond the limit without local fragmentation | `Host.Send.dontFragment`, `Host.Ipv4Built`, `Host.MaxSizes4`, `Host.HostPaths.sendLimit`, `Host.Ipv4Send` |
| 1122 3.3.1.1 | Use the address mask to decide whether a destination is on a connected network; pass limited broadcast and multicast to the link; operate with no gateways | `Host.sameNet4`, `Host.connected4`, `Host.direct4`, `Host.FirstHop.onLink` |
| 1122 3.3.1.2, 3.3.1.3 | Keep a route cache of next-hop gateways; pick a default gateway when there is no entry and build an entry; support multiple defaults | `Host.RouteEntry`, `Host.HostPaths.route`, `Host.FirstHop`, `Host.CacheAfterSend`, `Host.HostConfig.gateways4` |
| 1122 3.3.1.4 | Detect a failed next-hop gateway and choose another; take advice from other layers; never ping a gateway continuously, and ping only while sending to it without another positive indication | `Host.Advice`, `Host.AdviceReceived`, `Host.GatewayAdvice`, `Host.LinkFailureReceived`, `Host.GatewayPingAllowed`, `Host.Replaceable` |
| 1122 3.3.1.5 | When the current default fails, select a different default (if another is known) for the failed route and for new routes | `Host.Replaceable`, `Host.FirstHop`, `Host.CacheAfterSend` |
| 1122 3.3.1.6 | Addresses, masks and a preference-ordered list of default gateways are configurable | `Host.HostConfig.local4`, `Host.HostConfig.mask4`, `Host.HostConfig.gateways4` |
| 3927 2.6.2, 2.7 | Never send a packet with a 169.254/16 source or destination to a router | `Host.linkLocal4`, `Host.direct4`, `Host.reachable4` |
| 1191 3 | Reduce the PMTU estimate of the relevant path on a Datagram Too Big; handle a zero Next-Hop MTU; never below 68; never raised by a Too Big; converge | `Host.TooBigReceived4`, `Host.Ipv4PmtuAfterTooBig`, `Host.HostConfig.oldMtu`, `Host.Ipv4PmtuConverges` |
| 1191 3 | Try an increase no sooner than 5 minutes after a Too Big for the destination or 1 minute after a successful increase | `Host.IncreaseAllowed`, `Host.Ipv4PmtuIncreaseAllowed`, `Host.PmtuRaised`, `Host.PathForgotten`, `Host.Ipv4Send` (larger probes) |
| 1191 3.1 | With PMTU Discovery, no datagram over 576 octets without the receiver's permission | `Host.Send.receiverLimit`, `Host.Ipv4Sendable` |
| 1191 6.1 | Transports can set DF and learn MMS_S from the PMTU | `Host.Ipv4Built`, `Host.MaxSizes4` |
| 1191 6.2, 6.3; 8201 5.2, 5.3 | Keep a PMTU per path, starting at the first-hop MTU; age estimates only as an allowed increase | `Host.PathKey`, `Host.PathEntry`, `Host.HostPaths.estimate`, `Host.PmtuRaised`, `Host.PathForgotten` |
| 8201 1, 3, 4, 5.4 | Without discovery send at most 1280 octets; discover even toward apparent on-link neighbors; reduce on a Packet Too Big of 1280 or more, discard smaller ones; probes only after 5 minutes and unfragmented | `Host.HostPaths.sendLimit`, `Host.Ipv6InitialPmtu`, `Host.TooBigReceived6`, `Host.Ipv6PmtuAfterTooBig`, `Host.Ipv6PacketSizeAllowed` |
| 1122 3.3.5 | Source-route forwarding obeys gateway TTL and option rules, with a switch defaulting off for nonlocal forwarding | `Ipv4IncompleteRouteAllowed`, `Ipv4ForwardedOptions`, `Ipv4SourceRouteContext` |
| 1122 3.3.6 | Recognize legal broadcasts and the all-zeros form; link-broadcast sends have IP broadcast or multicast destinations | `Ipv4HostConfig.directedBroadcast`, `v4IsZeroBroadcast`, `Ipv4DestinedForHost`, `Ipv4HostMaySend` |
| 792 message formats | Checksum includes the complete message, odd data zero padded; preserve ID/sequence/data and ignore received unused fields | `Wire.words16`, `Icmp4HasError`, `icmp4Meaning`, `Icmp4Encodes` |
| 792 error formats | Quote the original header and at least the first eight data octets; unused sender fields are zero; use the correct type/code and pointer | `Icmp4Quote`, `Icmp4Encodes`, `Icmp4ErrorFor` |
| 1191 4 | DF/oversize errors include next-hop MTU and zero high unused half | `Ipv4DfDiscardReport`, `Icmp4ErrorFor`, `Icmp4Encodes` |
| 1812 5.2.2, 5.2.7.1 | Only permitted header-length errors may generate reports; use defined unreachable codes | `V4BadIhlReportable`, `Ipv4Error.AllowedReport`, `Icmp4Cause.unreachableCode` |
| 6633 3 | Never originate Source Quench | `Icmp4Encodes` |
| 6633 3, 8 | Hosts silently discard received Source Quench; the IP layer may do so itself | `Icmp4AllowedAction` (discard at the IP layer, or hand-off to the quoted transport, which must then discard it: sections 3, 5 and 6); `Host.ValidIcmp` takes the IP-layer discard |
| 6864 4, 4.1 | Use ID only for fragmentation; atomic datagrams ignore ID and do not disturb reassembly | `Ipv4Atomic`, `Ipv4WholeProcessing` |
| 6864 4.3 | Never clear DF in transit or fragment DF packets; constrain non-atomic output by ID lifetime | `Ipv4Fragmentation`, `Ipv4MustNotFragment`, `Ipv4IdentificationUnique` |
| 3168 5.3 | Preserve CE on reassembly; discard CE mixed with Not-ECT | `EcnReassembly`, `Ipv4Reassembly`, `Ipv6Reassembly` |
| 2113 2.1, 2.2 | Router Alert has length four, is copied to fragments, and unknown values are ignored | `ipv4OptionErrors`, `ipv4OptionCopied`, `Ipv4RouterAlertAction` |
| 4302 2.1-2.6 | AH length, next header, SPI and sequence are correctly encoded; sender reserved bits zero, received bits retained; IPv6 alignment is eight octets | `ahMeaning`, `AhEncodes`, `IpsecHeaderContract` |
| 4302 2.4; 4303 2.1 | Never transmit reserved SPIs; SPI zero is invalid on receipt | `ahMeaning`, `AhEncodes`, `espMeaning`, `EspEncodes` |
| 4303 2.2-2.6 | ESP carries sequence, protected contents and trailer; default padding is incremental; honor block and ICV alignment | `EspEncodes`, `espPlaintextMeaning`, `EspPlaintextEncodes` |
| 4303 2.6 | Use Next Header 59 for dummy packets; transmitters must support generating them | `EspPlaintext.nextHeader`, `EspPlaintextEncodes`, `IpsecHeaderContract.esp_complete`, `Host.IpsecServiceContract.sends_dummy`, `Host.IpsecServiceContract.sends` |
| 4303 2.6 | Dummy packets retain SPI, Sequence Number, Padding, Pad Length, Next Header and ICV; other plaintext payload need not be well formed | `EspEncodes`, `EspPlaintextEncodes`; SA-dependent ICV is supplied by `Host.IpsecTransforms` |
| 4303 2.6 | Discard received dummy packets without indicating an error | `Host.IpsecOpenResult`, `Host.IpsecReceive`, `Host.IpsecCleartext.discard` |
| 4302 3.4.1; 4303 3.4.1 | Reassemble before security processing; discard a packet offered to AH or ESP that appears to be a fragment; never deliver protected contents without security acceptance | `Ipv6Tail.ipsec`, `Ipv4Reassembly`, `Host.reassembled4` (clears More Fragments and Fragment Offset), `Host.IpsecUnfragmented`, `Host.IpsecReceive`, `Host.IpsecServiceContract` |
| 8200 3 | Version six, fixed header fields and payload length have their specified meaning; a local Hop Limit of zero is not a discard reason | `Ipv6HasError`, `ipv6Meaning`, `Ipv6Encodes`, `Ipv6HostDelivery` |
| 8200 4, 4.1 | Process extension headers strictly in order; accept arbitrary order/repetition except Hop-by-Hop immediately after the base header | `walkChain`, `Ipv6ReceiverContract`; `Ipv6RecommendedOrder` is advisory |
| 8200 4.2 | Process options in order and use all eight type bits; unknown actions skip, discard or report as encoded | `walkOptions`, `optionAction`, `Ipv6Error.AllowedReport` |
| 8200 4.2 | Recognize Pad1 and PadN; padding is zero on send; honor option alignment | `walkOptions`, `Ipv6Encodes` |
| 8200 4.2; 4302 3.3.3.1.2.2 | With AH, treat the data of options that may change en route as zero-valued octets when verifying the ICV | `optionMayChange`, `zeroMutableOptionData`, `zeroMutableExtOptions`, `ahZeroMutable6`, `Host.IpsecServiceContract.ah_zeroes_mutable` |
| 4302 3.3.3.1, 3.3.3.1.2.1 | With AH over IPv6, zero DSCP, ECN, Flow Label and Hop Limit when verifying the ICV; keep the immutable fields and the predicted destination | `ahZeroIpv6Base`, `ahZeroMutable6`, `ahZeroMutable`, `Host.IpsecServiceContract.ah_zeroes_mutable` |
| 4302 3.3.3.1, 3.3.3.1.1.1 | With AH over IPv4, zero DSCP, ECN, Flags, Fragment Offset, TTL and Header Checksum when verifying the ICV; keep the immutable fields and the predicted destination | `ahZeroIpv4Base`, `ahZeroMutable4`, `ahZeroMutable`, `Host.IpsecServiceContract.ah_zeroes_mutable` |
| 4302 3.3.3.1, 3.3.3.1.1.2, A1 | With AH over IPv4, zero every mutable or unrecognized option whole, by its length octet, when verifying the ICV; keep the immutable options | `ipv4OptionImmutable`, `zeroMutableIpv4Options`, `ahZeroMutable4`, `Host.IpsecServiceContract.ah_zeroes_mutable` |
| 4302 3.3.3, 3.3.3.1, 3.3.3.1.1, 3.3.3.1.2 | The AH sender computes the ICV over the IP header with every mutable field zeroed and every mutable but predictable field set to its value at the receiver | `ahSendForm`, `ahPredict4` (`sourceRouteFinal`), `ahPredict6` (`ahPredictExt`, `routing0Arrival`), `ahZeroMutable`, `Host.IpsecServiceContract.ah_seals_send_form` |
| 4302 A2 (send side) | Before computing the ICV, AH removes (or skips over) an atomic Fragment header handed down by IP and puts its Next Header in the previous header | `skipAtomicFragmentExt`, `skipAtomicFragment6`, `ahSendForm`, `Host.IpsecServiceContract.ah_seals_send_form` |
| 8200 4.3, 4.6 | Options headers have the specified eight-octet length and placement | `extSize`, `walkChain`, `Ipv6Encodes` |
| 8200 4.4; 5095 3 | Treat Routing Type zero as unknown: ignore at Segments Left zero; otherwise discard and point at Routing Type | `walkChain`, `Ipv6Error.report` |
| 8200 4.5 | Fragment only at the source; unique recent ID per source/destination | `Ipv6Fragmentation`, `Ipv6IdentificationUnique`, `Ipv6Forward` |
| 8200 4.5 | Split after per-fragment headers; first fragment includes the whole upper header; sizes fit MTU, offsets and nonlast lengths align, and fragments never overlap | `Ipv6Split`, `Ipv6Fragmentation`, `Ipv6FragmenterContract` |
| 8200 4.5 | Fragment reserved fields are zero on send and ignored on receive | `Ipv6Encodes`, `walkChain` |
| 8200 4.5 | Match source/destination/ID; rebuild from fragment zero, remove Fragment header, restore length and next header | `SameIpv6Packet`, `Ipv6Reassembly` |
| 8200 4.5; 6946 3 | Atomic fragments are processed independently and never disturb other reassemblies | `Ipv6AtomicProcessing` |
| 8200 4.5 | Abandon after sixty seconds from first arrival; discard malformed lengths, oversized reassembly and overlapping packets | `Ipv6ReassemblyAbandon`, `Ipv6ReassemblyContract`, `Ipv6Overlap` |
| 7112 5 | Include the entire header chain in fragment zero; incomplete-chain reports use type four, code three, pointer zero | `chainComplete`, `upperHeaderSize`, `Ipv6Error.report`, `Ipv6FragmenterContract` |
| 8200 4.7 | No Next Header terminates processing; ignore trailing octets and preserve them when forwarding | `walkChain`, `Ipv6Tail.noNext`, `Ipv6Forward` |
| 8200 5 | Link MTU at least 1280; accept link-sized packets and reassemble at least 1500 | `ipv6MinMtu`, `ipv6MinReassembly`, `Ipv6ReassemblyContract`, `Host.HostConfig.Valid` |
| 8200 8.1 | Pseudo-header uses the final destination, upper length and protocol; IPv6 UDP has a mandatory nonzero checksum (zero maps to all ones) | `pseudoHeader6`, `ipv6ReceivedPseudoHeader`, `Ipv6UdpDefaultChecksum`, `Ipv6UdpDefaultSendChecksum` |
| 8200 8.3 | Account for extension headers when calculating upper-layer payload/MSS | `Ipv6UpperPayloadFits` |
| 8200 8.4 | Do not automatically reverse a received Routing header into a response | `Ipv6ResponseRouting` |
| 2675 2, 3 | Jumbo length exceeds 65535; base length zero, Hop-by-Hop placement, alignment and no Fragment header; report defined malformed cases | `v6JumboField`, `v6PacketPayloadLength`, `walkOptions`, `walkChain`, `Ipv6Encodes` |
| 2675 3 | Jumbo pseudo-header uses actual upper-layer length | `ipv6ReceivedPseudoHeader`, `pseudoHeader6` |
| 2675 5.1, 5.2 | Apply Jumbo MSS and urgent-pointer rules, splitting the segment when the urgent offset is 65,535 or past 65,535 inside the data | `JumboTcpMssSent`, `JumboTcpMssReceived`, `JumboTcpUrgentSend`, `jumboTcpUrgentReceived` |
| 2711 2.1, 2.2 | At most one Router Alert; immutable two-octet value; final destinations and unrecognized values ignore it | `Ipv6Encodes`, `walkOptions`, `Ipv6RouterAlertAction` |
| 2711 3 | RSVP packets carry Router Alert | `Ipv6RouterAlertRequired`, `Ipv6Encodes` |
| 4291 2.5.2 | Never assign unspecified or use it as a destination; never forward its source | `Ipv6DestinedForNode`, `Ipv6NodeMaySend`, `Ipv6MustNotForward` |
| 4291 2.5.3 | Loopback stays inside one node; discard network arrivals to loopback | `Ipv6NodeMaySend`, `Ipv6SourceInvalid`, `Ipv6DestinedForNode`, `Ipv6MustNotForward` |
| 4291 2.5.6 | Never forward link-local sources or destinations to another link | `Ipv6MustNotForward` |
| 4291 2.7 | Never send multicast sources or scope-zero destinations; discard scope zero, treat reserved scope fifteen as global and enforce scope at routers | `Ipv6NodeMaySend`, `Ipv6SourceInvalid`, `Ipv6DestinedForNode`, `Ipv6MustNotForward` |
| 4291 2.7.1, 2.8 | Recognize own unicast/anycast, loopback, all-nodes, solicited-node and joined multicast addresses | `Ipv6DestinedForNode`, `v6SolicitedNode` |
| 4443 2 | Implement ICMPv6 with protocol number 58 | `walkChain`, `Icmp6ReceiverContract`, `Icmp6AllowedAction` |
| 4443 2.2 | Choose the invoking unicast destination as reply source when applicable, otherwise an owned unicast address | `Icmp6SourceAddress`, `Icmp6EchoReplyFor` |
| 4443 2.3 | Verify and generate the pseudo-header checksum | `Icmp6ChecksumVerifies`, `Icmp6HasError`, `Icmp6Encodes` |
| 4443 2.4(a), 2.4(b) | Deliver unknown errors to the originating upper layer; silently discard unknown informational messages | `Icmp6AllowedAction`, `invokingProtocol` |
| 4443 2.4(c), 2.4(d) | Quote as much as fits minimum MTU and preserve it for the originating process; do not invent absent transport fields | `Icmp6Quote`, `Icmp6AllowedAction`, `invokingProtocol` |
| 4443 2.4(e) | Never error about ICMPv6 errors/Redirects, nonspecific sources, multicast or link-group packets except the defined exceptions | `Icmp6ErrorForbidden`, `Icmp6ErrorResponse` |
| 4443 2.4(f) | Rate-limit originated errors | `Icmp6RateLimited` (over the times of every error the node originates; burst and rate are the node's parameters) |
| 4443 3.1 | No ICMP for congestion; prevent point-to-point reflection; notify upper layer of Destination Unreachable | `Icmp6NotForCongestion`, `Ipv6PointToPointLoop`, `Ipv6Forward`, `Icmp6AllowedAction` |
| 4443 3.2 | Router sends Packet Too Big with MTU for oversize transit traffic; receiver passes it upward | `Icmp6ForwardReport`, `Icmp6ErrorFor`, `Icmp6AllowedAction` |
| 4443 3.3 | Discard expired forwarded Hop Limit; pass received Time Exceeded upward | `Ipv6Forward`, `Icmp6AllowedAction` |
| 4443 3.4 | Discard packets with header problems; Parameter Problem has the correct code/pointer and notifies the upper layer | `Ipv6Error.report`, `Icmp6ErrorFor`, `Icmp6AllowedAction` |
| 4443 3.1, 3.3, 4.1, 4.2 | Initialize unused/reserved fields and Echo code to zero; ignore received reserved fields | `Icmp6Encodes`, `icmp6Meaning`, `Icmp6HasError` |
| 4443 4.1, 4.2 | Implement Echo responder; preserve identifier, sequence and all data even across fragmentation; select a unicast reply source; pass replies to originator | `Icmp6EchoReplyFor`, `Icmp6AllowedAction` |
| 1122 3.3.2 | The reassembly timeout is a fixed value, recommended between 60 and 120 seconds (SHOULD) | `Ipv4ReassemblyTimeoutRecommended`; `Host.HostConfig.TimeoutRecommended` |
| 8200 4.2 | Pad more than one octet with PadN, not several Pad1 options (SHOULD, sender) | `Ipv6PaddingPreferred`, `Ipv6PacketPaddingPreferred` |
| 8200 4.5, erratum 5945 | Fragment Offset counts from the first octet after the Per-Fragment headers: the Extension and Upper-Layer headers are part of the Fragmentable Part | `Ipv6Fragmentation`, `Ipv6Reassembly`, `walkChain` |
| 8200 8.1 | Zero-checksum mode is an exception enabled per port for UDP tunnel protocols, for sending and/or receiving; everything else keeps the default | `Ipv6UdpZeroChecksum`, `Ipv6UdpReceiveChecksum`, `Ipv6UdpSendChecksum`, `ipv6UdpReceiveChecksum_default`, `ipv6UdpSendChecksum_default` |
| 8021 4; 8201 4; 8200 Appendix B | Ignore a Packet Too Big reporting less than 1280 octets; no rule makes a source generate atomic fragments (RFC 8200 removed the RFC 2460 section 5 one) | `Icmp6AllowedAction` (`tooBigRefused`), `Ipv6Fragmentation` (at least two fragment packets), `Host.Ipv6PmtuAfterTooBig`, `Host.TooBigReceived6` |
| 4884 3, 4, 4.6 | An extension structure goes only on ICMPv4 Destination Unreachable, Time Exceeded and Parameter Problem and on ICMPv6 Destination Unreachable and Time Exceeded; with it the length attribute is set, and the original datagram is at least 128 octets, zero padded to a 32-bit (ICMPv4) or 64-bit (ICMPv6) boundary | `icmp4Extensible`, `icmp6Extensible`, `icmpPaddedOriginal`, `Icmp4ExtendedEncodes`, `Icmp6ExtendedEncodes` |
| 4884 5.4, 5.5, 9 | A zero length attribute means no extensions; a receiver checks the length attribute and the structure's syntax and verifies its checksum | `icmpMultipart`, `icmpExtensionMeaning`, `icmpExtensionObjects` |
| 4884 7, 8 | The structure is one header (version 2, reserved zero, checksum or zero) and one or more objects of whole 32-bit words; the whole message stays within the minimum reassembly buffer size | `IcmpExtension`, `IcmpExtensionObject`, `IcmpExtensionEncodes`, `Icmp4ExtendedEncodes`, `Icmp6ExtendedEncodes` |
| 6040 4.1 | A tunnel ingress forwards the inner ECN field unchanged and, in normal mode, copies it to the outer header; compatibility mode clears the outer field | `TunnelIngressMode`, `tunnelIngressEcn`, `TunnelIngress` |
| 6040 4.2 | A tunnel egress sets the outgoing ECN field from the arriving inner and outer fields (Figure 4), never propagating a mark onto a Not-ECT inner packet and dropping CE over Not-ECT | `tunnelEgressEcn`, `tunnelEgress`, `withEcn`, `Host.IpsecOpenResult` |

This file states the Internet Protocol layer as the RFCs define it, in Lean,
without reference to any implementation. It is written to judge code: a parser,
an encoder, a fragmenter, a reassembler, or an ICMP responder is correct when it
meets the contracts at the end of each part (`Ipv4ReceiverContract`,
`Ipv4EncoderContract`, `Ipv6ReceiverContract`, `Icmp4ReceiverContract`, and so on).

Sources (text checked against https://www.rfc-editor.org/rfc/rfcNNNN.txt):

* RFC 791  Internet Protocol (IPv4): header, options, fragmentation, reassembly.
* RFC 1122 Requirements for Internet Hosts, sections 3.2.1, 3.2.2, 3.3.2, 3.3.3:
  the host rules that RFC 791 left open (silent discard on bad version and bad
  checksum, address validity, TTL, option handling, ICMP error rules, new codes).
* RFC 792  ICMP for IPv4: every message format.
* The RFCs that update RFC 791, RFC 792 and RFC 1122 in the parts stated here:
  RFC 6633 (Updates: 792, 1122, 1812; Source Quench: "A host MUST NOT send ICMP
  Source Quench messages", and a received one "the IP layer MAY silently
  discard" (RFC 6633 3)), RFC 6864 (Updates: 791, 1122, 2003; the Identification field of
  atomic datagrams), RFC 6918 (Updates: 792, 950; "formally deprecates"
  Information Request/Reply and other types, with no RFC 2119 requirement, so
  no rule here changes: RFC 1122 3.2.2.7 already lets a host ignore them), and
  RFC 6814 (deprecates the Stream ID option, with no Updates line and no RFC 2119
  requirement, so no rule here changes: RFC 1122 3.2.1.8(b) already says it
  "SHOULD NOT be sent" and "MUST be silently ignored" on receipt, RFC 1122 3.2.1.8(b)).
* RFC 1191 section 4: the Next-Hop MTU field of Destination Unreachable code 4.
* RFC 8200 IPv6: header, extension headers, options, fragmentation, reassembly,
  packet size rules, the upper-layer pseudo-header (section 8.1).
* RFC 5095 section 3 (Routing Type 0 is treated as unrecognized), RFC 6946
  (atomic fragments, folded into RFC 8200 section 4.5), RFC 7112 section 5
  (the first fragment carries the whole header chain).
* RFC 4443 ICMPv6: message formats, checksum, processing rules.
* RFC 4291 sections 2.5.2, 2.5.3, 2.5.6, 2.7, 2.7.1 and 2.8, which RFC 8200
  section 3 cites for the address fields: the unspecified, loopback,
  link-local and multicast address rules, and the addresses a node recognizes
  as its own. They are the IPv6 counterpart of RFC 1122 3.2.1.3.
* RFC 1812 sections 5.2.2 and 5.2.7.1: the optional header-length error report
  and Destination Unreachable codes 13-15. RFC 1812 sections 3.2 and 4.3.2.7:
  the link-layer unicast, broadcast or multicast classification of an
  arrival, and a router's ICMP suppression for link multicast.
* RFC 3168 section 5.3: ECN during fragment reassembly, as cited by RFC 8200
  section 4.5; RFC 9293 3.1, RFC 768 Format and RFC 4303 2 for the header
  lengths needed to enforce the first-fragment rule.
* RFC 4884 (Updates: 792, 4443): the length attribute of the "original
  datagram" field and the ICMP Extension Structure.
* RFC 6040 (Updates: 3168, 4301, 4774) sections 4.1 and 4.2: the ECN field at
  a tunnel ingress and egress.
* RFC 8021 section 4 (Informational): its two recommendations. RFC 8201
  section 4 makes the first a rule, and RFC 8200 dropped the RFC 2460 section 5
  rule that made hosts generate atomic fragments.
* RFC Editor erratum 5945 on RFC 8200 section 4.5 (Verified): the Extension
  and Upper-Layer headers belong to the Fragmentable Part.

## How the rules are stated

Every receive rule is one of three kinds, and the kind is part of the spec:

* A *must-reject* rule: the RFC says the datagram is discarded (or it cannot be
  interpreted at all). A receiver must reject it. These are the errors with
  `mandatory = true`.
* A *may-reject* rule: the RFC puts a duty on the sender ("must be zero",
  "padding is zero", SHOULD discard ... MAY accept) and RFC 791 section 3.2
  tells the receiver to "accept any datagram that it can interpret". A receiver
  may reject it with that error, or accept it with the meaning the spec gives.
  These are the errors with `mandatory = false`.
* Everything else is valid and must be accepted with exactly the meaning that
  the `...Meaning` function gives (every field).

Where several rules are broken at once, any of the broken rules is an allowed
error, except where an RFC fixes the order: IPv6 extension headers and options
are processed strictly in order (RFC 8200 sections 4 and 4.2), so the first
error met in that order is the error, and an IPv4 datagram with a bad version or
bad checksum is discarded silently (RFC 1122 3.2.1.1, 3.2.1.2), so no rule that
would send ICMP applies to it.

Where an RFC lets the sender choose (fragment sizes, which octets of an ICMP
error to quote beyond the minimum, the TTL decrement), the spec is a relation
that admits every allowed choice and nothing else.

## Scope

The messages and fields a Fictionet host or router stack uses: the full IPv4
header with every RFC 791 option and Router Alert, the full IPv6 header with
Hop-by-Hop Options, Destination Options, Routing and Fragment headers, Router
Alert and Jumbo Payload, AH/ESP header handling, fragmentation and reassembly
for both, forwarding (TTL and Hop Limit), the address rules at hosts and routers
for both versions, the condition behind every ICMP and ICMPv6 error code, and
every ICMP and ICMPv6 message type defined in RFC 792 and RFC 4443.

## Left out, with the reason

* Cryptographic algorithms and key establishment have their own specifications.
  AH/ESP header formats, structural checks and the protected-payload boundary
  are specified here (RFC 4302 sections 2 and 3; RFC 4303 sections 2 and 3).
  Association lookup, sequence allocation and replay state are host state,
  stated in `IpHostRules.lean` (`IpsecSelect`, `IpsecSend`, `IpsecReceive`).
  A syntactically decoded security header never authorizes delivery of its
  protected contents.
* Routing header types other than 0 (type 2 Mobile IPv6, type 3 RPL, type 4
  segment routing): each is defined by its own RFC outside this list. Every
  routing type is therefore unrecognized here, which RFC 8200 section 4.4 fully
  specifies (and RFC 5095 requires for type 0). For the same reason the RFC
  4291 rules that multicast and unspecified addresses must not "appear in any
  Routing header" (RFC 4291 2.7, 2.5.2) have no field to apply to: RFC 8200 4.4 gives
  the Routing header only "type-specific data", and where addresses sit in it is
  defined by each routing type's own RFC.
* Options beyond padding, Router Alert and Jumbo Payload need their defining
  protocol's semantics. Router Alert (RFC 2113, RFC 2711) and Jumbo Payload
  (RFC 2675) are covered below; recognition callbacks cannot bypass their rules.
* Neighbor Discovery and MLD messages (ICMPv6 types 130-137, 143) and IGMP:
  separate protocols (RFC 4861, RFC 3810, RFC 3376). Their ICMPv6 types are
  passed to those specs through the `recognizesType` input of `Icmp6AllowedAction`.
* ICMP Address Mask Request/Reply (types 17, 18, RFC 950): not in this list.
  Types 17 and 18 decode as unknown types.
* The contents of RFC 4884 extension objects: RFC 4884 "does not define any
  ICMP extension objects", only the structure, which is covered below
  (multi-part ICMP messages).
* RFC 6936, the requirements on a node that enables UDP zero-checksum mode
  (RFC 8200 8.1 cites it): not in this list. The mode's place in the IPv6
  rules is covered (`Ipv6UdpZeroChecksum`); a node that turns it on for a
  port owes RFC 6936 as well.
* DSCP-specific forwarding policy: RFC 791's precedence/D/T/R layout was
  replaced by DSCP and ECN (RFC 2474, RFC 3168). The octet is carried intact;
  ECN reassembly is covered because RFC 8200 4.5 expressly requires it.
* Security policy and the externally assigned compartments, handling markings
  and transmission control codes of the RFC 791 Security option. Its four
  fields and sixteen specified security-level encodings are covered. This spec
  decodes the historical eleven-octet RFC 791 form. RFC 1108 defines a different
  variable-length form (which can also be eleven octets); that format and its
  security-policy processing need a separate protocol profile. Other type-130
  lengths are opaque on receipt, not assertions that the RFC 1108 contents are
  valid. This encoder originates only the RFC 791 form.

Path MTU Discovery and routing are host state. Their wire fields and
per-message validity are here; the state and its rules are in
`IpHostPaths.lean`: the route cache, first-hop choice, Redirects, advice and
dead-gateway handling of RFC 1122 sections 3.3.1.1-3.3.1.6, 3.2.2.1 and
3.2.2.2 (`FirstHop`, `CacheAfterSend`, `RedirectReceived4`, `AdviceReceived`,
`UnreachableReceived4`), and the per-path estimates, their decrease, aging and
probes of RFC 1191 sections 3 and 6 and RFC 8201 sections 1, 3, 4 and 5
(`TooBigReceived4`, `TooBigReceived6`, `PmtuRaised`, `PathForgotten`,
`IncreaseAllowed`), with the SEND and GET_MAXSIZES rules of RFC 1122 sections
3.3.2-3.4 (`Ipv4Send`, `MaxSizes4`).
-/

namespace FictionetSpec.Ip

/-! ## Octets and numbers -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (octet list type, no RFC rule).
-/
/-- Octets on the wire, first octet first. -/
abbrev Bytes := List UInt8

/- RFC text (verbatim):
  None: this definition states no RFC rule (octet accessor, no RFC rule).
-/
/-- The octet at offset `i` as a number (0 past the end; every use is guarded by a
length check). -/
def byteAt (b : Bytes) (i : Nat) : Nat := ((b[i]?).map UInt8.toNat).getD 0

/- RFC text (verbatim):
RFC 791 APPENDIX B:
  APPENDIX B:  Data Transmission Order

  The order of transmission of the header and data described in this
  document is resolved to the octet level.  Whenever a diagram shows a
  group of octets, the order of transmission of those octets is the normal
  order in which they are read in English.  For example, in the following
  diagram the octets are transmitted in the order they are numbered.
-/
/-- Big-endian unsigned integer of `n` octets at offset `i` (network byte order,
RFC 791 Appendix B). -/
def beNat (b : Bytes) (i n : Nat) : Nat :=
  (List.range n).foldl (fun acc k => acc * 256 + byteAt b (i + k)) 0

/- RFC text (verbatim):
RFC 791 APPENDIX B:
  APPENDIX B:  Data Transmission Order

  The order of transmission of the header and data described in this
  document is resolved to the octet level.  Whenever a diagram shows a
  group of octets, the order of transmission of those octets is the normal
  order in which they are read in English.  For example, in the following
  diagram the octets are transmitted in the order they are numbered.
-/
def be16 (b : Bytes) (i : Nat) : Nat := beNat b i 2
/- RFC text (verbatim):
RFC 791 APPENDIX B:
  APPENDIX B:  Data Transmission Order

  The order of transmission of the header and data described in this
  document is resolved to the octet level.  Whenever a diagram shows a
  group of octets, the order of transmission of those octets is the normal
  order in which they are read in English.  For example, in the following
  diagram the octets are transmitted in the order they are numbered.
-/
def be32 (b : Bytes) (i : Nat) : Nat := beNat b i 4

/- RFC text (verbatim):
  None: this definition states no RFC rule (octet accessor, no RFC rule).
-/
/-- `len` octets starting at `off`. -/
def slice (b : Bytes) (off len : Nat) : Bytes := (b.drop off).take len

/- RFC text (verbatim):
RFC 791 APPENDIX B:
  APPENDIX B:  Data Transmission Order

  The order of transmission of the header and data described in this
  document is resolved to the octet level.  Whenever a diagram shows a
  group of octets, the order of transmission of those octets is the normal
  order in which they are read in English.  For example, in the following
  diagram the octets are transmitted in the order they are numbered.
-/
/-- The `n`-octet big-endian encoding of `x mod 256^n`. -/
def natBytes (n x : Nat) : Bytes :=
  (List.range n).map (fun k => UInt8.ofNat ((x / 256 ^ (n - 1 - k)) % 256))

/- RFC text (verbatim):
  None: this definition states no RFC rule (octet update, no RFC rule).
-/
/-- Replace the octets at `off ..< off + v.length` with `v`. -/
def overwrite (b : Bytes) (off : Nat) (v : Bytes) : Bytes :=
  b.take off ++ v ++ b.drop (off + v.length)

/-! ## The Internet checksum

RFC 791 section 3.1 (Header Checksum), RFC 792 (every message: "the 16-bit ones's
complement of the one's complement sum of the ICMP message starting with the ICMP
Type ... If the total length is odd, the received data is padded with one octet of
zeros", RFC 792), RFC 4443 section 2.3, RFC 8200 section 8.1. The words, the one's
complement sum and the checksum a sender writes (computed with the checksum
field set to zero) are the wire prelude's `Wire.words16`, `Wire.onesSum` and
`Wire.internetChecksum`. -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (conversion to the prelude's byte type, no RFC rule).
-/
/-- The same octets as the prelude's bytes. -/
def toWire (b : Bytes) : Wire.Bytes := b.map (fun x => ⟨x.toBitVec⟩)

/- RFC text (verbatim):
RFC 791 3.1:
  Header Checksum:  16 bits

  A checksum on the header only.  Since some header fields change
  (e.g., time to live), this is recomputed and verified at each point
  that the internet header is processed.
-/
/-- A received checksum verifies when the one's complement sum over the covered
octets, checksum field included, is all ones. -/
def ChecksumVerifies (b : Bytes) : Prop := Wire.onesSum (toWire b) = 65535

/- RFC text (verbatim):
RFC 791 3.1:
  Header Checksum:  16 bits

  A checksum on the header only.  Since some header fields change
  (e.g., time to live), this is recomputed and verified at each point
  that the internet header is processed.
-/
/-- `b` with the 16-bit checksum field at `off` set to the value a sender writes. -/
def withChecksum (b : Bytes) (off : Nat) : Bytes :=
  let z := overwrite b off [0, 0]
  overwrite z off (natBytes 2 (Wire.internetChecksum (toWire z)))

/- RFC text (verbatim):
RFC 792 Parameter Problem Message:
  Description

  If the gateway or host processing a datagram finds a problem with
  the header parameters such that it cannot complete processing the
  datagram it must discard the datagram.  One potential source of
  such a problem is with incorrect arguments in an option.  The
  gateway or host may also notify the source host via the parameter
  problem message.  This message is only sent if the error caused
  the datagram to be discarded.

RFC 4443 3.4:
  Description

  If an IPv6 node processing a packet finds a problem with a field in
  the IPv6 header or extension headers such that it cannot complete
  processing the packet, it MUST discard the packet and SHOULD
  originate an ICMPv6 Parameter Problem message to the packet's source,
  indicating the type and location of the problem.
-/
/-- What a receiver may do instead of, or besides, discarding: send nothing, or
send an ICMP / ICMPv6 Parameter Problem with this code and pointer. -/
inductive ErrorReport where
  | silent
  | parameterProblem (code pointer : Nat)
  deriving DecidableEq, Repr

/-! # Part 1. IPv4 (RFC 791, RFC 1122) -/

/-! ## IPv4 header layout (RFC 791 section 3.1, Figure 4)

Offsets: 0 Version/IHL, 1 Type of Service, 2 Total Length, 4 Identification,
6 Flags/Fragment Offset, 8 Time to Live, 9 Protocol, 10 Header Checksum,
12 Source Address, 16 Destination Address, 20 Options and Padding. -/

/- RFC text (verbatim):
RFC 791 3.1:
  Version:  4 bits

  The Version field indicates the format of the internet header.  This
  document describes version 4.
-/
def v4Version (b : Bytes) : Nat := byteAt b 0 / 16
/- RFC text (verbatim):
RFC 791 3.1:
  IHL:  4 bits

  Internet Header Length is the length of the internet header in 32
  bit words, and thus points to the beginning of the data.  Note that
  the minimum value for a correct header is 5.
-/
/-- Internet Header Length in 32-bit words. -/
def v4Ihl (b : Bytes) : Nat := byteAt b 0 % 16
/- RFC text (verbatim):
RFC 791 3.1:
  Type of Service:  8 bits

  The Type of Service provides an indication of the abstract
  parameters of the quality of service desired.  These parameters are
  to be used to guide the selection of the actual service parameters
  when transmitting a datagram through a particular network.  Several
  networks offer service precedence, which somehow treats high
  precedence traffic as more important than other traffic (generally
  by accepting only traffic above a certain precedence at time of high
  load).  The major choice is a three way tradeoff between low-delay,
  high-reliability, and high-throughput.
-/
def v4Tos (b : Bytes) : Nat := byteAt b 1
/- RFC text (verbatim):
RFC 791 3.1:
  Total Length:  16 bits

  Total Length is the length of the datagram, measured in octets,
  including internet header and data.  This field allows the length of
  a datagram to be up to 65,535 octets.  Such long datagrams are
  impractical for most hosts and networks.  All hosts must be prepared
  to accept datagrams of up to 576 octets (whether they arrive whole
  or in fragments).  It is recommended that hosts only send datagrams
  larger than 576 octets if they have assurance that the destination
  is prepared to accept the larger datagrams.
-/
def v4TotalLength (b : Bytes) : Nat := be16 b 2
/- RFC text (verbatim):
RFC 791 3.1:
  Identification:  16 bits

  An identifying value assigned by the sender to aid in assembling the
  fragments of a datagram.
-/
def v4Identification (b : Bytes) : Nat := be16 b 4
/- RFC text (verbatim):
RFC 791 3.1:
  Various Control Flags.

  Bit 0: reserved, must be zero
  Bit 1: (DF) 0 = May Fragment,  1 = Don't Fragment.
  Bit 2: (MF) 0 = Last Fragment, 1 = More Fragments.
-/
/-- Flags bit 0: reserved, must be zero. -/
def v4ReservedFlag (b : Bytes) : Bool := (byteAt b 6 / 128) % 2 = 1
/- RFC text (verbatim):
RFC 791 3.1:
  Various Control Flags.

  Bit 0: reserved, must be zero
  Bit 1: (DF) 0 = May Fragment,  1 = Don't Fragment.
  Bit 2: (MF) 0 = Last Fragment, 1 = More Fragments.
-/
/-- Flags bit 1: DF, 1 = Don't Fragment. -/
def v4DF (b : Bytes) : Bool := (byteAt b 6 / 64) % 2 = 1
/- RFC text (verbatim):
RFC 791 3.1:
  Various Control Flags.

  Bit 0: reserved, must be zero
  Bit 1: (DF) 0 = May Fragment,  1 = Don't Fragment.
  Bit 2: (MF) 0 = Last Fragment, 1 = More Fragments.
-/
/-- Flags bit 2: MF, 1 = More Fragments. -/
def v4MF (b : Bytes) : Bool := (byteAt b 6 / 32) % 2 = 1
/- RFC text (verbatim):
RFC 791 3.1:
  The fragment offset is measured in units of 8 octets (64 bits).  The
  first fragment has offset zero.

RFC 791 3.1:
  Fragment Offset:  13 bits
-/
/-- Fragment Offset, in units of 8 octets (13 bits). -/
def v4FragmentOffset (b : Bytes) : Nat := be16 b 6 % 8192
/- RFC text (verbatim):
RFC 791 3.1:
  Time to Live:  8 bits

  This field indicates the maximum time the datagram is allowed to
  remain in the internet system.  If this field contains the value
  zero, then the datagram must be destroyed.  This field is modified
  in internet header processing.  The time is measured in units of
  seconds, but since every module that processes a datagram must
  decrease the TTL by at least one even if it process the datagram in
  less than a second, the TTL must be thought of only as an upper
  bound on the time a datagram may exist.  The intention is to cause
  undeliverable datagrams to be discarded, and to bound the maximum
  datagram lifetime.
-/
def v4Ttl (b : Bytes) : Nat := byteAt b 8
/- RFC text (verbatim):
RFC 791 3.1:
  Protocol:  8 bits

  This field indicates the next level protocol used in the data
  portion of the internet datagram.  The values for various protocols
  are specified in "Assigned Numbers" [9].
-/
def v4Protocol (b : Bytes) : Nat := byteAt b 9
/- RFC text (verbatim):
RFC 791 3.1:
  Header Checksum:  16 bits

  A checksum on the header only.  Since some header fields change
  (e.g., time to live), this is recomputed and verified at each point
  that the internet header is processed.
-/
def v4Checksum (b : Bytes) : Nat := be16 b 10
/- RFC text (verbatim):
RFC 791 3.1:
  Source Address:  32 bits

  The source address.  See section 3.2.
-/
def v4Src (b : Bytes) : Nat := be32 b 12
/- RFC text (verbatim):
RFC 791 3.1:
  Destination Address:  32 bits

  The destination address.  See section 3.2.
-/
def v4Dst (b : Bytes) : Nat := be32 b 16

/- RFC text (verbatim):
RFC 791 3.1:
  IHL:  4 bits

  Internet Header Length is the length of the internet header in 32
  bit words, and thus points to the beginning of the data.  Note that
  the minimum value for a correct header is 5.
-/
/-- Header length in octets. "the minimum value for a correct header is 5"
(RFC 791 3.1, IHL); the maximum, with IHL = 15, is 60 octets. -/
def v4HeaderLen (b : Bytes) : Nat := v4Ihl b * 4

/-! ## IPv4 errors -/

/- RFC text (verbatim):
RFC 792 Parameter Problem Message:
  The pointer identifies the octet of the original datagram's header
  where the error was detected (it may be in the middle of an
  option).  For example, 1 indicates something is wrong with the
  Type of Service, and (if there are options present) 20 indicates
  something is wrong with the type code of the first option.

RFC 791 3.1:
  Total Length:  16 bits

  Total Length is the length of the datagram, measured in octets,
  including internet header and data.  This field allows the length of
  a datagram to be up to 65,535 octets.  Such long datagrams are
  impractical for most hosts and networks.  All hosts must be prepared
  to accept datagrams of up to 576 octets (whether they arrive whole
  or in fragments).  It is recommended that hosts only send datagrams
  larger than 576 octets if they have assurance that the destination
  is prepared to accept the larger datagrams.

RFC 1122 3.2.1.1:
  A datagram whose version number is not 4 MUST be silently
  discarded.

RFC 791 3.1:
  IHL:  4 bits

  Internet Header Length is the length of the internet header in 32
  bit words, and thus points to the beginning of the data.  Note that
  the minimum value for a correct header is 5.

RFC 1122 3.1:
  In the following, the action specified in certain cases is to
  "silently discard" a received datagram.  This means that the
  datagram will be discarded without further processing and that the
  host will not send any ICMP error message (see Section 3.2.2) as a
  result.  However, for diagnosis of problems a host SHOULD provide
  the capability of logging the error (see Section 1.2.3), including
  the contents of the silently-discarded datagram, and SHOULD record
  the event in a statistics counter.

RFC 791 3.1:
  If the route data area is already full (the pointer exceeds the
  length) the datagram is forwarded without inserting the address
  into the recorded route.  If there is some room but not enough
  room for a full address to be inserted, the original datagram is
  considered to be in error and is discarded.  In either case an
  ICMP parameter problem message may be sent to the source
  host [3].

RFC 791 3.1:
  Must be copied on fragmentation.  This option appears at most
  once in a datagram.

RFC 791 3.2:
  The implementation of a protocol must be robust.  Each implementation
  must expect to interoperate with others created by different
  individuals.  While the goal of this specification is to be explicit
  about the protocol there is the possibility of differing
  interpretations.  In general, an implementation must be conservative
  in its sending behavior, and liberal in its receiving behavior.  That
  is, it must be careful to send well-formed datagrams, but must accept
  any datagram that it can interpret (e.g., not object to technical
  errors where the meaning is still clear).

RFC 791 3.1:
  Padding:  variable

  The internet header padding is used to ensure that the internet
  header ends on a 32 bit boundary.  The padding is zero.

RFC 791 3.1:
  Various Control Flags.

  Bit 0: reserved, must be zero
  Bit 1: (DF) 0 = May Fragment,  1 = Don't Fragment.
  Bit 2: (MF) 0 = Last Fragment, 1 = More Fragments.

RFC 791 3.2:
  The More Fragments flag bit (MF) is set if the datagram is not the
  last fragment.  The Fragment Offset field identifies the fragment
  location, relative to the beginning of the original unfragmented
  datagram.  Fragments are counted in units of 8 octets.  The
  fragmentation strategy is designed so than an unfragmented datagram
  has all zero fragmentation information (MF = 0, fragment offset =
  0).  If an internet datagram is fragmented, its data portion must be
  broken on 8 octet boundaries.
-/
/-- Every reason an IPv4 datagram may or must be rejected. Pointers are octet
offsets into the datagram's header, as ICMP Parameter Problem carries them
(RFC 792: "identifies the octet of the original datagram's header where the
error was detected"); the octet named is the field in error. -/
inductive Ipv4Error where
  /-- Fewer than 20 octets, fewer than IHL*4 octets, or fewer octets than Total
  Length (RFC 791 3.1: Total Length is "the length of the datagram"). -/
  | truncated
  /-- Version is not 4 (RFC 791 3.1; RFC 1122 3.2.1.1: "MUST be silently
  discarded"). -/
  | badVersion
  /-- IHL below 5 (RFC 791 3.1: "the minimum value for a correct header is 5"). -/
  | badIhl
  /-- Total Length below the header length (RFC 791 3.1: Total Length includes
  the internet header). -/
  | badTotalLength
  /-- Header checksum does not verify (RFC 1122 3.2.1.2: "silently discard"). -/
  | badChecksum
  /-- A multi-octet option type is the last octet of the options area, so its
  length octet is missing (RFC 791 3.1, Case 2). Pointer at the type octet. -/
  | optionNoLength (ptr : Nat)
  /-- Option length below 2 (it counts the type and length octets), running past
  the options area, or not the length the option's definition requires. Pointer
  at the length octet. -/
  | optionBadLength (ptr : Nat)
  /-- A route or timestamp pointer below its smallest legal value or not on an
  entry boundary. Pointer at the pointer octet. -/
  | optionBadPointer (ptr : Nat)
  /-- Timestamp flag not 0, 1 or 3. Pointer at the oflw/flg octet. -/
  | optionBadFlag (ptr : Nat)
  /-- "some room but not enough room for a full" entry (RFC 791, Record Route
  and Internet Timestamp). Pointer at the pointer octet. -/
  | optionNoRoom (ptr : Nat)
  /-- A second Security, Loose or Strict Source Route, Record Route, Stream ID or
  Timestamp option: each "appears at most once in a datagram". That is a rule on
  the sender; RFC 791 gives no discard rule for it, and a receiver "must accept
  any datagram that it can interpret" (3.2), so it is may-reject. The meaning
  keeps every option in order. Pointer at the second one's type octet. -/
  | optionDuplicate (ptr : Nat)
  /-- Both a Loose and a Strict Source Route option. RFC 1122 3.2.1.8(c): "MUST
  NOT be sent; the effect on routing of multiple Source Route options is
  implementation-specific". May-reject. Pointer at the later one's type. -/
  | twoSourceRoutes (ptr : Nat)
  /-- A non-zero octet after End of Option List (RFC 791 3.1 Padding: "The
  padding is zero"). May-reject. Pointer at that octet. -/
  | nonzeroPadding (ptr : Nat)
  /-- Reserved flag set (RFC 791 3.1 Flags: "Bit 0: reserved, must be zero").
  May-reject. -/
  | reservedFlag
  /-- More Fragments set and a data length that is not a multiple of 8 (RFC 791
  3.2: "its data portion must be broken on 8 octet boundaries"). A duty on the
  fragmenter; RFC 791 has no discard rule for the receiver (unlike RFC 8200 4.5),
  so it is may-reject. -/
  | fragmentMisaligned
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1122 3.2.1.2:
  A host MUST verify the IP header checksum on every received
  datagram and silently discard every datagram that has a bad
  checksum.

RFC 1122 3.2.1.1:
  A datagram whose version number is not 4 MUST be silently
  discarded.
-/
/-- Must-reject (true) or may-reject (false). -/
def Ipv4Error.mandatory : Ipv4Error → Bool
  | .optionDuplicate _ => false
  | .fragmentMisaligned => false
  | .twoSourceRoutes _ => false
  | .nonzeroPadding _ => false
  | .reservedFlag => false
  | _ => true

/- RFC text (verbatim):
RFC 1122 3.2.2.5:
  A host SHOULD generate Parameter Problem messages.  An
  incoming Parameter Problem message MUST be passed to the
  transport layer, and it MAY be reported to the user.
-/
/-- The report RFC 792 / RFC 1122 attach to each error. Truncation, bad version
and bad checksum are silent (RFC 1122 3.2.1.1, 3.2.1.2). IHL four has the
optional Parameter Problem exception of RFC 1812 5.2.2, guarded by
`V4BadIhlReportable` at origination. Option and flag errors are header-parameter problems: "A host
SHOULD generate Parameter Problem messages" (RFC 1122 3.2.2.5), code 0 with the
pointer (RFC 792). A misaligned fragment has no ICMP report defined. -/
def Ipv4Error.report : Ipv4Error → ErrorReport
  | .badIhl => .parameterProblem 0 0
  | .badTotalLength => .parameterProblem 0 2
  | .optionNoLength p => .parameterProblem 0 p
  | .optionBadLength p => .parameterProblem 0 p
  | .optionBadPointer p => .parameterProblem 0 p
  | .optionBadFlag p => .parameterProblem 0 p
  | .optionNoRoom p => .parameterProblem 0 p
  | .optionDuplicate p => .parameterProblem 0 p
  | .twoSourceRoutes p => .parameterProblem 0 p
  | .nonzeroPadding p => .parameterProblem 0 p
  | .reservedFlag => .parameterProblem 0 6
  | _ => .silent

/- RFC text (verbatim):
RFC 1122 3.2.2.5:
  A host SHOULD generate Parameter Problem messages.  An
  incoming Parameter Problem message MUST be passed to the
  transport layer, and it MAY be reported to the user.
-/
/-- A receiver that rejects with error `e` may send `e.report` or nothing
(Parameter Problem is a SHOULD, RFC 1122 3.2.2.5), subject to the rules on when
ICMP errors must not be sent (`Icmp4ErrorForbidden`). -/
def Ipv4Error.AllowedReport (e : Ipv4Error) (r : ErrorReport) : Prop :=
  r = .silent ∨ r = e.report

/-! ## IPv4 options (RFC 791 section 3.1 "Options"; RFC 1122 3.2.1.8) -/

/- RFC text (verbatim):
RFC 791 3.1:
  The option-length octet counts the option-type octet and the
  option-length octet as well as the option-data octets.

RFC 791 3.1:
  Case 1:  A single octet of option-type.

  Case 2:  An option-type octet, an option-length octet, and the
           actual option-data octets.

RFC 791 3.1:
  Case 1:  A single octet of option-type.
-/
/-- An option as framed on the wire: Case 1, a single octet of option-type
(End of Option List = 0, No Operation = 1); Case 2, type, length, data, where
"the option-length octet counts the option-type octet and the option-length
octet as well as the option-data octets". -/
inductive RawOption where
  | single (type : Nat)
  | tlv (type len : Nat) (data : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 791 3.2:
  The options might not end on a 32-bit boundary.  The internet header
  must be filled out with octets of zeros.  The first of these would
  be interpreted as the end-of-options option, and the remainder as
  internet header padding.
-/
/-- Result of framing the options area. -/
structure OptionFraming where
  /-- Each framed option with the header offset of its type octet. -/
  items : List (Nat × RawOption)
  /-- Header offset where padding starts and the padding octets: the octets
  after End of Option List ("the remainder as internet header padding", RFC 791
  3.2 Options). Empty when the options fill the area exactly. -/
  padStart : Nat
  padding : Bytes
  /-- A framing error, after which no further option can be read. -/
  error : Option Ipv4Error
  deriving Repr

/- RFC text (verbatim):
RFC 791 3.1:
  Options:  variable

  The options may appear or not in datagrams.  They must be
  implemented by all IP modules (host and gateways).  What is optional
  is their transmission in any particular datagram, not their
  implementation.

RFC 791 3.1:
  The option field is variable in length.  There may be zero or more
  options.  There are two cases for the format of an option:

RFC 791 3.1:
  The option-length octet counts the option-type octet and the
  option-length octet as well as the option-data octets.
-/
/-- Frame the options area `l`, whose first octet is at header offset `pos`. -/
def frameIpv4Options (pos : Nat) : Bytes → OptionFraming
  | [] => { items := [], padStart := pos, padding := [], error := none }
  | t :: rest =>
    if t.toNat = 0 then
      { items := [(pos, .single 0)], padStart := pos + 1, padding := rest, error := none }
    else if t.toNat = 1 then
      let r := frameIpv4Options (pos + 1) rest
      { r with items := (pos, .single 1) :: r.items }
    else
      match rest with
      | [] => { items := [], padStart := pos, padding := [],
                error := some (.optionNoLength pos) }
      | len :: data =>
        if len.toNat < 2 ∨ len.toNat - 2 > data.length then
          { items := [], padStart := pos, padding := [],
            error := some (.optionBadLength (pos + 1)) }
        else
          let r := frameIpv4Options (pos + len.toNat) (data.drop (len.toNat - 2))
          { r with items := (pos, .tlv t.toNat len.toNat (data.take (len.toNat - 2))) :: r.items }
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/- RFC text (verbatim):
RFC 791 3.1:
  Specific Option Definitions

RFC 791 3.1:
  This option indicates the end of the option list.  This might
  not coincide with the end of the internet header according to
  the internet header length.  This is used at the end of all
  options, not the end of each option, and need only be used if
  the end of the options would not otherwise coincide with the end
  of the internet header.

RFC 1122 3.2.1.8:
  (b)  Stream Identifier Option

  This option is obsolete; it SHOULD NOT be sent, and it
  MUST be silently ignored if received.

RFC 1122 3.2.1.8:
  All IP options (except NOP or END-OF-LIST) received in
  datagrams MUST be passed to the transport layer (or to ICMP
  processing when the datagram is an ICMP message).  The IP
  and transport layer MUST each interpret those IP options
  that they understand and silently ignore the others.
-/
/-- The decoded options (RFC 791 3.1, "Specific Option Definitions"). -/
inductive Ipv4Option where
  /-- Type 0. "This is used at the end of all options." -/
  | endOfList
  /-- Type 1. -/
  | noOperation
  /-- Type 130, length 11: S, C, H (16 bits each), TCC (24 bits). -/
  | security (s c h : BitVec 16) (tcc : BitVec 24)
  /-- Type 131: pointer and route data (a series of 4-octet addresses). -/
  | looseSourceRoute (pointer : Nat) (route : List (BitVec 32))
  /-- Type 137. -/
  | strictSourceRoute (pointer : Nat) (route : List (BitVec 32))
  /-- Type 7. -/
  | recordRoute (pointer : Nat) (route : List (BitVec 32))
  /-- Type 136, length 4. Obsolete: "it SHOULD NOT be sent, and it MUST be
  silently ignored if received" (RFC 1122 3.2.1.8(b)). -/
  | streamId (id : BitVec 16)
  /-- RFC 2113 section 2.1: type 148, copied, length four, network-order value. -/
  | routerAlert (value : BitVec 16)
  /-- Type 68: pointer, overflow (4 bits), flag (4 bits) and the timestamp data
  area (length - 4 octets) as it stands. -/
  | timestamp (pointer : Nat) (overflow : BitVec 4) (flag : Nat) (area : Bytes)
  /-- Any other type, with its data. RFC 1122 3.2.1.8: "interpret those IP
  options that they understand and silently ignore the others". Also type 130 of
  a length other than 11 (the RFC 1108 form) and type 136 of a length other than
  4 (ignored per RFC 1122 3.2.1.8(b)). -/
  | other (type : Nat) (data : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 791 3.1:
  The copied flag indicates that this option is copied into all
  fragments on fragmentation.
-/
/-- The copied flag (bit 0 of the type octet): "this option is copied into all
fragments on fragmentation". -/
def ipv4OptionCopied (type : Nat) : Bool := type / 128 = 1

/- RFC text (verbatim):
RFC 791 3.1:
  The following internet options are defined:

  CLASS NUMBER LENGTH DESCRIPTION
  ----- ------ ------ -----------
    0     0      -    End of Option list.  This option occupies only
                      1 octet; it has no length octet.
    0     1      -    No Operation.  This option occupies only 1
                      octet; it has no length octet.
    0     2     11    Security.  Used to carry Security,
                      Compartmentation, User Group (TCC), and
                      Handling Restriction Codes compatible with DOD
                      requirements.
    0     3     var.  Loose Source Routing.  Used to route the
                      internet datagram based on information
                      supplied by the source.
    0     9     var.  Strict Source Routing.  Used to route the
                      internet datagram based on information
                      supplied by the source.
    0     7     var.  Record Route.  Used to trace the route an
                      internet datagram takes.
    0     8      4    Stream ID.  Used to carry the stream
                      identifier.
    2     4     var.  Internet Timestamp.
-/
def Ipv4Option.type : Ipv4Option → Nat
  | .endOfList => 0
  | .noOperation => 1
  | .security .. => 130
  | .looseSourceRoute .. => 131
  | .strictSourceRoute .. => 137
  | .recordRoute .. => 7
  | .streamId _ => 136
  | .routerAlert _ => 148
  | .timestamp .. => 68
  | .other t _ => t

/- RFC text (verbatim):
  None: this definition states no RFC rule (octet decoding helper, no RFC rule).
-/
/-- Addresses from route data. -/
def addrList (d : Bytes) : List (BitVec 32) :=
  (List.range (d.length / 4)).map (fun k => BitVec.ofNat 32 (be32 d (4 * k)))

/- RFC text (verbatim):
RFC 791 3.1:
  The option begins with the option type code.  The second octet
  is the option length which includes the option type code and the
  length octet, the pointer octet, and length-3 octets of route
  data.  The third octet is the pointer into the route data
  indicating the octet which begins the next source address to be
  processed.  The pointer is relative to this option, and the
  smallest legal value for the pointer is 4.

RFC 791 3.1:
  A route data is composed of a series of internet addresses.
  Each internet address is 32 bits or 4 octets.  If the pointer is
  greater than the length, the source route is empty (and the
  recorded route full) and the routing is to be based on the
  destination address field.

RFC 791 3.1:
  If the route data area is already full (the pointer exceeds the
  length) the datagram is forwarded without inserting the address
  into the recorded route.  If there is some room but not enough
  room for a full address to be inserted, the original datagram is
  considered to be in error and is discarded.  In either case an
  ICMP parameter problem message may be sent to the source
  host [3].

RFC 791 3.1:
  The Option Length is the number of octets in the option counting
  the type, length, pointer, and overflow/flag octets (maximum
  length 40).

RFC 791 3.1:
  The Pointer is the number of octets from the beginning of this
  option to the end of timestamps plus one (i.e., it points to the
  octet beginning the space for next timestamp).  The smallest
  legal value is 5.  The timestamp area is full when the pointer
  is greater than the length.

RFC 791 3.1:
  If there is some room but not enough room for a full timestamp
  to be inserted, or the overflow count itself overflows, the
  original datagram is considered to be in error and is discarded.
  In either case an ICMP parameter problem message may be sent to
  the source host [3].
-/
/-- Every rule one framed option at header offset `pos` breaks (all of them, so
that any may be reported).

Route options (Loose Source and Record Route, Strict Source and Record Route,
Record Route): "the option length which includes the option type code and the
length octet, the pointer octet, and length-3 octets of route data"; "A route
data is composed of a series of internet addresses. Each internet address is 32
bits" (so length - 3 is a multiple of 4); "the smallest legal value for the
pointer is 4"; the pointer indicates "the octet which begins the next" address,
so a pointer at or below the length sits on an address boundary (4 + 4k); "If the
pointer is greater than the length, the source route is empty (and the recorded
route full)"; "If there is some room but not enough room for a full address to be
inserted, the original datagram is considered to be in error" (Record Route; the
source route options share the layout).

Internet Timestamp: length counts "the type, length, pointer, and overflow/flag
octets"; "The smallest legal value [of the pointer] is 5"; flag values 0, 1, 3;
entries are 4 octets (flag 0) or 8 octets (flags 1, 3); the pointer "points to the
octet beginning the space for next timestamp", so at or below the length it sits
on an entry boundary; "If there is some room but not enough room for a full
timestamp to be inserted ... the original datagram is considered to be in error".
The data area need not be a multiple of the entry size: only a pointer that
reaches a partial entry is an error.

Security (130) and Stream ID (136) of other lengths are not errors: see
`Ipv4Option.other`. Unknown types are never errors (RFC 1122 3.2.1.8).

`sending` distinguishes the wire representation from processing an arrival.
A Timestamp option may have just consumed its last complete slot or had its
overflow incremented from 14 to 15. Those are valid outgoing values (RFC 791
3.1; reflection in RFC 1122 3.2.2.6). Insufficient room for the next stamp and
incrementing an already maximal overflow are errors at the next processing
node, not reasons to reject the previous node's encoding. Length, flag and
pointer alignment checks remain in both modes.

`timestampImplemented` reflects RFC 1122 3.2.1.8 (e): processing a
received Timestamp option (checking remaining slot room and overflow = 15) is
OPTIONAL and applies only to hosts that implement it; structural framing
checks (`len < 4`, valid flag, aligned pointer) remain unconditional. -/
/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  (e)  Timestamp Option

       Implementation of originating and processing the
       Timestamp option is OPTIONAL.  If it is implemented,
       the following rules apply:
-/
def ipv4OptionErrors (pos : Nat) (option : RawOption) (sending : Bool := false)
    (timestampImplemented : Bool := true) : List Ipv4Error :=
  match option with
  | .single _ => []
  | .tlv t len d =>
    if t = 68 then
      if sending = false ∧ timestampImplemented = false then []
      else if len < 4 then [.optionBadLength (pos + 1)]
      else
        let ptr := byteAt d 0
        let flag := byteAt d 1 % 16
        let flagOk := flag = 0 ∨ flag = 1 ∨ flag = 3
        let entry := if flag = 0 then 4 else 8
        (if ptr < 5 then [.optionBadPointer (pos + 2)] else []) ++
        (if flagOk then [] else [.optionBadFlag (pos + 3)]) ++
        (if flagOk ∧ ptr ≥ 5 ∧ ptr ≤ len ∧ (ptr - 5) % entry ≠ 0 then
          [.optionBadPointer (pos + 2)] else []) ++
        (if sending = false ∧ flagOk ∧ ptr ≥ 5 ∧ ptr ≤ len ∧
            ptr + entry - 1 > len then
          [.optionNoRoom (pos + 2)] else []) ++
        (if sending = false ∧ len < ptr ∧ byteAt d 1 / 16 = 15 then
          [.optionBadFlag (pos + 3)] else [])
    else if t = 131 ∨ t = 137 ∨ t = 7 then
      if len < 3 then [.optionBadLength (pos + 1)]
      else
        let ptr := byteAt d 0
        (if (len - 3) % 4 ≠ 0 then [.optionBadLength (pos + 1)] else []) ++
        (if ptr < 4 then [.optionBadPointer (pos + 2)] else []) ++
        (if ptr ≥ 4 ∧ ptr ≤ len ∧ ptr % 4 ≠ 0 then [.optionBadPointer (pos + 2)] else []) ++
        (if ptr ≥ 4 ∧ ptr ≤ len ∧ ptr + 3 > len then [.optionNoRoom (pos + 2)] else [])
    else if t = 148 ∧ len ≠ 4 then [.optionBadLength (pos + 1)]
    else []

/- RFC text (verbatim):
RFC 791 3.1:
  The following internet options are defined:

  CLASS NUMBER LENGTH DESCRIPTION
  ----- ------ ------ -----------
    0     0      -    End of Option list.  This option occupies only
                      1 octet; it has no length octet.
    0     1      -    No Operation.  This option occupies only 1
                      octet; it has no length octet.
    0     2     11    Security.  Used to carry Security,
                      Compartmentation, User Group (TCC), and
                      Handling Restriction Codes compatible with DOD
                      requirements.
    0     3     var.  Loose Source Routing.  Used to route the
                      internet datagram based on information
                      supplied by the source.
    0     9     var.  Strict Source Routing.  Used to route the
                      internet datagram based on information
                      supplied by the source.
    0     7     var.  Record Route.  Used to trace the route an
                      internet datagram takes.
    0     8      4    Stream ID.  Used to carry the stream
                      identifier.
    2     4     var.  Internet Timestamp.
-/
/-- The decoded value of one framed option, when it breaks no rule. -/
def decodeIpv4Option : RawOption → Ipv4Option
  | .single 0 => .endOfList
  | .single _ => .noOperation
  | .tlv t len d =>
    if t = 130 ∧ len = 11 then
      .security (BitVec.ofNat 16 (be16 d 0)) (BitVec.ofNat 16 (be16 d 2))
        (BitVec.ofNat 16 (be16 d 4)) (BitVec.ofNat 24 (beNat d 6 3))
    else if t = 136 ∧ len = 4 then .streamId (BitVec.ofNat 16 (be16 d 0))
    else if t = 148 then .routerAlert (BitVec.ofNat 16 (be16 d 0))
    else if t = 68 then
      .timestamp (byteAt d 0) (BitVec.ofNat 4 (byteAt d 1 / 16)) (byteAt d 1 % 16) (d.drop 2)
    else if t = 131 then .looseSourceRoute (byteAt d 0) (addrList (d.drop 1))
    else if t = 137 then .strictSourceRoute (byteAt d 0) (addrList (d.drop 1))
    else if t = 7 then .recordRoute (byteAt d 0) (addrList (d.drop 1))
    else .other t d

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  All IP options (except NOP or END-OF-LIST) received in
  datagrams MUST be passed to the transport layer (or to ICMP
  processing when the datagram is an ICMP message).  The IP
  and transport layer MUST each interpret those IP options
  that they understand and silently ignore the others.
-/
def interpretIpv4Option (pos : Nat) (r : RawOption) (sending : Bool := false)
    (timestampImplemented : Bool := true) : Except Ipv4Error Ipv4Option :=
  match ipv4OptionErrors pos r sending timestampImplemented with
  | [] => .ok (decodeIpv4Option r)
  | e :: _ => .error e

/- RFC text (verbatim):
RFC 791 3.1:
  Must be copied on fragmentation.  Appears at most once in a
  datagram.
-/
/-- Kinds that appear at most once (RFC 791: Security, LSRR, SSRR, Record Route,
Stream ID, Timestamp each "Appears at most once in a datagram"). -/
def Ipv4Option.onceKind : Ipv4Option → Option Nat
  | .security .. => some 130
  | .looseSourceRoute .. => some 131
  | .strictSourceRoute .. => some 137
  | .recordRoute .. => some 7
  | .streamId _ => some 136
  | .timestamp .. => some 68
  | _ => none

/- RFC text (verbatim):
RFC 791 3.1:
  The loose source and record route (LSRR) option provides a means
  for the source of an internet datagram to supply routing
  information to be used by the gateways in forwarding the
  datagram to the destination, and to record the route
  information.

RFC 791 3.1:
  The strict source and record route (SSRR) option provides a
  means for the source of an internet datagram to supply routing
  information to be used by the gateways in forwarding the
  datagram to the destination, and to record the route
  information.
-/
def Ipv4Option.isSourceRoute : Ipv4Option → Bool
  | .looseSourceRoute .. => true
  | .strictSourceRoute .. => true
  | _ => false

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  DISCUSSION:
       Passing all received IP options to the transport layer
       is a deliberate "violation of strict layering" that is
       designed to ease the introduction of new transport-
       relevant IP options in the future.  Each layer must
       pick out any options that are relevant to its own
       processing and ignore the rest.  For this purpose,
       every IP option except NOP and END-OF-LIST will include
       a specification of its own length.

RFC 1122 3.2.1.8:
  All IP options (except NOP or END-OF-LIST) received in
  datagrams MUST be passed to the transport layer (or to ICMP
  processing when the datagram is an ICMP message).  The IP
  and transport layer MUST each interpret those IP options
  that they understand and silently ignore the others.
-/
/-- Interpret all framed options, keeping their offsets; the first framed option
that does not interpret yields its error. -/
def interpretAll (items : List (Nat × RawOption)) (sending : Bool := false)
    (timestampImplemented : Bool := true) :
    Except Ipv4Error (List (Nat × Ipv4Option)) :=
  match items with
  | [] => .ok []
  | (p, r) :: rest => do
    let o ← interpretIpv4Option p r sending timestampImplemented
    let os ← interpretAll rest sending timestampImplemented
    pure ((p, o) :: os)

/- RFC text (verbatim):
RFC 791 3.1:
  Options:  variable

  The options may appear or not in datagrams.  They must be
  implemented by all IP modules (host and gateways).  What is optional
  is their transmission in any particular datagram, not their
  implementation.

RFC 791 3.1:
  The option field is variable in length.  There may be zero or more
  options.  There are two cases for the format of an option:

RFC 1122 3.2.1.8:
  This document does not define the order in which a
  receiver must process multiple options in the same IP
  header.  Hosts sending multiple options must be aware
  that this introduces an ambiguity in the meaning of
  certain options when combined with a source-route
  option.
-/
/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  (b)  Stream Identifier Option

       This option is obsolete; it SHOULD NOT be sent, and it
       MUST be silently ignored if received.
-/
/-- Option-level errors of the options area that starts at header offset 20 and
has the given octets. Framing errors stop reading; every framed option before
the framing error is still checked. The kind of an option for the at-most-once
rules is read from its type and length (`decodeIpv4Option`), whether or not its
other fields are well formed. On receive (`sending = false`), duplicate Stream
Identifier options (136) are silently ignored per RFC 1122 3.2.1.8 (b). -/
def Ipv4OptionsError (area : Bytes) (e : Ipv4Error) (sending : Bool := false)
    (timestampImplemented : Bool := true) : Prop :=
  let f := frameIpv4Options 20 area
  f.error = some e
  ∨ (∃ p r, (p, r) ∈ f.items ∧ e ∈ ipv4OptionErrors p r sending timestampImplemented)
  ∨ (∃ (i j : Nat) (pi pj : Nat) (ri rj : RawOption) (k : Nat),
      i < j ∧ f.items[i]? = some (pi, ri) ∧ f.items[j]? = some (pj, rj) ∧
      (decodeIpv4Option ri).onceKind = some k ∧ (decodeIpv4Option rj).onceKind = some k ∧
      (k ≠ 136 ∨ sending = true) ∧
      e = .optionDuplicate pj)
  ∨ (∃ (i j : Nat) (pi pj : Nat) (ri rj : RawOption),
      i < j ∧ f.items[i]? = some (pi, ri) ∧ f.items[j]? = some (pj, rj) ∧
      (decodeIpv4Option ri).isSourceRoute ∧ (decodeIpv4Option rj).isSourceRoute ∧
      (decodeIpv4Option ri).onceKind ≠ (decodeIpv4Option rj).onceKind ∧
      e = .twoSourceRoutes pj)
  ∨ (∃ k, k < f.padding.length ∧ byteAt f.padding k ≠ 0 ∧ e = .nonzeroPadding (f.padStart + k))

/-! ## IPv4 receive rules -/

/- RFC text (verbatim):
RFC 1122 3.2.1.1:
  A datagram whose version number is not 4 MUST be silently
  discarded.

RFC 1122 3.2.1.2:
  A host MUST verify the IP header checksum on every received
  datagram and silently discard every datagram that has a bad
  checksum.
-/
/-- The header is long enough to read, has version 4 and IHL of at least 5, and
its checksum verifies: only then may anything be reported about it by ICMP. -/
def V4HeaderTrusted (b : Bytes) : Prop :=
  b.length ≥ 20 ∧ v4Version b = 4 ∧ v4Ihl b ≥ 5 ∧ b.length ≥ v4HeaderLen b ∧
  ChecksumVerifies (b.take (v4HeaderLen b))

/- RFC text (verbatim):
RFC 1812 5.2.2:
  If the packet passes the second and third tests, the IP header length
  field is at least 4, and both the IP total length field and the
  packet length reported by the Link Layer are at least 16 then,
  despite the above rule, the router MAY respond with an ICMP Parameter
  Problem message, whose pointer points at the IP header length field
  (if it failed the fourth test) or the IP total length field (if it
  failed the fifth test).  However, it still MUST discard the packet
  and still SHOULD log the error.

RFC 1812 5.2.2:
  Additionally, the router SHOULD verify that the packet length
  reported by the Link Layer is at least as large as the IP total
  length recorded in the packet's IP header.  If it appears that the
  packet has been truncated, the packet MUST be discarded, the error
  SHOULD be logged, and the router SHOULD respond with an ICMP
  Parameter Problem message whose pointer points at the IP total length
  field.
-/
/-- The router exception permitting a Parameter Problem for IHL four (RFC
1812 5.2.2): version and checksum must be correct, and both lengths at least
sixteen. Smaller IHLs still cannot be reported. -/
def V4BadIhlReportable (b : Bytes) : Prop :=
  b.length ≥ 16 ∧ v4Version b = 4 ∧ v4Ihl b = 4 ∧ v4TotalLength b ≥ 16 ∧
  ChecksumVerifies (b.take 16)

/- RFC text (verbatim):
RFC 1122 3.2.1.1:
  A datagram whose version number is not 4 MUST be silently
  discarded.

RFC 1122 3.2.1.2:
  A host MUST verify the IP header checksum on every received
  datagram and silently discard every datagram that has a bad
  checksum.

RFC 791 3.1:
  IHL:  4 bits

  Internet Header Length is the length of the internet header in 32
  bit words, and thus points to the beginning of the data.  Note that
  the minimum value for a correct header is 5.

RFC 791 3.1:
  Total Length:  16 bits

  Total Length is the length of the datagram, measured in octets,
  including internet header and data.  This field allows the length of
  a datagram to be up to 65,535 octets.  Such long datagrams are
  impractical for most hosts and networks.  All hosts must be prepared
  to accept datagrams of up to 576 octets (whether they arrive whole
  or in fragments).  It is recommended that hosts only send datagrams
  larger than 576 octets if they have assurance that the destination
  is prepared to accept the larger datagrams.

RFC 791 3.1:
  Various Control Flags.

  Bit 0: reserved, must be zero
  Bit 1: (DF) 0 = May Fragment,  1 = Don't Fragment.
  Bit 2: (MF) 0 = Last Fragment, 1 = More Fragments.
-/
/-- `Ipv4HasError b e`: the octets `b` delivered by the link layer break the rule
behind `e`. Octets beyond Total Length are link-layer padding and are not part of
the datagram (RFC 791 3.1, Total Length). -/
def Ipv4HasError (b : Bytes) (e : Ipv4Error) (sending : Bool := false)
    (timestampImplemented : Bool := true) : Prop :=
  match e with
  | .truncated =>
    b.length < 20 ∨ (v4Ihl b ≥ 5 ∧ b.length < v4HeaderLen b) ∨
    (b.length ≥ 20 ∧ b.length < v4TotalLength b)
  | .badVersion => b.length ≥ 1 ∧ v4Version b ≠ 4
  | .badIhl => b.length ≥ 1 ∧ v4Ihl b < 5
  | .badChecksum =>
    b.length ≥ 20 ∧ v4Ihl b ≥ 5 ∧ b.length ≥ v4HeaderLen b ∧
    ¬ ChecksumVerifies (b.take (v4HeaderLen b))
  | .badTotalLength => V4HeaderTrusted b ∧ v4TotalLength b < v4HeaderLen b
  | .reservedFlag => V4HeaderTrusted b ∧ v4ReservedFlag b = true
  | .fragmentMisaligned =>
    V4HeaderTrusted b ∧ v4TotalLength b ≥ v4HeaderLen b ∧ v4MF b = true ∧
    (v4TotalLength b - v4HeaderLen b) % 8 ≠ 0
  | e => V4HeaderTrusted b ∧ Ipv4OptionsError (slice b 20 (v4HeaderLen b - 20)) e sending timestampImplemented

/- RFC text (verbatim):
RFC 1122 3.2.1.1:
  A datagram whose version number is not 4 MUST be silently
  discarded.

RFC 1122 3.2.1.2:
  A host MUST verify the IP header checksum on every received
  datagram and silently discard every datagram that has a bad
  checksum.
-/
/-- `b` must be rejected. -/
def Ipv4MustReject (b : Bytes) (timestampImplemented : Bool := true) : Prop :=
  ∃ e, Ipv4HasError b e false timestampImplemented ∧ e.mandatory = true

/- RFC text (verbatim):
RFC 791 3.1:
  IHL:  4 bits

  Internet Header Length is the length of the internet header in 32
  bit words, and thus points to the beginning of the data.  Note that
  the minimum value for a correct header is 5.

RFC 791 3.1:
  Total Length:  16 bits

  Total Length is the length of the datagram, measured in octets,
  including internet header and data.  This field allows the length of
  a datagram to be up to 65,535 octets.  Such long datagrams are
  impractical for most hosts and networks.  All hosts must be prepared
  to accept datagrams of up to 576 octets (whether they arrive whole
  or in fragments).  It is recommended that hosts only send datagrams
  larger than 576 octets if they have assurance that the destination
  is prepared to accept the larger datagrams.
-/
/-- `b` breaks no rule at all. -/
def Ipv4Valid (b : Bytes) (sending : Bool := false) (timestampImplemented : Bool := true) : Prop :=
  ∀ e, ¬ Ipv4HasError b e sending timestampImplemented

/-! ## The meaning of an IPv4 datagram -/

/- RFC text (verbatim):
RFC 791 3.1:
   0                   1                   2                   3
   0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |Version|  IHL  |Type of Service|          Total Length         |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |         Identification        |Flags|      Fragment Offset    |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |  Time to Live |    Protocol   |         Header Checksum       |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                       Source Address                          |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                    Destination Address                        |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                    Options                    |    Padding    |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
-/
/-- Every header field (RFC 791 3.1). Version is 4 and is not stored. -/
structure Ipv4Header where
  ihl : BitVec 4
  tos : BitVec 8
  totalLength : BitVec 16
  identification : BitVec 16
  reservedFlag : Bool
  df : Bool
  mf : Bool
  fragmentOffset : BitVec 13
  ttl : BitVec 8
  protocol : BitVec 8
  checksum : BitVec 16
  src : BitVec 32
  dst : BitVec 32
  /-- The options in order, No Operation and End of Option List included. -/
  options : List Ipv4Option
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 791 3.1:
  A summary of the contents of the internet header follows:
-/
structure Ipv4Datagram where
  header : Ipv4Header
  /-- The data: octets IHL*4 ..< Total Length. -/
  payload : Bytes
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 791 3.1:
  IHL:  4 bits

  Internet Header Length is the length of the internet header in 32
  bit words, and thus points to the beginning of the data.  Note that
  the minimum value for a correct header is 5.

RFC 791 3.1:
  Total Length:  16 bits

  Total Length is the length of the datagram, measured in octets,
  including internet header and data.  This field allows the length of
  a datagram to be up to 65,535 octets.  Such long datagrams are
  impractical for most hosts and networks.  All hosts must be prepared
  to accept datagrams of up to 576 octets (whether they arrive whole
  or in fragments).  It is recommended that hosts only send datagrams
  larger than 576 octets if they have assurance that the destination
  is prepared to accept the larger datagrams.

RFC 791 3.1:
  Options:  variable

  The options may appear or not in datagrams.  They must be
  implemented by all IP modules (host and gateways).  What is optional
  is their transmission in any particular datagram, not their
  implementation.
-/
/-- The meaning of `b`, defined whenever `b` breaks no must-reject rule. -/
def ipv4Meaning (b : Bytes) (sending : Bool := false) (timestampImplemented : Bool := true) : Option Ipv4Datagram :=
  let hl := v4HeaderLen b
  let tl := v4TotalLength b
  let f := frameIpv4Options 20 (slice b 20 (hl - 20))
  if b.length ≥ 20 ∧ v4Ihl b ≥ 5 ∧ hl ≤ tl ∧ tl ≤ b.length ∧ f.error = none then
    match interpretAll f.items sending timestampImplemented with
    | .ok opts =>
      some
        { header :=
            { ihl := BitVec.ofNat 4 (v4Ihl b)
              tos := BitVec.ofNat 8 (v4Tos b)
              totalLength := BitVec.ofNat 16 tl
              identification := BitVec.ofNat 16 (v4Identification b)
              reservedFlag := v4ReservedFlag b
              df := v4DF b
              mf := v4MF b
              fragmentOffset := BitVec.ofNat 13 (v4FragmentOffset b)
              ttl := BitVec.ofNat 8 (v4Ttl b)
              protocol := BitVec.ofNat 8 (v4Protocol b)
              checksum := BitVec.ofNat 16 (v4Checksum b)
              src := BitVec.ofNat 32 (v4Src b)
              dst := BitVec.ofNat 32 (v4Dst b)
              options := opts.map Prod.snd }
          payload := slice b hl (tl - hl) }
    | .error _ => none
  else none

/- RFC text (verbatim):
RFC 791 3.2:
  The implementation of a protocol must be robust.  Each implementation
  must expect to interoperate with others created by different
  individuals.  While the goal of this specification is to be explicit
  about the protocol there is the possibility of differing
  interpretations.  In general, an implementation must be conservative
  in its sending behavior, and liberal in its receiving behavior.  That
  is, it must be careful to send well-formed datagrams, but must accept
  any datagram that it can interpret (e.g., not object to technical
  errors where the meaning is still clear).
-/
/-- What an IPv4 receiver must do with the octets `b` (header-level checks; the
host-level address checks are `Ipv4HostAccepts`). A decoder `dec` meets it when:
it rejects only for a rule `b` really breaks; it rejects whenever a must-reject
rule is broken; what it accepts it decodes to exactly `ipv4Meaning b`; and it
accepts every valid datagram. RFC 791 3.2: "careful to send well-formed
datagrams, but must accept any datagram that it can interpret". -/
structure Ipv4ReceiverContract (dec : Bytes → Except Ipv4Error Ipv4Datagram)
    (timestampImplemented : Bool := true) : Prop where
  rejects_for_real_errors : ∀ b e, dec b = .error e → Ipv4HasError b e false timestampImplemented
  rejects_when_required : ∀ b, Ipv4MustReject b timestampImplemented → ∃ e, dec b = .error e
  accepts_with_meaning : ∀ b d, dec b = .ok d → ipv4Meaning b false timestampImplemented = some d
  accepts_valid : ∀ b, Ipv4Valid b false timestampImplemented → ∃ d, dec b = .ok d

/-! ## IPv4 sending rules -/

/- RFC text (verbatim):
RFC 791 3.1:
  Security (S field):  16 bits

  Specifies one of 16 levels of security (eight of which are
  reserved for future use).
-/
/-- The sixteen Security field encodings in RFC 791 3.1, Security option.
The last eight are reserved encodings; assignments of the other three fields
come from the authorities named in that section. -/
def Ipv4SecurityLevel (s : BitVec 16) : Prop :=
  s.toNat = 0x0000 ∨ s.toNat = 0xf135 ∨ s.toNat = 0x789a ∨ s.toNat = 0xbc4d ∨
  s.toNat = 0x5e26 ∨ s.toNat = 0xaf13 ∨ s.toNat = 0xd788 ∨ s.toNat = 0x6bc5 ∨
  s.toNat = 0x35e2 ∨ s.toNat = 0x9af1 ∨ s.toNat = 0x4d78 ∨ s.toNat = 0x24bd ∨
  s.toNat = 0x135e ∨ s.toNat = 0x89af ∨ s.toNat = 0xc4d6 ∨ s.toNat = 0xe26b

/- RFC text (verbatim):
RFC 791 3.1:
  A summary of the contents of the internet header follows:

RFC 791 3.1:
  Header Checksum:  16 bits

  A checksum on the header only.  Since some header fields change
  (e.g., time to live), this is recomputed and verified at each point
  that the internet header is processed.

RFC 791 3.1:
  Padding:  variable

  The internet header padding is used to ensure that the internet
  header ends on a 32 bit boundary.  The padding is zero.
-/
/-- `b` is exactly what a sender must put on the wire for datagram `d`:
every wire-format rule holds (including the sender-only ones: reserved flag zero,
padding zero, at most one source route), version 4, the checksum computed as RFC
791 3.1 defines it, no octets beyond Total Length, and the meaning of `b` is `d`.
End of Option List terminates the options, with zero padding through IHL; RFC
791 3.1 does not require the shortest possible padded header.
Sender validity uses structural option interpretation. Receive-time
Timestamp updates are checked by the default receiving interpretation. -/
def Ipv4Encodes (d : Ipv4Datagram) (b : Bytes) : Prop :=
  Ipv4Valid b true ∧ b.length = v4TotalLength b ∧
  b.take (v4HeaderLen b) = withChecksum (b.take (v4HeaderLen b)) 10 ∧
  (∀ o ∈ d.header.options, match o with
    | .security s _ _ _ => Ipv4SecurityLevel s
    | .other 130 _ => False
    | _ => True) ∧
  ipv4Meaning b true = some d

/- RFC text (verbatim):
RFC 791 3.1:
  Header Checksum:  16 bits

  A checksum on the header only.  Since some header fields change
  (e.g., time to live), this is recomputed and verified at each point
  that the internet header is processed.

RFC 791 3.1:
  Total Length:  16 bits

  Total Length is the length of the datagram, measured in octets,
  including internet header and data.  This field allows the length of
  a datagram to be up to 65,535 octets.  Such long datagrams are
  impractical for most hosts and networks.  All hosts must be prepared
  to accept datagrams of up to 576 octets (whether they arrive whole
  or in fragments).  It is recommended that hosts only send datagrams
  larger than 576 octets if they have assurance that the destination
  is prepared to accept the larger datagrams.
-/
/-- An encoder meets the contract when it produces exactly the octets
`Ipv4Encodes` describes, for every datagram it agrees to send. -/
def Ipv4EncoderContract (enc : Ipv4Datagram → Option Bytes) : Prop :=
  (∀ d b, enc d = some b → ∃ d', Ipv4Encodes d' b ∧
    d' = { d with header := { d.header with checksum := d'.header.checksum } }) ∧
  (∀ d, (∃ b d', Ipv4Encodes d' b ∧
    d' = { d with header := { d.header with checksum := d'.header.checksum } }) →
    ∃ b, enc d = some b)

/-! ## IPv4 addresses at a host (RFC 1122 3.2.1.3) -/

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  There are now five classes of IP addresses: Class A through
  Class E.  Class D addresses are used for IP multicasting
  [IP:4], while Class E addresses are reserved for
  experimental use.
-/
def v4IsMulticast (a : BitVec 32) : Prop := a.toNat / 2 ^ 28 = 14
/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  (c)  { -1, -1 }

  Limited broadcast.  It MUST NOT be used as a source
  address.
-/
def v4IsLimitedBroadcast (a : BitVec 32) : Prop := a.toNat = 2 ^ 32 - 1
/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

  Internal host loopback address.  Addresses of this form
  MUST NOT appear outside a host.
-/
def v4IsLoopback (a : BitVec 32) : Prop := a.toNat / 2 ^ 24 = 127
/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  There are now five classes of IP addresses: Class A through
  Class E.  Class D addresses are used for IP multicasting
  [IP:4], while Class E addresses are reserved for
  experimental use.
-/
def v4IsClassE (a : BitVec 32) : Prop := a.toNat / 2 ^ 28 = 15 ∧ ¬ v4IsLimitedBroadcast a
/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  IP addresses are not permitted to have the value 0 or -1 for
  any of the <Host-number>, <Network-number>, or <Subnet-
  number> fields (except in the special cases listed above).
  This implies that each of these fields will be at least two
  bits long.

RFC 1122 3.2.1.3:
  { <Network-number>, <Host-number> }

  or
      { <Network-number>, <Subnet-number>, <Host-number> }

RFC 1122 3.2.1.3:
  { <Network-number>, <Host-number> }
-/
/-- {0, 0} and {0, Host-number}: "this network". -/
def v4IsThisNetwork (a : BitVec 32) : Prop := a.toNat / 2 ^ 24 = 0
/- RFC text (verbatim):
RFC 1122 3.3.6:
           There is a class of hosts* that use non-standard broadcast
           address forms, substituting 0 for -1.  All hosts SHOULD
  _________________________
  *4.2BSD Unix and its derivatives, but not 4.3BSD.
           recognize and accept any of these non-standard broadcast
           addresses as the destination address of an incoming datagram.
           A host MAY optionally have a configuration option to choose the
           0 or the -1 form of broadcast address, for each physical
           interface, but this option SHOULD default to the standard (-1)
           form.
-/
/-- {0, 0} as a destination: the non-standard form of the limited broadcast
used by hosts "substituting 0 for -1" (RFC 1122 3.3.6). -/
def v4IsZeroBroadcast (a : BitVec 32) : Prop := a.toNat = 0

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  A host MUST silently discard an incoming datagram that is
  not destined for the host.  An incoming datagram is destined
  for the host if the datagram's destination address field is:

RFC 1122 3.2.1.3:
  (3)  the address for a multicast group of which the host is
       a member on the incoming physical interface.
-/
/-- What a host knows about its own addressing. -/
structure Ipv4HostConfig where
  ownAddress : BitVec 32 → Prop
  /-- Directed broadcast addresses valid for the connected networks, cases (d),
  (e), (f) of RFC 1122 3.2.1.3. -/
  directedBroadcast : BitVec 32 → Prop
  /-- Multicast groups joined on the arrival interface. -/
  memberOf : BitVec 32 → Prop

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  A host MUST silently discard an incoming datagram containing
  an IP source address that is invalid by the rules of this
  section.  This validation could be done in either the IP
  layer or by each protocol in the transport layer.

RFC 1812 4.2.2.11:
  (e) { 127, <any> }

  Internal host loopback address.  Addresses of this form MUST
  NOT appear outside a host.

RFC 1812 4.2.2.11:
  When a router originates any datagram, the IP source address MUST be
  one of its own IP addresses (but not a broadcast or multicast
  address).  The only exception is during initialization.
-/
/-- Source addresses a host must discard: "A host MUST silently discard an
incoming datagram containing an IP source address that is invalid by the rules
of this section": limited broadcast (c), directed broadcast (d)-(f), loopback from
outside the host (g: "MUST NOT appear outside a host"), multicast ("not a
broadcast or multicast address"), and Class E. A source "MUST be one of its
own IP addresses" (3.2.1.3) and Class E addresses are "reserved", so no host
has one; RFC 1122 3.2.2 names "a Class E address" among the sources that do "not define
a single host" (RFC 1122 3.2.2); and RFC 1812 5.3.7 states the rule outright: "An IP source
address is invalid if it is a special IP address ... or is not a unicast
address." -/
def Ipv4SourceInvalid (cfg : Ipv4HostConfig) (arrivedFromNetwork : Bool) (src : BitVec 32) : Prop :=
  v4IsLimitedBroadcast src ∨ cfg.directedBroadcast src ∨ v4IsMulticast src ∨
  (arrivedFromNetwork ∧ v4IsLoopback src) ∨ v4IsClassE src

/- RFC text (verbatim):
RFC 1122 3.2.1.7:
  A host MUST NOT send a datagram with a Time-to-Live (TTL)
  value of zero.

RFC 1122 3.2.1.3:
  When a host sends any datagram, the IP source address MUST
  be one of its own IP addresses (but not a broadcast or
  multicast address).

RFC 1122 3.2.1.3:
  (a)  { 0, 0 }

  This host on this network.  MUST NOT be sent, except as
  a source address as part of an initialization procedure
  by which the host learns its own IP address.

RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

  Internal host loopback address.  Addresses of this form
  MUST NOT appear outside a host.

RFC 1122 3.3.6:
  When a host sends a datagram to a link-layer broadcast address,
  the IP destination address MUST be a legal IP broadcast or IP
  multicast address.

RFC 1122 3.2.1.8:
  (b)  Stream Identifier Option

  This option is obsolete; it SHOULD NOT be sent, and it
  MUST be silently ignored if received.
-/
/-- Host send rules beyond the format (RFC 1122), for datagram `d` handed to an
interface (`toNetwork = true`) or looped back inside the host (`false`).

* "A host MUST NOT send a datagram with a Time-to-Live (TTL) value of zero"
  (3.2.1.7).
* Source: "the IP source address MUST be one of its own IP addresses (but not a
  broadcast or multicast address)" (3.2.1.3). The one exception: {0, 0} and
  {0, Host-number} "MUST NOT be sent, except as a source address as part of an
  initialization procedure by which the host learns its own IP address" (3.2.1.3
  (a), (b)), so while `initializing` such a source is allowed.
* Destination: {0, 0} and {0, Host-number} are never a destination (the same
  (a), (b): only as a source).
* "{ 127, <any> } ... Addresses of this form MUST NOT appear outside a host"
  (3.2.1.3 (g)): neither address field is a loopback address on a datagram sent
  to the network.
* "When a host sends a datagram to a link-layer broadcast address, the IP
  destination address MUST be a legal IP broadcast or IP multicast address"
  (3.3.6): with `toLinkBroadcast`, the destination is the limited broadcast, a
  directed broadcast of a connected network, or multicast.
* The Stream Identifier option "SHOULD NOT be sent" (3.2.1.8(b)), a SHOULD, so
  not part of this predicate. -/
def Ipv4HostMaySend (cfg : Ipv4HostConfig) (initializing toNetwork toLinkBroadcast : Bool)
    (d : Ipv4Datagram) : Prop :=
  let src := d.header.src
  let dst := d.header.dst
  d.header.ttl.toNat ≠ 0 ∧
  ((cfg.ownAddress src ∧ ¬ v4IsThisNetwork src ∧
     ¬ v4IsLimitedBroadcast src ∧ ¬ cfg.directedBroadcast src ∧
     ¬ v4IsMulticast src) ∨
   (initializing = true ∧ v4IsThisNetwork src)) ∧
  ¬ v4IsThisNetwork dst ∧
  (toNetwork = true → ¬ v4IsLoopback src ∧ ¬ v4IsLoopback dst) ∧
  (toLinkBroadcast = true →
    v4IsLimitedBroadcast dst ∨ cfg.directedBroadcast dst ∨ v4IsMulticast dst)

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

  Internal host loopback address.  Addresses of this form
  MUST NOT appear outside a host.

RFC 1122 3.2.1.3:
  A host MUST silently discard an incoming datagram that is
  not destined for the host.  An incoming datagram is destined
  for the host if the datagram's destination address field is:

RFC 1812 4.2.3.1:
  (2) SHOULD silently discard on receipt (i.e., do not even deliver to
       applications in the router) any packet addressed to 0.0.0.0 or {
       <Network-prefix>, 0 }.  If these packets are not silently
       discarded, they MUST be treated as IP broadcasts (see Section
       [5.3.5]).  There MAY be a configuration option to allow receipt
       of these packets.  This option SHOULD default to discarding
       them.
-/
/-- "An incoming datagram is destined for the host if the datagram's destination
address field is: (1) (one of) the host's IP address(es); or (2) an IP broadcast
address valid for the connected network; or (3) the address for a multicast group
of which the host is a member on the incoming physical interface." A loopback
destination on a datagram that arrived from the network is never destined for the
host: "{ 127, <any> } ... Addresses of this form MUST NOT appear outside a host"
(3.2.1.3 (g)), which covers every address field, so such a datagram falls under
"A host MUST silently discard an incoming datagram that is not destined for the
host". The all-zeros address is a broadcast address a host accepts: "there is
a class of hosts that use non-standard broadcast address forms, substituting 0
for -1. All hosts SHOULD recognize and accept any of these non-standard
broadcast addresses as the destination address of an incoming datagram" (RFC
1122 3.3.6). The network forms with zeros are among `directedBroadcast`. RFC
1812 4.2.3.1 lets a router discard such a packet instead, and says that one
not discarded "MUST be treated as IP broadcasts"; this is a host. -/
def Ipv4DestinedForHost (cfg : Ipv4HostConfig) (arrivedFromNetwork : Bool) (dst : BitVec 32) : Prop :=
  ¬ (arrivedFromNetwork = true ∧ v4IsLoopback dst) ∧
  (cfg.ownAddress dst ∨ v4IsLimitedBroadcast dst ∨ v4IsZeroBroadcast dst ∨
   cfg.directedBroadcast dst ∨ (v4IsMulticast dst ∧ cfg.memberOf dst))

/- RFC text (verbatim):
  None: this definition states no RFC rule (arithmetic helper, no RFC rule).
-/
/-- Number of route-data octets in a route option with these addresses. -/
def routeLen (route : List (BitVec 32)) : Nat := 3 + 4 * route.length

/- RFC text (verbatim):
RFC 791 3.1:
  If the address in destination address field has been reached and
  the pointer is not greater than the length, the next address in
  the source route replaces the address in the destination address
  field, and the recorded route address replaces the source
  address just used, and pointer is increased by four.

RFC 1122 3.2.1.8:
  If host receives a datagram containing a completed
  source route (i.e., the pointer points beyond the last
  field), the datagram has reached its final destination;
  the option as received (the recorded route) MUST be
  passed up to the transport layer (or to ICMP message
  processing).  This recorded route will be reversed and
  used to form a return source route for reply datagrams
  (see discussion of IP Options in Section 4).  When a
  return source route is built, it MUST be correctly
  formed even if the recorded route included the source
  host (see case (B) in the discussion below).

RFC 1122 3.2.1.3:
  (a)  { 0, 0 }

  This host on this network.  MUST NOT be sent, except as
  a source address as part of an initialization procedure
  by which the host learns its own IP address.
-/
/-- The datagram carries a Loose or Strict Source Route whose pointer is not
greater than its length: the route is not completed. RFC 791 3.1: "If the
address in destination address field has been reached and the pointer is not
greater than the length, the next address in the source route replaces the
address in the destination address field" and the datagram goes on. RFC 1122
3.2.1.8(c) treats the datagram as having reached its final destination only
with a "completed source route (i.e., the pointer points beyond the last
field)". A datagram with more than one source route "MUST NOT be sent"
(3.2.1.8(c)); if one arrives, it is at its final destination only when every
source route in it is completed. -/
def Ipv4Option.incompleteRoute : Ipv4Option → Bool
  | .looseSourceRoute ptr route => decide (ptr ≤ routeLen route)
  | .strictSourceRoute ptr route => decide (ptr ≤ routeLen route)
  | _ => false

/- RFC text (verbatim):
RFC 791 3.1:
  If the address in destination address field has been reached and
  the pointer is not greater than the length, the next address in
  the source route replaces the address in the destination address
  field, and the recorded route address replaces the source
  address just used, and pointer is increased by four.

RFC 1122 3.2.1.8:
  If host receives a datagram containing a completed
  source route (i.e., the pointer points beyond the last
  field), the datagram has reached its final destination;
  the option as received (the recorded route) MUST be
  passed up to the transport layer (or to ICMP message
  processing).  This recorded route will be reversed and
  used to form a return source route for reply datagrams
  (see discussion of IP Options in Section 4).  When a
  return source route is built, it MUST be correctly
  formed even if the recorded route included the source
  host (see case (B) in the discussion below).
-/
def Ipv4IncompleteSourceRoute (d : Ipv4Datagram) : Prop :=
  ∃ o ∈ d.header.options, o.incompleteRoute = true

/- RFC text (verbatim):
RFC 1122 3.2.1.7:
  A host MUST NOT discard a datagram just because it was
  received with TTL less than 2.
-/
/-- The datagram may be delivered locally: it is destined for the host, its
source is valid, and it carries no incomplete source route (such a datagram is
not at its final destination; `Ipv4IncompleteRouteAction` says what the host
does with it). "A host MUST NOT discard a datagram just because it was received
with TTL less than 2" (RFC 1122 3.2.1.7): TTL plays no part. -/
def Ipv4HostAccepts (cfg : Ipv4HostConfig) (arrivedFromNetwork : Bool) (d : Ipv4Datagram) : Prop :=
  Ipv4DestinedForHost cfg arrivedFromNetwork d.header.dst ∧
  ¬ Ipv4SourceInvalid cfg arrivedFromNetwork d.header.src ∧
  ¬ Ipv4IncompleteSourceRoute d

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  A host MUST silently discard an incoming datagram that is
  not destined for the host.  An incoming datagram is destined
  for the host if the datagram's destination address field is:

RFC 1122 3.3.6:
  A host SHOULD silently discard a datagram that is received via
  a link-layer broadcast (see Section 2.4) but does not specify
  an IP multicast or broadcast destination address.
-/
/-- The host's delivery decision for a decoded datagram (`deliver = true`:
local delivery; `false`: silent discard). Delivery is allowed only when
`Ipv4HostAccepts` holds. Discarding is required when it does not hold ("A host
MUST silently discard an incoming datagram that is not destined for the host",
and the source rule, RFC 1122 3.2.1.3). Discarding an accepted datagram is
allowed in one case: "A host SHOULD silently discard a datagram that is received
via a link-layer broadcast (see Section 2.4) but does not specify an IP multicast
or broadcast destination address" (RFC 1122 3.3.6), a SHOULD, so the host may
follow it or deliver. `viaLinkBroadcast` says the frame arrived on a link-layer
broadcast. -/
def Ipv4HostDelivery (cfg : Ipv4HostConfig) (arrivedFromNetwork viaLinkBroadcast : Bool)
    (d : Ipv4Datagram) (deliver : Bool) : Prop :=
  if deliver then Ipv4HostAccepts cfg arrivedFromNetwork d
  else
    ¬ Ipv4HostAccepts cfg arrivedFromNetwork d ∨
    (viaLinkBroadcast = true ∧
      ¬ (v4IsLimitedBroadcast d.header.dst ∨ v4IsZeroBroadcast d.header.dst ∨
         cfg.directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst))

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  All IP options (except NOP or END-OF-LIST) received in
  datagrams MUST be passed to the transport layer (or to ICMP
  processing when the datagram is an ICMP message).  The IP
  and transport layer MUST each interpret those IP options
  that they understand and silently ignore the others.
-/
/-- Received options a host passes up: "All IP options (except NOP or
END-OF-LIST) received in datagrams MUST be passed to the transport layer (or to
ICMP processing when the datagram is an ICMP message)" (RFC 1122 3.2.1.8). -/
def ipv4OptionsPassedUp (d : Ipv4Datagram) : List Ipv4Option :=
  d.header.options.filter (fun o => o.type ≠ 0 ∧ o.type ≠ 1)

/- RFC text (verbatim):
RFC 2113 2.2:
  Hosts shall ignore this option.  Routers that do not recognize this
  option shall ignore it.  Routers that recognize this option shall
  examine packets carrying it more closely (check the IP Protocol
  field, for example) to determine whether or not further processing is
  necessary.  Unrecognized value fields shall be silently ignored.
-/
/-- RFC 2113 section 2.2: hosts ignore Router Alert; supporting transit
routers inspect value zero. Unknown values are silently ignored. The copied
bit is part of type 148, so the existing fragment-copy rule includes it. -/
def Ipv4RouterAlertAction (isHost recognizesOption : Bool) (value : BitVec 16)
    (inspect : Bool) : Prop :=
  inspect = (isHost = false && recognizesOption && value.toNat == 0)

/-! ## IPv4 forwarding: TTL (RFC 791 3.1 and 3.2 Time to Live) -/

/- RFC text (verbatim):
RFC 791 3.1:
  Time to Live:  8 bits

  This field indicates the maximum time the datagram is allowed to
  remain in the internet system.  If this field contains the value
  zero, then the datagram must be destroyed.  This field is modified
  in internet header processing.  The time is measured in units of
  seconds, but since every module that processes a datagram must
  decrease the TTL by at least one even if it process the datagram in
  less than a second, the TTL must be thought of only as an upper
  bound on the time a datagram may exist.  The intention is to cause
  undeliverable datagrams to be discarded, and to bound the maximum
  datagram lifetime.

RFC 791 3.2:
  Checksum

  The internet header checksum is recomputed if the internet header is
  changed.  For example, a reduction of the time to live, additions or
  changes to internet options, or due to fragmentation.  This checksum
  at the internet level is intended to protect the internet header
  fields from transmission errors.
-/
/-- A gateway forwarding datagram `d` as `d'`: "If this field contains the value
zero, then the datagram must be destroyed"; "every module that processes a
datagram must decrease the TTL by at least one". The decrement also reflects the
known time spent processing, in whole seconds. `none` represents RFC 791 section
3.2's case where no local timing information is available and the required
decrement is one. A datagram that would leave with TTL zero is destroyed.
"The internet header checksum is recomputed if the internet header is changed"
(RFC 791 3.2 Checksum): `d'` must then be encoded with `Ipv4Encodes`. -/
def Ipv4TtlForward (residenceSeconds : Option Nat) (d d' : Ipv4Datagram) : Prop :=
  d'.header.ttl.toNat ≥ 1 ∧
  d'.header.ttl.toNat + 1 ≤ d.header.ttl.toNat ∧
  d.header.ttl.toNat ≤ d'.header.ttl.toNat + max 1 (residenceSeconds.getD 0)

/- RFC text (verbatim):
RFC 791 3.1:
  Time to Live:  8 bits

  This field indicates the maximum time the datagram is allowed to
  remain in the internet system.  If this field contains the value
  zero, then the datagram must be destroyed.  This field is modified
  in internet header processing.  The time is measured in units of
  seconds, but since every module that processes a datagram must
  decrease the TTL by at least one even if it process the datagram in
  less than a second, the TTL must be thought of only as an upper
  bound on the time a datagram may exist.  The intention is to cause
  undeliverable datagrams to be discarded, and to bound the maximum
  datagram lifetime.

RFC 791 3.2:
  This field must be decreased at each point that the internet header
  is processed to reflect the time spent processing the datagram.
  Even if no local information is available on the time actually
  spent, the field must be decremented by 1.  The time is measured in
  units of seconds (i.e. the value 1 means one second).  Thus, the
  maximum time to live is 255 seconds or 4.25 minutes.  Since every
  module that processes a datagram must decrease the TTL by at least
  one even if it process the datagram in less than a second, the TTL
  must be thought of only as an upper bound on the time a datagram may
  exist.  The intention is to cause undeliverable datagrams to be
  discarded, and to bound the maximum datagram lifetime.
-/
/-- The datagram must be destroyed at a gateway: no TTL above zero remains after
accounting for the known elapsed time and decreasing by at least one. A Time
Exceeded code 0 may then be sent (RFC 792;
`Icmp4Cause.ttlExpired`). -/
def Ipv4TtlExpires (residenceSeconds : Option Nat) (d : Ipv4Datagram) : Prop :=
  d.header.ttl.toNat ≤ max 1 (residenceSeconds.getD 0)

/-! ## IPv4 option processing at a node (RFC 791 3.1) -/

/- RFC text (verbatim):
RFC 791 3.1:
  The recorded route address is the internet module's own internet
  address as known in the environment into which this datagram is
  being forwarded.

RFC 791 3.1:
  If the address in destination address field has been reached and
  the pointer is not greater than the length, the next address in
  the source route replaces the address in the destination address
  field, and the recorded route address replaces the source
  address just used, and pointer is increased by four.

RFC 791 3.1:
  A route data is composed of a series of internet addresses.
  Each internet address is 32 bits or 4 octets.  If the pointer is
  greater than the length, the source route is empty (and the
  recorded route full) and the routing is to be based on the
  destination address field.
-/
/-- Source route step for Loose or Strict Source and Record Route, at a node whose
address is in the destination field (`me = d.dst`), recording `out`, "the
internet module's own internet address as known in the environment into which
this datagram is being forwarded": "If the address in destination address field
has been reached and the pointer is not greater than the length, the next address
in the source route replaces the address in the destination address field, and
the recorded route address replaces the source address just used, and pointer is
increased by four." With the pointer greater than the length, "the routing is to
be based on the destination address field" and nothing changes. -/
def SourceRouteStep (dst : BitVec 32) (ptr : Nat) (route : List (BitVec 32)) (out : BitVec 32)
    (dst' : BitVec 32) (ptr' : Nat) (route' : List (BitVec 32)) : Prop :=
  4 ≤ ptr ∧ ptr < 256 ∧ routeLen route ≤ 40 ∧
  if ptr ≤ routeLen route then
    let k := (ptr - 4) / 4
    ptr % 4 = 0 ∧ ptr + 3 ≤ routeLen route ∧
    route[k]? = some dst' ∧ route' = route.set k out ∧ ptr' = ptr + 4
  else dst' = dst ∧ ptr' = ptr ∧ route' = route

/- RFC text (verbatim):
RFC 791 3.1:
  This option is a strict source route because the gateway or host
  IP must send the datagram directly to the next address in the
  source route through only the directly connected network
  indicated in the next address to reach the next gateway or host
  specified in the route.
-/
/-- Strict source routing (RFC 791 3.1, Strict Source and Record Route): "the
gateway or host IP must send the datagram directly to the next address in the
source route through only the directly connected network indicated in the next
address to reach the next gateway or host specified in the route". `onLink a`
says that address `a` is on a network this node is directly connected to (so it
can be the link-layer destination of the datagram). The next hop is reachable
only when it is on such a network. -/
def StrictNextHopReachable (onLink : BitVec 32 → Prop) (next : BitVec 32) : Prop :=
  onLink next

/- RFC text (verbatim):
RFC 1122 3.3.5:
  Subject to restrictions given below, a host MAY be able to act
  as an intermediate hop in a source route, forwarding a source-
  routed datagram to the next specified hop.

RFC 1122 3.3.5:
  If a host receives a datagram with an incomplete source route
  but does not forward it for some reason, the host SHOULD return
  an ICMP Destination Unreachable (code 5, Source Route Failed)
  message, unless the datagram was itself an ICMP error message.

RFC 1122 3.3.5:
  A source-routed datagram being forwarded MAY (and normally
  will) have a source address that is not one of the IP
  addresses of the forwarding host.
-/
/-- What a host does with a datagram that is destined for it (by address) and has
a valid source but carries an incomplete source route (RFC 1122 3.3.5). -/
inductive Ipv4IncompleteRouteAction where
  /-- "A host MAY be able to act as an intermediate hop in a source route,
  forwarding a source-routed datagram to the next specified hop": the datagram as
  forwarded, after `SourceRouteStep`, and `nextHop`, the IP address of the node it
  is sent to on the outgoing network (its link-layer destination). -/
  | forward (out : Ipv4Datagram) (nextHop : BitVec 32)
  /-- Not forwarded, with or without a Destination Unreachable code 5. -/
  | drop (unreachable5 : Bool)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1122 3.3.5:
  If a host receives a datagram with an incomplete source route
  but does not forward it for some reason, the host SHOULD return
  an ICMP Destination Unreachable (code 5, Source Route Failed)
  message, unless the datagram was itself an ICMP error message.

RFC 791 3.1:
  This option is a loose source route because the gateway or host
  IP is allowed to use any route of any number of other
  intermediate gateways to reach the next address in the route.

RFC 791 3.1:
  This option is a strict source route because the gateway or host
  IP must send the datagram directly to the next address in the
  source route through only the directly connected network
  indicated in the next address to reach the next gateway or host
  specified in the route.
-/
/-- "If a host receives a datagram with an incomplete source route but does not
forward it for some reason, the host SHOULD return an ICMP Destination
Unreachable (code 5, Source Route Failed) message, unless the datagram was itself
an ICMP error message" (RFC 1122 3.3.5). A SHOULD: the code 5 is allowed, not
required, and never allowed for an ICMP error datagram (`isIcmpError`). Local
delivery is never allowed (`Ipv4HostAccepts`). The forwarded datagram follows
the RFC 791 3.1 source route step: the next address replaces the destination,
this host's address `out` toward the next hop replaces it in the route, and the
pointer grows by four. Record Route and Timestamp options are updated under
RFC 1122 section 3.3.5. Only the destination, these options, the TTL
(`Ipv4TtlForward`) and the checksum change; `o` is then encoded with
`Ipv4Encodes` (and fragmented for the outgoing link as for any datagram).

The next hop. A loose source route lets the datagram reach the next address
through any gateways ("the gateway or host IP is allowed to use any route of any
number of other intermediate gateways to reach the next address in the route",
RFC 791 3.1 Loose Source and Record Route), so `nextHop` is free. A strict
source route requires the next address to be on a directly connected network
(`StrictNextHopReachable onLink`) and the datagram to be sent "directly to the
next address", so `nextHop` is that address. When the next address of a strict
route is not on a directly connected network, forwarding is not allowed, so the
only allowed action is `drop` (with code 5 allowed as above). -/
structure Ipv4SourceRouteContext where
  /-- This node's address on the outgoing interface, recorded in route options. -/
  outgoingAddress : BitVec 32
  /-- The time this node stamps into a Timestamp option, in milliseconds since
  midnight UT; absent when no standard value is available (`TimestampValue`). -/
  timestampTime : Option Nat
  /-- The operator-set clock when the datagram is stamped, in milliseconds
  since midnight UT. `Ipv4ForwardedOptions` requires `timestampTime` to be a
  standard value of it (`StandardTime`, RFC 1122 3.2.1.8(e), 3.2.2.8). -/
  clockMs : Nat
  /-- Known residence time in whole seconds; absent when local timing
  information is unavailable (RFC 791 section 3.2). -/
  residenceSeconds : Option Nat
  /-- Physical interfaces on which the datagram arrived and will leave. -/
  arrivalInterface : Nat
  outgoingInterface : Nat
  /-- RFC 1122 section 3.3.5 requires a configurable switch for non-local
  source routing, initially disabled. -/
  nonLocalForwardingEnabled : Bool := false

/- RFC text (verbatim):
RFC 791 3.1:
  If the route data area is already full (the pointer exceeds the
  length) the datagram is forwarded without inserting the address
  into the recorded route.  If there is some room but not enough
  room for a full address to be inserted, the original datagram is
  considered to be in error and is discarded.  In either case an
  ICMP parameter problem message may be sent to the source
  host [3].

RFC 791 3.1:
  When an internet module routes a datagram it checks to see if
  the record route option is present.  If it is, it inserts its
  own internet address as known in the environment into which this
  datagram is being forwarded into the recorded route begining at
  the octet indicated by the pointer, and increments the pointer
  by four.
-/
/-- Record Route at a forwarding node: "If the route data area is already full
(the pointer exceeds the length) the datagram is forwarded without inserting the
address"; otherwise it "inserts its own internet address ... beginning at the octet
indicated by the pointer, and increments the pointer by four". The step checks
the option's bounds, pointer alignment and room for a complete address. -/
def RecordRouteStep (ptr : Nat) (route : List (BitVec 32)) (out : BitVec 32)
    (ptr' : Nat) (route' : List (BitVec 32)) : Prop :=
  4 ≤ ptr ∧ ptr < 256 ∧ routeLen route ≤ 40 ∧
  if ptr ≤ routeLen route then
    ptr % 4 = 0 ∧ ptr + 3 ≤ routeLen route ∧
    route' = route.set ((ptr - 4) / 4) out ∧ ptr' = ptr + 4
  else route' = route ∧ ptr' = ptr

/- RFC text (verbatim):
RFC 791 3.1:
  The Timestamp is a right-justified, 32-bit timestamp in
  milliseconds since midnight UT.  If the time is not available in
  milliseconds or cannot be provided with respect to midnight UT
  then any time may be inserted as a timestamp provided the high
  order bit of the timestamp field is set to one to indicate the
  use of a non-standard value.
-/
/-- A timestamp value: "a right-justified, 32-bit timestamp in milliseconds since
midnight UT. If the time is not available in milliseconds or cannot be provided
with respect to midnight UT then any time may be inserted as a timestamp provided
the high order bit of the timestamp field is set to one". The same rule holds for
ICMP Timestamp (RFC 792) and RFC 1122 3.2.1.8(e) applies it to the option. -/
def TimestampValue (msSinceMidnightUT : Option Nat) (v : BitVec 32) : Prop :=
  match msSinceMidnightUT with
  | some ms => v.toNat = ms ∧ ms < 86400000
  | none => v.toNat ≥ 2 ^ 31

/- RFC text (verbatim):
RFC 1122 3.2.2.8:
  The preferred form for a timestamp value (the "standard
  value") is in units of milliseconds since midnight Universal
  Time.  However, it may be difficult to provide this value
  with millisecond resolution.  For example, many systems use
  clocks that update only at line frequency, 50 or 60 times
  per second.  Therefore, some latitude is allowed in a
  "standard value":
-/
/-- RFC 1122 3.2.2.8, the rules for a "standard value" (milliseconds since
midnight UT), which 3.2.1.8(e) applies to the Timestamp option: “(a) A
"standard value" MUST be updated at least 15 times per second (i.e., at most
the six low-order bits of the value may be undefined). (b) The accuracy of a
"standard value" MUST approximate that of operator-set CPU clocks”. `clockMs`
is the host's operator-set clock, read as milliseconds since midnight UT when
the value is taken; the value agrees with it in every bit above the six
low-order bits. -/
def StandardTimestamp (clockMs value : Nat) : Prop :=
  clockMs < 86400000 ∧ value < 86400000 ∧ value / 64 = clockMs / 64

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  o    A timestamp value MUST follow the rules given in
       Section 3.2.2.8 for the ICMP Timestamp message.
-/
/-- A stamped time, with `clockMs` the operator-set clock reading when it is
taken: a standard value present follows the rules above. RFC 1122 3.2.1.8(e):
"A timestamp value MUST follow the rules given in Section 3.2.2.8 for the ICMP
Timestamp message". `Ipv4ForwardedOptions` requires it of
`Ipv4SourceRouteContext.timestampTime`, and `TimestampReplyFor` of its
`receivedAt` and `transmittedAt`. -/
def StandardTime (clockMs : Nat) (time : Option Nat) : Prop :=
  ∀ ms, time = some ms → StandardTimestamp clockMs ms

/- RFC text (verbatim):
RFC 791 3.1:
  3 -- the internet address fields are prespecified.  An IP
       module only registers its timestamp if it matches its own
       address with the next specified internet address.

RFC 791 3.1:
  If the timestamp data area is already full (the pointer exceeds
  the length) the datagram is forwarded without inserting the
  timestamp, but the overflow count is incremented by one.

RFC 791 3.1:
  If there is some room but not enough room for a full timestamp
  to be inserted, or the overflow count itself overflows, the
  original datagram is considered to be in error and is discarded.
  In either case an ICMP parameter problem message may be sent to
  the source host [3].
-/
/-- Timestamp option at a node with address `me` stamping `ts`. Flag 0: a
timestamp at the pointer, pointer + 4. Flag 1: address then timestamp, pointer +
8. Flag 3: "An IP module only registers its timestamp if it matches its own
address with the next specified internet address". Full area: "forwarded without
inserting the timestamp, but the overflow count is incremented by one"; "or the
overflow count itself overflows, the original datagram is considered to be in
error and is discarded" (the step is then undefined: `False`). The pointer is
counted from the option start; the area starts at option octet 4 (offset 5 in
pointer terms), so area index = pointer - 5. -/
def TimestampStep (ptr : Nat) (oflw : BitVec 4) (flag : Nat) (area : Bytes) (me : BitVec 32)
    (ts : BitVec 32) (ptr' : Nat) (oflw' : BitVec 4) (area' : Bytes) : Prop :=
  let len := area.length + 4
  5 ≤ ptr ∧ ptr < 256 ∧ len ≤ 40 ∧ (flag = 0 ∨ flag = 1 ∨ flag = 3) ∧
  if ptr > len then
    oflw.toNat < 15 ∧ oflw'.toNat = oflw.toNat + 1 ∧ ptr' = ptr ∧ area' = area
  else
    let entry := if flag = 0 then 4 else 8
    (ptr - 5) % entry = 0 ∧ ptr + entry - 1 ≤ len ∧ oflw' = oflw ∧
    (if flag = 0 then
       area' = overwrite area (ptr - 5) (natBytes 4 ts.toNat) ∧ ptr' = ptr + 4
     else if flag = 1 then
       area' = overwrite area (ptr - 5) (natBytes 4 me.toNat ++ natBytes 4 ts.toNat) ∧
       ptr' = ptr + 8
     else
       if be32 area (ptr - 5) = me.toNat then
         area' = overwrite area (ptr - 1) (natBytes 4 ts.toNat) ∧ ptr' = ptr + 8
       else area' = area ∧ ptr' = ptr)

/- RFC text (verbatim):
RFC 1122 3.3.5:
  A host that is forwarding a source-routed datagram
  containing a Record Route option MUST update that option,
  if it has room.

RFC 1122 3.3.5:
  A host that is forwarding a source-routed datagram
  containing a Timestamp Option MUST add the current
  timestamp to that option, according to the rules for this
  option.
-/
/-- Options after source-route forwarding. RFC 1122 section 3.3.5 requires
Record Route and Timestamp processing as well as the source-route step.
A stamped time is a standard value of the node's clock (`StandardTime`,
RFC 1122 3.2.1.8(e)). Other options retain their contents and their order. -/
def Ipv4ForwardedOptions (ctx : Ipv4SourceRouteContext) (sourceRoute : Ipv4Option)
    (before after : List Ipv4Option) : Prop :=
  before.length = after.length ∧
  ∀ (i : Nat) (op op' : Ipv4Option), before[i]? = some op → after[i]? = some op' →
    if op.isSourceRoute then op' = sourceRoute
    else match op with
    | .recordRoute ptr route =>
      ∃ ptr' route', op' = .recordRoute ptr' route' ∧
        RecordRouteStep ptr route ctx.outgoingAddress ptr' route'
    | .timestamp ptr oflw flag area =>
      ∃ ptr' oflw' area' ts, op' = .timestamp ptr' oflw' flag area' ∧
        StandardTime ctx.clockMs ctx.timestampTime ∧ TimestampValue ctx.timestampTime ts ∧
        TimestampStep ptr oflw flag area ctx.outgoingAddress ts ptr' oflw' area'
    | _ => op' = op

/- RFC text (verbatim):
RFC 1122 3.3.5:
  To define the rules restricting host forwarding of source-
  routed datagrams, we use the term "local source-routing" if the
  next hop will be through the same physical interface through
  which the datagram arrived; otherwise, it is "non-local
  source-routing".

RFC 1122 3.3.5:
  o    A host is permitted to perform local source-routing
       without restriction.

RFC 1122 3.3.5:
  o    A host that supports non-local source-routing MUST have a
       configurable switch to disable forwarding, and this switch
       MUST default to disabled.
-/
/-- An incomplete source route is forwarded only on the arrival interface
or when the non-local forwarding switch is enabled. Route and timestamp
options undergo their required forwarding steps before transmission. -/
def Ipv4IncompleteRouteAllowed (isIcmpError : Bool) (onLink : BitVec 32 → Prop)
    (ctx : Ipv4SourceRouteContext) (d : Ipv4Datagram)
    (act : Ipv4IncompleteRouteAction) : Prop :=
  isIcmpError = decide (d.header.protocol.toNat = 1 ∧ d.payload ≠ [] ∧
    byteAt d.payload 0 ∈ [3, 4, 5, 11, 12]) ∧
  Ipv4IncompleteSourceRoute d ∧
  match act with
  | .drop u => u = true → isIcmpError = false
  | .forward o nextHop =>
    (ctx.arrivalInterface = ctx.outgoingInterface ∨ ctx.nonLocalForwardingEnabled = true) ∧
    ∃ dst' ptr' route',
      (match d.header.options.find? Ipv4Option.isSourceRoute with
       | some (.looseSourceRoute ptr route) =>
         SourceRouteStep d.header.dst ptr route ctx.outgoingAddress dst' ptr' route' ∧
         Ipv4ForwardedOptions ctx (.looseSourceRoute ptr' route') d.header.options o.header.options
       | some (.strictSourceRoute ptr route) =>
         SourceRouteStep d.header.dst ptr route ctx.outgoingAddress dst' ptr' route' ∧
         Ipv4ForwardedOptions ctx (.strictSourceRoute ptr' route') d.header.options o.header.options ∧
         StrictNextHopReachable onLink dst' ∧ nextHop = dst'
       | _ => False) ∧
      Ipv4TtlForward ctx.residenceSeconds d o ∧ o.payload = d.payload ∧
      o.header = { d.header with dst := dst', ttl := o.header.ttl,
                                 options := o.header.options, checksum := o.header.checksum }

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  If host receives a datagram containing a completed
  source route (i.e., the pointer points beyond the last
  field), the datagram has reached its final destination;
  the option as received (the recorded route) MUST be
  passed up to the transport layer (or to ICMP message
  processing).  This recorded route will be reversed and
  used to form a return source route for reply datagrams
  (see discussion of IP Options in Section 4).  When a
  return source route is built, it MUST be correctly
  formed even if the recorded route included the source
  host (see case (B) in the discussion below).

RFC 1122 3.2.1.8:
  (B):  {S, >>G2, G3, ... Gn, D}  <---- WRONG

  (where >> represents the pointer).  If (A) is
  sent, the datagram received at D will contain the
  option: {G1, G2, ... Gn >>}, with S and D as the
  IP source and destination addresses.  If (B) were
  sent, the datagram received at D would again
  contain S and D as the same IP source and
  destination addresses, but the option would be:
  {S, G1, ...Gn >>}; i.e., the originating host
  would be the first hop in the route.
-/
/-- Originating a source route (RFC 1122 3.2.1.8(c), case (A), "CORRECT"): to
reach `final` via gateways `g1 :: gs`, the datagram goes to `g1` with route data
`gs ++ [final]` and pointer 4. -/
def OriginatedSourceRoute (hops : List (BitVec 32)) (final : BitVec 32)
    (dst : BitVec 32) (ptr : Nat) (route : List (BitVec 32)) : Prop :=
  ∃ g1 gs, hops = g1 :: gs ∧ dst = g1 ∧ route = gs ++ [final] ∧ ptr = 4

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  If host receives a datagram containing a completed
  source route (i.e., the pointer points beyond the last
  field), the datagram has reached its final destination;
  the option as received (the recorded route) MUST be
  passed up to the transport layer (or to ICMP message
  processing).  This recorded route will be reversed and
  used to form a return source route for reply datagrams
  (see discussion of IP Options in Section 4).  When a
  return source route is built, it MUST be correctly
  formed even if the recorded route included the source
  host (see case (B) in the discussion below).
-/
/-- The return route built from a completed source route received from `src`
with recorded route `recorded` (RFC 1122 3.2.1.8(c): "This recorded route will be
reversed and used to form a return source route"; at D the option reads
{G1, ... Gn >>} with source S, so the reply goes to Gn with route
Gn-1, ..., G1, S). "When a return source route is built, it MUST be correctly
formed even if the recorded route included the source host (see case (B))": with
the wrong form (B), {S, >>G2, ... Gn, D} as sent, the option at D reads
{S, G1, ... Gn >>}, so a leading S is removed before reversing and the return
route is again Gn-1, ..., G1, S. With no recorded gateway the return destination
is S and the reversed option has no route addresses. -/
def ReturnSourceRoute (src : BitVec 32) (recorded : List (BitVec 32))
    (dst : BitVec 32) (route : List (BitVec 32)) : Prop :=
  let gateways := match recorded with
    | s :: rest => if s = src then rest else recorded
    | [] => []
  match gateways.reverse with
  | [] => dst = src ∧ route = []
  | gn :: rest => dst = gn ∧ route = rest ++ [src]

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  If host receives a datagram containing a completed
  source route (i.e., the pointer points beyond the last
  field), the datagram has reached its final destination;
  the option as received (the recorded route) MUST be
  passed up to the transport layer (or to ICMP message
  processing).  This recorded route will be reversed and
  used to form a return source route for reply datagrams
  (see discussion of IP Options in Section 4).  When a
  return source route is built, it MUST be correctly
  formed even if the recorded route included the source
  host (see case (B) in the discussion below).

RFC 1122 3.3.5:
  If a host receives a datagram with an incomplete source route
  but does not forward it for some reason, the host SHOULD return
  an ICMP Destination Unreachable (code 5, Source Route Failed)
  message, unless the datagram was itself an ICMP error message.
-/
/-- The return route rule for a reply `out` to request `req` (RFC 1122 3.2.2.6 for
Echo, 3.2.2.8 for Timestamp: if a Source Route option is received in an ICMP
Echo or Timestamp Request, the return route MUST be reversed and used as a Source
Route option for the Echo or Timestamp Reply message). A return route is built
only from a "completed source route (i.e., the pointer points beyond the last
field)" (3.2.1.8(c)): the reply goes to the first hop of the return route, which
the reply carries with pointer 4. A request whose source route is not completed
was not delivered to this host as final destination ("a host ... with an
incomplete source route", 3.3.5, is an intermediate hop), so no reply is allowed
for it. Without a source route the reply goes to the request's source. -/
def ReturnRouteRule (req out : Ipv4Datagram) : Prop :=
  match req.header.options.find? Ipv4Option.isSourceRoute with
  | some (.looseSourceRoute ptr route) =>
    ptr > routeLen route ∧
    ∃ dst' route', ReturnSourceRoute req.header.src route dst' route' ∧
      out.header.dst = dst' ∧
      (route' = [] ∨ Ipv4Option.looseSourceRoute 4 route' ∈ out.header.options)
  | some (.strictSourceRoute ptr route) =>
    ptr > routeLen route ∧
    ∃ dst' route', ReturnSourceRoute req.header.src route dst' route' ∧
      out.header.dst = dst' ∧
      (route' = [] ∨ Ipv4Option.strictSourceRoute 4 route' ∈ out.header.options)
  | _ => out.header.dst = req.header.src

/- RFC text (verbatim):
RFC 791 3.1:
  A recorded route is composed of a series of internet addresses.
  Each internet address is 32 bits or 4 octets.  If the pointer is
  greater than the length, the recorded route data area is full.
  The originating host must compose this option with a large
  enough route data area to hold all the address expected.  The
  size of the option does not change due to adding addresses.  The
  intitial contents of the route data area must be zero.

RFC 791 3.1:
  The originating host must compose this option with a large
  enough timestamp data area to hold all the timestamp information
  expected.  The size of the option does not change due to adding
  timestamps.  The intitial contents of the timestamp data area
  must be zero or internet address/zero pairs.
-/
/-- "The originating host must compose this option with a large enough route data
area to hold all the address expected ... The intitial contents of the route data
area must be zero." (Record Route) and, for Timestamp, "The intitial contents of
the timestamp data area must be zero or internet address/zero pairs." This is
the option as composed. When Timestamp is implemented, the originating host
then records its own timestamp in it (`Ipv4OriginatedOptions`, RFC 1122
3.2.1.8(e)). -/
def OriginatedRecordRoute (ptr : Nat) (route : List (BitVec 32)) : Prop :=
  ptr = 4 ∧ ∀ a ∈ route, a.toNat = 0

/- RFC text (verbatim):
RFC 791 3.1:
  A recorded route is composed of a series of internet addresses.
  Each internet address is 32 bits or 4 octets.  If the pointer is
  greater than the length, the recorded route data area is full.
  The originating host must compose this option with a large
  enough route data area to hold all the address expected.  The
  size of the option does not change due to adding addresses.  The
  intitial contents of the route data area must be zero.
-/
def OriginatedTimestamp (ptr : Nat) (oflw : BitVec 4) (flag : Nat) (area : Bytes) : Prop :=
  ptr = 5 ∧ oflw.toNat = 0 ∧
  (if flag = 3 then ∀ k, 8 * k + 8 ≤ area.length → be32 area (8 * k + 4) = 0
   else ∀ k, k < area.length → byteAt area k = 0)

/- RFC text (verbatim):
RFC 791 3.1:
  The originating host must compose this option with a large
  enough timestamp data area to hold all the timestamp information
  expected.  The size of the option does not change due to adding
  timestamps.  The intitial contents of the timestamp data area
  must be zero or internet address/zero pairs.

RFC 791 3.1:
  Internet Timestamp

  +--------+--------+--------+--------+
  |01000100| length | pointer|oflw|flg|
  +--------+--------+--------+--------+
  |         internet address          |
  +--------+--------+--------+--------+
  |             timestamp             |
  +--------+--------+--------+--------+
  |                 .                 |
                    .
                    .
  Type = 68
-/
/-- One Timestamp option `op` stamped as `op'` by a node whose address is `me`,
at time `time` (`TimestampValue`, `TimestampStep`). Every other option has no
stamped form. -/
def TimestampStamped (me : BitVec 32) (time : Option Nat) (op op' : Ipv4Option) : Prop :=
  match op with
  | .timestamp ptr oflw flag area =>
    ∃ ptr' oflw' area' ts, op' = .timestamp ptr' oflw' flag area' ∧
      TimestampValue time ts ∧ TimestampStep ptr oflw flag area me ts ptr' oflw' area'
  | _ => False

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  o    The originating host MUST record a timestamp in a
       Timestamp option whose Internet address fields are
       not pre-specified or whose first pre-specified
       address is the host's interface address.
  o    The destination host MUST (if possible) add the
       current timestamp to a Timestamp option before
       passing the option to the transport layer or to
       ICMP for processing.

RFC 1122 3.2.1.8:
  o    A timestamp value MUST follow the rules given in
       Section 3.2.2.8 for the ICMP Timestamp message.
-/
/-- The options an originating host that implements Timestamp sends, from the
options `supplied` by the transport. RFC 1122 3.2.1.8(e): "The originating host
MUST record a timestamp in a Timestamp option whose Internet address fields are
not pre-specified or whose first pre-specified address is the host's interface
address." A Timestamp option in which nothing is recorded yet (pointer 5, as
composed: `OriginatedTimestamp`) gets one `TimestampStep` by the host at its
interface address `me`. With flag 0 or 1 the addresses are not pre-specified
and the step always records. With flag 3 the step records exactly when the
address at pointer 5, the first pre-specified one, is `me`. Every other option
is sent as supplied. The time is a standard value of the operator-set clock
`clockMs` (`StandardTime`; 3.2.1.8(e): "A timestamp value MUST follow the rules
given in Section 3.2.2.8"). -/
def Ipv4OriginatedOptions (me : BitVec 32) (clockMs : Nat) (time : Option Nat)
    (supplied sent : List Ipv4Option) : Prop :=
  StandardTime clockMs time ∧ supplied.length = sent.length ∧
  ∀ (i : Nat) (op op' : Ipv4Option), supplied[i]? = some op → sent[i]? = some op' →
    match op with
    | .timestamp 5 _ _ _ => TimestampStamped me time op op'
    | _ => op' = op

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  o    The originating host MUST record a timestamp in a
       Timestamp option whose Internet address fields are
       not pre-specified or whose first pre-specified
       address is the host's interface address.
  o    The destination host MUST (if possible) add the
       current timestamp to a Timestamp option before
       passing the option to the transport layer or to
       ICMP for processing.
-/
/-- The options a destination host that implements Timestamp passes to the
transport, or to ICMP for an ICMP message, for datagram `d` received on the
interface with address `me`. RFC 1122 3.2.1.8(e): "The destination host MUST
(if possible) add the current timestamp to a Timestamp option before passing
the option to the transport layer or to ICMP for processing." Each Timestamp
option gets one `TimestampStep` when one exists. When none does (the overflow
count would overflow, which RFC 791 3.1 makes an error, or the option is
malformed) the stamp is not possible and the option is passed as received.
Every other option is unchanged. Then, as in `ipv4OptionsPassedUp` (RFC 1122
3.2.1.8), every option but No Operation and End of Option List is passed, in
order. The time is a standard value of the operator-set clock `clockMs`
(`StandardTime`, 3.2.1.8(e)). -/
def Ipv4DestinationOptions (me : BitVec 32) (clockMs : Nat) (time : Option Nat)
    (d : Ipv4Datagram) (passed : List Ipv4Option) : Prop :=
  StandardTime clockMs time ∧
  ∃ stamped : List Ipv4Option, stamped.length = d.header.options.length ∧
    (∀ (i : Nat) (op op' : Ipv4Option), d.header.options[i]? = some op → stamped[i]? = some op' →
      match op with
      | .timestamp .. =>
        TimestampStamped me time op op' ∨
          ((¬ ∃ o, TimestampStamped me time op o) ∧ op' = op)
      | _ => op' = op) ∧
    passed = stamped.filter (fun o => o.type ≠ 0 ∧ o.type ≠ 1)

/-! ## IPv4 fragmentation (RFC 791 3.2, RFC 1122 3.3.3) -/

/- RFC text (verbatim):
RFC 791 3.1:
  May be copied, introduced, or deleted on fragmentation, or for
  any other reason.
-/
/-- Options a non-first fragment carries: the copied ones, in order. No Operation
and End of Option List "May be copied, introduced, or deleted on fragmentation",
so they are ignored in the comparison. -/
def substantive (os : List Ipv4Option) : List Ipv4Option :=
  os.filter (fun o => o.type ≠ 0 ∧ o.type ≠ 1)

/- RFC text (verbatim):
RFC 791 3.2:
  If the Don't Fragment flag (DF) bit is set, then internet
  fragmentation of this datagram is NOT permitted, although it may be
  discarded.  This can be used to prohibit fragmentation in cases
  where the receiving host does not have sufficient resources to
  reassemble internet fragments.

RFC 791 3.2:
  The More Fragments flag bit (MF) is set if the datagram is not the
  last fragment.  The Fragment Offset field identifies the fragment
  location, relative to the beginning of the original unfragmented
  datagram.  Fragments are counted in units of 8 octets.  The
  fragmentation strategy is designed so than an unfragmented datagram
  has all zero fragmentation information (MF = 0, fragment offset =
  0).  If an internet datagram is fragmented, its data portion must be
  broken on 8 octet boundaries.

RFC 791 3.2:
  Procedure:

  IF TL =< MTU THEN Submit this datagram to the next step
       in datagram processing ELSE IF DF = 1 THEN discard the
  datagram ELSE
  To produce the first fragment:
  (1)  Copy the original internet header;
  (2)  OIHL <- IHL; OTL <- TL; OFO <- FO; OMF <- MF;
  (3)  NFB <- (MTU-IHL*4)/8;
  (4)  Attach the first NFB*8 data octets;
  (5)  Correct the header:
       MF <- 1;  TL <- (IHL*4)+(NFB*8);
       Recompute Checksum;
  (6)  Submit this fragment to the next step in
       datagram processing;
  To produce the second fragment:
  (7)  Selectively copy the internet header (some options
       are not copied, see option definitions);
  (8)  Append the remaining data;
  (9)  Correct the header:
       IHL <- (((OIHL*4)-(length of options not copied))+3)/4;

RFC 791 3.2:
  In the above procedure each fragment (except the last) was made
  the maximum allowable size.  An alternative might produce less
  than the maximum size datagrams.  For example, one could implement
  a fragmentation procedure that repeatly divided large datagrams in
  half until the resulting fragments were less than the maximum
  transmission unit size.
-/
/-- `frags` (as datagrams, in data order) is a correct fragmentation of `orig` for
a network of maximum transmission unit `mtu`. RFC 791 3.2: "If the Don't Fragment
flag (DF) bit is set, then internet fragmentation of this datagram is NOT
permitted"; the data "must be broken on 8 octet boundaries"; the first fragment
keeps the original header and options; the others "Selectively copy the internet
header (some options are not copied, see option definitions)"; each fragment's
offset is the original offset plus its position in 8-octet units; MF is set on
every fragment but the last, which keeps the original MF; each fits the MTU. Any
split satisfying these is allowed ("An alternative might produce less than the
maximum size datagrams"). Every fragment's octets must then satisfy
`Ipv4Encodes`. -/
def Ipv4Fragmentation (mtu : Nat) (orig : Ipv4Datagram) (frags : List Ipv4Datagram) : Prop :=
  orig.header.df = false ∧ frags ≠ [] ∧ 68 ≤ mtu ∧
  (∃ b, Ipv4Encodes orig b) ∧
  -- the data is the concatenation of the fragments' data, in order
  (frags.map Ipv4Datagram.payload).foldr (· ++ ·) [] = orig.payload ∧
  (∀ (i : Nat) (f : Ipv4Datagram), frags[i]? = some f →
    (∃ b, Ipv4Encodes f b) ∧
    (frags.length > 1 → f.payload ≠ []) ∧
    let before := ((frags.take i).map (fun g => g.payload.length)).foldl (· + ·) 0
    before % 8 = 0 ∧
    f.header.fragmentOffset.toNat * 8 = orig.header.fragmentOffset.toNat * 8 + before ∧
    (i + 1 < frags.length → f.header.mf = true ∧ f.payload.length % 8 = 0) ∧
    (i + 1 = frags.length → f.header.mf = orig.header.mf) ∧
    f.header.totalLength.toNat ≤ mtu ∧
    f.header.totalLength.toNat = f.header.ihl.toNat * 4 + f.payload.length ∧
    f.header.tos = orig.header.tos ∧ f.header.identification = orig.header.identification ∧
    f.header.df = orig.header.df ∧ f.header.reservedFlag = false ∧
    f.header.ttl = orig.header.ttl ∧ f.header.protocol = orig.header.protocol ∧
    f.header.src = orig.header.src ∧ f.header.dst = orig.header.dst ∧
    (i = 0 → substantive f.header.options = substantive orig.header.options) ∧
    (i ≠ 0 → substantive f.header.options =
      (substantive orig.header.options).filter (fun o => ipv4OptionCopied o.type)))

/- RFC text (verbatim):
RFC 792 Destination Unreachable Message:
  Another case is when a datagram must be fragmented to be forwarded
  by a gateway yet the Don't Fragment flag is on.  In this case the
  gateway must discard the datagram and may return a destination
  unreachable message.
-/
/-- When a datagram larger than the MTU has DF set, "the gateway must discard the
datagram and may return a destination unreachable message" with code 4
(RFC 792), carrying the next-hop MTU; RFC 1191 section 4 makes the message
required (`Ipv4DfDiscardReport`). -/
def Ipv4MustNotFragment (mtu : Nat) (d : Ipv4Datagram) : Prop :=
  d.header.df = true ∧ d.header.totalLength.toNat > mtu

/- RFC text (verbatim):
RFC 791 3.2:
  Every internet module must be able to forward a datagram of 68
  octets without further fragmentation.  This is because an internet
  header may be up to 60 octets, and the minimum fragment is 8 octets.
-/
/-- "Every internet module must be able to forward a datagram of 68 octets
without further fragmentation" (RFC 791 3.2): no link MTU below 68. -/
def ipv4MinMtu : Nat := 68

/-! ## IPv4 reassembly (RFC 791 3.2, RFC 1122 3.3.2) -/

/- RFC text (verbatim):
RFC 791 3.2:
  An Example Reassembly Procedure

  For each datagram the buffer identifier is computed as the
  concatenation of the source, destination, protocol, and
  identification fields.  If this is a whole datagram (that is both
  the fragment offset and the more fragments  fields are zero), then
  any reassembly resources associated with this buffer identifier
  are released and the datagram is forwarded to the next step in
  datagram processing.
-/
/-- The reassembly key: "the concatenation of the source, destination, protocol,
and identification fields". -/
def SameIpv4Datagram (a c : Ipv4Datagram) : Prop :=
  a.header.src = c.header.src ∧ a.header.dst = c.header.dst ∧
  a.header.protocol = c.header.protocol ∧ a.header.identification = c.header.identification

/- RFC text (verbatim):
  None: this definition states no RFC rule (arithmetic helper, no RFC rule).
-/
def fragStart (f : Ipv4Datagram) : Nat := f.header.fragmentOffset.toNat * 8
/- RFC text (verbatim):
  None: this definition states no RFC rule (arithmetic helper, no RFC rule).
-/
def fragEnd (f : Ipv4Datagram) : Nat := fragStart f + f.payload.length

/- RFC text (verbatim):
RFC 791 3.2:
  An Example Reassembly Procedure

  For each datagram the buffer identifier is computed as the
  concatenation of the source, destination, protocol, and
  identification fields.  If this is a whole datagram (that is both
  the fragment offset and the more fragments  fields are zero), then
  any reassembly resources associated with this buffer identifier
  are released and the datagram is forwarded to the next step in
  datagram processing.
-/
/-- A whole datagram: "both the fragment offset and the more fragments fields are
zero"; it is delivered as it is, and "any reassembly resources associated with
this buffer identifier are released". -/
def Ipv4Whole (d : Ipv4Datagram) : Prop := d.header.fragmentOffset.toNat = 0 ∧ d.header.mf = false

/- RFC text (verbatim):
RFC 791 3.2:
  If this is the first fragment (that is the fragment offset is
  zero)  this header is placed in the header buffer.  If this is the
  last fragment ( that is the more fragments field is zero) the
  total data length is computed.  If this fragment completes the
  datagram (tested by checking the bits set in the fragment block
  table), then the datagram is sent to the next step in datagram
  processing; otherwise the timer is set to the maximum of the
  current timer value and the value of the time to live field from
  this fragment; and the reassembly routine gives up control.
-/
/-- A set of fragments of one datagram is complete and consistent with total data
length `tdl`: all share the key, some fragment has offset 0, every last fragment
(MF = 0) ends at `tdl` ("If this is the last fragment ... the total data length
is computed"), no fragment extends past `tdl`, and every octet below `tdl` is
covered. Such a set must be reassembled (within the size a host must accept). -/
def Ipv4FragmentsComplete (fs : List Ipv4Datagram) (tdl : Nat) : Prop :=
  (∀ f ∈ fs, ¬ Ipv4Whole f) ∧
  (∀ a ∈ fs, ∀ c ∈ fs, SameIpv4Datagram a c) ∧
  (∃ f ∈ fs, fragStart f = 0) ∧
  (∃ f ∈ fs, f.header.mf = false) ∧
  (∀ f ∈ fs, f.header.mf = false → fragEnd f = tdl) ∧
  (∀ f ∈ fs, fragEnd f ≤ tdl) ∧
  (∀ k, k < tdl → ∃ f ∈ fs, fragStart f ≤ k ∧ k < fragEnd f)

/- RFC text (verbatim):
RFC 3168 5.3:
  ECN-capable packets MAY have the DF (Don't Fragment) bit set.
  Reassembly of a fragmented packet MUST NOT lose indications of
  congestion.  In other words, if any fragment of an IP packet to be
  reassembled has the CE codepoint set, then one of two actions MUST be
  taken:

RFC 3168 5.3:
  If both actions are applicable, either MAY be chosen.  Reassembly of
  a fragmented packet MUST NOT change the ECN codepoint when all of the
  fragments carry the same codepoint.
-/
/-- ECN on reassembly (RFC 3168 section 5.3). A received CE mark must survive
reassembly, and CE mixed with Not-ECT forbids reassembly. Identical codepoints
remain unchanged. The RFC leaves other mixed combinations unspecified. -/
def EcnReassembly (codes : List Nat) (result : Nat) : Prop :=
  result < 4 ∧
  (3 ∈ codes → 0 ∉ codes ∧ result = 3) ∧
  ∀ code ∈ codes, (∀ c ∈ codes, c = code) → result = code

/-! ## ECN at a tunnel endpoint (RFC 6040 4.1, 4.2)

The two-bit ECN field is the low two bits of the IPv4 TOS octet and of the
IPv6 Traffic Class (RFC 3168 5): 0 Not-ECT, 1 ECT(1), 2 ECT(0), 3 CE. These
rules are for "any IP packet (v4 or v6) with any Diffserv codepoint" carried
in an IP-in-IP tunnel, IPsec tunnel mode included (RFC 6040 updates RFC
4301). -/

/- RFC text (verbatim):
RFC 3168 5:
  In RFC 2481 [RFC2481], the ECN field was divided into the ECN-Capable
  Transport (ECT) bit and the CE bit.  The ECN field with only the
  ECN-Capable Transport (ECT) bit set in RFC 2481 corresponds to the
  ECT(0) codepoint in this document, and the ECN field with both the
  ECT and CE bit in RFC 2481 corresponds to the CE codepoint in this
  document.  The '01' codepoint was left undefined in RFC 2481, and
  this is the reason for recommending the use of ECT(0) when only a
  single ECT codepoint is needed.

RFC 8200 3:
  Traffic Class       8-bit Traffic Class field.  See Section 7.
-/
/-- The ECN field of an IPv4 or IPv6 header. The IPv6 Traffic Class is the low
half of octet 0 and the high half of octet 1 (RFC 8200 3), so its low two
bits are bits 5 and 4 of octet 1. -/
def ecnField (ipv6 : Bool) (b : Bytes) : Nat :=
  if ipv6 then byteAt b 1 / 16 % 4 else v4Tos b % 4

/- RFC text (verbatim):
RFC 6040 4.1:
  In normal mode, an encapsulator compliant with this specification
  MUST construct the outer encapsulating IP header by copying the
  two-bit ECN field of the incoming IP header.  In compatibility mode,
  it clears the ECN field in the outer header to the Not-ECT codepoint
  (the IPv4 header checksum also changes whenever the ECN field is
  changed).  These rules are tabulated for convenience in Figure 3.
-/
/-- `b` with its ECN field set to `code`. Nothing else changes, except that
"the IPv4 header checksum also changes whenever the ECN field is changed"
(RFC 6040 4.1): it is the one a sender writes over the new header. -/
def withEcn (ipv6 : Bool) (b : Bytes) (code : Nat) : Bytes :=
  if ipv6 then
    overwrite b 1 [UInt8.ofNat (byteAt b 1 / 64 * 64 + code % 4 * 16 + byteAt b 1 % 16)]
  else
    let marked := overwrite b 1 [UInt8.ofNat (byteAt b 1 / 4 * 4 + code % 4)]
    withChecksum (marked.take (v4HeaderLen marked)) 10 ++ marked.drop (v4HeaderLen marked)

/- RFC text (verbatim):
RFC 6040 4.1:
  Two modes of encapsulation are defined here; a REQUIRED 'normal mode'
  and a 'compatibility mode', which is for backward compatibility with
  tunnel decapsulators that do not understand ECN.  Note that these are
  modes of the ingress tunnel endpoint only, not the whole tunnel.
  Section 4.3 explains why two modes are necessary and specifies the
  circumstances in which it is sufficient to solely implement normal
  mode.
-/
/-- RFC 6040 4.1: "Two modes of encapsulation are defined here; a REQUIRED
'normal mode' and a 'compatibility mode', which is for backward compatibility
with tunnel decapsulators that do not understand ECN." -/
inductive TunnelIngressMode where
  | normal
  | compatibility
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 6040 4.1:
  In normal mode, an encapsulator compliant with this specification
  MUST construct the outer encapsulating IP header by copying the
  two-bit ECN field of the incoming IP header.  In compatibility mode,
  it clears the ECN field in the outer header to the Not-ECT codepoint
  (the IPv4 header checksum also changes whenever the ECN field is
  changed).  These rules are tabulated for convenience in Figure 3.
-/
/-- RFC 6040 4.1, Figure 3, the departing outer header's ECN field: "In normal
mode, an encapsulator compliant with this specification MUST construct the
outer encapsulating IP header by copying the two-bit ECN field of the incoming
IP header. In compatibility mode, it clears the ECN field in the outer header
to the Not-ECT codepoint". -/
def tunnelIngressEcn (mode : TunnelIngressMode) (incoming : Nat) : Nat :=
  match mode with
  | .normal => incoming
  | .compatibility => 0

/- RFC text (verbatim):
RFC 6040 4.1:
  Whatever the mode, an encapsulator forwards the inner header without
  changing the ECN field.

RFC 6040 4.3:
  To comply with this specification, a tunnel ingress MUST at least
  implement normal mode.  Unless it will never be used with legacy
  tunnel egress nodes (RFC 2003, RFC 2401, or RFC 2481 or the limited
  functionality mode of RFC 3168), an ingress MUST also implement
  compatibility mode for backward compatibility with tunnel egresses
  that do not propagate explicit congestion notifications [RFC4774].

RFC 6040 4.3:
  For instance, IPsec tunnel endpoints compatible with RFC 4301
  invariably use Internet Key Exchange Protocol version 2 (IKEv2)
  [RFC5996] for key exchange, the original specification of which
  was introduced alongside RFC 4301.  Therefore, both endpoints of
  an RFC 4301 tunnel can be sure that the other end is compatible
  with RFC 4301, because the tunnel is only formed after IKEv2 key
  management has completed, at which point both ends will be
  compliant with RFC 4301 by definition.  Therefore an IPsec tunnel
  ingress does not need compatibility mode, as it will never
  interact with legacy ECN tunnels.  To comply with the present
  specification, it only needs to implement the required normal
  mode, which is identical to the pre-existing RFC 4301 behaviour.
-/
/-- RFC 6040 4.1 at an ingress: `inner` is the packet that goes into the
tunnel and `outer` the header built around it. "Whatever the mode, an
encapsulator forwards the inner header without changing the ECN field", and
the outer field is `tunnelIngressEcn`'s. Section 4.3: "a tunnel ingress MUST
at least implement normal mode", and an IPsec tunnel ingress "only needs to
implement the required normal mode". -/
def TunnelIngress (mode : TunnelIngressMode) (innerV6 outerV6 : Bool)
    (incoming inner outer : Bytes) : Prop :=
  ecnField innerV6 inner = ecnField innerV6 incoming ∧
  ecnField outerV6 outer = tunnelIngressEcn mode (ecnField innerV6 incoming)

/- RFC text (verbatim):
RFC 6040 4.2:
  o  If the inner ECN field is Not-ECT, the decapsulator MUST NOT
     propagate any other ECN codepoint onwards.  This is because the
     inner Not-ECT marking is set by transports that rely on dropped
     packets as an indication of congestion and would not understand or
     respond to any other ECN codepoint [RFC4774].  Specifically:

RFC 6040 4.2:
  *  If the inner ECN field is Not-ECT and the outer ECN field is
     CE, the decapsulator MUST drop the packet.

RFC 6040 4.2:
  *  If the inner ECN field is Not-ECT and the outer ECN field is
     Not-ECT, ECT(0), or ECT(1), the decapsulator MUST forward the
     outgoing packet with the ECN field cleared to Not-ECT.

RFC 6040 4.2:
  o  In all other cases where the inner supports ECN, the decapsulator
     MUST set the outgoing ECN field to the more severe marking of the
     outer and inner ECN fields, where the ranking of severity from
     highest to lowest is CE, ECT(1), ECT(0), Not-ECT.  This in no way
     precludes cases where ECT(1) and ECT(0) have the same severity;
-/
/-- RFC 6040 4.2, Figure 4, the outgoing ECN field for an arriving inner and
outer field, `none` where the figure says drop. "If the inner ECN field is
Not-ECT, the decapsulator MUST NOT propagate any other ECN codepoint onwards":
with a CE outer "the decapsulator MUST drop the packet", and otherwise it
"MUST forward the outgoing packet with the ECN field cleared to Not-ECT". "In
all other cases where the inner supports ECN, the decapsulator MUST set the
outgoing ECN field to the more severe marking of the outer and inner ECN
fields, where the ranking of severity from highest to lowest is CE, ECT(1),
ECT(0), Not-ECT." -/
def tunnelEgressEcn (inner outer : Nat) : Option Nat :=
  if inner % 4 = 0 then (if outer % 4 = 3 then none else some 0)
  else if inner % 4 = 3 ∨ outer % 4 = 3 then some 3
  else if inner % 4 = 1 ∨ outer % 4 = 1 then some 1
  else some 2

/- RFC text (verbatim):
RFC 6040 4.2:
  To decapsulate the inner header at the tunnel egress, a compliant
  tunnel egress MUST set the outgoing ECN field to the codepoint at the
  intersection of the appropriate arriving inner header (row) and outer
  header (column) in Figure 4 (the IPv4 header checksum also changes
  whenever the ECN field is changed).  There is no need for more than
  one mode of decapsulation, as these rules cater for all known
  requirements.

RFC 6040 4.2:
   The ECN field in the outgoing header is set to the codepoint at the
     intersection of the appropriate arriving inner header (row) and
     arriving outer header (column), or the packet is dropped where
  indicated.  Currently unused combinations are indicated by '(!!!)' or
                                  '(!)'

RFC 6040 4.2:
  +---------+------------------------------------------------+
  |Arriving |            Arriving Outer Header               |
  |   Inner +---------+------------+------------+------------+
  |  Header | Not-ECT | ECT(0)     | ECT(1)     |     CE     |
  +---------+---------+------------+------------+------------+
  | Not-ECT | Not-ECT |Not-ECT(!!!)|Not-ECT(!!!)| <drop>(!!!)|
  |  ECT(0) |  ECT(0) | ECT(0)     | ECT(1)     |     CE     |
  |  ECT(1) |  ECT(1) | ECT(1) (!) | ECT(1)     |     CE     |
  |    CE   |      CE |     CE     |     CE(!!!)|     CE     |
  +---------+---------+------------+------------+------------+
-/
/-- RFC 6040 4.2 at an egress: the packet that leaves the tunnel is the inner
packet with its ECN field set from Figure 4, or nothing when the figure says
drop. `outerEcn` is the ECN field of the arriving outer header. -/
def tunnelEgress (innerV6 : Bool) (outerEcn : Nat) (inner : Bytes) : Option Bytes :=
  (tunnelEgressEcn (ecnField innerV6 inner) outerEcn).map (withEcn innerV6 inner)

/-- Figure 4 of RFC 6040, cell by cell: rows are the inner field, columns the
outer field, in the figure's order Not-ECT, ECT(0), ECT(1), CE. -/
example :
    [0, 2, 1, 3].map (fun inner => [0, 2, 1, 3].map (tunnelEgressEcn inner)) =
      [[some 0, some 0, some 0, none],
       [some 2, some 2, some 1, some 3],
       [some 1, some 1, some 1, some 3],
       [some 3, some 3, some 3, some 3]] := by decide

/- RFC text (verbatim):
RFC 791 3.2:
  Procedure:

  (1)  BUFID <- source|destination|protocol|identification;
  (2)  IF FO = 0 AND MF = 0
  (3)     THEN IF buffer with BUFID is allocated
  (4)             THEN flush all reassembly for this BUFID;
  (5)          Submit datagram to next step; DONE.
  (6)     ELSE IF no buffer with BUFID is allocated
  (7)             THEN allocate reassembly resources
                       with BUFID;
                       TIMER <- TLB; TDL <- 0;
  (8)          put data from fragment into data buffer with
               BUFID from octet FO*8 to
                                   octet (TL-(IHL*4))+FO*8;
  (9)          set RCVBT bits from FO
                                  to FO+((TL-(IHL*4)+7)/8);
  (10)         IF MF = 0 THEN TDL <- TL-(IHL*4)+(FO*8)
  (11)         IF FO = 0 THEN put header in header buffer
  (12)         IF TDL # 0
  (13)          AND all RCVBT bits from 0
                                       to (TDL+7)/8 are set
  (14)            THEN TL <- TDL+(IHL*4)
  (15)                 Submit datagram to next step;
  (16)                 free all reassembly resources
                       for this BUFID; DONE.
  (17)         TIMER <- MAX(TIMER,TTL);
  (18)         give up until next fragment or timer expires;
  (19) timer expires: flush all reassembly with this BUFID; DONE.

RFC 791 3.2:
  In the case that two or more fragments contain the same data
  either identically or through a partial overlap, this procedure
  will use the more recently arrived copy in the data buffer and
  datagram delivered.

RFC 1122 3.3.2:
  Logically, reassembly is performed by simply copying each
  fragment into the packet buffer at the proper offset.
  Note that fragments may overlap if successive
  retransmissions use different packetizing but the same
  reassembly Id.
-/
/-- `r` is an allowed reassembly of `fs`. RFC 791's procedure: all share the key;
the total data length comes from a last fragment ("IF MF = 0 THEN TDL <-
TL-(IHL*4)+(FO*8)"); every octet below it has arrived ("all RCVBT bits from 0 to
(TDL+7)/8 are set"); the header is that of a fragment with offset 0 ("IF FO = 0
THEN put header in header buffer") with MF and offset zero and "TL <-
TDL+(IHL*4)" (its checksum is recomputed, so it is not compared). Each data octet
comes from a fragment covering it: where overlapping fragments disagree, RFC
791 3.2's example takes "the more recently arrived copy" (RFC 791 3.2) and RFC 1122 3.3.2 notes that
"fragments may overlap", so any covering fragment's octet is allowed. The
procedure is an example, so a reassembler may also refuse inconsistent sets
(those that are not `Ipv4FragmentsComplete`). RFC 3168 section 5.3 determines
the reassembled ECN bits; the rest of the first header's TOS octet is retained. -/
def Ipv4Reassembly (fs : List Ipv4Datagram) (r : Ipv4Datagram) : Prop :=
  (∀ f ∈ fs, ¬ Ipv4Whole f ∧
    ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f) ∧
  ∃ tdl first last,
    (∀ a ∈ fs, ∀ c ∈ fs, SameIpv4Datagram a c) ∧
    first ∈ fs ∧ fragStart first = 0 ∧ last ∈ fs ∧ last.header.mf = false ∧
    fragEnd last = tdl ∧
    (∀ k, k < tdl → ∃ f ∈ fs, fragStart f ≤ k ∧ k < fragEnd f) ∧
    first.header.ihl.toNat * 4 + tdl ≤ 65535 ∧
    EcnReassembly (fs.map (fun f => f.header.tos.toNat % 4)) (r.header.tos.toNat % 4) ∧
    r.header.tos.toNat / 4 = first.header.tos.toNat / 4 ∧
    r.header = { first.header with
      mf := false, fragmentOffset := 0, tos := r.header.tos,
      totalLength := BitVec.ofNat 16 (first.header.ihl.toNat * 4 + tdl),
      checksum := r.header.checksum } ∧
    r.payload.length = tdl ∧
    ∀ k, k < tdl → ∃ f ∈ fs, fragStart f ≤ k ∧ k < fragEnd f ∧
      r.payload[k]? = f.payload[k - fragStart f]?

/- RFC text (verbatim):
RFC 1122 3.3.2:
  We designate the largest datagram size that can be reassembled
  by EMTU_R ("Effective MTU to receive"); this is sometimes
  called the "reassembly buffer size".  EMTU_R MUST be greater
  than or equal to 576, SHOULD be either configurable or
  indefinite, and SHOULD be greater than or equal to the MTU of
  the connected network(s).

RFC 791 3.1:
  Total Length:  16 bits

  Total Length is the length of the datagram, measured in octets,
  including internet header and data.  This field allows the length of
  a datagram to be up to 65,535 octets.  Such long datagrams are
  impractical for most hosts and networks.  All hosts must be prepared
  to accept datagrams of up to 576 octets (whether they arrive whole
  or in fragments).  It is recommended that hosts only send datagrams
  larger than 576 octets if they have assurance that the destination
  is prepared to accept the larger datagrams.
-/
/-- "EMTU_R MUST be greater than or equal to 576" (RFC 1122 3.3.2; RFC 791 3.1:
"All hosts must be prepared to accept datagrams of up to 576 octets (whether they
arrive whole or in fragments)"): a complete set of fragments reassembling to at
most 576 octets must be delivered. -/
def ipv4MinReassembly : Nat := 576

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).
-/
/-- The reassembly timeout (RFC 1122 3.3.2): "There MUST be a reassembly timeout.
The reassembly timeout value SHOULD be a fixed value, not set from the remaining
TTL. It is recommended that the value lie between 60 seconds and 120 seconds. If
this timeout expires, the partially-reassembled datagram MUST be discarded". The
timer starts when the first fragment of the datagram to arrive allocates the
buffer (RFC 791 3.2 procedure: "TIMER <- TLB", RFC 791 3.2), and RFC 1122 replaces the
RFC 791 3.2 procedure's extension from the TTL ("TIMER <- MAX(TIMER,TTL)",
RFC 791 3.2) with a recommended
fixed value. The following predicate describes that fixed-timeout profile;
`Ipv4TimedReassemblyContract` also permits dynamic finite deadlines. A datagram can be reassembled
only from fragments that all arrived before the timeout, counted from the
earliest of them, expired. `fs` lists (arrival time in seconds, fragment);
`timeout` is the implementation's timeout in seconds. In this profile it is a
fixed positive number; the recommended range is
`Ipv4ReassemblyTimeoutRecommended`. -/
def Ipv4WithinTimeout (timeout : Nat) (fs : List (Nat × Ipv4Datagram)) : Prop :=
  ∀ a ∈ fs, ∀ c ∈ fs, c.1 < a.1 + timeout

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).

RFC 1122 3.3.2:
  DISCUSSION:
       The IP specification says that the reassembly timeout
       should be the remaining TTL from the IP header, but this
       does not work well because gateways generally treat TTL as
       a simple hop count rather than an elapsed time.  If the
       reassembly timeout is too small, datagrams will be
       discarded unnecessarily, and communication may fail.  The
       timeout needs to be at least as large as the typical
       maximum delay across the Internet.  A realistic minimum
       reassembly timeout would be 60 seconds.

RFC 1122 3.3.2:
  If the reassembly timeout is set too high, buffer
  resources in the receiving host will be tied up too long,
  and the MSL (Maximum Segment Lifetime) [TCP:1] will be
  larger than necessary.  The MSL controls the maximum rate
  at which fragmented datagrams can be sent using distinct
  values of the 16-bit Ident field; a larger MSL lowers the
  maximum rate.  The TCP specification [TCP:1] arbitrarily
  assumes a value of 2 minutes for MSL.  This sets an upper
  limit on a reasonable reassembly timeout value.
-/
/-- RFC 1122 3.3.2: "The reassembly timeout value SHOULD be a fixed value, not
set from the remaining TTL. It is recommended that the value lie between 60
seconds and 120 seconds." `timeout` is the fixed value in seconds. The
DISCUSSION gives both ends: "A realistic minimum reassembly timeout would be
60 seconds", and the 2-minute MSL "sets an upper limit on a reasonable
reassembly timeout value". A SHOULD, so `Ipv4ReassemblyContract` holds for
any positive timeout; a host that follows the recommendation meets this
too. -/
def Ipv4ReassemblyTimeoutRecommended (timeout : Nat) : Prop :=
  60 ≤ timeout ∧ timeout ≤ 120

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).
-/
/-- A reassembler `reasm` with reassembly timeout `timeout` meets the contract.
Its input is the fragments of one key that it holds, in arrival order, with
arrival times in seconds. There is a timeout (`timeout_pos`). What it delivers is
a correct reassembly of fragments that all arrived within the timeout, so a
datagram whose fragments are spread over more than `timeout` seconds is never
delivered: its earlier fragments "MUST be discarded" when the timeout expires.
Every complete set that arrives within the timeout and whose reassembled size is
at most 576 octets is delivered unless CE and Not-ECT occur together: RFC 3168
section 5.3 forbids reassembly of that mixture. The set's fragments with More
Fragments set carry a multiple of 8 octets, as RFC 791 3.2 requires of the
sender; a misaligned one breaks the may-reject rule `fragmentMisaligned`, so
a receiver may refuse it and owes no delivery of a set that holds one. CE alone does not supply an
independent reason to drop a packet. -/
structure Ipv4ReassemblyContract (timeout : Nat)
    (reasm : List (Nat × Ipv4Datagram) → Option Ipv4Datagram) : Prop where
  timeout_pos : 0 < timeout
  sound : ∀ fs r, reasm fs = some r →
    Ipv4WithinTimeout timeout fs ∧ Ipv4Reassembly (fs.map Prod.snd) r
  delivers_576 : ∀ fs tdl first, Ipv4FragmentsComplete (fs.map Prod.snd) tdl →
    (∀ f ∈ fs.map Prod.snd, ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f) →
    (∀ f ∈ fs.map Prod.snd, f.header.mf = true → f.payload.length % 8 = 0) →
    ¬ ((∃ f ∈ fs, f.2.header.tos.toNat % 4 = 0) ∧
       (∃ f ∈ fs, f.2.header.tos.toNat % 4 = 3)) →
    Ipv4WithinTimeout timeout fs → first ∈ fs.map Prod.snd →
    fragStart first = 0 → first.header.ihl.toNat * 4 + tdl ≤ ipv4MinReassembly →
    ∃ r, reasm fs = some r

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).
-/
/-- A finite reassembly deadline after every received prefix (RFC 1122 3.3.2).
Fixed timeouts are recommended, not mandatory. A dynamic policy may extend a
timer only while its old deadline has not expired; it cannot resurrect expired
fragments using information from a later arrival. Deadlines and arrivals use
the same time coordinate, and the input is in arrival order. -/
def Ipv4DeadlineTrace (deadline : List (Nat × Ipv4Datagram) → Nat)
    (fs : List (Nat × Ipv4Datagram)) : Prop :=
  ∀ (i : Nat) t f, fs[i]? = some (t, f) →
    t < deadline (fs.take (i + 1)) ∧
    (i > 0 → t < deadline (fs.take i)) ∧
    (∀ (j : Nat) u g, j < i → fs[j]? = some (u, g) → u ≤ t)

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).
-/
/-- General reassembly timing, including dynamically chosen timeouts (RFC 1122
3.3.2). `now` is observation time and `fs` the fragments retained since this
buffer was allocated. When the current finite deadline expires there can be no
delivery and no retained fragments. A fixed policy is obtained by returning the
first arrival plus a constant; `Ipv4ReassemblyContract` is that special case.
Completed minimum-size packets cannot be arbitrarily rejected. -/
structure Ipv4TimedReassemblyContract
    (deadline : List (Nat × Ipv4Datagram) → Nat)
    (reasm : Nat → List (Nat × Ipv4Datagram) → Option Ipv4Datagram)
    (retained : Nat → List (Nat × Ipv4Datagram) → List (Nat × Ipv4Datagram)) : Prop where
  deadline_positive : ∀ t f, t < deadline [(t, f)]
  deadline_update : ∀ fs t f, fs ≠ [] → Ipv4DeadlineTrace deadline fs →
    (∀ a ∈ fs, a.1 ≤ t) → t < deadline fs → t < deadline (fs ++ [(t, f)])
  sound : ∀ now fs r, reasm now fs = some r →
    Ipv4DeadlineTrace deadline fs ∧ (∀ a ∈ fs, a.1 ≤ now) ∧ now < deadline fs ∧
    Ipv4Reassembly (fs.map Prod.snd) r
  expires : ∀ now fs, deadline fs ≤ now → reasm now fs = none ∧ retained now fs = []
  retains_received : ∀ now fs f, f ∈ retained now fs → f ∈ fs
  delivered : ∀ now fs r, reasm now fs = some r → retained now fs = []
  delivers_576 : ∀ now fs tdl first,
    Ipv4DeadlineTrace deadline fs → (∀ a ∈ fs, a.1 ≤ now) → now < deadline fs →
    Ipv4FragmentsComplete (fs.map Prod.snd) tdl →
    (∀ f ∈ fs.map Prod.snd, ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f) →
    (∀ f ∈ fs.map Prod.snd, f.header.mf = true → f.payload.length % 8 = 0) →
    ¬ (0 ∈ fs.map (fun f => f.2.header.tos.toNat % 4) ∧
       3 ∈ fs.map (fun f => f.2.header.tos.toNat % 4)) →
    first ∈ fs.map Prod.snd → fragStart first = 0 →
    first.header.ihl.toNat * 4 + tdl ≤ ipv4MinReassembly → ∃ r, reasm now fs = some r

/-! ## IPv4 Identification (RFC 791 3.2 Identification) -/

/- RFC text (verbatim):
RFC 6864 6.1:
  It later states that:

  Thus, the sender must choose the Identifier to be unique for this
  source, destination pair and protocol for the time the datagram
  (or any fragment of it) could be alive in the internet.

RFC 6864 4:
  o  Atomic datagrams: (DF==1)&&(MF==0)&&(frag_offset==0)

RFC 6864 4.1:
  >> Originating sources MAY set the IPv4 ID field of atomic datagrams
     to any value.

RFC 6864 4.3:
  >> Sources emitting non-atomic datagrams MUST NOT repeat IPv4 ID
     values within one MDL for a given source address/destination
     address/protocol tuple.

RFC 6864 4.2:
  >> The IPv4 ID of non-atomic datagrams MUST NOT be reused when
     sending a copy of an earlier non-atomic datagram.

RFC 6864 4.1:
  >> All devices that examine IPv4 headers MUST ignore the IPv4 ID
     field of atomic datagrams.
-/
/-- "the sender must choose the Identifier to be unique for this source,
destination pair and protocol for the time the datagram (or any fragment of it)
could be alive in the internet". `sent` lists (send time, datagram); `lifetime`
is the maximum datagram lifetime. `sent` lists datagrams as the sender's IP layer
originated them, before any fragmentation (fragments of one datagram share its
Identification).

RFC 6864 (which updates RFC 791 and RFC 1122) narrows and tightens this.
"Atomic datagrams: (DF==1)&&(MF==0)&&(frag_offset==0)" (RFC 6864 4), and
"Originating sources MAY set the IPv4 ID field of atomic datagrams to any value"
(RFC 6864 4.1), so the rule covers only non-atomic datagrams: "Sources emitting non-atomic
datagrams MUST NOT repeat IPv4 ID values within one MDL ... for a given source
address/destination address/protocol tuple" (RFC 6864 4.3). "The IPv4 ID of non-atomic
datagrams MUST NOT be reused when sending a copy of an earlier non-atomic
datagram" (RFC 6864 4.2) replaces the RFC 1122 3.2.1.5 permission to keep the
Identification in an identical copy, so two distinct sends (positions `i ≠ j`)
never share it, even with equal contents. On the receive side, "All devices that
examine IPv4 headers MUST ignore the IPv4 ID field of atomic datagrams" (4.1): no
rule in this spec reads it for an atomic datagram, since reassembly applies only
to datagrams with MF set or a nonzero offset. -/
def Ipv4Atomic (d : Ipv4Datagram) : Prop :=
  d.header.df = true ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0

/- RFC text (verbatim):
RFC 791 3.2:
  An Example Reassembly Procedure

  For each datagram the buffer identifier is computed as the
  concatenation of the source, destination, protocol, and
  identification fields.  If this is a whole datagram (that is both
  the fragment offset and the more fragments  fields are zero), then
  any reassembly resources associated with this buffer identifier
  are released and the datagram is forwarded to the next step in
  datagram processing.

RFC 791 3.2:
  Procedure:

  (1)  BUFID <- source|destination|protocol|identification;
  (2)  IF FO = 0 AND MF = 0
  (3)     THEN IF buffer with BUFID is allocated
  (4)             THEN flush all reassembly for this BUFID;
  (5)          Submit datagram to next step; DONE.
  (6)     ELSE IF no buffer with BUFID is allocated
  (7)             THEN allocate reassembly resources
                       with BUFID;
                       TIMER <- TLB; TDL <- 0;
  (8)          put data from fragment into data buffer with
               BUFID from octet FO*8 to
                                   octet (TL-(IHL*4))+FO*8;
  (9)          set RCVBT bits from FO
                                  to FO+((TL-(IHL*4)+7)/8);
  (10)         IF MF = 0 THEN TDL <- TL-(IHL*4)+(FO*8)
  (11)         IF FO = 0 THEN put header in header buffer
  (12)         IF TDL # 0
  (13)          AND all RCVBT bits from 0
                                       to (TDL+7)/8 are set
  (14)            THEN TL <- TDL+(IHL*4)
  (15)                 Submit datagram to next step;
  (16)                 free all reassembly resources
                       for this BUFID; DONE.
  (17)         TIMER <- MAX(TIMER,TTL);
  (18)         give up until next fragment or timer expires;
  (19) timer expires: flush all reassembly with this BUFID; DONE.

RFC 6864 4.1:
  >> All devices that examine IPv4 headers MUST ignore the IPv4 ID
     field of atomic datagrams.
-/
/-- A whole datagram bypasses reassembly (RFC 791 3.2). Atomic datagrams must
not affect another datagram's reassembly state through their Identification
field (RFC 6864 4.1). For a non-atomic whole datagram, RFC 791's example permits
freeing matching buffers; preserving them is also allowed by the example's
non-normative status. -/
def Ipv4WholeProcessing (held : List Ipv4Datagram) (incoming delivered : Ipv4Datagram)
    (remaining : List Ipv4Datagram) : Prop :=
  Ipv4Whole incoming ∧ delivered = incoming ∧
  (remaining = held ∨ (¬ Ipv4Atomic incoming ∧ remaining = held.filter (fun f =>
     f.header.src ≠ incoming.header.src ∨ f.header.dst ≠ incoming.header.dst ∨
     f.header.protocol ≠ incoming.header.protocol ∨
     f.header.identification ≠ incoming.header.identification)))

/- RFC text (verbatim):
RFC 791 3.2:
  Identification

  The choice of the Identifier for a datagram is based on the need to
  provide a way to uniquely identify the fragments of a particular
  datagram.  The protocol module assembling fragments judges fragments
  to belong to the same datagram if they have the same source,
  destination, protocol, and Identifier.  Thus, the sender must choose
  the Identifier to be unique for this source, destination pair and
  protocol for the time the datagram (or any fragment of it) could be
  alive in the internet.

RFC 6864 4.3:
  >> Sources emitting non-atomic datagrams MUST NOT repeat IPv4 ID
     values within one MDL for a given source address/destination
     address/protocol tuple.
-/
def Ipv4IdentificationUnique (lifetime : Nat) (sent : List (Nat × Ipv4Datagram)) : Prop :=
  lifetime > 0 ∧
  ∀ (i j t1 t2 : Nat) (d1 d2 : Ipv4Datagram), i ≠ j →
    sent[i]? = some (t1, d1) → sent[j]? = some (t2, d2) →
    ¬ Ipv4Atomic d1 → ¬ Ipv4Atomic d2 → t1 ≤ t2 → t2 < t1 + lifetime →
    ¬ SameIpv4Datagram d1 d2

/-! # Part 2. ICMP for IPv4 (RFC 792, RFC 1122 3.2.2, RFC 1191 4) -/

/-! ## ICMP message layout

Every message: Type (octet 0), Code (1), Checksum (2-3), then the type's fields
(RFC 792). The checksum covers the whole ICMP message "starting with the ICMP
Type". Protocol number 1 in the IP header. -/

/- RFC text (verbatim):
RFC 792 Message Formats:
  ICMP messages are sent using the basic IP header.  The first octet of
  the data portion of the datagram is a ICMP type field; the value of
  this field determines the format of the remaining data.  Any field
  labeled "unused" is reserved for later extensions and must be zero
  when sent, but receivers should not use these fields (except to
  include them in the checksum).  Unless otherwise noted under the
  individual format descriptions, the values of the internet header
  fields are as follows:
-/
def icmpType (m : Bytes) : Nat := byteAt m 0
/- RFC text (verbatim):
RFC 792 Message Formats:
  ICMP messages are sent using the basic IP header.  The first octet of
  the data portion of the datagram is a ICMP type field; the value of
  this field determines the format of the remaining data.  Any field
  labeled "unused" is reserved for later extensions and must be zero
  when sent, but receivers should not use these fields (except to
  include them in the checksum).  Unless otherwise noted under the
  individual format descriptions, the values of the internet header
  fields are as follows:
-/
def icmpCode (m : Bytes) : Nat := byteAt m 1

/- RFC text (verbatim):
RFC 792 Message Formats:
  ICMP messages are sent using the basic IP header.  The first octet of
  the data portion of the datagram is a ICMP type field; the value of
  this field determines the format of the remaining data.  Any field
  labeled "unused" is reserved for later extensions and must be zero
  when sent, but receivers should not use these fields (except to
  include them in the checksum).  Unless otherwise noted under the
  individual format descriptions, the values of the internet header
  fields are as follows:
-/
/-- The decoded messages. Fields RFC 792 labels "unused" are not part of the
meaning: they "must be zero when sent, but receivers should not use these fields
(except to include them in the checksum)". -/
inductive Icmp4Message where
  /-- Type 0. -/
  | echoReply (code : BitVec 8) (identifier sequence : BitVec 16) (data : Bytes)
  /-- Type 3. Codes 0-5 (RFC 792), 6-12 (RFC 1122 3.2.2.1), 13-15 (RFC 1812
  5.2.7.1) and any other code, carried as received. For code 4 the low 16 bits of
  the second word are the Next-Hop MTU (RFC 1191 4; 0 from routers that predate
  it). `original` is the "Internet Header + 64 bits of Original Datagram Data". -/
  | destinationUnreachable (code : BitVec 8) (nextHopMtu : Option (BitVec 16)) (original : Bytes)
  /-- Type 4. -/
  | sourceQuench (code : BitVec 8) (original : Bytes)
  /-- Type 5. Codes 0-3. -/
  | redirect (code : BitVec 8) (gateway : BitVec 32) (original : Bytes)
  /-- Type 8. -/
  | echo (code : BitVec 8) (identifier sequence : BitVec 16) (data : Bytes)
  /-- Type 11. Codes 0-1. -/
  | timeExceeded (code : BitVec 8) (original : Bytes)
  /-- Type 12. Code 0 (pointer), code 1 "required option is missing" (RFC 1122
  3.2.2.5). -/
  | parameterProblem (code : BitVec 8) (pointer : BitVec 8) (original : Bytes)
  /-- Type 13. -/
  | timestamp (code : BitVec 8) (identifier sequence : BitVec 16) (originate receive transmit : BitVec 32)
  /-- Type 14. -/
  | timestampReply (code : BitVec 8) (identifier sequence : BitVec 16) (originate receive transmit : BitVec 32)
  /-- Type 15. -/
  | informationRequest (code : BitVec 8) (identifier sequence : BitVec 16)
  /-- Type 16. -/
  | informationReply (code : BitVec 8) (identifier sequence : BitVec 16)
  /-- Any other type: "If an ICMP message of unknown type is received, it MUST be
  silently discarded" (RFC 1122 3.2.2). -/
  | unknown (type code : BitVec 8) (body : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 792 Message Formats:
  ICMP messages are sent using the basic IP header.  The first octet of
  the data portion of the datagram is a ICMP type field; the value of
  this field determines the format of the remaining data.  Any field
  labeled "unused" is reserved for later extensions and must be zero
  when sent, but receivers should not use these fields (except to
  include them in the checksum).  Unless otherwise noted under the
  individual format descriptions, the values of the internet header
  fields are as follows:
-/
/-- The fixed length of each message type: 8 octets of header for every type
(RFC 792 formats), 20 for Timestamp and Timestamp Reply (three 32-bit
timestamps), exactly 8 for Information Request and Reply, and at least 4 (type,
code, checksum) for an unknown type. -/
def icmp4MinLength (type : Nat) : Nat :=
  if type = 13 ∨ type = 14 then 20
  else if type = 0 ∨ type = 3 ∨ type = 4 ∨ type = 5 ∨ type = 8 ∨ type = 11 ∨ type = 12 ∨
          type = 15 ∨ type = 16 then 8
  else 4

/- RFC text (verbatim):
RFC 792 Message Formats:
  ICMP messages are sent using the basic IP header.  The first octet of
  the data portion of the datagram is a ICMP type field; the value of
  this field determines the format of the remaining data.  Any field
  labeled "unused" is reserved for later extensions and must be zero
  when sent, but receivers should not use these fields (except to
  include them in the checksum).  Unless otherwise noted under the
  individual format descriptions, the values of the internet header
  fields are as follows:
-/
/-- Types with a fixed total length (no trailing data). -/
def icmp4FixedLength (type : Nat) : Bool :=
  type = 13 ∨ type = 14 ∨ type = 15 ∨ type = 16

/- RFC text (verbatim):
RFC 1122 3.2.2:
  If an ICMP message of unknown type is received, it MUST be
  silently discarded.

RFC 792 Destination Unreachable Message:
  Checksum

  The checksum is the 16-bit ones's complement of the one's
  complement sum of the ICMP message starting with the ICMP Type.
  For computing the checksum , the checksum field should be zero.
  This checksum may be replaced in the future.
-/
inductive Icmp4Error where
  /-- Shorter than the type's format. -/
  | truncated
  /-- Checksum does not verify. -/
  | badChecksum
  /-- Octets after a fixed-length message (Timestamp, Information). May-reject:
  the format has no field for them. -/
  | trailingOctets
  /-- A code other than 0 in Echo, Echo Reply, Timestamp, Timestamp Reply,
  Information Request or Reply, Source Quench ("Code 0"; the identifier and
  sequence fields are defined "If code = 0"). May-reject. -/
  | undefinedCode
  /-- An error quote lacks the invoking header (RFC 792 error formats and RFC
  1122 3.2.2). May-reject: a tolerant decoder may retain the opaque quote for
  processing to discard. RFC 1812 5.2.2 permits a sixteen-octet header when
  reporting IHL four itself. -/
  | shortQuote
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1122 3.2.2:
  If an ICMP message of unknown type is received, it MUST be
  silently discarded.
-/
def Icmp4Error.mandatory : Icmp4Error → Bool
  | .truncated => true
  | .badChecksum => true
  | _ => false

/- RFC text (verbatim):
RFC 792 Message Formats:
  ICMP messages are sent using the basic IP header.  The first octet of
  the data portion of the datagram is a ICMP type field; the value of
  this field determines the format of the remaining data.  Any field
  labeled "unused" is reserved for later extensions and must be zero
  when sent, but receivers should not use these fields (except to
  include them in the checksum).  Unless otherwise noted under the
  individual format descriptions, the values of the internet header
  fields are as follows:
-/
def icmp4CodeZeroTypes (type : Nat) : Bool :=
  type = 0 ∨ type = 8 ∨ type = 13 ∨ type = 14 ∨ type = 15 ∨ type = 16 ∨ type = 4

/- RFC text (verbatim):
RFC 792 Introduction:
  The ICMP messages typically report errors in the processing of
  datagrams.  To avoid the infinite regress of messages about messages
  etc., no ICMP messages are sent about ICMP messages.  Also ICMP
  messages are only sent about errors in handling fragment zero of
  fragemented datagrams.  (Fragment zero has the fragment offeset equal
  zero).
-/
/-- Errors of the ICMP message `m` (the IP data of a datagram with protocol 1).
No ICMP message is ever sent about a malformed ICMP message: all are silent
(RFC 792: "no ICMP messages are sent about ICMP messages"). -/
def Icmp4HasError (m : Bytes) : Icmp4Error → Prop
  | .truncated => m.length < icmp4MinLength (icmpType m)
  | .badChecksum => m.length ≥ 4 ∧ ¬ ChecksumVerifies m
  | .trailingOctets =>
    icmp4FixedLength (icmpType m) = true ∧ m.length > icmp4MinLength (icmpType m)
  | .undefinedCode => m.length ≥ 2 ∧ icmp4CodeZeroTypes (icmpType m) = true ∧ icmpCode m ≠ 0
  | .shortQuote =>
    let t := icmpType m
    let q := m.drop 8
    (t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 11 ∨ t = 12) ∧ m.length ≥ 8 ∧
      q.length < (if t = 12 ∧ icmpCode m = 0 ∧ byteAt m 4 = 0 ∧ v4Ihl q = 4
                  then 16 else max 20 (v4HeaderLen q))

/- RFC text (verbatim):
RFC 792 Message Formats:
  ICMP messages are sent using the basic IP header.  The first octet of
  the data portion of the datagram is a ICMP type field; the value of
  this field determines the format of the remaining data.  Any field
  labeled "unused" is reserved for later extensions and must be zero
  when sent, but receivers should not use these fields (except to
  include them in the checksum).  Unless otherwise noted under the
  individual format descriptions, the values of the internet header
  fields are as follows:

RFC 1122 3.2.2:
  If an ICMP message of unknown type is received, it MUST be
  silently discarded.
-/
def icmp4Meaning (m : Bytes) : Option Icmp4Message :=
  let t := icmpType m
  let c := BitVec.ofNat 8 (icmpCode m)
  let id := BitVec.ofNat 16 (be16 m 4)
  let sq := BitVec.ofNat 16 (be16 m 6)
  let rest := m.drop 8
  if m.length < icmp4MinLength t then none
  else if t = 0 then some (.echoReply c id sq rest)
  else if t = 8 then some (.echo c id sq rest)
  else if t = 3 then
    some (.destinationUnreachable c
      (if icmpCode m = 4 then some (BitVec.ofNat 16 (be16 m 6)) else none) rest)
  else if t = 4 then some (.sourceQuench c rest)
  else if t = 5 then some (.redirect c (BitVec.ofNat 32 (be32 m 4)) rest)
  else if t = 11 then some (.timeExceeded c rest)
  else if t = 12 then some (.parameterProblem c (BitVec.ofNat 8 (byteAt m 4)) rest)
  else if t = 13 then
    some (.timestamp c id sq (BitVec.ofNat 32 (be32 m 8)) (BitVec.ofNat 32 (be32 m 12))
      (BitVec.ofNat 32 (be32 m 16)))
  else if t = 14 then
    some (.timestampReply c id sq (BitVec.ofNat 32 (be32 m 8)) (BitVec.ofNat 32 (be32 m 12))
      (BitVec.ofNat 32 (be32 m 16)))
  else if t = 15 then some (.informationRequest c id sq)
  else if t = 16 then some (.informationReply c id sq)
  else some (.unknown (BitVec.ofNat 8 t) c (m.drop 4))

/- RFC text (verbatim):
RFC 1122 3.2.2:
  If an ICMP message of unknown type is received, it MUST be
  silently discarded.
-/
structure Icmp4ReceiverContract (dec : Bytes → Except Icmp4Error Icmp4Message) : Prop where
  rejects_for_real_errors : ∀ m e, dec m = .error e → Icmp4HasError m e
  rejects_when_required : ∀ m e, Icmp4HasError m e → e.mandatory = true → ∃ e', dec m = .error e'
  accepts_with_meaning : ∀ m x, dec m = .ok x → icmp4Meaning m = some x
  accepts_valid : ∀ m, (∀ e, ¬ Icmp4HasError m e) → ∃ x, dec m = .ok x

/- RFC text (verbatim):
RFC 792 Message Formats:
  ICMP messages are sent using the basic IP header.  The first octet of
  the data portion of the datagram is a ICMP type field; the value of
  this field determines the format of the remaining data.  Any field
  labeled "unused" is reserved for later extensions and must be zero
  when sent, but receivers should not use these fields (except to
  include them in the checksum).  Unless otherwise noted under the
  individual format descriptions, the values of the internet header
  fields are as follows:
-/
/-- Octets RFC 792 calls unused, per type, as offsets into the message: the
second word of Destination Unreachable (except the Next-Hop MTU of code 4, RFC
1191), Source Quench and Time Exceeded, and octets 5-7 of Parameter Problem. -/
def icmp4UnusedOctets (type code : Nat) : List Nat :=
  if type = 3 then (if code = 4 then [4, 5] else [4, 5, 6, 7])
  else if type = 4 ∨ type = 11 then [4, 5, 6, 7]
  else if type = 12 then [5, 6, 7]
  else []

/- RFC text (verbatim):
RFC 792 Message Formats:
  ICMP messages are sent using the basic IP header.  The first octet of
  the data portion of the datagram is a ICMP type field; the value of
  this field determines the format of the remaining data.  Any field
  labeled "unused" is reserved for later extensions and must be zero
  when sent, but receivers should not use these fields (except to
  include them in the checksum).  Unless otherwise noted under the
  individual format descriptions, the values of the internet header
  fields are as follows:

RFC 792 Destination Unreachable Message:
  Checksum

  The checksum is the 16-bit ones's complement of the one's
  complement sum of the ICMP message starting with the ICMP Type.
  For computing the checksum , the checksum field should be zero.
  This checksum may be replaced in the future.
-/
/-- `m` is exactly what a sender must emit for message `x`: its meaning is `x`,
unused octets are zero, the checksum is computed over the message with the field
zeroed, the code is 0 where the format says so, fixed-length types carry nothing
after their fields, and only defined codes are originated (RFC 792 message
formats, RFC 1122 3.2.2.1 and 3.2.2.5, RFC 1812 5.2.7.1). Source Quench
origination is prohibited by RFC 6633 section 3. Unknown received codes remain
decodable; that does not authorize originating them. -/
def Icmp4Encodes (x : Icmp4Message) (m : Bytes) : Prop :=
  (∀ e, ¬ Icmp4HasError m e) ∧ icmp4Meaning m = some x ∧
  m = withChecksum m 2 ∧
  (∀ k ∈ icmp4UnusedOctets (icmpType m) (icmpCode m), byteAt m k = 0) ∧
  (match x with
   | .parameterProblem c p q =>
     (q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q) ∨
     (c.toNat = 0 ∧ p.toNat = 0 ∧ V4BadIhlReportable q)
   | .destinationUnreachable _ _ q | .redirect _ _ q | .timeExceeded _ q =>
     q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q
   | _ => True) ∧
  (match x with
   | .unknown .. | .sourceQuench .. => False
   | .destinationUnreachable c _ _ => c.toNat ≤ 15
   | .redirect c _ _ => c.toNat ≤ 3
   | .timeExceeded c _ => c.toNat ≤ 1
   | .parameterProblem c _ _ => c.toNat ≤ 1
   | _ => True)

/-! ## ICMP errors: when one may be sent and what it carries (RFC 792, RFC 1122 3.2.2) -/

/- RFC text (verbatim):
RFC 1122 3.2.2:
  An ICMP error message MUST NOT be sent as the result of
  receiving:

RFC 1122 3.2.2:
  *    an ICMP error message, or
-/
/-- The error-message types (RFC 1122 3.2.2). -/
def icmp4IsErrorType (type : Nat) : Bool :=
  type = 3 ∨ type = 4 ∨ type = 5 ∨ type = 11 ∨ type = 12

/- RFC text (verbatim):
RFC 1122 3.2.2:
  An ICMP error message MUST NOT be sent as the result of
  receiving:
-/
/-- How the offending datagram arrived. Every rule about it is read from the
received octets themselves, so that it applies also to datagrams whose options
fail to decode (the ones the IPv4 receive rules answer with Parameter Problem). -/
structure Ipv4Arrival where
  /-- The offending datagram's octets as received, up to Total Length (all of
  them when Total Length is larger than what arrived). -/
  octets : Bytes
  /-- How the frame was addressed, as the link hands it up with the datagram
  (`StackBoundary.IpInput.ipv4`): "The classification of the packet's
  destination physical address as a Link Layer unicast, broadcast, or
  multicast" (RFC 1812 3.2), so an IPv4 unicast datagram in a link multicast
  frame is told apart from one in a unicast frame. -/
  link : StackBoundary.LinkCast
  /-- Whether the destination field is an IP broadcast address for the arrival
  network. -/
  dstIsBroadcast : Bool

/- RFC text (verbatim):
  None: this definition states no RFC rule (reads the link classification).
-/
/-- The frame was a link-layer broadcast. -/
def Ipv4Arrival.linkLayerBroadcast (a : Ipv4Arrival) : Bool := a.link == .broadcast

/- RFC text (verbatim):
  None: this definition states no RFC rule (reads the link classification).
-/
/-- The frame was a link-layer multicast. -/
def Ipv4Arrival.linkLayerMulticast (a : Ipv4Arrival) : Bool := a.link == .multicast

/- RFC text (verbatim):
RFC 792 Introduction:
  The ICMP messages typically report errors in the processing of
  datagrams.  To avoid the infinite regress of messages about messages
  etc., no ICMP messages are sent about ICMP messages.  Also ICMP
  messages are only sent about errors in handling fragment zero of
  fragemented datagrams.  (Fragment zero has the fragment offeset equal
  zero).

RFC 1122 3.2.2:
  NOTE: THESE RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT
  ELSEWHERE IN THIS DOCUMENT FOR SENDING ICMP ERROR MESSAGES.
-/
/- RFC text (verbatim):
RFC 1812 4.2.3.1:
  (2) SHOULD silently discard on receipt (i.e., do not even deliver to
       applications in the router) any packet addressed to 0.0.0.0 or {
       <Network-prefix>, 0 }.  If these packets are not silently
       discarded, they MUST be treated as IP broadcasts (see Section
       [5.3.5]).
-/
/-- "An ICMP error message MUST NOT be sent as the result of receiving:" an ICMP
error message, or a datagram destined to an IP broadcast or IP multicast address,
or a datagram sent as a link-layer broadcast, or a non-initial fragment, or a
datagram whose source address does not define a single host -- e.g., a zero
address, a loopback address, a broadcast address, a multicast address, or a Class
E address (RFC 1122 3.2.2; RFC 792: "ICMP messages are only sent about errors in
handling fragment zero"; RFC 1122 3.3.6 / RFC 1812 4.2.3.1: 0.0.0.0 is an IP
broadcast). "THESE RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT ELSEWHERE".
The fields are read from the received octets: the Protocol field (offset 9), the
first data octet (at IHL*4, the ICMP type), the Fragment Offset, and the source
and destination addresses. -/
def Icmp4ErrorForbidden (srcIsBroadcast : BitVec 32 → Prop) (a : Ipv4Arrival) : Prop :=
  let b := a.octets
  let src := BitVec.ofNat 32 (v4Src b)
  let dst := BitVec.ofNat 32 (v4Dst b)
  (v4Protocol b = 1 ∧ b.length > v4HeaderLen b ∧
    icmp4IsErrorType (byteAt b (v4HeaderLen b)) = true) ∨
  a.dstIsBroadcast = true ∨ v4IsMulticast dst ∨ v4IsLimitedBroadcast dst ∨
  v4IsThisNetwork dst ∨
  a.linkLayerBroadcast = true ∨
  v4FragmentOffset b ≠ 0 ∨
  v4IsThisNetwork src ∨ v4IsLoopback src ∨ srcIsBroadcast src ∨
  v4IsLimitedBroadcast src ∨ v4IsMulticast src ∨ v4IsClassE src

/- RFC text (verbatim):
RFC 1122 3.2.2:
  Every ICMP error message includes the Internet header and at
  least the first 8 data octets of the datagram that triggered
  the error; more than 8 octets MAY be sent; this header and data
  MUST be unchanged from the received datagram.
-/
/-- The quoted part of an error message: "Every ICMP error message includes the
Internet header and at least the first 8 data octets of the datagram that
triggered the error; more than 8 octets MAY be sent; this header and data MUST be
unchanged from the received datagram" (RFC 1122 3.2.2). `orig` is the offending
datagram's octets as received (up to Total Length). -/
def Icmp4Quote (orig : Bytes) (quote : Bytes) : Prop :=
  quote <+: orig ∧ quote.length ≥ min orig.length (v4HeaderLen orig + 8)

/- RFC text (verbatim):
RFC 1122 3.2.2:
  An ICMP error message MUST NOT be sent as the result of
  receiving:

RFC 1812 4.3.2.7:
  o A packet sent as a Link Layer broadcast or multicast, or
-/
/-- When the node must not send an ICMP error about arrival `a`. A host
applies the RFC 1122 3.2.2 list (`Icmp4ErrorForbidden`). A router's list
(RFC 1812 4.3.2.7: "An ICMP error message MUST NOT be sent as the result of
receiving: ... A packet sent as a Link Layer broadcast or multicast")
adds link-layer multicast; its other items are already in the host list. -/
def Icmp4ErrorSuppressed (isRouter : Bool) (srcIsBroadcast : BitVec 32 → Prop)
    (a : Ipv4Arrival) : Prop :=
  Icmp4ErrorForbidden srcIsBroadcast a ∨ (isRouter = true ∧ a.linkLayerMulticast = true)

/- RFC text (verbatim):
RFC 1122 3.2.2:
  An ICMP error message MUST NOT be sent as the result of
  receiving:

RFC 1122 3.2.2:
  Every ICMP error message includes the Internet header and at
  least the first 8 data octets of the datagram that triggered
  the error; more than 8 octets MAY be sent; this header and data
  MUST be unchanged from the received datagram.
-/
/-- What the node that originates an ICMP error knows beyond the offending
datagram's octets. -/
structure Icmp4ErrorContext where
  /-- Router header-validation requirements apply when acting as a router
  (RFC 1812 5.2.2), rather than as a destination host, and so does the
  router's link-multicast suppression (RFC 1812 4.3.2.7,
  `Icmp4ErrorSuppressed`). -/
  isRouter : Bool := false
  /-- Broadcast addresses of any network, for the "source address does not define
  a single host" rule (RFC 1122 3.2.2). -/
  srcIsBroadcast : BitVec 32 → Prop
  /-- This node's addressing, for the rules that apply "in the destination host"
  (RFC 792, Destination Unreachable codes 2 and 3) and for the Redirect rule on
  source routes. -/
  host : Ipv4HostConfig
  /-- Transport protocols this host supports (RFC 1122 3.2.2.1, code 2: "when
  the designated transport protocol is not supported"). -/
  supportsProtocol : Nat → Bool
  /-- Addresses on the network the offending datagram arrived from (RFC 792
  Redirect: "If G2 and the host identified by the internet source address of the
  datagram are on the same network"). -/
  arrivalNetwork : BitVec 32 → Prop
  /-- This node's local rules require an option that the datagram lacks (RFC
  1122 3.2.2.5: "Code 1 = required option is missing"; "in use in the military
  community for a missing security option"). Which options are required is local
  policy, so the node states it. -/
  requiredOptionAbsent : Bytes → Prop

/- RFC text (verbatim):
RFC 792 Destination Unreachable Message:
  Code

  0 = net unreachable;

RFC 792 Destination Unreachable Message:
  Description

  If, according to the information in the gateway's routing tables,
  the network specified in the internet destination field of a
  datagram is unreachable, e.g., the distance to the network is
  infinity, the gateway may send a destination unreachable message
  to the internet source host of the datagram.  In addition, in some
  networks, the gateway may be able to determine if the internet
  destination host is unreachable.  Gateways in these networks may
  send destination unreachable messages to the source host when the
  destination host is unreachable.

RFC 792 Destination Unreachable Message:
  0 = net unreachable;

  1 = host unreachable;

RFC 792 Destination Unreachable Message:
  1 = host unreachable;

  2 = protocol unreachable;

RFC 792 Destination Unreachable Message:
  If, in the destination host, the IP module cannot deliver the
  datagram  because the indicated protocol module or process port is
  not active, the destination host may send a destination
  unreachable message to the source host.

RFC 1122 3.2.2.1:
  2    (Protocol Unreachable), when the designated transport
       protocol is not supported; or

RFC 792 Destination Unreachable Message:
  2 = protocol unreachable;

  3 = port unreachable;

RFC 1122 3.2.2.1:
  3    (Port Unreachable), when the designated transport
       protocol (e.g., UDP) is unable to demultiplex the
       datagram but has no protocol mechanism to inform the
       sender.

RFC 792 Destination Unreachable Message:
  3 = port unreachable;

  4 = fragmentation needed and DF set;

RFC 792 Destination Unreachable Message:
  Another case is when a datagram must be fragmented to be forwarded
  by a gateway yet the Don't Fragment flag is on.  In this case the
  gateway must discard the datagram and may return a destination
  unreachable message.

RFC 1191 4:
  When a router is unable to forward a datagram because it exceeds the
  MTU of the next-hop network and its Don't Fragment bit is set, the
  router is required to return an ICMP Destination Unreachable message
  to the source of the datagram, with the Code indicating
  "fragmentation needed and DF set".  To support the Path MTU Discovery
  technique specified in this memo, the router MUST include the MTU of
  that next-hop network in the low-order 16 bits of the ICMP header
  field that is labelled "unused" in the ICMP specification [7].  The
  high-order 16 bits remain unused, and MUST be set to zero.  Thus, the
  message has the following format:

RFC 792 Destination Unreachable Message:
  4 = fragmentation needed and DF set;

  5 = source route failed.

RFC 1122 3.2.2.1:
  6 = destination network unknown
  7 = destination host unknown

RFC 1122 3.2.2.1:
  8 = source host isolated

RFC 1122 3.2.2.1:
  8 = source host isolated

  9 = communication with destination network
          administratively prohibited

RFC 1122 3.2.2.1:
  10 = communication with destination host
           administratively prohibited

RFC 1122 3.2.2.1:
  11 = network unreachable for type of service

RFC 1122 3.2.2.1:
  11 = network unreachable for type of service

  12 = host unreachable for type of service

RFC 1812 5.2.7.1:
  13 = Communication Administratively Prohibited - generated if a
       router cannot forward a packet due to administrative filtering;

RFC 1812 5.2.7.1:
  14 = Host Precedence Violation.  Sent by the first hop router to a
       host to indicate that a requested precedence is not permitted
       for the particular combination of source/destination host or
       network, upper layer protocol, and source/destination port;

RFC 1812 5.2.7.1:
  15 = Precedence cutoff in effect.  The network operators have imposed
       a minimum level of precedence required for operation, the
       datagram was sent with a precedence below this level;

RFC 792 Time Exceeded Message:
  Code

  0 = time to live exceeded in transit;

RFC 792 Time Exceeded Message:
  Description

  If the gateway processing a datagram finds the time to live field
  is zero it must discard the datagram.  The gateway may also notify
  the source host via the time exceeded message.

RFC 791 3.1:
  Time to Live:  8 bits

  This field indicates the maximum time the datagram is allowed to
  remain in the internet system.  If this field contains the value
  zero, then the datagram must be destroyed.  This field is modified
  in internet header processing.  The time is measured in units of
  seconds, but since every module that processes a datagram must
  decrease the TTL by at least one even if it process the datagram in
  less than a second, the TTL must be thought of only as an upper
  bound on the time a datagram may exist.  The intention is to cause
  undeliverable datagrams to be discarded, and to bound the maximum
  datagram lifetime.

RFC 792 Time Exceeded Message:
  0 = time to live exceeded in transit;

  1 = fragment reassembly time exceeded.

RFC 792 Time Exceeded Message:
  If a host reassembling a fragmented datagram cannot complete the
  reassembly due to missing fragments within its time limit it
  discards the datagram, and it may send a time exceeded message.

RFC 791 3.1:
  If there is some room but not enough room for a full timestamp
  to be inserted, or the overflow count itself overflows, the
  original datagram is considered to be in error and is discarded.
  In either case an ICMP parameter problem message may be sent to
  the source host [3].

RFC 791 3.1:
  If the route data area is already full (the pointer exceeds the
  length) the datagram is forwarded without inserting the address
  into the recorded route.  If there is some room but not enough
  room for a full address to be inserted, the original datagram is
  considered to be in error and is discarded.  In either case an
  ICMP parameter problem message may be sent to the source
  host [3].

RFC 1122 3.2.2.5:
  A new variant on the Parameter Problem message is hereby
  defined:
    Code 1 = required option is missing.

RFC 792 Redirect Message:
  Description

  The gateway sends a redirect message to a host in the following
  situation.  A gateway, G1, receives an internet datagram from a
  host on a network to which the gateway is attached.  The gateway,
  G1, checks its routing table and obtains the address of the next
  gateway, G2, on the route to the datagram's internet destination
  network, X.  If G2 and the host identified by the internet source
  address of the datagram are on the same network, a redirect
  message is sent to the host.  The redirect message advises the
  host to send its traffic for network X directly to gateway G2 as
  this is a shorter path to the destination.  The gateway forwards
  the original datagram's data to its internet destination.
-/
/-- Why an ICMP error is sent (RFC 792, RFC 1122 3.2.2.1, 3.2.2.5, 3.3.2, RFC 1191
section 4, RFC 1812 5.2.7.1 for Destination Unreachable codes 13-15). Each
constructor is the condition that its code names. Where the condition is a fact
about this node's routing tables or policy, which the offending octets cannot
show, the constructor is the node's statement of that fact (as with
`Icmp6Cause`); every condition the octets can show is checked by
`Icmp4ErrorFor`. -/
inductive Icmp4Cause where
  /-- Destination Unreachable code 0, "net unreachable": "according to the
  information in the gateway's routing tables, the network specified in the
  internet destination field of a datagram is unreachable" (RFC 792). -/
  | netUnreachable
  /-- Code 1, "host unreachable": the gateway "may be able to determine if the
  internet destination host is unreachable" (RFC 792). -/
  | hostUnreachable
  /-- Code 2, "protocol unreachable": "in the destination host, the IP module
  cannot deliver the datagram because the indicated protocol module ... is not
  active" (RFC 792); "when the designated transport protocol is not supported" (RFC 1122 3.2.2.1). -/
  | protocolUnreachable
  /-- Code 3, "port unreachable": in the destination host, the "process port is
  not active" (RFC 792); "when the designated transport protocol (e.g., UDP) is
  unable to demultiplex the datagram but has no protocol mechanism to inform the
  sender" (RFC 1122 3.2.2.1). The missing listener is the transport's fact. -/
  | portUnreachable
  /-- Code 4, "fragmentation needed and DF set": "a datagram must be fragmented
  to be forwarded by a gateway yet the Don't Fragment flag is on" (RFC 792);
  `nextHopMtu` is "the MTU of that next-hop network" (RFC 1191 4). -/
  | fragNeeded (nextHopMtu : Nat)
  /-- Code 5, "source route failed" (RFC 792): a datagram with an incomplete source route
  that is not forwarded (RFC 1122 3.3.5; `Ipv4IncompleteRouteAllowed`). -/
  | sourceRouteFailed
  /-- Codes 6-12 (RFC 1122 3.2.2.1): "destination network unknown", "destination
  host unknown", "source host isolated", "communication with destination network
  administratively prohibited", "communication with destination host
  administratively prohibited", "network unreachable for type of service", "host
  unreachable for type of service". -/
  | destNetworkUnknown
  | destHostUnknown
  | sourceHostIsolated
  | netProhibited
  | hostProhibited
  | netUnreachableForTos
  | hostUnreachableForTos
  /-- Codes 13-15 (RFC 1812 5.2.7.1): "Communication Administratively
  Prohibited", "Host Precedence Violation", "Precedence cutoff in effect". -/
  | commProhibited
  | hostPrecedenceViolation
  | precedenceCutoff
  /-- Time Exceeded code 0, "time to live exceeded in transit": "If the gateway
  processing a datagram finds the time to live field is zero it must discard the
  datagram" (RFC 792). `decrease` is the amount by which this module decreases
  the TTL: "every module that processes a datagram must decrease the TTL by at
  least one even if it process the datagram in less than a second" (RFC 791 3.2),
  more for a datagram held longer (the TTL counts seconds). -/
  | ttlExpired (decrease : Nat)
  /-- Time Exceeded code 1, "fragment reassembly time exceeded": "If a host
  reassembling a fragmented datagram cannot complete the reassembly due to missing
  fragments within its time limit" (RFC 792), sent about fragment zero (RFC 1122
  3.3.2; when it must be sent: `Ipv4ReassemblyTimeoutReport`). -/
  | reassemblyTimeout
  /-- Parameter Problem for a header error of the datagram (`Ipv4HasError`), with
  the code and pointer that error reports. -/
  | headerError (e : Ipv4Error)
  /-- Parameter Problem for an Internet Timestamp option whose "overflow count
  itself overflows" at this node: "the original datagram is considered to be in
  error and is discarded. In either case an ICMP parameter problem message may be
  sent" (RFC 791 3.1). -/
  | timestampOverflow
  /-- Parameter Problem code 1, "required option is missing" (RFC 1122 3.2.2.5). -/
  | requiredOptionMissing
  /-- Redirect with code `code` (0 network, 1 host, 2 type of service and
  network, 3 type of service and host) advising gateway `gateway`, "the next
  gateway, G2, on the route to the datagram's internet destination network"
  (RFC 792). -/
  | redirect (code : Nat) (gateway : BitVec 32)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 792 Destination Unreachable Message:
  Code

  0 = net unreachable;
-/
/-- The Destination Unreachable code of each cause that has one (RFC 792, RFC 1122
3.2.2.1, RFC 1812 5.2.7.1). -/
def Icmp4Cause.unreachableCode : Icmp4Cause → Option Nat
  | .netUnreachable => some 0
  | .hostUnreachable => some 1
  | .protocolUnreachable => some 2
  | .portUnreachable => some 3
  | .fragNeeded _ => some 4
  | .sourceRouteFailed => some 5
  | .destNetworkUnknown => some 6
  | .destHostUnknown => some 7
  | .sourceHostIsolated => some 8
  | .netProhibited => some 9
  | .hostProhibited => some 10
  | .netUnreachableForTos => some 11
  | .hostUnreachableForTos => some 12
  | .commProhibited => some 13
  | .hostPrecedenceViolation => some 14
  | .precedenceCutoff => some 15
  | _ => none

/- RFC text (verbatim):
RFC 792 Destination Unreachable Message:
  Description

  If, according to the information in the gateway's routing tables,
  the network specified in the internet destination field of a
  datagram is unreachable, e.g., the distance to the network is
  infinity, the gateway may send a destination unreachable message
  to the internet source host of the datagram.  In addition, in some
  networks, the gateway may be able to determine if the internet
  destination host is unreachable.  Gateways in these networks may
  send destination unreachable messages to the source host when the
  destination host is unreachable.

RFC 792 Destination Unreachable Message:
  If, in the destination host, the IP module cannot deliver the
  datagram  because the indicated protocol module or process port is
  not active, the destination host may send a destination
  unreachable message to the source host.

RFC 792 Destination Unreachable Message:
  Codes 0, 1, 4, and 5 may be received from a gateway.  Codes 2 and
  3 may be received from a host.

RFC 792 Destination Unreachable Message:
  Another case is when a datagram must be fragmented to be forwarded
  by a gateway yet the Don't Fragment flag is on.  In this case the
  gateway must discard the datagram and may return a destination
  unreachable message.

RFC 1191 4:
  When a router is unable to forward a datagram because it exceeds the
  MTU of the next-hop network and its Don't Fragment bit is set, the
  router is required to return an ICMP Destination Unreachable message
  to the source of the datagram, with the Code indicating
  "fragmentation needed and DF set".  To support the Path MTU Discovery
  technique specified in this memo, the router MUST include the MTU of
  that next-hop network in the low-order 16 bits of the ICMP header
  field that is labelled "unused" in the ICMP specification [7].  The
  high-order 16 bits remain unused, and MUST be set to zero.  Thus, the
  message has the following format:

RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).

RFC 792 Parameter Problem Message:
  The pointer identifies the octet of the original datagram's header
  where the error was detected (it may be in the middle of an
  option).  For example, 1 indicates something is wrong with the
  Type of Service, and (if there are options present) 20 indicates
  something is wrong with the type code of the first option.

RFC 792 Parameter Problem Message:
  Description

  If the gateway or host processing a datagram finds a problem with
  the header parameters such that it cannot complete processing the
  datagram it must discard the datagram.  One potential source of
  such a problem is with incorrect arguments in an option.  The
  gateway or host may also notify the source host via the parameter
  problem message.  This message is only sent if the error caused
  the datagram to be discarded.
-/
/-- The message an ICMP error for `cause` about the offending octets `orig` must
be, and the conditions the octets must meet for that cause (the quote is checked
by `Icmp4ErrorResponse`):

* Codes 2 and 3 are sent by "the destination host" (RFC 792: "If, in the
  destination host, ... Codes 2 and 3 may be received from a host"): the datagram
  is destined for this host (`Ipv4DestinedForHost`). Code 2 needs its protocol to
  be unsupported; code 3 needs it to be supported (the transport is the one that
  cannot demultiplex). The invoking header is from an offset-zero packet,
  which may have More Fragments set: RFC 792 permits errors about fragment
  zero, and RFC 1122 3.2.2 requires the quoted header to remain unchanged.
  Reassembly does not turn that received fragment header into a whole-packet
  header. Completion before transport delivery is a separate reassembly duty.
* Code 4 needs DF set and a datagram larger than the next-hop MTU (RFC 792: "must
  be fragmented to be forwarded ... yet the Don't Fragment flag is on"), and
  carries that MTU in the Next-Hop MTU field (RFC 1191 4: "the router MUST include
  the MTU of that next-hop network in the low-order 16 bits"; "The high-order 16
  bits remain unused, and MUST be set to zero", which `Icmp4Encodes` checks). A
  link MTU is at least 68 (`ipv4MinMtu`) and fits the 16-bit field.
* Code 5 needs an incomplete Loose or Strict Source Route in the datagram.
* Time Exceeded code 0 needs the TTL to reach zero when decreased by this module
  (by at least one); code 1 needs the datagram to be fragment zero of a
  fragmented datagram (Fragment Offset 0, MF set; RFC 1122 3.3.2: "if fragment
  zero has been received").
* Parameter Problem code 0 carries the pointer that "identifies the octet of the
  original datagram's header where the error was detected" (RFC 792): for a header
  error, the pointer that error reports (`Ipv4Error.report`); an error with no
  Parameter Problem report (bad checksum and the like, which are silently
  discarded) cannot be the cause. For a timestamp overflow, the option's
  overflow/flag octet (option offset + 3), with the area full (pointer greater
  than length) and the overflow count already 15. Parameter Problem is "only sent
  if the error caused the datagram to be discarded" (RFC 792), which every one of
  these causes does.
* Parameter Problem code 1 has no pointer meaning (RFC 792 defines the pointer
  "If code = 0"), so its pointer octet is free.
* Redirect: the advised gateway and the datagram's source are both on the network
  the datagram arrived from (RFC 792), and "For datagrams with the IP source route
  options and the gateway address in the destination address field, a redirect
  message is not sent".
* The other Destination Unreachable codes are routing and policy facts of the
  node, with no condition on the octets.

No cause gives Source Quench: "A host MUST NOT send ICMP Source Quench messages"
(RFC 6633 3). -/
def Icmp4ErrorFor (ctx : Icmp4ErrorContext) (orig : Bytes) (cause : Icmp4Cause)
    (x : Icmp4Message) : Prop :=
  let dst := BitVec.ofNat 32 (v4Dst orig)
  let src := BitVec.ofNat 32 (v4Src orig)
  match cause with
  | .protocolUnreachable =>
    (∃ d, ipv4Meaning orig = some d ∧ Ipv4HostAccepts ctx.host true d ∧
      d.header.fragmentOffset = 0) ∧
    v4Protocol orig ≠ 1 ∧ ctx.supportsProtocol (v4Protocol orig) = false ∧
    ∃ q, x = .destinationUnreachable 2 none q
  | .portUnreachable =>
    (∃ d, ipv4Meaning orig = some d ∧ Ipv4HostAccepts ctx.host true d ∧
      d.header.fragmentOffset = 0) ∧
    ctx.supportsProtocol (v4Protocol orig) = true ∧
    ∃ q, x = .destinationUnreachable 3 none q
  | .fragNeeded mtu =>
    v4DF orig = true ∧ v4TotalLength orig > mtu ∧ ipv4MinMtu ≤ mtu ∧ mtu < 65536 ∧
    ∃ q, x = .destinationUnreachable 4 (some (BitVec.ofNat 16 mtu)) q
  | .sourceRouteFailed =>
    (∃ d, ipv4Meaning orig = some d ∧ Ipv4IncompleteSourceRoute d) ∧
    ∃ q, x = .destinationUnreachable 5 none q
  | .ttlExpired decrease =>
    1 ≤ decrease ∧ v4Ttl orig ≤ decrease ∧ ∃ q, x = .timeExceeded 0 q
  | .reassemblyTimeout =>
    v4FragmentOffset orig = 0 ∧ v4MF orig = true ∧ ∃ q, x = .timeExceeded 1 q
  | .headerError e =>
    Ipv4HasError orig e ∧
    match e.report with
    | .parameterProblem c p => ∃ q, x = .parameterProblem (BitVec.ofNat 8 c) (BitVec.ofNat 8 p) q
    | .silent => False
  | .timestampOverflow =>
    ∃ p len d, (p, RawOption.tlv 68 len d) ∈
        (frameIpv4Options 20 (slice orig 20 (v4HeaderLen orig - 20))).items ∧
      len ≥ 4 ∧ byteAt d 0 > len ∧ byteAt d 1 / 16 = 15 ∧
      ∃ q, x = .parameterProblem 0 (BitVec.ofNat 8 (p + 3)) q
  | .requiredOptionMissing =>
    ctx.requiredOptionAbsent orig ∧ ∃ p q, x = .parameterProblem 1 p q
  | .redirect c g =>
    c ≤ 3 ∧ ctx.arrivalNetwork g ∧ ctx.arrivalNetwork src ∧
    (∀ d, ipv4Meaning orig = some d →
      ¬ ((d.header.options.find? Ipv4Option.isSourceRoute).isSome ∧ ctx.host.ownAddress dst)) ∧
    ∃ q, x = .redirect (BitVec.ofNat 8 c) g q
  | c =>
    match c.unreachableCode with
    | some k => ∃ q, x = .destinationUnreachable (BitVec.ofNat 8 k) none q
    | none => False

/- RFC text (verbatim):
RFC 792 Destination Unreachable Message:
  Destination Address

  The source network and address from the original datagram's data.
-/
/-- An ICMP error datagram `out` about arrival `a`, for `cause`, carrying message
`x`: the offending header can be trusted (version 4, IHL at least 5, all of it
present, checksum verifies: a datagram failing these is silently discarded, RFC
1122 3.2.1.1, 3.2.1.2); it is not forbidden (`Icmp4ErrorSuppressed`, the host
list of `Icmp4ErrorForbidden` plus a router's link-multicast rule, which takes
precedence over every requirement to send); it goes to the offending datagram's
source as received ("The source network and address from the original datagram's
data"); the message is the one for the cause (`Icmp4ErrorFor`); and its quote is
correct. The restrictions, the destination, the cause's conditions and the quote
are all read from the received octets `a.octets`. -/
def Icmp4ErrorResponse (ctx : Icmp4ErrorContext) (a : Ipv4Arrival) (cause : Icmp4Cause)
    (out : Ipv4Datagram) (x : Icmp4Message) : Prop :=
  let orig := a.octets
  (V4HeaderTrusted orig ∨ (cause = .headerError .badIhl ∧ V4BadIhlReportable orig)) ∧
  (ctx.isRouter = true → v4TotalLength orig < v4HeaderLen orig →
    v4TotalLength orig ≥ 16 ∧ cause = .headerError .badTotalLength) ∧
  ¬ Icmp4ErrorSuppressed ctx.isRouter ctx.srcIsBroadcast a ∧
  ¬ ctx.host.directedBroadcast (BitVec.ofNat 32 (v4Dst orig)) ∧
  ctx.host.ownAddress out.header.src ∧
  Ipv4HostMaySend ctx.host false true false out ∧
  Ipv4Whole out ∧
  (∃ b, Ipv4Encodes out b) ∧
  out.header.protocol.toNat = 1 ∧ out.header.dst = BitVec.ofNat 32 (v4Src orig) ∧
  Icmp4Encodes x out.payload ∧
  Icmp4ErrorFor ctx orig cause x ∧
  match x with
  | .destinationUnreachable _ _ q | .redirect _ _ q | .timeExceeded _ q
  | .parameterProblem _ _ q => Icmp4Quote orig q
  | _ => False

/- RFC text (verbatim):
RFC 1191 4:
  When a router is unable to forward a datagram because it exceeds the
  MTU of the next-hop network and its Don't Fragment bit is set, the
  router is required to return an ICMP Destination Unreachable message
  to the source of the datagram, with the Code indicating
  "fragmentation needed and DF set".  To support the Path MTU Discovery
  technique specified in this memo, the router MUST include the MTU of
  that next-hop network in the low-order 16 bits of the ICMP header
  field that is labelled "unused" in the ICMP specification [7].  The
  high-order 16 bits remain unused, and MUST be set to zero.  Thus, the
  message has the following format:

RFC 1122 3.2.2:
  An ICMP error message MUST NOT be sent as the result of
  receiving:

  *    an ICMP error message, or

  *    a datagram destined to an IP broadcast or IP multicast
       address, or

  *    a datagram sent as a link-layer broadcast, or

  *    a non-initial fragment, or

  *    a datagram whose source address does not define a single
       host -- e.g., a zero address, a loopback address, a
       broadcast address, a multicast address, or a Class E
       address.

  NOTE: THESE RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT
  ELSEWHERE IN THIS DOCUMENT FOR SENDING ICMP ERROR MESSAGES.
-/
/-- A router that discards a datagram because it has DF set and is larger than the
next-hop MTU (`Ipv4MustNotFragment`): "the router is required to return an ICMP
Destination Unreachable message to the source of the datagram, with the Code
indicating "fragmentation needed and DF set"" (RFC 1191 4, which makes RFC 792's
"may return" a requirement for routers that support Path MTU Discovery, the
technique RFC 1191 specifies). `report` is the error datagram and message sent,
or `none`. It must be sent unless the RFC 1122 3.2.2 restrictions forbid it
(including a destination that is a directed broadcast on `ctx.host`), which
"TAKE PRECEDENCE OVER ANY REQUIREMENT ELSEWHERE"; then it must not be. -/
def Ipv4DfDiscardReport (ctx : Icmp4ErrorContext) (a : Ipv4Arrival) (mtu : Nat)
    (report : Option (Ipv4Datagram × Icmp4Message)) : Prop :=
  match report with
  | some (out, x) => Icmp4ErrorResponse ctx a (.fragNeeded mtu) out x
  | none => ¬ V4HeaderTrusted a.octets ∨
      Icmp4ErrorSuppressed ctx.isRouter ctx.srcIsBroadcast a ∨
      ctx.host.directedBroadcast (BitVec.ofNat 32 (v4Dst a.octets))

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).

RFC 1122 3.2.2:
  NOTE: THESE RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT
  ELSEWHERE IN THIS DOCUMENT FOR SENDING ICMP ERROR MESSAGES.
-/
/-- When the reassembly timeout expires (RFC 1122 3.3.2): "the
partially-reassembled datagram MUST be discarded and an ICMP Time Exceeded
message sent to the source host (if fragment zero has been received)". `fs` are
the discarded fragments as they arrived; `report` is the fragment the Time
Exceeded code 1 is about, with the datagram and message sent, or `none`.

The RFC 1122 3.2.2 restrictions "TAKE PRECEDENCE OVER ANY REQUIREMENT
ELSEWHERE": a Time Exceeded about a fragment zero that carries an ICMP error, that
was sent to a broadcast (including a directed broadcast on `ctx.host`) or
multicast address or as a link-layer broadcast, or whose source does not define
a single host, or, at a router, that was sent as a link-layer multicast
(RFC 1812 4.3.2.7), must not be sent (`Icmp4ErrorResponse` includes
`¬ Icmp4ErrorSuppressed` and `¬ ctx.host.directedBroadcast`). So a report is
sent about a received fragment zero, and one must be sent exactly when some
received fragment zero is not forbidden. -/
def Ipv4ReassemblyTimeoutReport (ctx : Icmp4ErrorContext) (fs : List Ipv4Arrival)
    (report : Option (Ipv4Arrival × Ipv4Datagram × Icmp4Message)) : Prop :=
  match report with
  | some (f, out, x) => f ∈ fs ∧ Icmp4ErrorResponse ctx f .reassemblyTimeout out x
  | none =>
    ∀ f ∈ fs, V4HeaderTrusted f.octets → v4FragmentOffset f.octets = 0 → v4MF f.octets = true →
      Icmp4ErrorSuppressed ctx.isRouter ctx.srcIsBroadcast f ∨
      ctx.host.directedBroadcast (BitVec.ofNat 32 (v4Dst f.octets))

/-! ## ICMP receive actions (RFC 792, RFC 1122 3.2.2.x) -/

/- RFC text (verbatim):
RFC 1122 3.2.2:
  If an ICMP message of unknown type is received, it MUST be
  silently discarded.

RFC 1122 3.2.2.1:
  A Destination Unreachable message that is received MUST be
  reported to the transport layer.  The transport layer SHOULD
  use the information appropriately; for example, see Sections
  4.1.3.3, 4.2.3.9, and 4.2.4 below.  A transport protocol
  that has its own mechanism for notifying the sender that a
  port is unreachable (e.g., TCP, which sends RST segments)
  MUST nevertheless accept an ICMP Port Unreachable for the
  same purpose.
-/
/-- What a host does with a received, accepted ICMP message. -/
inductive Icmp4Action where
  | discard
  /-- Pass to the transport protocol named in the quoted header ("the IP protocol
  number MUST be extracted from the original header and used to select the
  appropriate transport protocol entity", RFC 1122 3.2.2). -/
  | toTransport (protocol : Nat) (x : Icmp4Message)
  /-- Pass to the ICMP user interface (Echo Reply, RFC 1122 3.2.2.6). -/
  | toIcmpUser (x : Icmp4Message)
  /-- Internal handling of a reply to an Echo originated by the IP layer,
  exempt from user-interface delivery (RFC 1122 3.2.2.6). -/
  | toIpEcho (x : Icmp4Message)
  /-- Send this reply. -/
  | reply (out : Ipv4Datagram)
  /-- Update routing (Redirect, RFC 1122 3.2.2.2). -/
  | updateRoute (dst gateway : BitVec 32) (hostRedirect : Bool)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1122 3.2.2:
  In those cases where the Internet layer is required to pass an
  ICMP error message to the transport layer, the IP protocol
  number MUST be extracted from the original header and used to
  select the appropriate transport protocol entity to handle the
  error.
-/
/-- The quoted header is complete enough to name the protocol (RFC 1122 3.2.2:
the protocol number is extracted "from the original header"). Without it the
error cannot be delivered and is dropped. -/
def quotedProtocol (q : Bytes) : Option Nat :=
  if q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 then some (v4Protocol q) else none

/- RFC text (verbatim):
RFC 792 Echo or Echo Reply Message:
  Addresses

  The address of the source in an echo message will be the
  destination of the echo reply message.  To form an echo reply
  message, the source and destination addresses are simply reversed,
  the type code changed to 0, and the checksum recomputed.

RFC 792 Echo or Echo Reply Message:
  Description

  The data received in the echo message must be returned in the echo
  reply message.

RFC 792 Echo or Echo Reply Message:
  The identifier and sequence number may be used by the echo sender
  to aid in matching the replies with the echo requests.  For
  example, the identifier might be used like a port in TCP or UDP to
  identify a session, and the sequence number might be incremented
  on each echo request sent.  The echoer returns these same values
  in the echo reply.

RFC 1122 3.2.2.6:
  The IP source address in an ICMP Echo Reply MUST be the same
  as the specific-destination address (defined in Section
  3.2.1.3) of the corresponding ICMP Echo Request message.

RFC 1122 3.2.2.6:
  If a Source Route option is received in an ICMP Echo
  Request, the return route MUST be reversed and used as a
  Source Route option for the Echo Reply message.

RFC 1122 3.2.2.6:
  Data received in an ICMP Echo Request MUST be entirely
  included in the resulting Echo Reply.  However, if sending
  the Echo Reply requires intentional fragmentation that is
  not implemented, the datagram MUST be truncated to maximum
  transmission size (see Section 3.3.3) and sent.
-/
/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  (a)  { 0, 0 }

       This host on this network.  MUST NOT be sent, except as
       a source address as part of an initialization procedure
       by which the host learns its own IP address.

       See also Section 3.3.6 for a non-standard use of {0,0}.

  (b)  { 0, <Host-number> }

       Specified host on this network.  It MUST NOT be sent,
       except as a source address as part of an initialization
       procedure by which the host learns its full IP address.

RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

       Internal host loopback address.  Addresses of this form
       MUST NOT appear outside a host.
-/
/-- The first-hop destination of an IPv4 reply under `ReturnRouteRule`: the
first hop of the reversed completed source route when one is present, else the
request's source address. -/
def v4ReplyTarget (req : Ipv4Datagram) : BitVec 32 :=
  match req.header.options.find? Ipv4Option.isSourceRoute with
  | some (.looseSourceRoute _ route) | some (.strictSourceRoute _ route) =>
    match route.reverse with
    | hop :: _ => hop
    | [] => req.header.src
  | _ => req.header.src

/-- A reply target that RFC 1122 3.2.1.3 forbids sending an IPv4 reply to:
this-network (`0/8`), loopback (`127/8`), broadcast, multicast, or Class E. -/
def v4ReplyTargetForbidden (host : Ipv4HostConfig) (dst : BitVec 32) : Prop :=
  v4IsThisNetwork dst ∨ v4IsLoopback dst ∨ v4IsLimitedBroadcast dst ∨
  host.directedBroadcast dst ∨ v4IsMulticast dst ∨ v4IsClassE dst

/-- The Echo Reply to an Echo: "the source and destination addresses are simply
reversed, the type code changed to 0, and the checksum recomputed"; "The data
received in the echo message must be returned in the echo reply message"; "The
echoer returns these same values" of identifier and sequence. RFC 1122 3.2.2.6:
the reply's source "MUST be the same as the specific-destination address"
(`specific`); "If a Source Route option is received in an ICMP Echo Request, the
return route MUST be reversed and used as a Source Route option for the Echo
Reply message" (the reply then goes to the first hop of the return route, with
pointer 4). "Data received in an ICMP Echo Request MUST be entirely included in
the resulting Echo Reply. However, if sending the Echo Reply requires intentional
fragmentation that is not implemented, the datagram MUST be truncated to maximum
transmission size (see Section 3.3.3) and sent": `emtuS` is `some n` when this host
does not fragment and may send at most `n` octets, `none` when it fragments. -/
def EchoReplyFor (specific : BitVec 32) (emtuS : Option Nat) (req : Ipv4Datagram)
    (out : Ipv4Datagram) : Prop :=
  (∃ b, Ipv4Encodes out b) ∧
  Ipv4Whole out ∧
  out.header.ttl.toNat > 0 ∧
  ¬ v4IsThisNetwork req.header.src ∧ ¬ v4IsThisNetwork out.header.dst ∧
  ¬ v4IsLoopback out.header.dst ∧ ¬ v4IsLimitedBroadcast out.header.dst ∧
  ¬ v4IsMulticast out.header.dst ∧ ¬ v4IsClassE out.header.dst ∧
  ∃ c id sq data data', icmp4Meaning req.payload = some (.echo c id sq data) ∧
    out.header.src = specific ∧ out.header.protocol.toNat = 1 ∧
    Icmp4Encodes (.echoReply 0 id sq data') out.payload ∧
    (match emtuS with
     | none => data' = data
     | some n =>
       if out.header.ihl.toNat * 4 + 8 + data.length ≤ n then data' = data
       else data' <+: data ∧ out.header.totalLength.toNat = n) ∧
    ReturnRouteRule req out

/- RFC text (verbatim):
RFC 792 Timestamp or Timestamp Reply Message:
  Description

  The data received (a timestamp) in the message is returned in the
  reply together with an additional timestamp.  The timestamp is 32
  bits of milliseconds since midnight UT.  One use of these
  timestamps is described by Mills [5].

RFC 1122 3.2.2.8:
  o    The IP source address in an ICMP Timestamp Reply MUST
       be the same as the specific-destination address of the
       corresponding Timestamp Request message.
-/
/-- The Timestamp Reply: addresses reversed, type 14, "The data received (a
timestamp) in the message is returned in the reply together with an additional
timestamp": originate copied, receive and transmit stamped by this host (each a
`TimestampValue`), identifier and sequence returned. Each stamped time is a
standard value of the operator-set clock when it is taken (`receivedClock`,
`transmittedClock`; `StandardTime`, RFC 1122 3.2.2.8(a), (b)). RFC 1122
3.2.2.8: "The IP source address in an ICMP Timestamp Reply MUST be the same as
the specific-destination address of the corresponding Timestamp Request
message"; if a Source-route option is received in an ICMP Timestamp Request,
"the return route MUST be reversed and used as a Source Route option for the
Timestamp Reply message" (`ReturnRouteRule`). -/
def TimestampReplyFor (specific : BitVec 32) (receivedAt transmittedAt : Option Nat)
    (receivedClock transmittedClock : Nat) (req : Ipv4Datagram)
    (out : Ipv4Datagram) : Prop :=
  (∃ b, Ipv4Encodes out b) ∧
  Ipv4Whole out ∧
  out.header.ttl.toNat > 0 ∧
  ¬ v4IsThisNetwork req.header.src ∧ ¬ v4IsThisNetwork out.header.dst ∧
  ¬ v4IsLoopback out.header.dst ∧ ¬ v4IsLimitedBroadcast out.header.dst ∧
  ¬ v4IsMulticast out.header.dst ∧ ¬ v4IsClassE out.header.dst ∧
  StandardTime receivedClock receivedAt ∧ StandardTime transmittedClock transmittedAt ∧
  ∃ c id sq o r t, icmp4Meaning req.payload = some (.timestamp c id sq o r t) ∧
    ∃ r' t', TimestampValue receivedAt r' ∧ TimestampValue transmittedAt t' ∧
      out.header.src = specific ∧ ReturnRouteRule req out ∧
      out.header.protocol.toNat = 1 ∧
      Icmp4Encodes (.timestampReply 0 id sq o r' t') out.payload

/- RFC text (verbatim):
RFC 792 Information Request or Information Reply Message:
  Description

  This message may be sent with the source network in the IP header
  source and destination address fields zero (which means "this"
  network).  The replying IP module should send the reply with the
  addresses fully specified.  This message is a way for a host to
  find out the number of the network it is on.
-/
/-- Fill a zero network number using this interface's classful network number
for the historical Information Reply (RFC 792, Information Request/Reply;
RFC 791 3.2, Addressing). Already specified addresses remain unchanged. -/
def informationReplyDestination (iface source : BitVec 32) : BitVec 32 :=
  let hostRange := if iface.toNat < 2 ^ 31 then 2 ^ 24
                   else if iface.toNat < 3 * 2 ^ 30 then 2 ^ 16 else 2 ^ 8
  if source.toNat < hostRange then
    BitVec.ofNat 32 (iface.toNat / hostRange * hostRange + source.toNat)
  else source

/- RFC text (verbatim):
RFC 1122 3.2.2.6:
  Every host MUST implement an ICMP Echo server function that
  receives Echo Requests and sends corresponding Echo Replies.
  A host SHOULD also implement an application-layer interface
  for sending an Echo Request and receiving an Echo Reply, for
  diagnostic purposes.

RFC 1122 3.2.2.6:
  An ICMP Echo Request destined to an IP broadcast or IP
  multicast address MAY be silently discarded.

RFC 1122 3.2.2.6:
  Echo Reply messages MUST be passed to the ICMP user
  interface, unless the corresponding Echo Request originated
  in the IP layer.

RFC 1122 3.2.2.1:
  A Destination Unreachable message that is received MUST be
  reported to the transport layer.  The transport layer SHOULD
  use the information appropriately; for example, see Sections
  4.1.3.3, 4.2.3.9, and 4.2.4 below.  A transport protocol
  that has its own mechanism for notifying the sender that a
  port is unreachable (e.g., TCP, which sends RST segments)
  MUST nevertheless accept an ICMP Port Unreachable for the
  same purpose.

RFC 6633 3:
  If a Source Quench message is received, the IP layer MAY silently
  discard it.

RFC 6633 3:
  TCP MUST silently discard any received ICMP Source Quench
  messages.

RFC 6633 6:
  If a Source Quench message is received by any other transport-
  protocol instance, it MUST be silently ignored.

RFC 1122 3.2.2.2:
  A host receiving a Redirect message MUST update its routing
  information accordingly.  Every host MUST be prepared to
  accept both Host and Network Redirects and to process them
  as described in Section 3.3.1.2 below.

RFC 1122 3.2.2.2:
  A Redirect message SHOULD be silently discarded if the new
  gateway address it specifies is not on the same connected
  (sub-) net through which the Redirect arrived [INTRO:2,
  Appendix A], or if the source of the Redirect is not the
  current first-hop gateway for the specified destination (see
  Section 3.3.1).

RFC 1122 3.2.2.8:
  A host MAY implement Timestamp and Timestamp Reply.  If they
  are implemented, the following rules MUST be followed.
  o    The ICMP Timestamp server function returns a Timestamp
       Reply to every Timestamp message that is received.  If
       this function is implemented, it SHOULD be designed for
       minimum variability in delay (e.g., implemented in the
       kernel to avoid delay in scheduling a user process).

RFC 1122 3.2.2.7:
  A host SHOULD NOT implement these messages.

RFC 1122 3.2.1.1:
  A datagram whose version number is not 4 MUST be silently
  discarded.
-/
/-- The allowed actions for a received ICMP message `x` in datagram `d`, at a host
whose specific-destination address for `d` is `specific`.

* Echo: "Every host MUST implement an ICMP Echo server function"; "An ICMP Echo
  Request destined to an IP broadcast or IP multicast address MAY be silently
  discarded".
* Echo Reply: "MUST be passed to the ICMP user interface".
* Destination Unreachable, Time Exceeded, Parameter Problem: "MUST be reported
  to the transport layer" (RFC 1122 3.2.2.1, 3.2.2.4, 3.2.2.5), when the quoted header
  names the protocol.
* Source Quench: RFC 6633 3 replaces the RFC 1122 3.2.2.3 report rule: "If a
  Source Quench message is received, the IP layer MAY silently discard it." (RFC 6633 3) So
  discard, or pass it to the transport named in the quote. A transport that gets
  it "MUST silently discard" it (TCP, RFC 6633 3; UDP, DCCP, SCTP, section 5; any
  other transport "MUST be silently ignored", RFC 6633 section 6): it changes no
  transport state.
* Redirect (RFC 1122 3.2.2.2): "MUST update its routing information"; it "SHOULD be silently
  discarded if the new gateway address it specifies is not on the same connected
  (sub-) net through which the Redirect arrived ... or if the source of the
  Redirect is not the current first-hop gateway" (the arrival network and
  current routing table determine this). Codes 0
  and 2 are network redirects, 1 and 3 host redirects; "Every host MUST be
  prepared to accept both Host and Network Redirects".
* Timestamp: "A host MAY implement Timestamp and Timestamp Reply. If they are
  implemented ... returns a Timestamp Reply to every Timestamp message".
  Implementation support is a fixed node setting, not a per-request choice.
* Timestamp Reply: to the ICMP user.
* Information Request / Reply: "A host SHOULD NOT implement these messages":
  discard, or reply with the addresses filled in.
* Unknown type: "MUST be silently discarded".
* A message that breaks a may-reject rule may instead be rejected by the decoder
  (`Icmp4ReceiverContract`). -/
def Icmp4AllowedAction (host : Ipv4HostConfig) (onArrivalNetwork : BitVec 32 → Prop)
    (isCurrentGateway : BitVec 32 → BitVec 32 → Prop) (specific : BitVec 32) (emtuS : Option Nat)
    (receivedAt transmittedAt : Option Nat) (receivedClock transmittedClock : Nat)
    (timestampImplemented : Bool)
    (ipEchoRequests : List (BitVec 16 × BitVec 16 × BitVec 32))
    (d : Ipv4Datagram) (x : Icmp4Message) (act : Icmp4Action) : Prop :=
  let dstIsBroadcastOrMulticast := v4IsLimitedBroadcast d.header.dst ∨
    v4IsZeroBroadcast d.header.dst ∨
    host.directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst
  ((∃ a, host.ownAddress a) → host.ownAddress specific) ∧
  (¬ dstIsBroadcastOrMulticast ∧ ¬ v4IsThisNetwork d.header.dst → specific = d.header.dst) ∧
  icmp4Meaning d.payload = some x ∧
  match x with
  | .echo .. =>
    (∃ out, act = .reply out ∧ Ipv4HostMaySend host false true false out ∧
      ¬ host.directedBroadcast out.header.dst ∧ EchoReplyFor specific emtuS d out) ∨
    (act = .discard ∧ (dstIsBroadcastOrMulticast ∨ v4IsThisNetwork d.header.src ∨
      v4ReplyTargetForbidden host (v4ReplyTarget d)))
  | .echoReply _ id sq _ => act = .toIcmpUser x ∨
    ((id, sq, d.header.src) ∈ ipEchoRequests ∧ act = .toIpEcho x)
  | .destinationUnreachable _ _ q | .timeExceeded _ q
  | .parameterProblem _ _ q =>
    match quotedProtocol q with
    | some p => act = .toTransport p x
    | none => act = .discard
  | .sourceQuench _ q =>
    act = .discard ∨ (∃ p, quotedProtocol q = some p ∧ act = .toTransport p x)
  | .redirect c g q =>
    (c.toNat ≤ 3 ∧ quotedProtocol q ≠ none ∧
      act = .updateRoute (BitVec.ofNat 32 (v4Dst q)) g (c.toNat = 1 ∨ c.toNat = 3)) ∨
    ((¬ onArrivalNetwork g ∨
      ¬ isCurrentGateway (BitVec.ofNat 32 (v4Dst q)) d.header.src) ∧ act = .discard) ∨
    ((quotedProtocol q = none ∨ c.toNat > 3) ∧ act = .discard)
  | .timestamp .. =>
    (timestampImplemented = true ∧ ∃ out, act = .reply out ∧
      Ipv4HostMaySend host false true false out ∧ ¬ host.directedBroadcast out.header.dst ∧
      TimestampReplyFor specific receivedAt transmittedAt receivedClock transmittedClock d out) ∨
    (act = .discard ∧ (timestampImplemented = false ∨ dstIsBroadcastOrMulticast ∨
      v4IsThisNetwork d.header.src ∨ v4ReplyTargetForbidden host (v4ReplyTarget d)))
  | .timestampReply .. => act = .toIcmpUser x
  | .informationRequest _ id sq =>
    act = .discard ∨
    (host.ownAddress specific ∧ ∃ out, act = .reply out ∧ out.header.src = specific ∧
      out.header.dst = informationReplyDestination specific d.header.src ∧
      out.header.protocol.toNat = 1 ∧ out.header.ttl.toNat > 0 ∧
      Ipv4Whole out ∧
      (∃ b, Ipv4Encodes out b) ∧
      Icmp4Encodes (.informationReply 0 id sq) out.payload)
  | .informationReply .. => act = .discard ∨ act = .toIcmpUser x
  | .unknown .. => act = .discard

/-! ## IPsec headers at an IP endpoint

| Requirement | Definition | Source |
| --- | --- | --- |
| AH fixed fields, length and IPv6 alignment | `ahMeaning`, `AhEncodes` | RFC 4302 sections 2.1-2.6 |
| Sender reserved zero; received reserved value retained for ICV | `AhEncodes`, `ahMeaning` | RFC 4302 section 2.3 |
| ESP SPI, sequence and opaque protected body | `espMeaning`, `EspEncodes` | RFC 4303 sections 2.1-2.3 |
| SPI zero forbidden | `ahMeaning`, `espMeaning` | RFC 4302 section 2.4; RFC 4303 section 2.1 |
| ESP trailer length, padding and Next Header | `EspPlaintextEncodes`, `espPlaintextMeaning` | RFC 4303 sections 2.4-2.6 |
| Reassembly before security; no unauthenticated upper delivery | `Ipv6Tail.ipsec`, `Host.IpsecUnfragmented`, `Host.IpsecReceive` | RFC 4302 section 3.4.1; RFC 4303 section 3.4.1 |

An AH length is not an eight-octet IPv6 extension length. ESP's Next Header is
in its protected trailer; a chain walker cannot discover it by reading the first
octet of ESP. SA-selected IV, integrity length, encryption and ICV computation
are inputs from the cryptographic provider, not inferences from these octets.
-/

/- RFC text (verbatim):
RFC 4302 2:
  The protocol header (IPv4, IPv6, or IPv6 Extension) immediately
  preceding the AH header SHALL contain the value 51 in its Protocol
  (IPv4) or Next Header (IPv6, Extension) fields [DH98].  Figure 1
  illustrates the format for AH.

RFC 4302 2.2:
  This 8-bit field specifies the length of AH in 32-bit words (4-byte
  units), minus "2".  Thus, for example, if an integrity algorithm
  yields a 96-bit authentication value, this length field will be "4"
  (3 32-bit word fixed fields plus 3 32-bit words for the ICV, minus
  2).  For IPv6, the total length of the header must be a multiple of
  8-octet units.  (Note that although IPv6 [DH98] characterizes AH as
  an extension header, its length is measured in 32-bit words, not the
  64-bit words used by other IPv6 extension headers.)  See Section 2.6,
  "Integrity Check Value (ICV)", for comments on padding of this field,
  and Section 3.3.3.2.1, "ICV Padding".

RFC 4302 2.3:
  This 16-bit field is reserved for future use.  It MUST be set to
  "zero" by the sender, and it SHOULD be ignored by the recipient.
  (Note that the value is included in the ICV calculation, but is
  otherwise ignored by the recipient.)
-/
structure AhPacket where
  nextHeader : BitVec 8
  reserved : BitVec 16
  spi : BitVec 32
  sequence : BitVec 32
  /-- Includes explicit alignment padding; its size is selected by the SA. -/
  integrity : Bytes
  payload : Bytes
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4302 2.2:
  This 8-bit field specifies the length of AH in 32-bit words (4-byte
  units), minus "2".  Thus, for example, if an integrity algorithm
  yields a 96-bit authentication value, this length field will be "4"
  (3 32-bit word fixed fields plus 3 32-bit words for the ICV, minus
  2).  For IPv6, the total length of the header must be a multiple of
  8-octet units.  (Note that although IPv6 [DH98] characterizes AH as
  an extension header, its length is measured in 32-bit words, not the
  64-bit words used by other IPv6 extension headers.)  See Section 2.6,
  "Integrity Check Value (ICV)", for comments on padding of this field,
  and Section 3.3.3.2.1, "ICV Padding".

RFC 4302 2.3:
  This 16-bit field is reserved for future use.  It MUST be set to
  "zero" by the sender, and it SHOULD be ignored by the recipient.
  (Note that the value is included in the ICV calculation, but is
  otherwise ignored by the recipient.)

RFC 4302 2.4:
  The SPI is an arbitrary 32-bit value that is used by a receiver to
  identify the SA to which an incoming packet is bound.  For a unicast
  SA, the SPI can be used by itself to specify an SA, or it may be used
  in conjunction with the IPsec protocol type (in this case AH).
  Because for unicast SAs the SPI value is generated by the receiver,
  whether the value is sufficient to identify an SA by itself or
  whether it must be used in conjunction with the IPsec protocol value
  is a local matter.  The SPI field is mandatory, and this mechanism
  for mapping inbound traffic to unicast SAs described above MUST be
  supported by all AH implementations.
-/
/-- RFC 4302 sections 2.2-2.6. Reserved bits are not a structural rejection:
they are ignored semantically but remain covered by integrity verification. -/
def ahMeaning (ipv6 : Bool) (b : Bytes) : Option AhPacket :=
  let size := (byteAt b 1 + 2) * 4
  if b.length ≥ 12 ∧ size ≥ 12 ∧ size ≤ b.length ∧ be32 b 4 ≠ 0 ∧
      (ipv6 = true → size % 8 = 0) then
    some ⟨BitVec.ofNat 8 (byteAt b 0), BitVec.ofNat 16 (be16 b 2),
      BitVec.ofNat 32 (be32 b 4), BitVec.ofNat 32 (be32 b 8),
      slice b 12 (size - 12), b.drop size⟩
  else none

/- RFC text (verbatim):
RFC 4302 2.2:
  This 8-bit field specifies the length of AH in 32-bit words (4-byte
  units), minus "2".  Thus, for example, if an integrity algorithm
  yields a 96-bit authentication value, this length field will be "4"
  (3 32-bit word fixed fields plus 3 32-bit words for the ICV, minus
  2).  For IPv6, the total length of the header must be a multiple of
  8-octet units.  (Note that although IPv6 [DH98] characterizes AH as
  an extension header, its length is measured in 32-bit words, not the
  64-bit words used by other IPv6 extension headers.)  See Section 2.6,
  "Integrity Check Value (ICV)", for comments on padding of this field,
  and Section 3.3.3.2.1, "ICV Padding".

RFC 4302 2.3:
  This 16-bit field is reserved for future use.  It MUST be set to
  "zero" by the sender, and it SHOULD be ignored by the recipient.
  (Note that the value is included in the ICV calculation, but is
  otherwise ignored by the recipient.)
-/
def AhEncodes (ipv6 : Bool) (p : AhPacket) (b : Bytes) : Prop :=
  ahMeaning ipv6 b = some p ∧ p.reserved.toNat = 0 ∧
  p.spi.toNat ≥ 256 ∧
  b = [UInt8.ofNat p.nextHeader.toNat, UInt8.ofNat ((12 + p.integrity.length) / 4 - 2), 0, 0] ++
    natBytes 4 p.spi.toNat ++ natBytes 4 p.sequence.toNat ++ p.integrity ++ p.payload

/- RFC text (verbatim):
RFC 4303 2:
  The (outer) protocol header (IPv4, IPv6, or Extension) that
  immediately precedes the ESP header SHALL contain the value 50 in its
  Protocol (IPv4) or Next Header (IPv6, Extension) field (see IANA web
  page at http://www.iana.org/assignments/protocol-numbers).  Figure 1
  illustrates the top-level format of an ESP packet.  The packet begins
  with two 4-byte fields (Security Parameters Index (SPI) and Sequence
  Number).  Following these fields is the Payload Data, which has
  substructure that depends on the choice of encryption algorithm and
  mode, and on the use of TFC padding, which is examined in more detail
  later.  Following the Payload Data are Padding and Pad Length fields,
  and the Next Header field.  The optional Integrity Check Value (ICV)
  field completes the packet.
-/
structure EspPacket where
  spi : BitVec 32
  sequence : BitVec 32
  /-- SA-dependent IV, ciphertext, padding/trailer and integrity tag. -/
  sealed : Bytes
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4303 2.1:
  The SPI is an arbitrary 32-bit value that is used by a receiver to
  identify the SA to which an incoming packet is bound.  The SPI field
  is mandatory.

RFC 4303 2.2:
  This unsigned 32-bit field contains a counter value that increases by
  one for each packet sent, i.e., a per-SA packet sequence number.  For
  a unicast SA or a single-sender multicast SA, the sender MUST
  increment this field for every transmitted packet.  Sharing an SA
  among multiple senders is permitted, though generally not
  recommended.  ESP provides no means of synchronizing packet counters
  among multiple senders or meaningfully managing a receiver packet
  counter and window in the context of multiple senders.  Thus, for a
  multi-sender SA, the anti-replay features of ESP are not available
  (see Sections 3.3.3 and 3.4.3.)
-/
/-- Only the eight-octet fixed header is inspectable without the SA. The SA
provider must additionally check its IV, ciphertext and tag lengths. -/
def espMeaning (b : Bytes) : Option EspPacket :=
  if b.length ≥ 8 ∧ be32 b 0 ≠ 0 then
    some ⟨BitVec.ofNat 32 (be32 b 0), BitVec.ofNat 32 (be32 b 4), b.drop 8⟩
  else none

/- RFC text (verbatim):
RFC 4303 2:
  The (outer) protocol header (IPv4, IPv6, or Extension) that
  immediately precedes the ESP header SHALL contain the value 50 in its
  Protocol (IPv4) or Next Header (IPv6, Extension) field (see IANA web
  page at http://www.iana.org/assignments/protocol-numbers).  Figure 1
  illustrates the top-level format of an ESP packet.  The packet begins
  with two 4-byte fields (Security Parameters Index (SPI) and Sequence
  Number).  Following these fields is the Payload Data, which has
  substructure that depends on the choice of encryption algorithm and
  mode, and on the use of TFC padding, which is examined in more detail
  later.  Following the Payload Data are Padding and Pad Length fields,
  and the Next Header field.  The optional Integrity Check Value (ICV)
  field completes the packet.
-/
def EspEncodes (p : EspPacket) (b : Bytes) : Prop :=
  espMeaning b = some p ∧ p.spi.toNat ≥ 256 ∧ p.sealed.length ≥ 2 ∧
  b = natBytes 4 p.spi.toNat ++ natBytes 4 p.sequence.toNat ++ p.sealed

/- RFC text (verbatim):
RFC 4303 2:
  The (transmitted) ESP trailer consists of the Padding, Pad Length,
  and Next Header fields.  Additional, implicit ESP trailer data (which
  is not transmitted) is included in the integrity computation, as
  described below.

RFC 4303 2.5:
  The Pad Length field indicates the number of pad bytes immediately
  preceding it in the Padding field.  The range of valid values is 0 to
  255, where a value of zero indicates that no Padding bytes are
  present.  As noted above, this does not include any TFC padding
  bytes.  The Pad Length field is mandatory.
-/
structure EspPlaintext where
  payload : Bytes
  padding : Bytes
  nextHeader : BitVec 8
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4303 2.5:
  The Pad Length field indicates the number of pad bytes immediately
  preceding it in the Padding field.  The range of valid values is 0 to
  255, where a value of zero indicates that no Padding bytes are
  present.  As noted above, this does not include any TFC padding
  bytes.  The Pad Length field is mandatory.

RFC 4303 2.6:
  The Next Header is a mandatory, 8-bit field that identifies the type
  of data contained in the Payload Data field, e.g., an IPv4 or IPv6
  packet, or a next layer header and data.  The value of this field is
  chosen from the set of IP Protocol Numbers defined on the web page of
  the IANA, e.g., a value of 4 indicates IPv4, a value of 41 indicates
  IPv6, and a value of 6 indicates TCP.
-/
/-- Applies after successful SA processing has separated IV and tag and opened
the protected body (RFC 4303 sections 2.4-2.6, 3.4.3). Next Header 59 is a dummy
packet to discard, not a transport delivery (section 2.6). -/
def espPlaintextMeaning (b : Bytes) : Option EspPlaintext :=
  let padding := byteAt b (b.length - 2)
  if b.length ≥ 2 ∧ padding + 2 ≤ b.length then
    some ⟨b.take (b.length - padding - 2),
      slice b (b.length - padding - 2) padding, BitVec.ofNat 8 (byteAt b (b.length - 1))⟩
  else none

/- RFC text (verbatim):
RFC 4303 2.4:
  o If an encryption algorithm is employed that requires the
    plaintext to be a multiple of some number of bytes, e.g.,
    the block size of a block cipher, the Padding field is used
    to fill the plaintext (consisting of the Payload Data,
    Padding, Pad Length, and Next Header fields) to the size
    required by the algorithm.
-/
/-- The encryption transform specifies any algorithm-specific padding. Without
such a convention RFC 4303 section 2.4 requires 1,2,...,Pad Length. Block
alignment excludes IV; ICV alignment includes it (section 2.4). The next-layer
header is aligned to four/eight octets for IPv4/IPv6 (section 2.3). -/
def EspPlaintextEncodes (ipv6 : Bool) (ivLength blockSize : Nat) (defaultPadding : Bool)
    (p : EspPlaintext) (b : Bytes) : Prop :=
  espPlaintextMeaning b = some p ∧ p.padding.length ≤ 255 ∧ blockSize > 0 ∧
  b.length % blockSize = 0 ∧ (ivLength + b.length) % 4 = 0 ∧
  (8 + ivLength) % (if ipv6 then 8 else 4) = 0 ∧
  (defaultPadding = true →
    p.padding = (List.range p.padding.length).map (fun i => UInt8.ofNat (i + 1))) ∧
  b = p.payload ++ p.padding ++ [UInt8.ofNat p.padding.length, UInt8.ofNat p.nextHeader.toNat]

/- RFC text (verbatim):
RFC 4302 2.2:
  This 8-bit field specifies the length of AH in 32-bit words (4-byte
  units), minus "2".  Thus, for example, if an integrity algorithm
  yields a 96-bit authentication value, this length field will be "4"
  (3 32-bit word fixed fields plus 3 32-bit words for the ICV, minus
  2).  For IPv6, the total length of the header must be a multiple of
  8-octet units.  (Note that although IPv6 [DH98] characterizes AH as
  an extension header, its length is measured in 32-bit words, not the
  64-bit words used by other IPv6 extension headers.)  See Section 2.6,
  "Integrity Check Value (ICV)", for comments on padding of this field,
  and Section 3.3.3.2.1, "ICV Padding".

RFC 4303 2:
  The (outer) protocol header (IPv4, IPv6, or Extension) that
  immediately precedes the ESP header SHALL contain the value 50 in its
  Protocol (IPv4) or Next Header (IPv6, Extension) field (see IANA web
  page at http://www.iana.org/assignments/protocol-numbers).  Figure 1
  illustrates the top-level format of an ESP packet.  The packet begins
  with two 4-byte fields (Security Parameters Index (SPI) and Sequence
  Number).  Following these fields is the Payload Data, which has
  substructure that depends on the choice of encryption algorithm and
  mode, and on the use of TFC padding, which is examined in more detail
  later.  Following the Payload Data are Padding and Pad Length fields,
  and the Next Header field.  The optional Integrity Check Value (ICV)
  field completes the packet.
-/
/-- Structural codecs cannot be implemented by always failing. Integrity, SA
policy, replay checks and sequence generation are host rules of their own
(`Host.IpsecReceive`, `Host.IpsecSend`, `Host.IpsecServiceContract`). -/
structure IpsecHeaderContract
    (ahDecode : Bool → Bytes → Option AhPacket) (ahEncode : Bool → AhPacket → Option Bytes)
    (espDecode : Bytes → Option EspPacket) (espEncode : EspPacket → Option Bytes) : Prop where
  ah_decode : ∀ v b, ahDecode v b = ahMeaning v b
  ah_encode : ∀ v p b, ahEncode v p = some b → AhEncodes v p b
  ah_complete : ∀ v p, (∃ b, AhEncodes v p b) → ∃ b, ahEncode v p = some b
  esp_decode : ∀ b, espDecode b = espMeaning b
  esp_encode : ∀ p b, espEncode p = some b → EspEncodes p b
  esp_complete : ∀ p, (∃ b, EspEncodes p b) → ∃ b, espEncode p = some b

/-! # Part 3. IPv6 (RFC 8200, RFC 5095, RFC 7112) -/

/-! ## IPv6 header layout (RFC 8200 section 3)

Offsets: 0 Version (4 bits) / Traffic Class (8 bits) / Flow Label (20 bits),
4 Payload Length, 6 Next Header, 7 Hop Limit, 8 Source Address, 24 Destination
Address; 40 octets in all. -/

/- RFC text (verbatim):
RFC 8200 3:
  Version             4-bit Internet Protocol version number = 6.
-/
def v6Version (b : Bytes) : Nat := byteAt b 0 / 16
/- RFC text (verbatim):
RFC 8200 3:
  Traffic Class       8-bit Traffic Class field.  See Section 7.
-/
def v6TrafficClass (b : Bytes) : Nat := (be16 b 0 / 16) % 256
/- RFC text (verbatim):
RFC 8200 3:
  Flow Label          20-bit flow label.  See Section 6.
-/
def v6FlowLabel (b : Bytes) : Nat := be32 b 0 % 2 ^ 20
/- RFC text (verbatim):
RFC 8200 3:
  Payload Length      16-bit unsigned integer.  Length of the IPv6
                      payload, i.e., the rest of the packet
                      following this IPv6 header, in octets.  (Note
                      that any extension headers (see Section 4)
                      present are considered part of the payload,
                      i.e., included in the length count.)
-/
def v6PayloadLength (b : Bytes) : Nat := be16 b 4
/- RFC text (verbatim):
RFC 8200 3:
  Next Header         8-bit selector.  Identifies the type of header
                      immediately following the IPv6 header.  Uses
                      the same values as the IPv4 Protocol field
                      [IANA-PN].
-/
def v6NextHeader (b : Bytes) : Nat := byteAt b 6
/- RFC text (verbatim):
RFC 8200 3:
  Hop Limit           8-bit unsigned integer.  Decremented by 1 by
                      each node that forwards the packet.  When
                      forwarding, the packet is discarded if Hop
                      Limit was zero when received or is decremented
                      to zero.  A node that is the destination of a
                      packet should not discard a packet with Hop
                      Limit equal to zero; it should process the
                      packet normally.
-/
def v6HopLimit (b : Bytes) : Nat := byteAt b 7
/- RFC text (verbatim):
RFC 8200 3:
  Source Address      128-bit address of the originator of the
                      packet.  See [RFC4291].
-/
def v6Src (b : Bytes) : Nat := beNat b 8 16
/- RFC text (verbatim):
RFC 8200 3:
  Destination Address 128-bit address of the intended recipient of
                      the packet (possibly not the ultimate
                      recipient, if a Routing header is present).
                      See [RFC4291] and Section 4.4.
-/
def v6Dst (b : Bytes) : Nat := beNat b 24 16

/- RFC text (verbatim):
RFC 2675 3:
  If a node that understands the Jumbo Payload option receives a packet
  whose IPv6 header carries a Payload Length of zero and a Next Header
  value of zero (meaning that a Hop-by-Hop Options header follows), and
  whose link-layer framing indicates the presence of octets beyond the
  IPv6 header, the node must proceed to process the Hop-by-Hop Options
  header in order to determine the actual length of the payload from
  the Jumbo Payload option.
-/
/- RFC text (verbatim):
RFC 2675 2:
  Opt Data Len          8-bit value 4.

  Jumbo Payload Length  32-bit unsigned integer.  Length of the IPv6
                        packet in octets, excluding the IPv6 header
                        but including the Hop-by-Hop Options header
                        and any other extension headers present.
                        Must be greater than 65,535.
-/
/-- Locate the first Jumbo Payload field inside a bounded Hop-by-Hop options
area, requiring `Opt Data Len = 4` (RFC 2675 section 2) so malformed options
never read past their declared length. The ordinary option walk still checks
errors and actions in wire order. -/
def findJumboPayload (pos : Nat) : Bytes → Option (Nat × Nat)
  | [] => none
  | t :: rest =>
    if t.toNat = 0 then findJumboPayload (pos + 1) rest
    else match rest with
      | [] => none
      | len :: data =>
        if len.toNat > data.length then none
        else if t.toNat = 194 then
          if len.toNat = 4 then some (pos, be32 data 0) else none
        else findJumboPayload (pos + 2 + len.toNat) (data.drop len.toNat)
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/- RFC text (verbatim):
RFC 2675 2:
  Opt Data Len          8-bit value 4.

  Jumbo Payload Length  32-bit unsigned integer.  Length of the IPv6
                        packet in octets, excluding the IPv6 header
                        but including the Hop-by-Hop Options header
                        and any other extension headers present.
                        Must be greater than 65,535.
-/
def v6JumboField (b : Bytes) : Option (Nat × Nat) :=
  if v6NextHeader b = 0 ∧ b.length ≥ 48 + 8 * byteAt b 41 then
    findJumboPayload 42 (slice b 42 (6 + 8 * byteAt b 41))
  else none

/- RFC text (verbatim):
RFC 2675 2:
  Opt Data Len          8-bit value 4.

  Jumbo Payload Length  32-bit unsigned integer.  Length of the IPv6
                        packet in octets, excluding the IPv6 header
                        but including the Hop-by-Hop Options header
                        and any other extension headers present.
                        Must be greater than 65,535.

RFC 2675 3:
  Nodes that understand the Jumbo Payload option are required to detect
  a number of possible format errors, and if the erroneous packet was
  not destined to a multicast address, report the error by sending an
  ICMP Parameter Problem message [ICMPv6] to the packet's source.   The
  following list of errors specifies the values to be used in the Code
  and Pointer fields of the Parameter Problem message:

RFC 2675 3:
  error: IPv6 Payload Length != 0 and
         Jumbo Payload option present

RFC 2675 3:
  error: Jumbo Payload option present and
         Fragment header present
-/
/-- The Jumbo Payload field when it is a valid length. RFC 2675 3 (and 2): the Jumbo
Payload Length is less than or equal to 65,535 is an error, so such a field
declares no length for the packet. -/
def v6ValidJumboField (b : Bytes) : Option (Nat × Nat) :=
  (v6JumboField b).filter (fun j => 65535 < j.2)

/- RFC text (verbatim):
RFC 8200 3:
  Payload Length      16-bit unsigned integer.  Length of the IPv6
                      payload, i.e., the rest of the packet
                      following this IPv6 header, in octets.  (Note
                      that any extension headers (see Section 4)
                      present are considered part of the payload,
                      i.e., included in the length count.)

RFC 2675 2:
  Opt Data Len          8-bit value 4.

  Jumbo Payload Length  32-bit unsigned integer.  Length of the IPv6
                        packet in octets, excluding the IPv6 header
                        but including the Hop-by-Hop Options header
                        and any other extension headers present.
                        Must be greater than 65,535.
-/
def v6PacketPayloadLength (b : Bytes) : Nat :=
  if v6PayloadLength b = 0 then ((v6ValidJumboField b).map Prod.snd).getD 0 else v6PayloadLength b

/- RFC text (verbatim):
RFC 4291 2.7:
  binary 11111111 at the start of the address identifies the address
  as being a multicast address.
-/
/-- Multicast addresses: high-order octet 0xFF (RFC 4291 section 2.7, which RFC
8200 section 3 cites for addresses). -/
def v6IsMulticast (a : Nat) : Bool := a / 2 ^ 120 = 255

/- RFC text (verbatim):
RFC 8200 4:
  Extension headers are numbered from IANA IP Protocol Numbers
  [IANA-PN], the same values used for IPv4 and IPv6.  When processing a
  sequence of Next Header values in a packet, the first one that is not
  an extension header [IANA-EH] indicates that the next item in the
  packet is the corresponding upper-layer header.  A special "No Next
  Header" value is used if there is no upper-layer header.
-/
/-- Next Header values for the extension headers defined in RFC 8200, and No Next
Header. -/
def nhHopByHop : Nat := 0
/- RFC text (verbatim):
RFC 8200 4:
  Extension headers are numbered from IANA IP Protocol Numbers
  [IANA-PN], the same values used for IPv4 and IPv6.  When processing a
  sequence of Next Header values in a packet, the first one that is not
  an extension header [IANA-EH] indicates that the next item in the
  packet is the corresponding upper-layer header.  A special "No Next
  Header" value is used if there is no upper-layer header.
-/
def nhRouting : Nat := 43
/- RFC text (verbatim):
RFC 8200 4.5:
  The Fragment header is used by an IPv6 source to send a packet larger
  than would fit in the path MTU to its destination.  (Note: unlike
  IPv4, fragmentation in IPv6 is performed only by source nodes, not by
  routers along a packet's delivery path -- see Section 5.)  The
  Fragment header is identified by a Next Header value of 44 in the
  immediately preceding header and has the following format:
-/
def nhFragment : Nat := 44
/- RFC text (verbatim):
RFC 8200 4:
  Extension headers are numbered from IANA IP Protocol Numbers
  [IANA-PN], the same values used for IPv4 and IPv6.  When processing a
  sequence of Next Header values in a packet, the first one that is not
  an extension header [IANA-EH] indicates that the next item in the
  packet is the corresponding upper-layer header.  A special "No Next
  Header" value is used if there is no upper-layer header.
-/
def nhDestination : Nat := 60
/- RFC text (verbatim):
RFC 8200 4.7:
  The value 59 in the Next Header field of an IPv6 header or any
  extension header indicates that there is nothing following that
  header.  If the Payload Length field of the IPv6 header indicates the
  presence of octets past the end of a header whose Next Header field
  contains 59, those octets must be ignored and passed on unchanged if
  the packet is forwarded.
-/
def nhNoNext : Nat := 59
/- RFC text (verbatim):
RFC 4443 2.1:
  Every ICMPv6 message is preceded by an IPv6 header and zero or more
  IPv6 extension headers.  The ICMPv6 header is identified by a Next
  Header value of 58 in the immediately preceding header.  (This is
  different from the value used to identify ICMP for IPv4.)
-/
def nhIcmpv6 : Nat := 58
/- RFC text (verbatim):
RFC 4302 2:
  The protocol header (IPv4, IPv6, or IPv6 Extension) immediately
  preceding the AH header SHALL contain the value 51 in its Protocol
  (IPv4) or Next Header (IPv6, Extension) fields [DH98].  Figure 1
  illustrates the format for AH.
-/
/-- Authentication Header (RFC 4302). -/
def nhAuth : Nat := 51

/- RFC text (verbatim):
RFC 8200 4.5:
  (3)  Extension headers, if any, and the Upper-Layer header.  These
       headers must be in the first fragment.  Note: This restricts
       the size of the headers through the Upper-Layer header to the
       MTU of the path to the packet's destinations(s).

RFC 8200 4.5:
  o  If the first fragment does not include all headers through an
     Upper-Layer header, then that fragment should be discarded and
     an ICMP Parameter Problem, Code 3, message should be sent to
     the source of the fragment, with the Pointer field set to zero.
  o  If any of the fragments being reassembled overlap with any
     other fragments being reassembled for the same packet,
     reassembly of that packet must be abandoned and all the
     fragments that have been received for that packet must be
     discarded, and no ICMP error messages should be sent.
-/
/-- What a node recognizes beyond this spec's fixed content. -/
structure Ipv6Config where
  /-- Option types recognized besides Pad1 (0) and PadN (1). -/
  recognizesOption : Nat → Bool
  /-- Upper-layer Next Header values the node handles (e.g. 6, 17, 58). -/
  recognizesUpper : Nat → Bool
  /-- Header length supplied by the defining protocol for protocols outside this
  spec. Known headers are measured from their bytes by `upperHeaderSize`, so
  this setting cannot bypass their first-fragment requirement (RFC 8200 4.5). -/
  upperHeaderLen : Nat → Nat

/- RFC text (verbatim):
RFC 8200 4.5:
  (3)  Extension headers, if any, and the Upper-Layer header.  These
       headers must be in the first fragment.  Note: This restricts
       the size of the headers through the Upper-Layer header to the
       MTU of the path to the packet's destinations(s).

RFC 7112 5:
  When a host fragments an IPv6 datagram, it MUST include the entire
  IPv6 Header Chain in the First Fragment.

RFC 9293 3.1:
  Data Offset (DOffset):  4 bits
-/
/-- Whole upper-layer header length for RFC 8200 4.5 and RFC 7112 section 5.
TCP includes its options (RFC 9293 3.1 Data Offset), UDP has eight octets
(RFC 768 Format), ICMPv6 has its complete fixed fields (RFC 4443 3 and 4),
and ESP includes SPI and sequence number (RFC 4303 2). Encapsulated IPv4/IPv6
headers use RFC 791 3.1 and RFC 8200 3. Other protocol lengths are supplied by
their defining specification; a zero length cannot stand for a present header. -/
def upperHeaderSize (cfg : Ipv6Config) (nh : Nat) (b : Bytes) : Nat :=
  if nh = 6 then max 20 (4 * (byteAt b 12 / 16))
  else if nh = 17 ∨ nh = 50 then 8
  else if nh = 58 then
    if byteAt b 0 = 1 ∨ byteAt b 0 = 2 ∨ byteAt b 0 = 3 ∨ byteAt b 0 = 4 ∨
       byteAt b 0 = 128 ∨ byteAt b 0 = 129 then 8 else max 4 (cfg.upperHeaderLen nh)
  else if nh = 4 then max 20 (4 * (byteAt b 0 % 16))
  else if nh = 41 then 40
  else max 1 (cfg.upperHeaderLen nh)

/-! ## IPv6 errors -/

/- RFC text (verbatim):
RFC 8200 3:
  Version             4-bit Internet Protocol version number = 6.

RFC 8200 4.2:
  The PadN option is used to insert two or more octets of padding
  into the Options area of a header.  For N octets of padding, the
  Opt Data Len field contains the value N-2, and the Option Data
  consists of N-2 zero-valued octets.

RFC 8200 4:
  If, as a result of processing a header, the destination node is
  required to proceed to the next header but the Next Header value in
  the current header is unrecognized by the node, it should discard the
  packet and send an ICMP Parameter Problem message to the source of
  the packet, with an ICMP Code value of 1 ("unrecognized Next Header
  type encountered") and the ICMP Pointer field containing the offset
  of the unrecognized value within the original packet.  The same
  action should be taken if a node encounters a Next Header value of
  zero in any header other than an IPv6 header.

RFC 7112 5:
  A host that receives a First Fragment that does not satisfy the
  above-stated requirement SHOULD discard the packet and SHOULD send an
  ICMPv6 error message to the source address of the offending packet
  (subject to the rules for ICMPv6 errors specified in [RFC4443]).
  However, for backwards compatibility, implementations MAY include a
  configuration option that allows such fragments to be accepted.
-/
/-- Every reason an IPv6 packet may or must be rejected. Pointers are octet
offsets from the start of the packet, as ICMPv6 Parameter Problem carries them
(RFC 4443 3.4). -/
inductive Ipv6Error where
  /-- Fewer than 40 octets, or fewer than 40 + Payload Length. -/
  | truncated
  /-- Version is not 6 (RFC 8200 3: "4-bit Internet Protocol version number = 6"). -/
  | badVersion
  /-- An extension header runs past the payload. Parameter Problem code 0 at its
  Hdr Ext Len (or, when not even that is present, at the Next Header field that
  named it). -/
  | extOverrun (ptr : Nat)
  /-- An option runs past its header. Code 0 at its Opt Data Len, or at its
  Option Type when the header ends before the length octet. -/
  | optionOverrun (ptr : Nat)
  /-- An unrecognized option whose action bits are not 00 (RFC 8200 4.2). -/
  | optionUnrecognized (ptr : Nat) (action : Nat)
  /-- PadN data not all zero ("the Option Data consists of N-2 zero-valued
  octets", a sender rule). May-reject; code 0 at the octet. -/
  | padNonzero (ptr : Nat)
  /-- Next Header 0 in a header other than the IPv6 header (RFC 8200 4: "The same
  action should be taken if a node encounters a Next Header value of zero in any
  header other than an IPv6 header"). Code 1 at that field. -/
  | hopByHopMisplaced (ptr : Nat)
  /-- Unrecognized Routing Type with Segments Left non-zero (RFC 8200 4.4, RFC
  5095 3). Code 0 at the Routing Type. -/
  | routingUnrecognized (ptr : Nat)
  /-- Unrecognized Next Header (RFC 8200 4). Code 1 at that field. -/
  | nextHeaderUnrecognized (ptr : Nat)
  /-- M = 1 and a fragment length that is not a multiple of 8 (RFC 8200 4.5).
  Code 0 at the Payload Length field (offset 4). -/
  | fragmentMisaligned
  /-- The reassembled Payload Length would exceed 65,535 (RFC 8200 4.5). Code 0
  at the Fragment Offset field. -/
  | fragmentTooLong (ptr : Nat)
  /-- First fragment without the whole header chain (RFC 8200 4.5, RFC 7112 5:
  "SHOULD discard ... MAY include a configuration option that allows such
  fragments to be accepted"). May-reject; code 3, pointer 0. -/
  | firstFragmentIncomplete
  /-- AH/ESP cannot supply their mandatory fixed fields or AH length/alignment.
  Security failures are discarded, not passed to an ordinary upper protocol. -/
  | ipsecMalformed (ptr : Nat)
  /-- Sender alignment or Router Alert placement violation. -/
  | optionFormat (ptr : Nat)
  /-- RFC 2675 section 3: missing/invalid Jumbo field, nonzero base Payload
  Length with Jumbo, or any Fragment header with Jumbo Payload. -/
  | jumboMalformed (ptr : Nat)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4443 3.4:
  Description

  If an IPv6 node processing a packet finds a problem with a field in
  the IPv6 header or extension headers such that it cannot complete
  processing the packet, it MUST discard the packet and SHOULD
  originate an ICMPv6 Parameter Problem message to the packet's source,
  indicating the type and location of the problem.
-/
def Ipv6Error.mandatory : Ipv6Error → Bool
  | .padNonzero _ => false
  | .firstFragmentIncomplete => false
  | .optionFormat _ => false
  | _ => true

/- RFC text (verbatim):
RFC 4443 3.4:
  Description

  If an IPv6 node processing a packet finds a problem with a field in
  the IPv6 header or extension headers such that it cannot complete
  processing the packet, it MUST discard the packet and SHOULD
  originate an ICMPv6 Parameter Problem message to the packet's source,
  indicating the type and location of the problem.
-/
def Ipv6Error.report : Ipv6Error → ErrorReport
  | .extOverrun p => .parameterProblem 0 p
  | .optionOverrun p => .parameterProblem 0 p
  | .optionUnrecognized p a => if a ≥ 2 then .parameterProblem 2 p else .silent
  | .padNonzero p => .parameterProblem 0 p
  | .hopByHopMisplaced p => .parameterProblem 1 p
  | .routingUnrecognized p => .parameterProblem 0 p
  | .nextHeaderUnrecognized p => .parameterProblem 1 p
  | .fragmentMisaligned => .parameterProblem 0 4
  | .fragmentTooLong p => .parameterProblem 0 p
  | .firstFragmentIncomplete => .parameterProblem 3 0
  | .optionFormat p => .parameterProblem 0 p
  | .jumboMalformed p => .parameterProblem 0 p
  | _ => .silent

/- RFC text (verbatim):
RFC 8200 4.2:
  01 - discard the packet.

  10 - discard the packet and, regardless of whether or not the
       packet's Destination Address was a multicast address, send an
       ICMP Parameter Problem, Code 2, message to the packet's
       Source Address, pointing to the unrecognized Option Type.

RFC 8200 4.2:
  11 - discard the packet and, only if the packet's Destination
       Address was not a multicast address, send an ICMP Parameter
       Problem, Code 2, message to the packet's Source Address,
       pointing to the unrecognized Option Type.

RFC 8200 4.4:
  If Segments Left is non-zero, the node must discard the packet and
  send an ICMP Parameter Problem, Code 0, message to the packet's
  Source Address, pointing to the unrecognized Routing Type.

RFC 4443 2.4:
  NOTE: THE RESTRICTIONS UNDER (e) AND (f) ABOVE TAKE PRECEDENCE OVER
  ANY REQUIREMENT ELSEWHERE IN THIS DOCUMENT FOR ORIGINATING ICMP ERROR
  MESSAGES.
-/
/-- Allowed reports. The option action bits make the ICMPv6 message part of the
required action: 10 "regardless of whether or not the packet's Destination
Address was a multicast address, send an ICMP Parameter Problem, Code 2", 11
"only if the packet's Destination Address was not a multicast address" (RFC 8200
4.2); action 01 sends nothing. Unrecognized Routing Type with Segments Left
non-zero: "must discard the packet and send" (RFC 8200 4.4). Every other report
is a SHOULD (RFC 8200 4, 4.5; RFC 4443 3.4) and may be omitted. All are subject to
the rate limit and the restrictions of RFC 4443 2.4 (e), (f), which "TAKE
PRECEDENCE" (`Icmp6ErrorForbidden`, `Icmp6RateLimited`). -/
def Ipv6Error.AllowedReport (dstMulticast : Bool) (e : Ipv6Error) (r : ErrorReport) : Prop :=
  match e with
  | .optionUnrecognized _ 2 => r = e.report
  | .optionUnrecognized _ 3 => if dstMulticast then r = .silent else r = e.report
  | .optionUnrecognized _ _ => r = .silent
  | .routingUnrecognized _ => if dstMulticast then r = .silent else r = e.report
  | .jumboMalformed _ => if dstMulticast then r = .silent else r = e.report
  | _ => r = .silent ∨ r = e.report

/-! ## IPv6 options (RFC 8200 4.2) -/

/-!
| Requirement | Definition | Source |
| --- | --- | --- |
| Router Alert lengths, copied flag, alignment | `decodeIpv4Option`, `walkOptions` | RFC 2113 section 2.1; RFC 2711 section 2.1 |
| At most one IPv6 Router Alert per Hop-by-Hop header | `Ipv6Encodes` | RFC 2711 section 2.1 |
| Hosts/final recipients and unknown values ignore Router Alert | `Ipv4RouterAlertAction`, `Ipv6RouterAlertAction` | RFC 2113 section 2.2; RFC 2711 section 2.2 |
| Jumbo type, length, alignment, zero base length | `walkOptions` | RFC 2675 sections 2-3 |
| Zero base length requires Jumbo in Hop-by-Hop | `ipv6Walk` | RFC 2675 section 3 |
| Jumbo payload length governs actual packet bounds | `v6PacketPayloadLength` | RFC 2675 section 3 |
| Jumbo and Fragment cannot coexist | `walkChain`, `Ipv6Split` | RFC 2675 section 3 |
| Jumbo errors report exact pointers, except multicast | `Ipv6Error.AllowedReport` | RFC 2675 section 3 |
| UDP zero length and actual checksum length | `ipv6ReceivedPseudoHeader`, `Ipv6UdpDefaultSendChecksum` | RFC 2675 section 4 |
| TCP MSS and urgent-pointer adaptations | `JumboTcpMssSent`, `JumboTcpMssReceived`, `JumboTcpUrgentSend`, `jumboTcpUrgentReceived` | RFC 2675 section 5 |
-/

/- RFC text (verbatim):
RFC 2711 2.2:
  The option indicates that the contents of the datagram may be
  interesting to the router.  The router's interest and the actions
  taken by employing Router Alert MUST be specified in the RFC of the
  protocol that mandates or allows the use of Router Alert.

RFC 2711 2.2:
  Routers that recognize the option will examine datagrams carrying it
  more closely to determine whether or not further processing is
  necessary.  The router only needs to parse the packet in sufficient
  detail to decide whether the packet contains something of interest.
  The value field can be used by an implementation to speed processing
  of the datagram within the transit router.
-/
/-- RFC 2711 section 2.2: the final recipient ignores Router Alert, as does a
transit router that does not recognize its value. The interested protocol owns
the subsequent inspection; its definition mandates Router Alert origination
(section 3). Section 4.0 lets a transit router limit the option's use "by rate
or other means" (a MAY); that limit is not stated here. -/
def Ipv6RouterAlertAction (finalDestination recognizesValue : Bool) (inspect : Bool) : Prop :=
  inspect = (!finalDestination && recognizesValue)

/- RFC text (verbatim):
RFC 2711 2.1:
  The router alert option has the following format:

RFC 2675 2:
  The Jumbo Payload option is carried in an IPv6 Hop-by-Hop Options
  header, immediately following the IPv6 header.  This option has an
  alignment requirement of 4n + 2.  (See [IPv6, Section 4.2] for
  discussion of option alignment.)  The option has the following
  format:

RFC 2675 2:
  Opt Data Len          8-bit value 4.

  Jumbo Payload Length  32-bit unsigned integer.  Length of the IPv6
                        packet in octets, excluding the IPv6 header
                        but including the Hop-by-Hop Options header
                        and any other extension headers present.
                        Must be greater than 65,535.
-/
/-- RFC 2711 section 3: every RSVP packet (IP protocol 46) carries Router
Alert value one in Hop-by-Hop Options. Other using protocols specify their own
value and inclusion requirements; unknown values remain receivable. -/
inductive Ipv6Option where
  /-- Type 0, one octet, no length or data. -/
  | pad1
  /-- Type 1; Opt Data Len = data length (N - 2 for N octets of padding). -/
  | padN (data : Bytes)
  /-- RFC 2711 section 2.1: type 5, length two, network-order value. -/
  | routerAlert (value : BitVec 16)
  /-- RFC 2675 section 2: type 194, length four, payload length above 65535. -/
  | jumboPayload (length : BitVec 32)
  /-- Any other type the node recognizes or skips (action 00), with its data. -/
  | other (type : Nat) (data : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2711 3.0:
  All IPv6 datagrams containing an RSVP message MUST contain this
  option within the IPv6 Hop-by-Hop Options Header of such datagrams.
-/
def Ipv6RouterAlertRequired (protocol : Nat) (options : List Ipv6Option) : Prop :=
  protocol = 46 → Ipv6Option.routerAlert (BitVec.ofNat 16 1) ∈ options

/- RFC text (verbatim):
RFC 8200 4.2:
  1 - Option Data may change en route

  The three high-order bits described above are to be treated as part
  of the Option Type, not independent of the Option Type.  That is, a
  particular option is identified by a full 8-bit Option Type, not just
  the low-order 5 bits of an Option Type.

RFC 8200 4.2:
  The Option Type identifiers are internally encoded such that their
  highest-order 2 bits specify the action that must be taken if the
  processing IPv6 node does not recognize the Option Type:
-/
/-- The action an unrecognized option type demands: its two high-order bits. -/
def optionAction (type : Nat) : Nat := type / 64

/- RFC text (verbatim):
RFC 8200 4.2:
  The third-highest-order bit of the Option Type specifies whether or
  not the Option Data of that option can change en route to the
  packet's final destination.  When an Authentication header is present
  in the packet, for any option whose data may change en route, its
  entire Option Data field must be treated as zero-valued octets when
  computing or verifying the packet's authenticating value.
-/
/-- "The third-highest-order bit of the Option Type specifies whether or not the
Option Data of that option can change en route". -/
def optionMayChange (type : Nat) : Bool := (type / 32) % 2 = 1

/- RFC text (verbatim):
RFC 8200 4.2:
  The PadN option is used to insert two or more octets of padding
  into the Options area of a header.  For N octets of padding, the
  Opt Data Len field contains the value N-2, and the Option Data
  consists of N-2 zero-valued octets.

RFC 8200 4.2:
  The third-highest-order bit of the Option Type specifies whether or
  not the Option Data of that option can change en route to the
  packet's final destination.  When an Authentication header is present
  in the packet, for any option whose data may change en route, its
  entire Option Data field must be treated as zero-valued octets when
  computing or verifying the packet's authenticating value.

RFC 8200 4.2:
  The sequence of options within a header must be processed strictly in
  the order they appear in the header; a receiver must not, for
  example, scan through the header looking for a particular kind of
  option and process that option prior to processing all preceding
  ones.
-/
/-- Result of processing an options area in order. -/
structure OptionsWalk where
  options : List Ipv6Option
  /-- May-reject errors met (PadN data not zero). -/
  soft : List Ipv6Error
  /-- The error that stops processing, if any. -/
  stop : Option Ipv6Error
  deriving Repr

/- RFC text (verbatim):
RFC 8200 4:
  At the destination node, normal demultiplexing on the Next Header
  field of the IPv6 header invokes the module to process the first
  extension header, or the upper-layer header if no extension header is
  present.  The contents and semantics of each extension header
  determine whether or not to proceed to the next header.  Therefore,
  extension headers must be processed strictly in the order they appear
  in the packet; a receiver must not, for example, scan through a
  packet looking for a particular kind of extension header and process
  that header prior to processing all preceding ones.
-/
/-- Process the options area `l` whose first octet is at packet offset `pos`,
"strictly in the order they appear". -/
def walkOptions (cfg : Ipv6Config) (hopByHop : Bool) (headerStart basePayloadLength pos : Nat) :
    Bytes → OptionsWalk
  | [] => { options := [], soft := [], stop := none }
  | t :: rest =>
    if t.toNat = 0 then
      let r := walkOptions cfg hopByHop headerStart basePayloadLength (pos + 1) rest
      { r with options := .pad1 :: r.options }
    else
      match rest with
      | [] => { options := [], soft := [], stop := some (.optionOverrun pos) }
      | len :: data =>
        if len.toNat > data.length then
          { options := [], soft := [], stop := some (.optionOverrun (pos + 1)) }
        else
          let d := data.take len.toNat
          let r := walkOptions cfg hopByHop headerStart basePayloadLength
            (pos + 2 + len.toNat) (data.drop len.toNat)
          if t.toNat = 1 then
            let bad := (List.range d.length).filter (fun k => byteAt d k ≠ 0)
            { r with options := .padN d :: r.options,
                     soft := bad.map (fun k => Ipv6Error.padNonzero (pos + 2 + k)) ++ r.soft }
          else if t.toNat = 5 ∧ hopByHop then
            if len.toNat ≠ 2 then
              { options := [], soft := [], stop := some (.optionOverrun (pos + 1)) }
            else { r with
              options := .routerAlert (BitVec.ofNat 16 (be16 d 0)) :: r.options
              soft := (if (pos - headerStart) % 2 ≠ 0 then [.optionFormat pos] else []) ++ r.soft }
          else if t.toNat = 194 then
            if ¬ hopByHop then
              { options := [], soft := [], stop := some (.optionUnrecognized pos 3) }
            else if len.toNat ≠ 4 then
              { options := [], soft := [], stop := some (.optionOverrun (pos + 1)) }
            else if basePayloadLength ≠ 0 then
              { options := [], soft := [], stop := some (.jumboMalformed pos) }
            else if be32 d 0 ≤ 65535 then
              { options := [], soft := [], stop := some (.jumboMalformed (pos + 2)) }
            else { r with
              options := .jumboPayload (BitVec.ofNat 32 (be32 d 0)) :: r.options
              soft := (if (pos - headerStart) % 4 ≠ 2 then [.optionFormat pos] else []) ++ r.soft }
          else if cfg.recognizesOption t.toNat ∨ optionAction t.toNat = 0 then
            { r with options := .other t.toNat d :: r.options }
          else
            { options := [], soft := [],
              stop := some (.optionUnrecognized pos (optionAction t.toNat)) }
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/-! ## IPv6 extension headers (RFC 8200 4.3-4.7) -/

/- RFC text (verbatim):
RFC 8200 4.5:
  Reserved            8-bit reserved field.  Initialized to zero for
                      transmission; ignored on reception.
-/
inductive Ipv6Ext where
  /-- Next Header 0: Hdr Ext Len in 8-octet units not counting the first 8; the
  options fill the rest. -/
  | hopByHop (options : List Ipv6Option)
  /-- Next Header 60. -/
  | destination (options : List Ipv6Option)
  /-- Next Header 43: Routing Type, Segments Left, type-specific data. -/
  | routing (routingType segmentsLeft : Nat) (data : Bytes)
  /-- Next Header 44: Fragment Offset (13 bits, 8-octet units), M, Identification
  (32 bits). The 8-bit Reserved and 2-bit Res fields are "Initialized to zero
  for transmission; ignored on reception", so they are not part of the meaning. -/
  | fragment (offset : Nat) (more : Bool) (ident : BitVec 32)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 8200 4:
  Each extension header is an integer multiple of 8 octets long, in
  order to retain 8-octet alignment for subsequent headers.  Multi-
  octet fields within each extension header are aligned on their
  natural boundaries, i.e., fields of width n octets are placed at an
  integer multiple of n octets from the start of the header, for n = 1,
  2, 4, or 8.

RFC 8200 4:
  As illustrated in these examples, an IPv6 packet may carry zero, one,
  or more extension headers, each identified by the Next Header field
  of the preceding header:
-/
structure Ipv6ExtEntry where
  /-- Packet offset of the header's first octet. -/
  pos : Nat
  ext : Ipv6Ext
  /-- The header's own Next Header field. -/
  nextHeader : Nat
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 8200 4.7:
  The value 59 in the Next Header field of an IPv6 header or any
  extension header indicates that there is nothing following that
  header.  If the Payload Length field of the IPv6 header indicates the
  presence of octets past the end of a header whose Next Header field
  contains 59, those octets must be ignored and passed on unchanged if
  the packet is forwarded.
-/
/-- Where the header chain ends. -/
inductive Ipv6Tail where
  /-- An upper-layer header of this protocol starts at `offset`. -/
  | upper (protocol : Nat) (offset : Nat)
  /-- AH or ESP requires SA processing before any protected content is used.
  The chain resumes only after successful security processing
  (`Host.IpsecReceive`). -/
  | ipsec (protocol : Nat) (offset : Nat)
  /-- No Next Header: "those octets must be ignored and passed on unchanged if the
  packet is forwarded" (RFC 8200 4.7). -/
  | noNext (offset : Nat)
  /-- A fragment (not an atomic fragment): the octets from `offset` are a fragment
  of the Fragmentable Part, held for reassembly. -/
  | fragmentData (offset : Nat)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 8200 4:
  At the destination node, normal demultiplexing on the Next Header
  field of the IPv6 header invokes the module to process the first
  extension header, or the upper-layer header if no extension header is
  present.  The contents and semantics of each extension header
  determine whether or not to proceed to the next header.  Therefore,
  extension headers must be processed strictly in the order they appear
  in the packet; a receiver must not, for example, scan through a
  packet looking for a particular kind of extension header and process
  that header prior to processing all preceding ones.

RFC 8200 4:
  If, as a result of processing a header, the destination node is
  required to proceed to the next header but the Next Header value in
  the current header is unrecognized by the node, it should discard the
  packet and send an ICMP Parameter Problem message to the source of
  the packet, with an ICMP Code value of 1 ("unrecognized Next Header
  type encountered") and the ICMP Pointer field containing the offset
  of the unrecognized value within the original packet.  The same
  action should be taken if a node encounters a Next Header value of
  zero in any header other than an IPv6 header.
-/
structure ChainWalk where
  exts : List Ipv6ExtEntry
  soft : List Ipv6Error
  /-- The chain's end, or the errors that stop processing at one point (more than
  one when one header breaks several rules at once). -/
  result : Except (List Ipv6Error) Ipv6Tail
  deriving Repr

/- RFC text (verbatim):
RFC 8200 4.3:
  Hdr Ext Len         8-bit unsigned integer.  Length of the
                      Hop-by-Hop Options header in 8-octet units,
                      not including the first 8 octets.

RFC 4302 2.2:
  This 8-bit field specifies the length of AH in 32-bit words (4-byte
  units), minus "2".  Thus, for example, if an integrity algorithm
  yields a 96-bit authentication value, this length field will be "4"
  (3 32-bit word fixed fields plus 3 32-bit words for the ICV, minus
  2).  For IPv6, the total length of the header must be a multiple of
  8-octet units.  (Note that although IPv6 [DH98] characterizes AH as
  an extension header, its length is measured in 32-bit words, not the
  64-bit words used by other IPv6 extension headers.)  See Section 2.6,
  "Integrity Check Value (ICV)", for comments on padding of this field,
  and Section 3.3.3.2.1, "ICV Padding".
-/
/-- Length in octets of an extension header with this Next Header value whose
Hdr Ext Len (second octet) is `len`: 8 + 8 * len for Hop-by-Hop, Routing and
Destination Options (RFC 8200 4.3, 4.4, 4.6: "in 8-octet units, not including the
first 8 octets"); 8 for the Fragment header (4.5); (len + 2) * 4 for the
Authentication Header (RFC 4302 2.2, "in 32-bit words ... minus 2"). -/
def extSize (nh len : Nat) : Nat :=
  if nh = nhFragment then 8
  else if nh = nhAuth then (len + 2) * 4
  else 8 + 8 * len

theorem extSize_pos (nh len : Nat) : 0 < extSize nh len := by
  unfold extSize
  split
  · omega
  · split <;> omega

/- RFC text (verbatim):
RFC 8200 4.2:
  The third-highest-order bit of the Option Type specifies whether or
  not the Option Data of that option can change en route to the
  packet's final destination.  When an Authentication header is present
  in the packet, for any option whose data may change en route, its
  entire Option Data field must be treated as zero-valued octets when
  computing or verifying the packet's authenticating value.

RFC 4302 3.3.3.1.2.2:
  IPv6 options in the Hop-by-Hop and Destination Extension Headers
  contain a bit that indicates whether the option might change
  (unpredictably) during transit.  For any option for which contents
  may change en-route, the entire "Option Data" field must be treated
  as zero-valued octets when computing or verifying the ICV.  The
  Option Type and Opt Data Len are included in the ICV calculation.
  All options for which the bit indicates immutability are included in
  the ICV calculation.  See the IPv6 specification [DH98] for more
  information.
-/
/-- An options area as AH authenticates it (RFC 8200 4.2: "for any option whose
data may change en route, its entire Option Data field must be treated as
zero-valued octets when computing or verifying the packet's authenticating
value" (RFC 8200 4.2; RFC 4302 3.3.3.1.2.2: "The Option Type and Opt Data Len are included
in the ICV calculation"). Pad1 is one octet; every other option keeps its type
and length, and its data becomes zeros when `optionMayChange` holds. The
length is unchanged, including for a truncated last option. -/
def zeroMutableOptionData : Bytes → Bytes
  | [] => []
  | [t] => [t]
  | t :: len :: rest =>
    if t.toNat = 0 then t :: zeroMutableOptionData (len :: rest)
    else
      t :: len :: ((if optionMayChange t.toNat then List.replicate (min len.toNat rest.length) 0
        else rest.take len.toNat) ++ zeroMutableOptionData (rest.drop len.toNat))
termination_by l => l.length
decreasing_by all_goals (simp only [List.length_cons, List.length_drop]; omega)

/- RFC text (verbatim):
RFC 4302 3.3.3.1.2.2:
  IPv6 options in the Hop-by-Hop and Destination Extension Headers
  contain a bit that indicates whether the option might change
  (unpredictably) during transit.  For any option for which contents
  may change en-route, the entire "Option Data" field must be treated
  as zero-valued octets when computing or verifying the ICV.  The
  Option Type and Opt Data Len are included in the ICV calculation.
  All options for which the bit indicates immutability are included in
  the ICV calculation.  See the IPv6 specification [DH98] for more
  information.
-/
/-- The extension headers from Next Header `nh` at the start of `l`, with the
data of every option that may change en route set to zeros in each Hop-by-Hop
and Destination Options header (RFC 4302 3.3.3.1.2.2). Routing headers are
kept as they are; masking stops at the first other header, which for an AH
packet is the AH itself. -/
def zeroMutableExtOptions (nh : Nat) (l : Bytes) : Bytes :=
  if (nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting) ∧ 2 ≤ l.length then
    let size := extSize nh (l.getD 1 0).toNat
    let ext := l.take size
    (if nh = nhRouting then ext else ext.take 2 ++ zeroMutableOptionData (ext.drop 2)) ++
      zeroMutableExtOptions (l.getD 0 0).toNat (l.drop size)
  else l
termination_by l.length
decreasing_by
  have := extSize_pos nh (l.getD 1 0).toNat
  simp only [List.length_drop]; omega

/- RFC text (verbatim):
RFC 4302 3.3.3.1.1.1:
  Mutable (zeroed prior to ICV calculation)
          Differentiated Services Code Point (DSCP)
             (6 bits, see RFC 2474 [NBBB98])
          Explicit Congestion Notification (ECN)
             (2 bits, see RFC 3168 [RFB01])
          Flags
          Fragment Offset
          Time to Live (TTL)
          Header Checksum

RFC 4302 3.3.3.1.1.2:
  For IPv4 (unlike IPv6), there is no mechanism for tagging options as
  mutable in transit.  Hence the IPv4 options are explicitly listed in
  Appendix A and classified as immutable, mutable but predictable, or
  mutable.  For IPv4, the entire option is viewed as a unit; so even
  though the type and length fields within most options are immutable
  in transit, if an option is classified as mutable, the entire option
  is zeroed for ICV computation purposes.
-/
/-- The IPv6 base header as AH computes and verifies its ICV (RFC 4302
3.3.3.1.2.1). "Mutable (zeroed prior to ICV calculation)": DSCP and ECN (the
Traffic Class, the low four bits of octet 0 and the high four of octet 1),
Flow Label (the rest of octet 1, and octets 2 and 3) and Hop Limit (octet 7).
Version, Payload Length, Next Header, Source Address and Destination Address
are immutable and kept. With a Routing header the Destination Address is
"mutable but predictable": at the receiver it already holds the final
destination, the value the sender predicted, so it is kept too. -/
def ahZeroIpv6Base (h : Bytes) : Bytes :=
  h.mapIdx fun i b =>
    if i = 0 then b &&& 0xF0 else if i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7 then 0 else b

/- RFC text (verbatim):
RFC 8200 4.2:
  The third-highest-order bit of the Option Type specifies whether or
  not the Option Data of that option can change en route to the
  packet's final destination.  When an Authentication header is present
  in the packet, for any option whose data may change en route, its
  entire Option Data field must be treated as zero-valued octets when
  computing or verifying the packet's authenticating value.

RFC 4302 3.3.3.1.2.2:
  IPv6 options in the Hop-by-Hop and Destination Extension Headers
  contain a bit that indicates whether the option might change
  (unpredictably) during transit.  For any option for which contents
  may change en-route, the entire "Option Data" field must be treated
  as zero-valued octets when computing or verifying the ICV.  The
  Option Type and Opt Data Len are included in the ICV calculation.
  All options for which the bit indicates immutability are included in
  the ICV calculation.  See the IPv6 specification [DH98] for more
  information.
-/
/-- An IPv6 packet, or its header chain, as AH computes and verifies its ICV
(RFC 4302 3.3.3.1): the mutable base fields zeroed (`ahZeroIpv6Base`,
3.3.3.1.2.1) and the data of every option that may change en route zeroed
(`zeroMutableExtOptions`; RFC 8200 4.2, RFC 4302 3.3.3.1.2.2). The chain starts
at the base header's Next Header field. -/
def ahZeroMutable6 (p : Bytes) : Bytes :=
  ahZeroIpv6Base (p.take 40) ++ zeroMutableExtOptions (p.getD 6 0).toNat (p.drop 40)

/- RFC text (verbatim):
RFC 4302 A1:
             Opt.
  Copy Class  #   Name                       Reference
  ---- ----- ---  -------------------------  --------
  IMMUTABLE -- included in ICV calculation
    0   0     0   End of Options List        [RFC791]
    0   0     1   No Operation               [RFC791]
    1   0     2   Security                   [RFC1108] (historic but
                                             in use)
    1   0     5   Extended Security          [RFC1108] (historic but
                                             in use)
    1   0     6   Commercial Security
    1   0    20   Router Alert               [RFC2113]
    1   0    21   Sender Directed Multi-     [RFC1770]
                  Destination Delivery
  MUTABLE -- zeroed
    1   0      3  Loose Source Route         [RFC791]
    0   2      4  Time Stamp                 [RFC791]
    0   0      7  Record Route               [RFC791]
    1   0      9  Strict Source Route        [RFC791]
    0   2     18  Traceroute                 [RFC1393]

RFC 4302 3.3.3.1:
  As a new extension header or IPv4 option is created, it will be
  defined in its own RFC and SHOULD include (in the Security
  Considerations section) directions for how it should be handled when
  calculating the AH ICV.  If the IP (v4 or v6) implementation
  encounters an extension header that it does not recognize, it will
  discard the packet and send an ICMP message.  IPsec will never see
  the packet.  If the IPsec implementation encounters an IPv4 option
  that it does not recognize, it should zero the whole option, using
  the second byte of the option as the length.  IPv6 options (in
  Destination Extension Headers or the Hop-by-Hop Extension Header)
  contain a flag indicating mutability, which determines appropriate
  processing for such options.
-/
/-- RFC 4302 Appendix A1, "IMMUTABLE -- included in ICV calculation": End of
Options List (0), No Operation (1), Security (130), Extended Security (133),
Commercial Security (134), Router Alert (148) and Sender Directed
Multi-Destination Delivery (149). Every other option type is zeroed: those the
appendix lists as mutable or as experimental and superseded, and any the
implementation does not recognize (3.3.3.1: "it should zero the whole
option"). -/
def ipv4OptionImmutable (t : Nat) : Bool :=
  t == 0 || t == 1 || t == 130 || t == 133 || t == 134 || t == 148 || t == 149

/- RFC text (verbatim):
RFC 4302 3.3.3.1.1.2:
  For IPv4 (unlike IPv6), there is no mechanism for tagging options as
  mutable in transit.  Hence the IPv4 options are explicitly listed in
  Appendix A and classified as immutable, mutable but predictable, or
  mutable.  For IPv4, the entire option is viewed as a unit; so even
  though the type and length fields within most options are immutable
  in transit, if an option is classified as mutable, the entire option
  is zeroed for ICV computation purposes.

RFC 4302 3.3.3.1:
  As a new extension header or IPv4 option is created, it will be
  defined in its own RFC and SHOULD include (in the Security
  Considerations section) directions for how it should be handled when
  calculating the AH ICV.  If the IP (v4 or v6) implementation
  encounters an extension header that it does not recognize, it will
  discard the packet and send an ICMP message.  IPsec will never see
  the packet.  If the IPsec implementation encounters an IPv4 option
  that it does not recognize, it should zero the whole option, using
  the second byte of the option as the length.  IPv6 options (in
  Destination Extension Headers or the Hop-by-Hop Extension Header)
  contain a flag indicating mutability, which determines appropriate
  processing for such options.
-/
/-- An IPv4 options area as AH computes and verifies its ICV (RFC 4302
3.3.3.1.1.2: "if an option is classified as mutable, the entire option is
zeroed for ICV computation purposes"; RFC 4302 3.3.3.1: "using the second byte of the
option as the length"). No Operation is one octet. End of Options List ends
the options: the octets after it are header padding, kept as they are. A
length below two still covers the type and length octets. The length of the
area is unchanged. -/
def zeroMutableIpv4Options : Bytes → Bytes
  | [] => []
  | t :: rest =>
    if t.toNat = 0 then t :: rest
    else if t.toNat = 1 then t :: zeroMutableIpv4Options rest
    else
      let n := max 2 (rest.getD 0 0).toNat
      let option := (t :: rest).take n
      (if ipv4OptionImmutable t.toNat then option else List.replicate option.length 0) ++
        zeroMutableIpv4Options (rest.drop (n - 1))
termination_by l => l.length
decreasing_by all_goals (simp only [List.length_cons, List.length_drop]; omega)

/- RFC text (verbatim):
RFC 4302 3.3.3.1.1.1:
  Mutable (zeroed prior to ICV calculation)
          Differentiated Services Code Point (DSCP)
             (6 bits, see RFC 2474 [NBBB98])
          Explicit Congestion Notification (ECN)
             (2 bits, see RFC 3168 [RFB01])
          Flags
          Fragment Offset
          Time to Live (TTL)
          Header Checksum

RFC 4302 3.3.3.1.1.2:
  For IPv4 (unlike IPv6), there is no mechanism for tagging options as
  mutable in transit.  Hence the IPv4 options are explicitly listed in
  Appendix A and classified as immutable, mutable but predictable, or
  mutable.  For IPv4, the entire option is viewed as a unit; so even
  though the type and length fields within most options are immutable
  in transit, if an option is classified as mutable, the entire option
  is zeroed for ICV computation purposes.
-/
/-- The IPv4 base header as AH computes and verifies its ICV (RFC 4302
3.3.3.1.1.1). "Mutable (zeroed prior to ICV calculation)": DSCP and ECN
(octet 1), Flags and Fragment Offset (octets 6 and 7), Time to Live (octet 8)
and Header Checksum (octets 10 and 11). Version, IHL, Total Length,
Identification, Protocol, Source Address and Destination Address are immutable
and kept. With loose or strict source routing the Destination Address is
"mutable but predictable": at the receiver it already holds the final
destination, the value the sender predicted, so it is kept too. -/
def ahZeroIpv4Base (h : Bytes) : Bytes :=
  h.mapIdx fun i b => if i = 1 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 10 ∨ i = 11 then 0 else b

/- RFC text (verbatim):
RFC 4302 3.3.3.1.1.2:
  For IPv4 (unlike IPv6), there is no mechanism for tagging options as
  mutable in transit.  Hence the IPv4 options are explicitly listed in
  Appendix A and classified as immutable, mutable but predictable, or
  mutable.  For IPv4, the entire option is viewed as a unit; so even
  though the type and length fields within most options are immutable
  in transit, if an option is classified as mutable, the entire option
  is zeroed for ICV computation purposes.

RFC 4302 3.3.3.1.1.1:
  Mutable (zeroed prior to ICV calculation)
          Differentiated Services Code Point (DSCP)
             (6 bits, see RFC 2474 [NBBB98])
          Explicit Congestion Notification (ECN)
             (2 bits, see RFC 3168 [RFB01])
          Flags
          Fragment Offset
          Time to Live (TTL)
          Header Checksum
-/
/-- An IPv4 datagram, or its header, as AH computes and verifies its ICV (RFC
4302 3.3.3.1.1): the mutable base fields zeroed (`ahZeroIpv4Base`) and every
mutable option zeroed whole (`zeroMutableIpv4Options`). The options run from
octet 20 to the end of the header (IHL 32-bit words); the octets after the
header are kept. -/
def ahZeroMutable4 (p : Bytes) : Bytes :=
  let size := max 20 ((p.getD 0 0).toNat % 16 * 4)
  ahZeroIpv4Base (p.take 20) ++ zeroMutableIpv4Options ((p.take size).drop 20) ++ p.drop size

/- RFC text (verbatim):
RFC 4302 3.3.3.1:
  If a field may be modified during transit, the value of the field is
  set to zero for purposes of the ICV computation.  If a field is
  mutable, but its value at the (IPsec) receiver is predictable, then
  that value is inserted into the field for purposes of the ICV
  calculation.  The Integrity Check Value field is also set to zero in
  preparation for this computation.  Note that by replacing each
  field's value with zero, rather than omitting the field, alignment is
  preserved for the ICV calculation.  Also, the zero-fill approach
  ensures that the length of the fields that are so handled cannot be
  changed during transit, even though their contents are not explicitly
  covered by the ICV.
-/
/-- An IP packet, or its header, with every field that may change in transit
zeroed, as AH computes and verifies its ICV (RFC 4302 3.3.3.1: "If a field may
be modified during transit, the value of the field is set to zero for purposes
of the ICV computation"). -/
def ahZeroMutable (ipv6 : Bool) (p : Bytes) : Bytes :=
  if ipv6 then ahZeroMutable6 p else ahZeroMutable4 p

/- RFC text (verbatim):
RFC 4302 A2:
  Note that on the receive side, the IP implementation could leave a
  Fragmentation Extension Header in place when it does re-assembly.  If
  this happens, then when AH receives the packet, before doing ICV
  processing, AH MUST "remove" (or skip over) this header and change
  the previous header's "Next Header" field to be the "Next Header"
  field in the Fragmentation Extension Header.
-/
/-- The extension headers from Next Header `nh` at the start of `l`, with the
first atomic Fragment header removed (RFC 4302 A2, send side: “the IP
implementation could give the IPsec code a packet with a Fragmentation
Extension Header with Offset of 0 (first fragment) and a More Fragments Flag of
0 (last fragment). If this happens, then before doing ICV processing, AH MUST
first "remove" (or skip over) this header and change the previous header's
"Next Header" field to be the "Next Header" field in the Fragmentation
Extension Header.” RFC 4302 A2). The walk passes Hop-by-Hop, Destination Options and Routing
headers and stops at any other header. The result is the Next Header value for
the header before `l` and the chain. A Fragment header with a non-zero offset
or the M flag set is kept. -/
def skipAtomicFragmentExt (nh : Nat) (l : Bytes) : Nat × Bytes :=
  if nh = nhFragment ∧ 8 ≤ l.length ∧ be16 l 2 / 8 = 0 ∧ be16 l 2 % 2 = 0 then
    (byteAt l 0, l.drop 8)
  else if (nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting) ∧ 2 ≤ l.length then
    let rest := skipAtomicFragmentExt (byteAt l 0) (l.drop (extSize nh (byteAt l 1)))
    (nh, (l.take (extSize nh (byteAt l 1))).set 0 (UInt8.ofNat rest.1) ++ rest.2)
  else (nh, l)
termination_by l.length
decreasing_by
  have := extSize_pos nh (byteAt l 1)
  simp only [List.length_drop]; omega

/- RFC text (verbatim):
RFC 8200 4.5:
  The Payload Length of the reassembled packet is computed from
  the length of the Per-Fragment headers and the length and
  offset of the last fragment.  For example, a formula for
  computing the Payload Length of the reassembled original packet
  is:
-/
/-- An IPv6 header chain with its atomic Fragment header removed
(`skipAtomicFragmentExt`, RFC 4302 A2). The base header's Next Header becomes
the value the walk returns, and its Payload Length loses the eight octets of
the removed header, the value the receiver computes after reassembly (RFC 8200
4.5: "The Payload Length of the reassembled packet is computed from the length
of the Per-Fragment headers and the length and offset of the last fragment"). -/
def skipAtomicFragment6 (p : Bytes) : Bytes :=
  let chain := skipAtomicFragmentExt (byteAt p 6) (p.drop 40)
  let length := be16 p 4 - ((p.drop 40).length - chain.2.length)
  (((p.take 40).set 4 (UInt8.ofNat (length / 256))).set 5 (UInt8.ofNat length)).set 6
    (UInt8.ofNat chain.1) ++ chain.2

/- RFC text (verbatim):
RFC 791 3.1:
  If the address in destination address field has been reached and
  the pointer is not greater than the length, the next address in
  the source route replaces the address in the destination address
  field, and the recorded route address replaces the source
  address just used, and pointer is increased by four.

RFC 791 3.1:
  A route data is composed of a series of internet addresses.
  Each internet address is 32 bits or 4 octets.  If the pointer is
  greater than the length, the source route is empty (and the
  recorded route full) and the routing is to be based on the
  destination address field.
-/
/-- The final destination of the first source route in an IPv4 options area:
the last address of its route data. Each hop puts the next route address in
the destination address field (RFC 791 3.1, Loose and Strict Source and Record
Route: it "replaces the address in the destination address field"), so when
the route is used up, "the source route is empty (and the recorded route full)
and the routing is to be based on the destination address field", which then
holds the last route address. The route data starts
at option octet 3; the option needs room for one address. No Operation is one
octet, and End of Options List ends the options. -/
def sourceRouteFinal : Bytes → Option Bytes
  | [] => none
  | t :: rest =>
    if t.toNat = 0 then none
    else if t.toNat = 1 then sourceRouteFinal rest
    else
      let n := max 2 (rest.getD 0 0).toNat
      if (t.toNat = 131 ∨ t.toNat = 137) ∧ 7 ≤ n ∧ n ≤ rest.length + 1 then
        some (((t :: rest).take n).drop (n - 4))
      else sourceRouteFinal (rest.drop (n - 1))
termination_by l => l.length
decreasing_by all_goals (simp only [List.length_cons, List.length_drop]; omega)

/- RFC text (verbatim):
RFC 4302 3.3.3.1:
  If a field may be modified during transit, the value of the field is
  set to zero for purposes of the ICV computation.  If a field is
  mutable, but its value at the (IPsec) receiver is predictable, then
  that value is inserted into the field for purposes of the ICV
  calculation.  The Integrity Check Value field is also set to zero in
  preparation for this computation.  Note that by replacing each
  field's value with zero, rather than omitting the field, alignment is
  preserved for the ICV calculation.  Also, the zero-fill approach
  ensures that the length of the fields that are so handled cannot be
  changed during transit, even though their contents are not explicitly
  covered by the ICV.
-/
/-- An IPv4 header with its mutable but predictable field set to its value at
the receiver (RFC 4302 3.3.3.1: "If a field is mutable, but its value at the
(IPsec) receiver is predictable, then that value is inserted into the field for
purposes of the ICV calculation" (RFC 4302 3.3.3.1); RFC 4302 3.3.3.1.1.1: "Mutable but predictable"
"Destination Address (with loose or strict source routing)"). With a source
route the Destination Address becomes the route's final destination
(`sourceRouteFinal`). The source route option itself is mutable and zeroed
(`ipv4OptionImmutable`). -/
def ahPredict4 (p : Bytes) : Bytes :=
  match sourceRouteFinal ((p.take (max 20 (byteAt p 0 % 16 * 4))).drop 20) with
  | some final => p.take 16 ++ final ++ p.drop 20
  | none => p

/- RFC text (verbatim):
RFC 4302 A2:
  Option/Extension Name                  Reference
  -----------------------------------    ---------
  MUTABLE BUT PREDICTABLE -- included in ICV calculation
    Routing (Type 0)                    [DH98]

RFC 4302 A2:
      Routing (Type 0) -- The IPv6 Routing Header "Type 0" will
  rearrange the address fields within the packet during transit from
  source to destination.  However, the contents of the packet as it
  will appear at the receiver are known to the sender and to all
  intermediate hops.  Hence, the IPv6 Routing Header "Type 0" is
  included in the Integrity Check Value calculation as mutable but
  predictable.  The sender must order the field so that it appears as
  it will at the receiver, prior to performing the ICV computation.
-/
/-- A Type 0 Routing header `ext` as it arrives, sent with Destination Address
`dst` (RFC 4302 A2: "Routing (Type 0) ... the contents of the packet as it will
appear at the receiver are known to the sender ... The sender must order the
field so that it appears as it will at the receiver, prior to performing the
ICV computation"). Each node named by the header swaps the Destination Address
with the next address and decrements Segments Left (RFC 2460 4.4, the Type 0
processing RFC 4302 cites as [DH98]). So a header sent with `n` addresses and
Segments Left `n` arrives with Segments Left 0, `dst` and the first `n - 1`
addresses as its addresses, and the last address as the Destination Address.
The result is that destination and header. Any other Routing header has no
such prediction here. -/
def routing0Arrival (dst ext : Bytes) : Option (Bytes × Bytes) :=
  let n := (ext.drop 8).length / 16
  if byteAt ext 2 = 0 ∧ 0 < n ∧ byteAt ext 3 = n ∧ (ext.drop 8).length = 16 * n then
    some ((ext.drop 8).drop (16 * (n - 1)),
      ext.take 3 ++ [0] ++ (ext.take 8).drop 4 ++ dst ++ (ext.drop 8).take (16 * (n - 1)))
  else none

/- RFC text (verbatim):
RFC 4302 3.3.3.1.2.1:
  Mutable but predictable
          Destination Address (with Routing Extension Header)
-/
/-- The extension headers from Next Header `nh` at the start of `l`, with each
Type 0 Routing header as it arrives (`routing0Arrival`), and the Destination
Address `dst` as it arrives. The walk passes Hop-by-Hop, Destination Options
and Routing headers and stops at any other header. -/
def ahPredictExt (dst : Bytes) (nh : Nat) (l : Bytes) : Bytes × Bytes :=
  if (nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting) ∧ 2 ≤ l.length then
    let here := if nh = nhRouting then
        (routing0Arrival dst (l.take (extSize nh (byteAt l 1)))).getD
          (dst, l.take (extSize nh (byteAt l 1)))
      else (dst, l.take (extSize nh (byteAt l 1)))
    let rest := ahPredictExt here.1 (byteAt l 0) (l.drop (extSize nh (byteAt l 1)))
    (rest.1, here.2 ++ rest.2)
  else (dst, l)
termination_by l.length
decreasing_by
  have := extSize_pos nh (byteAt l 1)
  simp only [List.length_drop]; omega

/- RFC text (verbatim):
RFC 4302 3.3.3.1.2.1:
  Mutable but predictable
          Destination Address (with Routing Extension Header)

RFC 4302 3.3.3.1.2.1:
  Immutable
          Version
          Payload Length
          Next Header
          Source Address
          Destination Address (without Routing Extension Header)
-/
/-- An IPv6 header chain with its mutable but predictable fields set to their
values at the receiver (RFC 4302 3.3.3.1.2.1: "Mutable but predictable"
"Destination Address (with Routing Extension Header)"; A2, Routing (Type 0)):
`ahPredictExt` from the base header's Destination Address. -/
def ahPredict6 (p : Bytes) : Bytes :=
  let r := ahPredictExt ((p.take 40).drop 24) (byteAt p 6) (p.drop 40)
  p.take 24 ++ r.1 ++ r.2

/- RFC text (verbatim):
RFC 4302 3.3.3:
  The AH ICV is computed over:

  o IP or extension header fields before the AH header that are
    either immutable in transit or that are predictable in value
    upon arrival at the endpoint for the AH SA
  o the AH header (Next Header, Payload Len, Reserved, SPI,
    Sequence Number (low-order 32 bits), and the ICV (which is set
    to zero for this computation), and explicit padding bytes (if
    any))
  o everything after AH is assumed to be immutable in transit
  o the high-order bits of the ESN (if employed), and any implicit
    padding required by the integrity algorithm
-/
/-- The IP header an AH sender's ICV covers (RFC 4302 3.3.3: "IP or extension
header fields before the AH header that are either immutable in transit or
that are predictable in value upon arrival at the endpoint for the AH SA").
`h` is the IPv4 header with its options, or the IPv6 base header and the
extension headers before AH, as the sender emits them. An atomic Fragment
header is removed (`skipAtomicFragment6`, A2), the mutable but predictable
fields take their values at the receiver (`ahPredict4`, `ahPredict6`,
3.3.3.1), and the mutable fields are zeroed (`ahZeroMutable`, 3.3.3.1). -/
def ahSendForm (ipv6 : Bool) (h : Bytes) : Bytes :=
  if ipv6 then ahZeroMutable6 (ahPredict6 (skipAtomicFragment6 h))
  else ahZeroMutable4 (ahPredict4 h)

/- RFC text (verbatim):
RFC 8200 4:
  Extension headers are numbered from IANA IP Protocol Numbers
  [IANA-PN], the same values used for IPv4 and IPv6.  When processing a
  sequence of Next Header values in a packet, the first one that is not
  an extension header [IANA-EH] indicates that the next item in the
  packet is the corresponding upper-layer header.  A special "No Next
  Header" value is used if there is no upper-layer header.
-/
/-- The upper-layer protocol that ends the header chain starting with Next Header
`nh` at the start of `l` (RFC 8200 4: "the first one that is not an extension
header ... indicates that the next item in the packet is the corresponding
upper-layer header"), skipping extension headers by `extSize`. Nothing when the
chain ends in No Next Header, is cut short, or reaches a Fragment header with a
non-zero offset (the remaining headers are only in the first fragment). The
result is the protocol and the offset, counted from `pos` (the offset of the
start of `l`), where its header starts. -/
def chainUpperAt (nh pos : Nat) (l : Bytes) : Option (Nat × Nat) :=
  if nh = nhNoNext ∨ nh = 50 then none
  else if nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth then
    if l.length < 2 then none
    else if nh = nhFragment ∧ be16 l 2 / 8 ≠ 0 then none
    else if nh = nhAuth ∧
        (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0) then none
    else if _h : extSize nh (byteAt l 1) ≤ l.length then
      chainUpperAt (byteAt l 0) (pos + extSize nh (byteAt l 1)) (l.drop (extSize nh (byteAt l 1)))
    else none
  else some (nh, pos)
termination_by l.length
decreasing_by
  have := extSize_pos nh (byteAt l 1)
  simp [List.length_drop]
  omega

/- RFC text (verbatim):
RFC 8200 4:
  At the destination node, normal demultiplexing on the Next Header
  field of the IPv6 header invokes the module to process the first
  extension header, or the upper-layer header if no extension header is
  present.  The contents and semantics of each extension header
  determine whether or not to proceed to the next header.  Therefore,
  extension headers must be processed strictly in the order they appear
  in the packet; a receiver must not, for example, scan through a
  packet looking for a particular kind of extension header and process
  that header prior to processing all preceding ones.
-/
/-- The upper-layer protocol alone. -/
def chainUpper (nh : Nat) (l : Bytes) : Option Nat := (chainUpperAt nh 0 l).map Prod.fst

/- RFC text (verbatim):
RFC 7112 3:
  The first member of the IPv6 Header Chain is always an IPv6
  header.  For a subsequent header to qualify as a member of the
  header chain, it must be referenced by the "Next Header" field of
  the previous member of the header chain.  However, if a second
  IPv6 header appears in the header chain, as is the case when IPv6
  is tunneled over IPv6, the second IPv6 header is considered to be
  an Upper-Layer Header and terminates the header chain.  Likewise,
  if an Encapsulating Security Payload (ESP) header appears in the
  header chain, it is considered to be an Upper-Layer Header, and it
  terminates the header chain.
-/
/-- Walk the header chain of a fragment's data to check that it holds every header
through the upper-layer header (RFC 7112 section 5; RFC 8200 4.5): starting from
Next Header `nh` at the start of `l`, extension headers are skipped by their
lengths (Hop-by-Hop, Routing, Destination, Fragment: 8 + 8 * Hdr Ext Len, the
Fragment header 8; Authentication Header: (Payload Len + 2) * 4, RFC 4302 2.2);
ESP and every other value is the upper-layer header (if an Encapsulating
Security Payload (ESP) header appears in the header chain, it is considered to be
an Upper-Layer Header, RFC 8200 4.5), which must have `upperHeaderSize` octets present; No
Next Header ends the chain. -/
def chainHeaderSize (cfg : Ipv6Config) (nh : Nat) (l : Bytes) : Option Nat :=
  if nh = nhNoNext then some 0
  else if nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth then
    if l.length < 2 then none
    else if nh = nhAuth ∧
        (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0) then none
    else if _h : extSize nh (byteAt l 1) ≤ l.length then
      (chainHeaderSize cfg (byteAt l 0) (l.drop (extSize nh (byteAt l 1)))).map
        (extSize nh (byteAt l 1) + ·)
    else none
  else if upperHeaderSize cfg nh l ≤ l.length then some (upperHeaderSize cfg nh l) else none
termination_by l.length
decreasing_by
  have := extSize_pos nh (byteAt l 1)
  simp [List.length_drop]
  omega

/- RFC text (verbatim):
RFC 7112 5:
  When a host fragments an IPv6 datagram, it MUST include the entire
  IPv6 Header Chain in the First Fragment.
-/
def chainComplete (cfg : Ipv6Config) (nh : Nat) (l : Bytes) : Bool :=
  (chainHeaderSize cfg nh l).isSome

/- RFC text (verbatim):
RFC 2675 3:
  error: Jumbo Payload option present and
         Fragment header present
-/
/-- Sender check of the visible extension chain, including plaintext AH's
successor. ESP contents require the SA provider before they can be examined. -/
def chainHasFragment (nh : Nat) (l : Bytes) : Bool :=
  if nh = nhFragment then true
  else if nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhAuth then
    if l.length < 2 then false
    else if _h : extSize nh (byteAt l 1) ≤ l.length then
      chainHasFragment (byteAt l 0) (l.drop (extSize nh (byteAt l 1)))
    else false
  else false
termination_by l.length
decreasing_by
  have := extSize_pos nh (byteAt l 1)
  simp [List.length_drop]
  omega

/- RFC text (verbatim):
RFC 8200 4:
  At the destination node, normal demultiplexing on the Next Header
  field of the IPv6 header invokes the module to process the first
  extension header, or the upper-layer header if no extension header is
  present.  The contents and semantics of each extension header
  determine whether or not to proceed to the next header.  Therefore,
  extension headers must be processed strictly in the order they appear
  in the packet; a receiver must not, for example, scan through a
  packet looking for a particular kind of extension header and process
  that header prior to processing all preceding ones.

RFC 8200 4.1:
  IPv6 nodes must accept and attempt to process extension headers in
  any order and occurring any number of times in the same packet,
  except for the Hop-by-Hop Options header, which is restricted to
  appear immediately after an IPv6 header only.  Nonetheless, it is
  strongly advised that sources of IPv6 packets adhere to the above
  recommended order until and unless subsequent specifications revise
  that recommendation.
-/
/-- Process the header chain. `l` is the rest of the payload, starting at packet
offset `pos`; `nh` is the Next Header value found at packet offset `nhPos`;
`fromIpv6Header` says that field is the IPv6 header's own; `pl` is the Payload
Length; `dstMulticast` says the destination is multicast.

"extension headers must be processed strictly in the order they appear in the
packet" (RFC 8200 4); "IPv6 nodes must accept and attempt to process extension
headers in any order and occurring any number of times in the same packet,
except for the Hop-by-Hop Options header, which is restricted to appear
immediately after an IPv6 header only" (4.1). -/
def walkChain (cfg : Ipv6Config) (pl : Nat) (nh nhPos : Nat) (fromIpv6Header : Bool) (pos : Nat)
    (l : Bytes) (basePayloadLength : Nat := pl) : ChainWalk :=
  if nh = nhNoNext then { exts := [], soft := [], result := .ok (.noNext pos) }
  else if nh = nhHopByHop ∧ ¬ fromIpv6Header then
    { exts := [], soft := [], result := .error [.hopByHopMisplaced nhPos] }
  else if nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting then
    if l.length < 2 then { exts := [], soft := [], result := .error [.extOverrun nhPos] }
    else if _h : 8 + 8 * byteAt l 1 ≤ l.length then
      let n := byteAt l 0
      let size := 8 + 8 * byteAt l 1
      let content := slice l 2 (size - 2)
      let next := walkChain cfg pl n pos false (pos + size) (l.drop size) basePayloadLength
      if nh = nhRouting then
        let rtype := byteAt content 0
        let segLeft := byteAt content 1
        -- every Routing Type is unrecognized here (RFC 5095 3 for type 0)
        if segLeft ≠ 0 then
          { exts := [], soft := [], result := .error [.routingUnrecognized (pos + 2)] }
        else
          { next with exts := ⟨pos, .routing rtype segLeft (content.drop 2), n⟩ :: next.exts }
      else
        let w := walkOptions cfg (nh = nhHopByHop) pos basePayloadLength (pos + 2) content
        match w.stop with
        | some e => { exts := [], soft := w.soft, result := .error [e] }
        | none =>
          let ext := if nh = nhHopByHop then Ipv6Ext.hopByHop w.options
                     else Ipv6Ext.destination w.options
          { next with exts := ⟨pos, ext, n⟩ :: next.exts, soft := w.soft ++ next.soft }
    else { exts := [], soft := [], result := .error [.extOverrun (pos + 1)] }
  else if nh = nhFragment then
    if pl > 65535 then { exts := [], soft := [], result := .error [.jumboMalformed pos] }
    else if _h : l.length < 8 then { exts := [], soft := [], result := .error [.extOverrun nhPos] }
    else
      let n := byteAt l 0
      let offset := be16 l 2 / 8
      let more := be16 l 2 % 2 = 1
      let entry : Ipv6ExtEntry :=
        ⟨pos, .fragment offset more (BitVec.ofNat 32 (be32 l 4)), n⟩
      if offset = 0 ∧ n = nhHopByHop then
        { exts := [], soft := [], result := .error [.hopByHopMisplaced pos] }
      else if offset = 0 ∧ ¬ more then
        -- atomic fragment: "processed as a fully reassembled packet" (RFC 8200 4.5)
        let next := walkChain cfg pl n pos false (pos + 8) (l.drop 8) basePayloadLength
        { next with exts := entry :: next.exts }
      else
        let fragLen := l.length - 8
        let errs :=
          (if more ∧ fragLen % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
          (if (pos - 40) + 8 * offset + fragLen > 65535 then
            [Ipv6Error.fragmentTooLong (pos + 2)]
           else [])
        let soft :=
          if offset = 0 ∧ ¬ chainComplete cfg n (l.drop 8) then [Ipv6Error.firstFragmentIncomplete]
          else []
        if errs = [] then { exts := [entry], soft := soft, result := .ok (.fragmentData (pos + 8)) }
        else { exts := [], soft := soft, result := .error errs }
  else if nh = nhAuth then
    if (ahMeaning true l).isSome then
      { exts := [], soft := [], result := .ok (.ipsec nh pos) }
    else { exts := [], soft := [], result := .error [.ipsecMalformed pos] }
  else if nh = 50 then
    if (espMeaning l).isSome then
      { exts := [], soft := [], result := .ok (.ipsec nh pos) }
    else { exts := [], soft := [], result := .error [.ipsecMalformed pos] }
  else if nh = nhIcmpv6 ∨ cfg.recognizesUpper nh then
    { exts := [], soft := [], result := .ok (.upper nh pos) }
  else { exts := [], soft := [], result := .error [.nextHeaderUnrecognized nhPos] }
termination_by l.length
decreasing_by
  all_goals simp [List.length_drop]
  all_goals omega

/- RFC text (verbatim):
RFC 8200 3:
  Payload Length      16-bit unsigned integer.  Length of the IPv6
                      payload, i.e., the rest of the packet
                      following this IPv6 header, in octets.  (Note
                      that any extension headers (see Section 4)
                      present are considered part of the payload,
                      i.e., included in the length count.)

RFC 2675 2:
  Opt Data Len          8-bit value 4.

  Jumbo Payload Length  32-bit unsigned integer.  Length of the IPv6
                        packet in octets, excluding the IPv6 header
                        but including the Hop-by-Hop Options header
                        and any other extension headers present.
                        Must be greater than 65,535.
-/
/-- The payload of `b`, bounded by the ordinary or Jumbo Payload length.
Octets beyond that declared IP length are link padding, not packet data. -/
def v6Payload (b : Bytes) : Bytes := slice b 40 (v6PacketPayloadLength b)

/- RFC text (verbatim):
RFC 2675 3:
  If a node that understands the Jumbo Payload option receives a packet
  whose IPv6 header carries a Payload Length of zero and a Next Header
  value of zero (meaning that a Hop-by-Hop Options header follows), and
  whose link-layer framing indicates the presence of octets beyond the
  IPv6 header, the node must proceed to process the Hop-by-Hop Options
  header in order to determine the actual length of the payload from
  the Jumbo Payload option.

RFC 2675 3:
  error: IPv6 Payload Length = 0 and
         IPv6 Next Header = Hop-by-Hop Options and
         Jumbo Payload option not present
-/
/-- With a zero Payload Length and a Hop-by-Hop header, the packet's length is
the Jumbo Payload Length (RFC 2675 2). When there is no Jumbo option, or its
length is at most 65,535, the packet declares no length: the Hop-by-Hop header
is read from what arrived, so that its options are processed in order and the
error points at the Payload Length or at the invalid Jumbo Payload Length
(RFC 2675 3). -/
def ipv6Walk (cfg : Ipv6Config) (b : Bytes) : ChainWalk :=
  if v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none then
    if b.length ≥ 48 + 8 * byteAt b 41 then
      let w := walkOptions cfg true 40 0 42 (slice b 42 (6 + 8 * byteAt b 41))
      match w.stop with
      | some e => { exts := [], soft := w.soft, result := .error [e] }
      | none => { exts := [], soft := w.soft, result := .error [.jumboMalformed 4] }
    else { exts := [], soft := [], result := .error [.jumboMalformed 4] }
  else walkChain cfg (v6PacketPayloadLength b) (v6NextHeader b) 6 true 40 (v6Payload b)
    (v6PayloadLength b)

/- RFC text (verbatim):
RFC 8200 4:
  If, as a result of processing a header, the destination node is
  required to proceed to the next header but the Next Header value in
  the current header is unrecognized by the node, it should discard the
  packet and send an ICMP Parameter Problem message to the source of
  the packet, with an ICMP Code value of 1 ("unrecognized Next Header
  type encountered") and the ICMP Pointer field containing the offset
  of the unrecognized value within the original packet.  The same
  action should be taken if a node encounters a Next Header value of
  zero in any header other than an IPv6 header.

RFC 4443 3.4:
  Description

  If an IPv6 node processing a packet finds a problem with a field in
  the IPv6 header or extension headers such that it cannot complete
  processing the packet, it MUST discard the packet and SHOULD
  originate an ICMPv6 Parameter Problem message to the packet's source,
  indicating the type and location of the problem.
-/
/- RFC text (verbatim):
RFC 8200 4.2:
  The sequence of options within a header must be processed strictly in
  the order they appear in the header; a receiver must not, for
  example, scan through the header looking for a particular kind of
  option and process that option prior to processing all preceding
  ones.
-/
/-- When `Payload Length = 0` and `Next Header = 0` (Hop-by-Hop), any option
error in the Hop-by-Hop header (which fits in `b`) is detected in strict
left-to-right order before consulting a later Jumbo Payload length (RFC 8200
4.2, RFC 2675 3). -/
def v6EarlyHbhError (cfg : Ipv6Config) (b : Bytes) : Option Ipv6Error :=
  if v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ b.length ≥ 48 + 8 * byteAt b 41 then
    (walkOptions cfg true 40 0 42 (slice b 42 (6 + 8 * byteAt b 41))).stop
  else none

/-- `Ipv6HasError cfg b e`: packet `b` breaks the rule behind `e`. -/
def Ipv6HasError (cfg : Ipv6Config) (b : Bytes) (e : Ipv6Error) : Prop :=
  match e with
  | .truncated =>
      b.length < 40 ∨
      (v6Version b = 6 ∧ v6EarlyHbhError cfg b = none ∧ b.length < 40 + v6PacketPayloadLength b)
  | .badVersion => b.length ≥ 1 ∧ v6Version b ≠ 6
  | e =>
    b.length ≥ 40 ∧ v6Version b = 6 ∧
    (v6EarlyHbhError cfg b = some e ∨
     (b.length ≥ 40 + v6PacketPayloadLength b ∧
      (e ∈ (ipv6Walk cfg b).soft ∨
       ∃ es, (ipv6Walk cfg b).result = .error es ∧ e ∈ es)))

/- RFC text (verbatim):
RFC 4443 3.4:
  Description

  If an IPv6 node processing a packet finds a problem with a field in
  the IPv6 header or extension headers such that it cannot complete
  processing the packet, it MUST discard the packet and SHOULD
  originate an ICMPv6 Parameter Problem message to the packet's source,
  indicating the type and location of the problem.
-/
def Ipv6MustReject (cfg : Ipv6Config) (b : Bytes) : Prop :=
  ∃ e, Ipv6HasError cfg b e ∧ e.mandatory = true

/- RFC text (verbatim):
RFC 4443 3.4:
  Description

  If an IPv6 node processing a packet finds a problem with a field in
  the IPv6 header or extension headers such that it cannot complete
  processing the packet, it MUST discard the packet and SHOULD
  originate an ICMPv6 Parameter Problem message to the packet's source,
  indicating the type and location of the problem.
-/
def Ipv6Valid (cfg : Ipv6Config) (b : Bytes) : Prop := ∀ e, ¬ Ipv6HasError cfg b e

/-! ## The meaning of an IPv6 packet -/

/- RFC text (verbatim):
RFC 8200 3:
  Version             4-bit Internet Protocol version number = 6.

RFC 8200 3:
  Payload Length      16-bit unsigned integer.  Length of the IPv6
                      payload, i.e., the rest of the packet
                      following this IPv6 header, in octets.  (Note
                      that any extension headers (see Section 4)
                      present are considered part of the payload,
                      i.e., included in the length count.)
-/
structure Ipv6Header where
  trafficClass : BitVec 8
  flowLabel : BitVec 20
  payloadLength : BitVec 16
  nextHeader : BitVec 8
  hopLimit : BitVec 8
  src : BitVec 128
  dst : BitVec 128
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 8200 3:
  Payload Length      16-bit unsigned integer.  Length of the IPv6
                      payload, i.e., the rest of the packet
                      following this IPv6 header, in octets.  (Note
                      that any extension headers (see Section 4)
                      present are considered part of the payload,
                      i.e., included in the length count.)
-/
structure Ipv6Packet where
  header : Ipv6Header
  /-- The extension headers processed, in order. -/
  exts : List Ipv6ExtEntry
  tail : Ipv6Tail
  /-- The octets from the tail offset to the end of the payload: the upper-layer
  header and data, the fragment data, or the octets after No Next Header. -/
  body : Bytes
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 8200 3:
  Payload Length      16-bit unsigned integer.  Length of the IPv6
                      payload, i.e., the rest of the packet
                      following this IPv6 header, in octets.  (Note
                      that any extension headers (see Section 4)
                      present are considered part of the payload,
                      i.e., included in the length count.)
-/
def Ipv6Tail.offset : Ipv6Tail → Nat
  | .upper _ o => o
  | .ipsec _ o => o
  | .noNext o => o
  | .fragmentData o => o

/- RFC text (verbatim):
RFC 8200 3:
  Payload Length      16-bit unsigned integer.  Length of the IPv6
                      payload, i.e., the rest of the packet
                      following this IPv6 header, in octets.  (Note
                      that any extension headers (see Section 4)
                      present are considered part of the payload,
                      i.e., included in the length count.)

RFC 8200 4:
  Extension headers (except for the Hop-by-Hop Options header) are not
  processed, inserted, or deleted by any node along a packet's delivery
  path, until the packet reaches the node (or each of the set of nodes,
  in the case of multicast) identified in the Destination Address field
  of the IPv6 header.
-/
def ipv6Meaning (cfg : Ipv6Config) (b : Bytes) : Option Ipv6Packet :=
  if b.length ≥ 40 ∧ b.length ≥ 40 + v6PacketPayloadLength b ∧ v6Version b = 6 then
    match (ipv6Walk cfg b).result with
    | .ok tail =>
      some
        { header :=
            { trafficClass := BitVec.ofNat 8 (v6TrafficClass b)
              flowLabel := BitVec.ofNat 20 (v6FlowLabel b)
              payloadLength := BitVec.ofNat 16 (v6PayloadLength b)
              nextHeader := BitVec.ofNat 8 (v6NextHeader b)
              hopLimit := BitVec.ofNat 8 (v6HopLimit b)
              src := BitVec.ofNat 128 (v6Src b)
              dst := BitVec.ofNat 128 (v6Dst b) }
          exts := (ipv6Walk cfg b).exts
          tail := tail
          body := slice b tail.offset (40 + v6PacketPayloadLength b - tail.offset) }
    | .error _ => none
  else none

/- RFC text (verbatim):
RFC 8200 3:
  Hop Limit           8-bit unsigned integer.  Decremented by 1 by
                      each node that forwards the packet.  When
                      forwarding, the packet is discarded if Hop
                      Limit was zero when received or is decremented
                      to zero.  A node that is the destination of a
                      packet should not discard a packet with Hop
                      Limit equal to zero; it should process the
                      packet normally.
-/
/-- A destination node's receiver for packets addressed to it. "A node that is the
destination of a packet should not discard a packet with Hop Limit equal to zero;
it should process the packet normally" (RFC 8200 3): Hop Limit plays no part. -/
structure Ipv6ReceiverContract (cfg : Ipv6Config) (dec : Bytes → Except Ipv6Error Ipv6Packet) : Prop where
  rejects_for_real_errors : ∀ b e, dec b = .error e → Ipv6HasError cfg b e
  rejects_when_required : ∀ b, Ipv6MustReject cfg b → ∃ e, dec b = .error e
  accepts_with_meaning : ∀ b p, dec b = .ok p → ipv6Meaning cfg b = some p
  accepts_valid : ∀ b, Ipv6Valid cfg b → ∃ p, dec b = .ok p

/-! ## IPv6 addresses at a node (RFC 4291 2.5.2, 2.5.3, 2.5.6, 2.7, 2.7.1, 2.8)

RFC 8200 section 3 defines the address fields by reference: "Source Address
128-bit address of the originator of the packet" (RFC 8200 3; see RFC 4291), "Destination
Address 128-bit address of the intended recipient of the packet (possibly not the
ultimate recipient, if a Routing header is present)" (RFC 8200 3; See RFC 4291). The rules
RFC 4291 puts on those fields are stated here, as RFC 1122 3.2.1.3 is for IPv4. -/

/- RFC text (verbatim):
RFC 4291 2.5.2:
  The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
  must never be assigned to any node.  It indicates the absence of an
  address.  One example of its use is in the Source Address field of
  any IPv6 packets sent by an initializing host before it has learned
  its own address.
-/
/-- "The address 0:0:0:0:0:0:0:0 is called the unspecified address" (2.5.2). -/
def v6Unspecified : Nat := 0
/- RFC text (verbatim):
RFC 4291 2.5.3:
  The unicast address 0:0:0:0:0:0:0:1 is called the loopback address.
  It may be used by a node to send an IPv6 packet to itself.  It must
  not be assigned to any physical interface.  It is treated as having
  Link-Local scope, and may be thought of as the Link-Local unicast
  address of a virtual interface (typically called the "loopback
  interface") to an imaginary link that goes nowhere.
-/
/-- "The unicast address 0:0:0:0:0:0:0:1 is called the loopback address" (2.5.3). -/
def v6Loopback : Nat := 1
/- RFC text (verbatim):
RFC 4291 2.5.6:
  Link-Local addresses are for use on a single link.  Link-Local
  addresses have the following format:
-/
/-- Link-Local unicast addresses: the 10-bit prefix 1111111010 (FE80::/10, 2.5.6). -/
def v6IsLinkLocal (a : Nat) : Bool := a / 2 ^ 118 = 1018
/- RFC text (verbatim):
RFC 4291 2.7:
  |   8    |  4 |  4 |                  112 bits                   |
  +------ -+----+----+---------------------------------------------+
  |11111111|flgs|scop|                  group ID                   |
  +--------+----+----+---------------------------------------------+
-/
/-- The 4-bit scop field of a multicast address: the low half of its second octet
(2.7: "|11111111|flgs|scop|"). Value 0 is reserved. -/
def v6MulticastScope (a : Nat) : Nat := (a / 2 ^ 112) % 16
/- RFC text (verbatim):
RFC 4291 2.8:
  o The loopback address.

  o The All-Nodes multicast addresses defined in Section 2.7.1.

RFC 4291 2.7.1:
  The above multicast addresses identify the group of all IPv6 nodes,
  within scope 1 (interface-local) or 2 (link-local).
-/
/-- The All-Nodes multicast addresses FF01:0:0:0:0:0:0:1 and FF02:0:0:0:0:0:0:1
(2.7.1). -/
def v6IsAllNodes (a : Nat) : Prop := a = 0xff01 * 2 ^ 112 + 1 ∨ a = 0xff02 * 2 ^ 112 + 1
/- RFC text (verbatim):
RFC 4291 2.7.1:
  Solicited-Node multicast address are computed as a function of a
  node's unicast and anycast addresses.  A Solicited-Node multicast
  address is formed by taking the low-order 24 bits of an address
  (unicast or anycast) and appending those bits to the prefix
  FF02:0:0:0:0:1:FF00::/104 resulting in a multicast address in the
  range
-/
/-- The Solicited-Node multicast address of unicast or anycast address `u`:
"formed by taking the low-order 24 bits of an address (unicast or anycast) and
appending those bits to the prefix FF02:0:0:0:0:1:FF00::/104" (2.7.1). -/
def v6SolicitedNode (u : Nat) : Nat := 0xff02 * 2 ^ 112 + 2 ^ 32 + 0xff * 2 ^ 24 + u % 2 ^ 24

/- RFC text (verbatim):
RFC 4443 2.2:
  (a) If the message is a response to a message sent to one of the
      node's unicast addresses, the Source Address of the reply MUST be
      that same address.

RFC 4443 2.2:
  - a multicast group address,
  - an anycast address implemented by the node, or
  - a unicast address that does not belong to the node

RFC 4291 2.8:
  o Multicast addresses of all other groups to which the node
    belongs.
-/
/-- The node's own addresses. RFC 4443 2.2 tells "one of the node's unicast
addresses" apart from "an anycast address implemented by the node", although
anycast addresses are taken from the unicast space (RFC 4291 2.6); so the node
says which of its addresses are anycast. -/
structure Ipv6NodeAddresses where
  /-- Unicast-space addresses assigned to the node, on any interface (anycast
  ones included; the loopback address is not listed here). -/
  ownUnicast : BitVec 128 → Prop
  /-- Those addresses on the interface the packet arrived on. -/
  ownUnicastOnIface : BitVec 128 → Prop
  /-- The anycast addresses the node implements. -/
  ownAnycast : BitVec 128 → Prop
  /-- Multicast groups the node has joined on the interface the packet arrived on
  ("Multicast addresses of all other groups to which the node belongs", 2.8). -/
  memberOf : BitVec 128 → Prop

/- RFC text (verbatim):
RFC 4291 2.8:
  A host is required to recognize the following addresses as
  identifying itself:

RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.  A packet
  received on an interface with a destination address of loopback must
  be dropped.

RFC 4291 2.5.2:
  The unspecified address must not be used as the destination address
  of IPv6 packets or in IPv6 Routing headers.  An IPv6 packet with a
  source address of unspecified must never be forwarded by an IPv6
  router.

RFC 4291 2.5.2:
  The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
  must never be assigned to any node.  It indicates the absence of an
  address.  One example of its use is in the Source Address field of
  any IPv6 packets sent by an initializing host before it has learned
  its own address.

RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.  Nodes should not originate a packet to a
  multicast address whose scop field contains the reserved value F; if
  such a packet is sent or received, it must be treated the same as
  packets destined to a global (scop E) multicast address.
-/
/-- The packet is for this node: its destination is one of the addresses "A host
is required to recognize ... as identifying itself" (RFC 4291 2.8): its unicast and
anycast addresses, the loopback address, the All-Nodes multicast addresses, the
Solicited-Node multicast address of each of its unicast and anycast addresses on
the arrival interface, and the multicast groups it belongs to. Excluded:

* "A packet received on an interface with a destination address of loopback must
  be dropped" (2.5.3): with `arrivedFromNetwork`, a loopback destination is not
  this node.
* "The unspecified address must not be used as the destination address of IPv6
  packets" (2.5.2), and it "must never be assigned to any node".
* "Nodes must not originate a packet to a multicast address whose scop field
  contains the reserved value 0; if such a packet is received, it must be
  silently dropped" (2.7). -/
def Ipv6DestinedForNode (n : Ipv6NodeAddresses) (arrivedFromNetwork : Bool) (dst : BitVec 128) : Prop :=
  let a := dst.toNat
  a ≠ v6Unspecified ∧
  ¬ (arrivedFromNetwork = true ∧ a = v6Loopback) ∧
  ¬ (v6IsMulticast a = true ∧ v6MulticastScope a = 0) ∧
  (n.ownUnicast dst ∨ a = v6Loopback ∨
   (v6IsMulticast a = true ∧
     (n.memberOf dst ∨ v6IsAllNodes a ∨
      ∃ u, n.ownUnicastOnIface u ∧ a = v6SolicitedNode u.toNat)))

/- RFC text (verbatim):
RFC 4291 2.7:
  Multicast addresses must not be used as source addresses in IPv6
  packets or appear in any Routing header.

RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.  A packet
  received on an interface with a destination address of loopback must
  be dropped.

RFC 4291 2.5.2:
  The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
  must never be assigned to any node.  It indicates the absence of an
  address.  One example of its use is in the Source Address field of
  any IPv6 packets sent by an initializing host before it has learned
  its own address.
-/
/-- The source address breaks a rule on senders, so a receiver may discard the
packet: "Multicast addresses must not be used as source addresses in IPv6
packets" (2.7), and "The loopback address must not be used as the source address
in IPv6 packets that are sent outside of a single node" (2.5.3), so a loopback
source on a packet that arrived from a network. These are rules on the sender
with no discard rule for the receiver, so they are may-discard (as with the
may-reject rules of the receive contracts). The unspecified source is allowed: it
is used "in the Source Address field of any IPv6 packets sent by an initializing
host before it has learned its own address" (2.5.2). -/
def Ipv6SourceInvalid (arrivedFromNetwork : Bool) (src : BitVec 128) : Prop :=
  v6IsMulticast src.toNat = true ∨ (arrivedFromNetwork = true ∧ src.toNat = v6Loopback)

/- RFC text (verbatim):
RFC 8200 3:
  Hop Limit           8-bit unsigned integer.  Decremented by 1 by
                      each node that forwards the packet.  When
                      forwarding, the packet is discarded if Hop
                      Limit was zero when received or is decremented
                      to zero.  A node that is the destination of a
                      packet should not discard a packet with Hop
                      Limit equal to zero; it should process the
                      packet normally.
-/
/-- The node's delivery decision for a decoded packet (`deliver = true`: the
packet is processed as addressed to this node, its extension headers and upper
layer; `false`: discarded). Only a packet for this node is delivered (RFC 8200 4:
extension headers "are not processed, inserted, or deleted by any node along a packet's delivery path,
until the packet reaches the node (or each of the set of nodes, in the case of
multicast) identified in the Destination Address field" (RFC 8200 4; RFC 4291 2.5.3 and 2.7
for the dropped destinations). A packet for this node may be discarded only when
its source breaks a sender rule (`Ipv6SourceInvalid`). Hop Limit plays no part
(RFC 8200 3: the destination "should process the packet normally"). -/
def Ipv6HostDelivery (n : Ipv6NodeAddresses) (arrivedFromNetwork : Bool) (h : Ipv6Header)
    (deliver : Bool) : Prop :=
  if deliver then Ipv6DestinedForNode n arrivedFromNetwork h.dst
  else ¬ Ipv6DestinedForNode n arrivedFromNetwork h.dst ∨ Ipv6SourceInvalid arrivedFromNetwork h.src

/- RFC text (verbatim):
RFC 8200 3:
  Source Address      128-bit address of the originator of the
                      packet.  See [RFC4291].

RFC 4291 2.5.2:
  The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
  must never be assigned to any node.  It indicates the absence of an
  address.  One example of its use is in the Source Address field of
  any IPv6 packets sent by an initializing host before it has learned
  its own address.

RFC 4291 2.5.3:
  The unicast address 0:0:0:0:0:0:0:1 is called the loopback address.
  It may be used by a node to send an IPv6 packet to itself.  It must
  not be assigned to any physical interface.  It is treated as having
  Link-Local scope, and may be thought of as the Link-Local unicast
  address of a virtual interface (typically called the "loopback
  interface") to an imaginary link that goes nowhere.

RFC 4291 2.7:
  Multicast addresses must not be used as source addresses in IPv6
  packets or appear in any Routing header.

RFC 4291 2.5.2:
  The unspecified address must not be used as the destination address
  of IPv6 packets or in IPv6 Routing headers.  An IPv6 packet with a
  source address of unspecified must never be forwarded by an IPv6
  router.

RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.  Nodes should not originate a packet to a
  multicast address whose scop field contains the reserved value F; if
  such a packet is sent or received, it must be treated the same as
  packets destined to a global (scop E) multicast address.

RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.  A packet
  received on an interface with a destination address of loopback must
  be dropped.
-/
/-- Address rules for a packet this node originates, handed to an interface
(`toNetwork = true`) or looped back inside the node (`false`):

* The source is "the originator of the packet" (RFC 8200 3): one of this node's
  addresses; or the unspecified address, used by "an initializing host before it
  has learned its own address" (RFC 4291 2.5.2); or, inside the node, the loopback address
  ("It may be used by a node to send an IPv6 packet to itself", RFC 4291 2.5.3).
* "Multicast addresses must not be used as source addresses" (RFC 4291 2.7).
* "The unspecified address must not be used as the destination address" (RFC 4291 2.5.2).
* "Nodes must not originate a packet to a multicast address whose scop field
  contains the reserved value 0" (RFC 4291 2.7).
* "The loopback address must not be used as the source address in IPv6 packets
  that are sent outside of a single node. An IPv6 packet with a destination
  address of loopback must never be sent outside of a single node" (RFC 4291 2.5.3).
* "Nodes should not originate a packet to a multicast address whose scop field
  contains the reserved value F" (RFC 4291 2.7) is a "should", so not part of this predicate. -/
def Ipv6NodeMaySend (n : Ipv6NodeAddresses) (toNetwork : Bool) (h : Ipv6Header) : Prop :=
  let s := h.src.toNat
  let d := h.dst.toNat
  (n.ownUnicast h.src ∨ s = v6Unspecified ∨ (toNetwork = false ∧ s = v6Loopback)) ∧
  v6IsMulticast s = false ∧
  d ≠ v6Unspecified ∧
  ¬ (v6IsMulticast d = true ∧ v6MulticastScope d = 0) ∧
  (toNetwork = true → s ≠ v6Loopback ∧ d ≠ v6Loopback)

/-! ## IPv6 sending rules -/

/- RFC text (verbatim):
RFC 8200 4.5:
  Reserved            8-bit reserved field.  Initialized to zero for
                      transmission; ignored on reception.
-/
/-- `b` is exactly what a sender emits for packet `p`: valid for the receiver's
view with every option recognized-or-skippable as sent (`cfg`), version 6, no
octets beyond the payload, Pad1/PadN data zero (by validity), reserved Fragment
fields zero ("Initialized to zero for transmission"), every extension header a
multiple of 8 octets (by the length encoding), and meaning `p`. -/
def Ipv6Encodes (cfg : Ipv6Config) (p : Ipv6Packet) (b : Bytes) : Prop :=
  Ipv6Valid cfg b ∧ b.length = 40 + v6PacketPayloadLength b ∧ ipv6Meaning cfg b = some p ∧
  (v6JumboField b ≠ none → chainHasFragment (v6NextHeader b) (v6Payload b) = false) ∧
  (∀ off, p.tail = .upper 46 off → ∃ e ∈ p.exts, ∃ opts,
    e.ext = .hopByHop opts ∧ Ipv6RouterAlertRequired 46 opts) ∧
  (∀ e ∈ p.exts, match e.ext with
    | .hopByHop opts =>
      (opts.filter (fun o => match o with | .routerAlert _ => true | _ => false)).length ≤ 1 ∧
      (opts.filter (fun o => match o with | .jumboPayload _ => true | _ => false)).length ≤ 1
    | .destination opts => ∀ o ∈ opts, match o with
      | .other 5 _ => False
      | .routerAlert _ | .jumboPayload _ => False
      | _ => True
    | _ => True) ∧
  (∀ off, p.tail = .ipsec nhAuth off → ∃ a, AhEncodes true a p.body) ∧
  (∀ off, p.tail = .ipsec 50 off → ∃ e, EspEncodes e p.body) ∧
  ∀ e ∈ p.exts, ∀ o m i, e.ext = .fragment o m i →
    byteAt b (e.pos + 1) = 0 ∧ (be16 b (e.pos + 2) / 2) % 4 = 0

/- RFC text (verbatim):
RFC 8200 4.2:
  The Pad1 option is used to insert 1 octet of padding into the
  Options area of a header.  If more than one octet of padding is
  required, the PadN option, described next, should be used, rather
  than multiple Pad1 options.
-/
/-- RFC 8200 4.2: "The Pad1 option is used to insert 1 octet of padding into
the Options area of a header. If more than one octet of padding is required,
the PadN option, described next, should be used, rather than multiple Pad1
options." So in an options area a sender writes, no Pad1 follows a Pad1. A
SHOULD on the sender: a receiver accepts any run of Pad1 (`walkOptions`). -/
def Ipv6PaddingPreferred (options : List Ipv6Option) : Prop :=
  ∀ i : Nat, options[i]? = some .pad1 → options[i + 1]? ≠ some .pad1

/- RFC text (verbatim):
RFC 8200 4.2:
  The Pad1 option is used to insert 1 octet of padding into the
  Options area of a header.  If more than one octet of padding is
  required, the PadN option, described next, should be used, rather
  than multiple Pad1 options.
-/
/-- `Ipv6PaddingPreferred` in every options header of a packet. -/
def Ipv6PacketPaddingPreferred (p : Ipv6Packet) : Prop :=
  ∀ e ∈ p.exts, match e.ext with
    | .hopByHop opts | .destination opts => Ipv6PaddingPreferred opts
    | _ => True

/- RFC text (verbatim):
RFC 8200 3:
  Payload Length      16-bit unsigned integer.  Length of the IPv6
                      payload, i.e., the rest of the packet
                      following this IPv6 header, in octets.  (Note
                      that any extension headers (see Section 4)
                      present are considered part of the payload,
                      i.e., included in the length count.)

RFC 8200 3:
  Version             4-bit Internet Protocol version number = 6.
-/
/-- The encoder must produce a permitted wire representation of every
representable packet, and may reject only unrepresentable input (RFC 8200
sections 3 and 4). This rules out an encoder that always returns none. -/
def Ipv6EncoderContract (cfg : Ipv6Config) (enc : Ipv6Packet → Option Bytes) : Prop :=
  (∀ p b, enc p = some b → Ipv6Encodes cfg p b) ∧
  (∀ p, (∃ b, Ipv6Encodes cfg p b) → ∃ b, enc p = some b)

/- RFC text (verbatim):
RFC 8200 4.1:
  Each extension header should occur at most once, except for the
  Destination Options header, which should occur at most twice (once
  before a Routing header and once before the upper-layer header).

RFC 8200 4.1:
  IPv6 nodes must accept and attempt to process extension headers in
  any order and occurring any number of times in the same packet,
  except for the Hop-by-Hop Options header, which is restricted to
  appear immediately after an IPv6 header only.  Nonetheless, it is
  strongly advised that sources of IPv6 packets adhere to the above
  recommended order until and unless subsequent specifications revise
  that recommendation.
-/
/-- Recommended order (RFC 8200 4.1): Hop-by-Hop, Destination Options (before
Routing), Routing, Fragment, Authentication, ESP, Destination Options, upper
layer; "Each extension header should occur at most once, except for the
Destination Options header, which should occur at most twice". A SHOULD ("it is
strongly advised"), so a sender may break it and a receiver must accept any
order; stated here for senders that choose to follow it. -/
def extRank : Ipv6Ext → Nat
  | .hopByHop _ => 0
  | .destination _ => 1
  | .routing .. => 2
  | .fragment .. => 3

/- RFC text (verbatim):
RFC 8200 4.1:
  When more than one extension header is used in the same packet, it is
  recommended that those headers appear in the following order:
-/
def Ipv6RecommendedOrder (exts : List Ipv6ExtEntry) : Prop :=
  -- ranks never decrease, except that a Destination Options header may follow
  -- the Routing or Fragment header as the final one
  (∀ (i : Nat) (a c : Ipv6ExtEntry), exts[i]? = some a → exts[i + 1]? = some c →
    extRank a.ext ≤ extRank c.ext ∨ (∃ o, c.ext = .destination o ∧ exts.length = i + 2)) ∧
  (∀ k, k ≠ 1 → (exts.filter (fun e => extRank e.ext = k)).length ≤ 1) ∧
  (exts.filter (fun e => extRank e.ext = 1)).length ≤ 2 ∧
  (∀ (i : Nat) (a : Ipv6ExtEntry), exts[i]? = some a → extRank a.ext = 1 →
    i + 1 = exts.length ∨ ∃ j r, i < j ∧ exts[j]? = some r ∧ extRank r.ext = 2) ∧
  (∀ (i j : Nat) (a c : Ipv6ExtEntry), i < j →
    exts[i]? = some a → exts[j]? = some c → extRank a.ext = 1 → extRank c.ext = 1 →
    ∃ k r, i < k ∧ k < j ∧ exts[k]? = some r ∧ extRank r.ext = 2)

/-! ## IPv6 fragmentation at the source (RFC 8200 4.5, 5) -/

/- RFC text (verbatim):
RFC 8200 4.5:
  The Per-Fragment headers must consist of the IPv6 header plus any
  extension headers that must be processed by nodes en route to the
  destination, that is, all headers up to and including the Routing
  header if present, else the Hop-by-Hop Options header if present,
  else no extension headers.

RFC 8200 4.5:
  The Fragmentable Part consists of the rest of the packet after the
  upper-layer header or after any header (i.e., initial IPv6 header
  or extension header) that contains a Next Header value of No Next
  Header.
-/
/-- An original packet split into its three parts: Per-Fragment headers
(the IPv6 header and "all headers up to and including the Routing header if
present, else the Hop-by-Hop Options header if present, else no extension
headers"), the Extension and Upper-Layer headers, and the Fragmentable Part ("the
rest of the packet after the upper-layer header or after any header ... that
contains a Next Header value of No Next Header"). `nhField` is the packet offset
of the Next Header field of the last Per-Fragment header. -/
structure Ipv6Parts where
  perFragment : Bytes
  nhField : Nat
  extAndUpper : Bytes
  fragmentable : Bytes
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 8200 4.5:
  The Fragmentable Part consists of the rest of the packet after the
  upper-layer header or after any header (i.e., initial IPv6 header
  or extension header) that contains a Next Header value of No Next
  Header.

RFC 8200 4.5:
  Fragment Offset     13-bit unsigned integer.  The offset, in
                      8-octet units, of the data following this
                      header, relative to the start of the
                      Fragmentable Part of the original packet.

RFC 8200 4.5:
  (1)  The Per-Fragment headers of the original packet, with the
       Payload Length of the original IPv6 header changed to contain
       the length of this fragment packet only (excluding the length
       of the IPv6 header itself), and the Next Header field of the
       last header of the Per-Fragment headers changed to 44.
-/
/-- `parts` correctly splits original packet `orig` (as decoded by `cfg`):
the Per-Fragment part ends after the last Routing header if there is one, else
after the Hop-by-Hop header if there is one, else after the IPv6 header; the
Fragmentable Part starts after the upper-layer header (`upperLen` octets for the
packet's upper-layer protocol) or at the octet after a No Next Header. -/
def Ipv6Split (cfg : Ipv6Config) (upperLen : Nat) (orig : Bytes) (parts : Ipv6Parts) : Prop :=
  ∃ p, Ipv6Encodes cfg p orig ∧
    v6PacketPayloadLength orig ≤ 65535 ∧
    (∀ e ∈ p.exts, ∀ o m i, e.ext ≠ .fragment o m i) ∧
    (match p.tail with
     | .upper nh o => upperLen = upperHeaderSize cfg nh (orig.drop o) ∧ o + upperLen ≤ orig.length
     | .ipsec nh o => chainHeaderSize cfg nh (orig.drop o) = some upperLen ∧
         o + upperLen ≤ orig.length
     | .noNext _ => upperLen = 0
     | .fragmentData _ => False) ∧
    let perEnd :=
      match (p.exts.filter (fun e => extRank e.ext = 2)).getLast? with
      | some r => r.pos + 8 + 8 * byteAt orig (r.pos + 1)
      | none =>
        match p.exts.head? with
        | some h => if extRank h.ext = 0 then 8 + 8 * byteAt orig (h.pos + 1) + 40 else 40
        | none => 40
    let nhField :=
      match (p.exts.filter (fun e => e.pos + 1 ≤ perEnd ∧ e.pos ≥ 40)).getLast? with
      | some h => h.pos
      | none => 6
    let fragStartOff := match p.tail with
      | .upper _ o => o + upperLen
      | .ipsec _ o => o + upperLen
      | .noNext o => o
      | .fragmentData o => o
    parts.perFragment = orig.take perEnd ∧ parts.nhField = nhField ∧
    parts.extAndUpper = slice orig perEnd (fragStartOff - perEnd) ∧
    parts.fragmentable = slice orig fragStartOff (orig.length - fragStartOff)

/- RFC text (verbatim):
RFC 8200 4.5:
  The first fragment packet is composed of:

  (1)  The Per-Fragment headers of the original packet, with the
       Payload Length of the original IPv6 header changed to contain
       the length of this fragment packet only (excluding the length
       of the IPv6 header itself), and the Next Header field of the
       last header of the Per-Fragment headers changed to 44.

RFC 8200 4.5:
  (3)  Extension headers, if any, and the Upper-Layer header.  These
       headers must be in the first fragment.  Note: This restricts
       the size of the headers through the Upper-Layer header to the
       MTU of the path to the packet's destinations(s).

RFC 8200 4.5:
  The Fragmentable Part of the original packet is divided into
  fragments.  The lengths of the fragments must be chosen such that the
  resulting fragment packets fit within the MTU of the path to the
  packet's destination(s).  Each complete fragment, except possibly the
  last ("rightmost") one, is an integer multiple of 8 octets long.

RFC 8200 4:
  Each extension header is an integer multiple of 8 octets long, in
  order to retain 8-octet alignment for subsequent headers.  Multi-
  octet fields within each extension header are aligned on their
  natural boundaries, i.e., fields of width n octets are placed at an
  integer multiple of n octets from the start of the header, for n = 1,
  2, 4, or 8.

RFC 8200 4.5:
  (3)  The fragment itself.

  Fragments must not be created that overlap with any other fragments
  created from the original packet.

RFC 8200 4.5:
  Fragment Offset     13-bit unsigned integer.  The offset, in
                      8-octet units, of the data following this
                      header, relative to the start of the
                      Fragmentable Part of the original packet.

RFC 8200 4.5:
  The Fragmentable Part of the reassembled packet is constructed
  from the fragments following the Fragment headers in each of
  the fragment packets.  The length of each fragment is computed
  by subtracting from the packet's Payload Length the length of
  the headers between the IPv6 header and fragment itself; its
  relative position in Fragmentable Part is computed from its
  Fragment Offset value.

RFC 8200 4.5:
  PL.orig = PL.first - FL.first - 8 + (8 * FO.last) + FL.last

RFC 8200 4.5:
  where
  PL.orig  =  Payload Length field of reassembled packet.
  PL.first =  Payload Length field of first fragment packet.
  FL.first =  length of fragment following Fragment header of
              first fragment packet.
  FO.last  =  Fragment Offset field of Fragment header of last
              fragment packet.
  FL.last  =  length of fragment following Fragment header of
              last fragment packet.

RFC 8200 4.5:
  The Fragmentable Part consists of the rest of the packet after the
  upper-layer header or after any header (i.e., initial IPv6 header
  or extension header) that contains a Next Header value of No Next
  Header.
-/
/-- `pkts` (in order) are the fragment packets of `orig` for path MTU `mtu` with
Identification `ident`. RFC 8200 4.5: each fragment packet is the Per-Fragment
headers with Payload Length set to "the length of this fragment packet only
(excluding the length of the IPv6 header itself)" and "the Next Header field of the
last header of the Per-Fragment headers changed to 44", then a Fragment header
(Next Header = the first header after the Per-Fragment headers, offset in 8-octet
units, M = 1 except on the last, the Identification), then for the first only the
Extension and Upper-Layer headers ("These headers must be in the first
fragment"), then the fragment. "Each complete fragment, except possibly the last
... is an integer multiple of 8 octets long"; "Fragments must not be created that
overlap"; each fits the MTU.

What Fragment Offset counts from. The creation text says the offset is
"relative to the start of the Fragmentable Part of the original packet", which
read alone would leave the Extension and Upper-Layer headers of the first
fragment out of the offset space. The reassembly text of the same section
rules that reading out: "The Fragmentable Part of the reassembled packet is
constructed from the fragments following the Fragment headers in each of the
fragment packets", "its relative position in Fragmentable Part is computed
from its Fragment Offset value", and "PL.orig = PL.first - FL.first - 8 + (8 *
FO.last) + FL.last" with FL.first the "length of fragment following Fragment
header of first fragment packet". In the first fragment packet
what follows the Fragment header is the Extension and Upper-Layer headers and
then the first fragment, so PL.first - FL.first - 8 is the Per-Fragment
extension headers alone, and the formula yields the original Payload Length
only when 8 * FO.last + FL.last counts the Extension and Upper-Layer headers
too. This spec therefore takes the one reading under which the section's
creation and reassembly rules produce the original packet (and the one stacks
interoperate on, as under RFC 2460): Fragment Offset counts octets of the data
after the Fragment header, which in the first fragment packet starts with the
Extension and Upper-Layer headers. So the data of fragment packet `i` is
`ext ++ piece` (with `ext` empty after the first), it starts at
`extAndUpper.length + before` for `i > 0`, every start is a multiple of 8, and
every data length except the last is a multiple of 8. `Ipv6Reassembly`, the
`fragmentTooLong` check in `walkChain` and this relation all use this
reading.

RFC Editor erratum 5945 on this section (Verified) settles it the same way.
Its corrected text divides the original packet into two parts, not three: the
Per-Fragment headers and the Fragmentable Part, which "consists of the rest of
the packet", so the Extension and Upper-Layer headers are the start of the
Fragmentable Part and Fragment Offset counts them. The erratum keeps the
PL.orig formula as it is. -/
def Ipv6Fragmentation (mtu : Nat) (ident : BitVec 32) (parts : Ipv6Parts) (pkts : List Bytes) : Prop :=
  let firstNh := byteAt parts.perFragment parts.nhField
  ∃ pieces : List Bytes,
    2 ≤ pieces.length ∧ pieces.length = pkts.length ∧
    1280 ≤ mtu ∧ 40 ≤ parts.perFragment.length ∧
    parts.nhField < parts.perFragment.length ∧
    parts.perFragment.length + parts.extAndUpper.length + parts.fragmentable.length ≤ 65575 ∧
    pieces.foldr (· ++ ·) [] = parts.fragmentable ∧
    ∀ (i : Nat) (piece pkt : Bytes), pieces[i]? = some piece → pkts[i]? = some pkt →
      let before := ((pieces.take i).map List.length).foldl (· + ·) 0
      let last := i + 1 = pieces.length
      let ext := if i = 0 then parts.extAndUpper else []
      let start := if i = 0 then 0 else parts.extAndUpper.length + before
      let fragHdr : Bytes :=
        [UInt8.ofNat firstNh, 0] ++ natBytes 2 ((start / 8) * 8 + (if last then 0 else 1)) ++
        natBytes 4 ident.toNat
      let per := overwrite (overwrite parts.perFragment parts.nhField [44]) 4
        (natBytes 2 (parts.perFragment.length - 40 + 8 + ext.length + piece.length))
      (ext ++ piece).length > 0 ∧
      (¬ last → (ext.length + piece.length) % 8 = 0) ∧ start % 8 = 0 ∧ start / 8 < 8192 ∧
      parts.perFragment.length - 40 + 8 + ext.length + piece.length ≤ 65535 ∧
      pkt = per ++ fragHdr ++ ext ++ piece ∧ pkt.length ≤ mtu

/- RFC text (verbatim):
RFC 8200 4.5:
  o  If the first fragment does not include all headers through an
     Upper-Layer header, then that fragment should be discarded and
     an ICMP Parameter Problem, Code 3, message should be sent to
     the source of the fragment, with the Pointer field set to zero.
  o  If any of the fragments being reassembled overlap with any
     other fragments being reassembled for the same packet,
     reassembly of that packet must be abandoned and all the
     fragments that have been received for that packet must be
     discarded, and no ICMP error messages should be sent.

RFC 8200 4.5:
  (3)  Extension headers, if any, and the Upper-Layer header.  These
       headers must be in the first fragment.  Note: This restricts
       the size of the headers through the Upper-Layer header to the
       MTU of the path to the packet's destinations(s).

RFC 8200 5:
  A node must be able to accept a fragmented packet that, after
  reassembly, is as large as 1500 octets.  A node is permitted to
  accept fragmented packets that reassemble to more than 1500 octets.
  An upper-layer protocol or application that depends on IPv6
  fragmentation to send packets larger than the MTU of a path should
  not send packets larger than 1500 octets unless it has assurance that
  the destination is capable of reassembling packets of that larger
  size.
-/
/-- A fragmenter must use the actual packet's split, including its whole
upper-layer header, and return a fragmentation when that split fits the path
MTU (RFC 8200 4.5 and 5). An impossible split is an error, not permission to
emit malformed fragments. -/
def Ipv6FragmenterContract (cfg : Ipv6Config)
    (fragment : Nat → BitVec 32 → Bytes → Option (List Bytes)) : Prop :=
  ∀ mtu ident orig,
    let allowed := fun pkts => ∃ upperLen parts,
      Ipv6Split cfg upperLen orig parts ∧ Ipv6Fragmentation mtu ident parts pkts
    (∀ pkts, fragment mtu ident orig = some pkts → allowed pkts) ∧
    ((∃ pkts, allowed pkts) → ∃ pkts, fragment mtu ident orig = some pkts)

/- RFC text (verbatim):
RFC 8200 5:
  IPv6 requires that every link in the Internet have an MTU of 1280
  octets or greater.  This is known as the IPv6 minimum link MTU.  On
  any link that cannot convey a 1280-octet packet in one piece, link-
  specific fragmentation and reassembly must be provided at a layer
  below IPv6.
-/
/-- "IPv6 requires that every link in the Internet have an MTU of 1280 octets or
greater" (RFC 8200 5). -/
def ipv6MinMtu : Nat := 1280

/- RFC text (verbatim):
RFC 8200 4.5:
  For every packet that is to be fragmented, the source node generates
  an Identification value.  The Identification must be different than
  that of any other fragmented packet sent recently* with the same
  Source Address and Destination Address.  If a Routing header is
  present, the Destination Address of concern is that of the final
  destination.
-/
/-- "The Identification must be different than that of any other fragmented packet
sent recently with the same Source Address and Destination Address. If a Routing
header is present, the Destination Address of concern is that of the final
destination." `sent` lists (time, source, final destination, Identification,
original packet). -/
def Ipv6IdentificationUnique (lifetime : Nat)
    (sent : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)) : Prop :=
  lifetime > 0 ∧
  ∀ (a b : Nat) t1 s1 d1 i1 p1 t2 s2 d2 i2 p2, a ≠ b →
    sent[a]? = some (t1, s1, d1, i1, p1) → sent[b]? = some (t2, s2, d2, i2, p2) →
    t1 ≤ t2 → t2 < t1 + lifetime → s1 = s2 → d1 = d2 → i1 ≠ i2

/-! ## IPv6 reassembly (RFC 8200 4.5) -/

/- RFC text (verbatim):
RFC 8200 4.5:
  The Next Header values in the Fragment headers of different
  fragments of the same original packet may differ.  Only the value
  from the Offset zero fragment packet is used for reassembly.

RFC 8200 4.5:
  If the fragment is a whole datagram (that is, both the Fragment
  Offset field and the M flag are zero), then it does not need
  any further reassembly and should be processed as a fully
  reassembled packet (i.e., updating Next Header, adjust Payload
  Length, removing the Fragment header, etc.).  Any other
  fragments that match this packet (i.e., the same IPv6 Source
  Address, IPv6 Destination Address, and Fragment Identification)
  should be processed independently.

RFC 8200 4.5:
  The number and content of the headers preceding the Fragment
  header of different fragments of the same original packet may
  differ.  Whatever headers are present, preceding the Fragment
  header in each fragment packet, are processed when the packets
  arrive, prior to queueing the fragments for reassembly.  Only
  those headers in the Offset zero fragment packet are retained in
  the reassembled packet.
-/
/-- One received fragment packet, as reassembly sees it. -/
structure Ipv6Fragment where
  arrival : Nat
  src : BitVec 128
  dst : BitVec 128
  ident : BitVec 32
  /-- The octets before the Fragment header (IPv6 header and Per-Fragment
  headers), and the packet offset of the Next Header field that holds 44. -/
  perFragment : Bytes
  nhField : Nat
  /-- The Fragment header's Next Header, offset (8-octet units) and M flag. -/
  nextHeader : Nat
  offset : Nat
  more : Bool
  data : Bytes
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 8200 4.5:
  A Fragment Offset containing the offset of the fragment,
  in 8-octet units, relative to the start of the
  Fragmentable Part of the original packet.

RFC 8200 4.5:
  A Fragment Offset containing the offset of the fragment,
  in 8-octet units, relative to the start of the
  Fragmentable Part of the original packet.  The Fragment
  Offset of the first ("leftmost") fragment is 0.

RFC 8200 4.5:
  Fragment Offset     13-bit unsigned integer.  The offset, in
                      8-octet units, of the data following this
                      header, relative to the start of the
                      Fragmentable Part of the original packet.
-/
def Ipv6Fragment.start (f : Ipv6Fragment) : Nat := 8 * f.offset
/- RFC text (verbatim):
RFC 8200 4.5:
  Fragment Offset     13-bit unsigned integer.  The offset, in
                      8-octet units, of the data following this
                      header, relative to the start of the
                      Fragmentable Part of the original packet.
-/
def Ipv6Fragment.stop (f : Ipv6Fragment) : Nat := 8 * f.offset + f.data.length

/- RFC text (verbatim):
RFC 8200 4.5:
  If the fragment is a whole datagram (that is, both the Fragment
  Offset field and the M flag are zero), then it does not need
  any further reassembly and should be processed as a fully
  reassembled packet (i.e., updating Next Header, adjust Payload
  Length, removing the Fragment header, etc.).  Any other
  fragments that match this packet (i.e., the same IPv6 Source
  Address, IPv6 Destination Address, and Fragment Identification)
  should be processed independently.

RFC 8200 4.5:
  The Next Header values in the Fragment headers of different
  fragments of the same original packet may differ.  Only the value
  from the Offset zero fragment packet is used for reassembly.

RFC 8200 4.5:
  The number and content of the headers preceding the Fragment
  header of different fragments of the same original packet may
  differ.  Whatever headers are present, preceding the Fragment
  header in each fragment packet, are processed when the packets
  arrive, prior to queueing the fragments for reassembly.  Only
  those headers in the Offset zero fragment packet are retained in
  the reassembled packet.
-/
/-- Bind a reassembly record to its received bytes (RFC 8200 3 and 4.5).
The identification and addresses are read from that packet, the preceding
Next Header really points at its Fragment header, and no synthetic length or
offset can evade the wire limits. Only non-atomic fragments enter reassembly. -/
def Ipv6FragmentOf (cfg : Ipv6Config) (b : Bytes) (f : Ipv6Fragment) : Prop :=
  ¬ Ipv6MustReject cfg b ∧
  ∃ p e, ipv6Meaning cfg b = some p ∧ e ∈ p.exts ∧
    e.ext = .fragment f.offset f.more f.ident ∧
    p.tail = .fragmentData (e.pos + 8) ∧
    f.src = p.header.src ∧ f.dst = p.header.dst ∧
    f.perFragment = b.take e.pos ∧ f.nextHeader = e.nextHeader ∧ f.data = p.body ∧
    f.nhField = (match (p.exts.filter (fun h => h.pos < e.pos)).getLast? with
      | some h => h.pos
      | none => 6)

/- RFC text (verbatim):
RFC 8200 4.5:
  The Next Header values in the Fragment headers of different
  fragments of the same original packet may differ.  Only the value
  from the Offset zero fragment packet is used for reassembly.

RFC 8200 4.5:
  If the fragment is a whole datagram (that is, both the Fragment
  Offset field and the M flag are zero), then it does not need
  any further reassembly and should be processed as a fully
  reassembled packet (i.e., updating Next Header, adjust Payload
  Length, removing the Fragment header, etc.).  Any other
  fragments that match this packet (i.e., the same IPv6 Source
  Address, IPv6 Destination Address, and Fragment Identification)
  should be processed independently.

RFC 8200 4.5:
  The number and content of the headers preceding the Fragment
  header of different fragments of the same original packet may
  differ.  Whatever headers are present, preceding the Fragment
  header in each fragment packet, are processed when the packets
  arrive, prior to queueing the fragments for reassembly.  Only
  those headers in the Offset zero fragment packet are retained in
  the reassembled packet.
-/
/-- Reconstruct the received fragment's packet from its recorded fields (RFC
8200 4.5). `Ipv6FragmentOf` must hold, so truncating Nat encodings cannot make
out-of-range offsets or lengths into valid reassembly records. -/
def Ipv6Fragment.wire (f : Ipv6Fragment) : Bytes :=
  f.perFragment ++ [UInt8.ofNat f.nextHeader, 0] ++
    natBytes 2 (8 * f.offset + if f.more then 1 else 0) ++
    natBytes 4 f.ident.toNat ++ f.data

/- RFC text (verbatim):
RFC 8200 4.5:
  If the fragment is a whole datagram (that is, both the Fragment
  Offset field and the M flag are zero), then it does not need
  any further reassembly and should be processed as a fully
  reassembled packet (i.e., updating Next Header, adjust Payload
  Length, removing the Fragment header, etc.).  Any other
  fragments that match this packet (i.e., the same IPv6 Source
  Address, IPv6 Destination Address, and Fragment Identification)
  should be processed independently.

RFC 6946 4:
  A host that receives an IPv6 packet that includes a Fragment
  Header with the "Fragment Offset" equal to 0 and the "M" flag
  equal to 0 MUST process that packet in isolation from any other
  packets/fragments, even if such packets/fragments contain the same
  set {IPv6 Source Address, IPv6 Destination Address, Fragment
  Identification}.  A received atomic fragment should be
  "reassembled" from the contents of that sole fragment.
-/
/-- Process one atomic Fragment header as a completed packet: remove the header,
restore its predecessor's Next Header, adjust Payload Length, and leave pending
fragment queues unchanged (RFC 8200 4.5, RFC 6946 section 3). The wire meaning
still describes the bytes as received; this relation describes processing. -/
def Ipv6AtomicProcessing (cfg : Ipv6Config) (b out : Bytes)
    (held remaining : List Ipv6Fragment) : Prop :=
  ∃ p e ident, ipv6Meaning cfg b = some p ∧ e ∈ p.exts ∧
    e.ext = .fragment 0 false ident ∧
    let predecessor := match (p.exts.filter (fun h => h.pos < e.pos)).getLast? with
      | some h => h.pos
      | none => 6
    out = overwrite (overwrite
      (b.take e.pos ++ slice b (e.pos + 8) (40 + v6PacketPayloadLength b - e.pos - 8))
      predecessor [UInt8.ofNat e.nextHeader]) 4 (natBytes 2 (v6PayloadLength b - 8)) ∧
    remaining = held

/- RFC text (verbatim):
RFC 8200 4.5:
  The following rules govern reassembly:

  An original packet is reassembled only from fragment packets that
  have the same Source Address, Destination Address, and Fragment
  Identification.
-/
/-- "An original packet is reassembled only from fragment packets that have the
same Source Address, Destination Address, and Fragment Identification." -/
def SameIpv6Packet (a c : Ipv6Fragment) : Prop :=
  a.src = c.src ∧ a.dst = c.dst ∧ a.ident = c.ident

/- RFC text (verbatim):
RFC 8200 4.5:
  It should be noted that fragments may be duplicated in the
  network.  Instead of treating these exact duplicate fragments
  as overlapping fragments, an implementation may choose to
  detect this case and drop exact duplicate fragments while
  keeping the other fragments belonging to the same packet.

RFC 5722 Abstract:
  The fragmentation and reassembly algorithm specified in the base IPv6
  specification allows fragments to overlap.  This document
  demonstrates the security issues associated with allowing overlapping
  fragments and updates the IPv6 specification to explicitly forbid
  overlapping fragments.
-/
/- RFC text (verbatim):
RFC 8200 4.5:
  The Per-Fragment headers of the reassembled packet consists of all
  headers up to, but not including, the Fragment header of the first
  fragment packet (that is, the packet whose Fragment Offset is
  zero), with the following two changes:

RFC 8200 4.5:
  Only the value from the Offset zero fragment packet is used for
  reassembly.
-/
/-- Two fragments overlap: some octet of the Fragmentable Part lies in both,
or an empty non-atomic fragment falls strictly inside another fragment's span
or sets a conflicting final end. Exact duplicates may be dropped instead of
treated as overlapping ("an implementation may choose to detect this case and
drop exact duplicate fragments"); for offset-zero fragments, exact duplicates
must also agree on `nextHeader` and unfragmentable extension headers past the
40-octet base IPv6 header (excluding mutable Hop Limit and Traffic Class/ECN). -/
def Ipv6Overlap (dropDuplicates : Bool) (a c : Ipv6Fragment) : Prop :=
  ((a.start < a.stop ∧ c.start < c.stop ∧ a.start < c.stop ∧ c.start < a.stop) ∨
   (a.start = a.stop ∧ ((c.start < a.start ∧ a.start < c.stop) ∨ (a.more = false ∧ a.stop < c.stop))) ∨
   (c.start = c.stop ∧ ((a.start < c.start ∧ c.start < a.stop) ∨ (c.more = false ∧ c.stop < a.stop)))) ∧
  ¬ (dropDuplicates = true ∧ a.offset = c.offset ∧ a.data = c.data ∧ a.more = c.more ∧
    (a.offset = 0 → a.nextHeader = c.nextHeader ∧ a.perFragment.drop 40 = c.perFragment.drop 40))

/- RFC text (verbatim):
RFC 8200 4.5:
  o  If the first fragment does not include all headers through an
     Upper-Layer header, then that fragment should be discarded and
     an ICMP Parameter Problem, Code 3, message should be sent to
     the source of the fragment, with the Pointer field set to zero.
  o  If any of the fragments being reassembled overlap with any
     other fragments being reassembled for the same packet,
     reassembly of that packet must be abandoned and all the
     fragments that have been received for that packet must be
     discarded, and no ICMP error messages should be sent.

RFC 8200 4.5:
  The Payload Length of the reassembled packet is computed from
  the length of the Per-Fragment headers and the length and
  offset of the last fragment.  For example, a formula for
  computing the Payload Length of the reassembled original packet
  is:

RFC 8200 4.5:
  The Fragment header is not present in the final, reassembled
  packet.

RFC 8200 4.5:
  PL.orig = PL.first - FL.first - 8 + (8 * FO.last) + FL.last
-/
/-- `r` (octets) is the packet reassembled from fragments `fs` (positions in `fs`
are distinct receptions). "If any of the fragments being reassembled overlap with
any other fragments being reassembled for the same packet, reassembly of that
packet must be abandoned"; "If insufficient fragments are received to complete
reassembly of a packet within 60 seconds of the reception of the first-arriving
fragment of that packet, reassembly of that packet must be abandoned". The
Per-Fragment headers come from the offset-zero fragment, with its last Next
Header taken from that fragment's Fragment header and the Payload Length
"computed from the length of the Per-Fragment headers and the length and offset
of the last fragment"; the Fragmentable Part is the fragments' data at their
offsets; "The Fragment header is not present in the final, reassembled
packet". Each fragment's `data` is every octet after its Fragment header (for
the offset-zero fragment, the Extension and Upper-Layer headers and then the
first fragment), placed at 8 * Fragment Offset: the reading `Ipv6Fragmentation`
explains, under which `plOrig` is the RFC's "PL.orig = PL.first - FL.first - 8 +
(8 * FO.last) + FL.last". ECN is combined under RFC 3168 section 5.3, which
RFC 8200 section 4.5 expressly requires; the other Traffic Class and Flow Label
bits remain those of the first fragment. -/
def Ipv6Reassembly (dropDuplicates : Bool) (fs : List Ipv6Fragment) (r : Bytes) : Prop :=
  ∃ first last : Ipv6Fragment,
    first ∈ fs ∧ first.offset = 0 ∧ last ∈ fs ∧ last.more = false ∧
    (∀ a ∈ fs, ∀ c ∈ fs, SameIpv6Packet a c) ∧
    (∀ (i j : Nat) (a c : Ipv6Fragment), i ≠ j → fs[i]? = some a → fs[j]? = some c →
      ¬ Ipv6Overlap dropDuplicates a c) ∧
    (∀ f ∈ fs, f.stop ≤ last.stop) ∧
    (∀ f ∈ fs, f.more = false → f.stop = last.stop) ∧
    (∀ k, k < last.stop → ∃ f ∈ fs, f.start ≤ k ∧ k < f.stop) ∧
    (∀ a ∈ fs, ∀ c ∈ fs, c.arrival ≤ a.arrival + 60) ∧
    EcnReassembly (fs.map (fun f => v6TrafficClass f.perFragment % 4)) (v6TrafficClass r % 4) ∧
    let plOrig := first.perFragment.length - 40 + last.stop
    plOrig ≤ 65535 ∧
    let base := overwrite (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]) 4
      (natBytes 2 plOrig)
    let hdr := overwrite base 1
      [UInt8.ofNat (byteAt base 1 / 64 * 64 + (v6TrafficClass r % 4) * 16 + byteAt base 1 % 16)]
    r.take first.perFragment.length = hdr ∧
    r.length = first.perFragment.length + last.stop ∧
    ∀ f ∈ fs, slice r (first.perFragment.length + f.start) f.data.length = f.data

/- RFC text (verbatim):
RFC 8200 4.5:
  o  If insufficient fragments are received to complete reassembly
     of a packet within 60 seconds of the reception of the first-
     arriving fragment of that packet, reassembly of that packet
     must be abandoned and all the fragments that have been received
     for that packet must be discarded.  If the first fragment
     (i.e., the one with a Fragment Offset of zero) has been
     received, an ICMP Time Exceeded -- Fragment Reassembly Time
     Exceeded message should be sent to the source of that fragment.

RFC 8200 4.5:
  o  If the first fragment does not include all headers through an
     Upper-Layer header, then that fragment should be discarded and
     an ICMP Parameter Problem, Code 3, message should be sent to
     the source of the fragment, with the Pointer field set to zero.
  o  If any of the fragments being reassembled overlap with any
     other fragments being reassembled for the same packet,
     reassembly of that packet must be abandoned and all the
     fragments that have been received for that packet must be
     discarded, and no ICMP error messages should be sent.
-/
/-- "If insufficient fragments are received to complete reassembly ... within 60
seconds ... If the first fragment (i.e., the one with a Fragment Offset of zero)
has been received, an ICMP Time Exceeded -- Fragment Reassembly Time Exceeded
message should be sent"; after an overlap, "no ICMP error messages should be
sent". -/
def ipv6ReassemblyTimeout : Nat := 60

/- RFC text (verbatim):
RFC 8200 4.5:
  o  If insufficient fragments are received to complete reassembly
     of a packet within 60 seconds of the reception of the first-
     arriving fragment of that packet, reassembly of that packet
     must be abandoned and all the fragments that have been received
     for that packet must be discarded.  If the first fragment
     (i.e., the one with a Fragment Offset of zero) has been
     received, an ICMP Time Exceeded -- Fragment Reassembly Time
     Exceeded message should be sent to the source of that fragment.
-/
/-- Why reassembly of one packet was abandoned. -/
inductive Ipv6ReassemblyAbandon where
  /-- Insufficient fragments within `ipv6ReassemblyTimeout` seconds of the first
  arrival. -/
  | timeout
  /-- Two of the fragments overlap ("reassembly of that packet must be abandoned
  and all the fragments that have been received for that packet must be
  discarded"). -/
  | overlap
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 8200 4.5:
  o  If insufficient fragments are received to complete reassembly
     of a packet within 60 seconds of the reception of the first-
     arriving fragment of that packet, reassembly of that packet
     must be abandoned and all the fragments that have been received
     for that packet must be discarded.  If the first fragment
     (i.e., the one with a Fragment Offset of zero) has been
     received, an ICMP Time Exceeded -- Fragment Reassembly Time
     Exceeded message should be sent to the source of that fragment.
-/
/- RFC text (verbatim):
RFC 5722 4:
  When reassembling an IPv6 datagram, if one or more its constituent
  fragments is determined to be an overlapping fragment, the entire
  datagram (and any constituent fragments, including those not yet
  received) MUST be silently discarded.
-/
/-- The ICMPv6 report allowed when reassembly of fragments `fs` is abandoned
(RFC 8200 4.5, RFC 5722 4). `report` is the fragment quoted as the invoking
packet of the ICMPv6 error sent (on a timeout, a Time Exceeded code 1), or
`none` when nothing is sent. On a timeout, "If the first fragment (i.e., the
one with a Fragment Offset of zero) has been received, an ICMP Time Exceeded --
Fragment Reassembly Time Exceeded message should be sent to the source of that
fragment": the report may only be about a received offset-zero fragment (a
"should", so sending nothing is also allowed). On an overlap, RFC 5722 4
mandates silent discard ("MUST be silently discarded"), so no report may be
sent. -/
def Ipv6ReassemblyReport (fs : List Ipv6Fragment) (why : Ipv6ReassemblyAbandon)
    (report : Option Ipv6Fragment) : Prop :=
  match why, report with
  | _, none => True
  | .timeout, some f => f ∈ fs ∧ f.offset = 0
  | .overlap, some _ => False

/- RFC text (verbatim):
RFC 8200 5:
  A node must be able to accept a fragmented packet that, after
  reassembly, is as large as 1500 octets.  A node is permitted to
  accept fragmented packets that reassemble to more than 1500 octets.
  An upper-layer protocol or application that depends on IPv6
  fragmentation to send packets larger than the MTU of a path should
  not send packets larger than 1500 octets unless it has assurance that
  the destination is capable of reassembling packets of that larger
  size.
-/
/-- "A node must be able to accept a fragmented packet that, after reassembly, is
as large as 1500 octets" (RFC 8200 5). -/
def ipv6MinReassembly : Nat := 1500

/- RFC text (verbatim):
RFC 8200 4.5:
  The following rules govern reassembly:

  An original packet is reassembled only from fragment packets that
  have the same Source Address, Destination Address, and Fragment
  Identification.

RFC 8200 5:
  A node must be able to accept a fragmented packet that, after
  reassembly, is as large as 1500 octets.  A node is permitted to
  accept fragmented packets that reassemble to more than 1500 octets.
  An upper-layer protocol or application that depends on IPv6
  fragmentation to send packets larger than the MTU of a path should
  not send packets larger than 1500 octets unless it has assurance that
  the destination is capable of reassembling packets of that larger
  size.

RFC 7112 5:
  A host that receives a First Fragment that does not satisfy the
  above-stated requirement SHOULD discard the packet and SHOULD send an
  ICMPv6 error message to the source address of the offending packet
  (subject to the rules for ICMPv6 errors specified in [RFC4443]).
  However, for backwards compatibility, implementations MAY include a
  configuration option that allows such fragments to be accepted.
-/
/-- Complete packets within the required receive size are delivered when their
ECN combination permits reassembly. RFC 3168 section 5.3 forbids reassembling CE
with Not-ECT; CE without Not-ECT retains the minimum-size delivery requirement.
The first fragment must include the complete header chain for a profile that
discards incomplete first fragments (RFC 7112 section 5, RFC 8200 section 4.5).
That receive-processing failure is may-reject, so merely passing the mandatory
fragment decoder checks does not remove the permitted rejection. -/
structure Ipv6ReassemblyContract (cfg : Ipv6Config) (dropDuplicates : Bool)
    (reasm : List Ipv6Fragment → Option Bytes) : Prop where
  sound : ∀ fs r, reasm fs = some r →
    (∀ f ∈ fs, Ipv6FragmentOf cfg f.wire f) ∧ Ipv6Reassembly dropDuplicates fs r
  delivers_1500 : ∀ fs r, (∀ f ∈ fs, Ipv6FragmentOf cfg f.wire f) →
    (∀ f ∈ fs, ¬ Ipv6HasError cfg f.wire .firstFragmentIncomplete) →
    ¬ ((∃ f ∈ fs, v6TrafficClass f.perFragment % 4 = 0) ∧
       (∃ f ∈ fs, v6TrafficClass f.perFragment % 4 = 3)) →
    Ipv6Reassembly dropDuplicates fs r → r.length ≤ ipv6MinReassembly →
    ∃ r', reasm fs = some r'

/-! ## IPv6 forwarding (RFC 8200 3, 4.4, 5; RFC 4443 3.2, 3.3; RFC 4291 2.5.2, 2.5.3, 2.5.6, 2.7) -/

/- RFC text (verbatim):
RFC 4443 3.1:
  One specific case in which a Destination Unreachable message is sent
  with a code 3 is in response to a packet received by a router from a
  point-to-point link, destined to an address within a subnet assigned
  to that same link (other than one of the receiving router's own
  addresses).  In such a case, the packet MUST NOT be forwarded back
  onto the arrival link.

RFC 4291 2.7:
  0  reserved
  1  Interface-Local scope
  2  Link-Local scope
  3  reserved
  4  Admin-Local scope
  5  Site-Local scope
  6  (unassigned)
  7  (unassigned)
  8  Organization-Local scope
  9  (unassigned)
  A  (unassigned)
  B  (unassigned)
  C  (unassigned)
  D  (unassigned)
  E  Global scope
  F  reserved

RFC 4443 3.1:
  If the reason for the failure to deliver is that the destination is
  beyond the scope of the source address, the Code field is set to 2.
  This condition can occur only when the scope of the source address is
  smaller than the scope of the destination address (e.g., when a
  packet has a link-local source address and a global-scope destination
  address) and the packet cannot be delivered to the destination
  without leaving the scope of the source address.
-/
/-- The outgoing link a router has chosen for a packet. `leavesZone s` says that
the outgoing interface is outside the arrival interface's region of scope `s`
(the multicast scop values of RFC 4291 2.7: 1 interface-local, 2 link-local, 4
admin-local, 5 site-local, 8 organization-local, E global); `leavesZone 2` means
the packet would go to another link. Where those regions end is configuration
of the router, so it states them. -/
structure Ipv6OutLink where
  mtu : Nat
  leavesZone : Nat → Bool
  /-- Arrival/route facts needed for the point-to-point return prohibition
  (RFC 4443 3.1). -/
  arrivalPointToPoint : Bool := false
  sameAsArrival : Bool := false
  destinationOnArrivalSubnet : BitVec 128 → Bool := fun _ => false
  ownAddress : BitVec 128 → Bool := fun _ => false

/- RFC text (verbatim):
RFC 4443 3.1:
  One specific case in which a Destination Unreachable message is sent
  with a code 3 is in response to a packet received by a router from a
  point-to-point link, destined to an address within a subnet assigned
  to that same link (other than one of the receiving router's own
  addresses).  In such a case, the packet MUST NOT be forwarded back
  onto the arrival link.
-/
/-- A router must not return a packet onto the point-to-point arrival link
when its destination is another address on that link's subnet (RFC 4443 3.1).
Destination Unreachable code three is an allowed response. -/
def Ipv6PointToPointLoop (link : Ipv6OutLink) (b : Bytes) : Prop :=
  link.arrivalPointToPoint = true ∧ link.sameAsArrival = true ∧
  link.destinationOnArrivalSubnet (BitVec.ofNat 128 (v6Dst b)) = true ∧
  link.ownAddress (BitVec.ofNat 128 (v6Dst b)) = false

/- RFC text (verbatim):
RFC 4291 2.5.2:
  The unspecified address must not be used as the destination address
  of IPv6 packets or in IPv6 Routing headers.  An IPv6 packet with a
  source address of unspecified must never be forwarded by an IPv6
  router.

RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.  A packet
  received on an interface with a destination address of loopback must
  be dropped.

RFC 4291 2.5.6:
  Routers must not forward any packets with Link-Local source or
  destination addresses to other links.

RFC 4291 2.7:
  Multicast addresses must not be used as source addresses in IPv6
  packets or appear in any Routing header.

RFC 4291 2.7:
  Routers must not forward any multicast packets beyond of the scope
  indicated by the scop field in the destination multicast address.

RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.  Nodes should not originate a packet to a
  multicast address whose scop field contains the reserved value F; if
  such a packet is sent or received, it must be treated the same as
  packets destined to a global (scop E) multicast address.
-/
/-- The address rules under which a router must not forward the packet `b` on
`link` (forwarding sends the packet out again, so every rule on sending applies):

* "An IPv6 packet with a source address of unspecified must never be forwarded by
  an IPv6 router" (2.5.2), and "The unspecified address must not be used as the
  destination address of IPv6 packets" (2.5.2).
* "An IPv6 packet with a destination address of loopback must never be sent
  outside of a single node and must never be forwarded by an IPv6 router", and
  "The loopback address must not be used as the source address in IPv6 packets
  that are sent outside of a single node" (2.5.3).
* "Routers must not forward any packets with Link-Local source or destination
  addresses to other links" (2.5.6).
* "Multicast addresses must not be used as source addresses" (2.7).
* "Routers must not forward any multicast packets beyond of the scope indicated by
  the scop field in the destination multicast address" (2.7), and a multicast
  destination with scop 0 "must be silently dropped" (2.7). -/
def Ipv6MustNotForward (link : Ipv6OutLink) (b : Bytes) : Prop :=
  let s := v6Src b
  let d := v6Dst b
  s = v6Unspecified ∨ d = v6Unspecified ∨ s = v6Loopback ∨ d = v6Loopback ∨
  ((v6IsLinkLocal s = true ∨ v6IsLinkLocal d = true) ∧ link.leavesZone 2 = true) ∨
  v6IsMulticast s = true ∨
  Ipv6PointToPointLoop link b ∨
  (v6IsMulticast d = true ∧ (v6MulticastScope d = 0 ∨ link.leavesZone (v6MulticastScope d) = true))

/- RFC text (verbatim):
RFC 8200 3:
  Hop Limit           8-bit unsigned integer.  Decremented by 1 by
                      each node that forwards the packet.  When
                      forwarding, the packet is discarded if Hop
                      Limit was zero when received or is decremented
                      to zero.  A node that is the destination of a
                      packet should not discard a packet with Hop
                      Limit equal to zero; it should process the
                      packet normally.

RFC 4443 3.3:
  Description

  If a router receives a packet with a Hop Limit of zero, or if a
  router decrements a packet's Hop Limit to zero, it MUST discard the
  packet and originate an ICMPv6 Time Exceeded message with Code 0 to
  the source of the packet.  This indicates either a routing loop or
  too small an initial Hop Limit value.

RFC 4443 3.2:
  Description

  A Packet Too Big MUST be sent by a router in response to a packet
  that it cannot forward because the packet is larger than the MTU of
  the outgoing link.  The information in this message is used as part
  of the Path MTU Discovery process [PMTU].

RFC 8200 4.5:
  The Fragment header is used by an IPv6 source to send a packet larger
  than would fit in the path MTU to its destination.  (Note: unlike
  IPv4, fragmentation in IPv6 is performed only by source nodes, not by
  routers along a packet's delivery path -- see Section 5.)  The
  Fragment header is identified by a Next Header value of 44 in the
  immediately preceding header and has the following format:
-/
/-- A router's decision for a packet it forwards on `link`. "the packet is
discarded if Hop Limit was zero when received or is decremented to zero" (RFC 8200
3) and the router "MUST discard the packet and originate an ICMPv6 Time Exceeded
message with Code 0" (RFC 4443 3.3); "A Packet Too Big MUST be sent by a router in
response to a packet that it cannot forward because the packet is larger than the
MTU of the outgoing link" (RFC 4443 3.2), with MTU "The Maximum Transmission Unit of the next-hop
link" (RFC 4443 3.2). Routers never fragment (RFC 8200 4.5: "fragmentation in IPv6 is
performed only by source nodes"). Otherwise the Hop Limit is "Decremented by 1".
A packet that an address rule forbids forwarding (`Ipv6MustNotForward`) is
discarded. Whether an ICMPv6 error is then allowed is decided by
`Icmp6ErrorResponse`. -/
inductive Ipv6ForwardOutcome where
  | forward (out : Bytes)
  | timeExceeded
  | packetTooBig (mtu : Nat)
  | addressUnreachable
  | headerError (error : Ipv6Error)
  | discard
  deriving DecidableEq, Repr

/- The allowed outcomes. When several reasons not to forward hold at once (the
Hop Limit runs out, the packet is too big, an address rule forbids it), the RFCs
give no order, so any of them is allowed, except that a multicast packet with scop
0 "must be silently dropped" (RFC 4291 2.7): only `discard`. -/
/- RFC text (verbatim):
RFC 8200 4:
  Extension headers (except for the Hop-by-Hop Options header) are not
  processed, inserted, or deleted by any node along a packet's delivery
  path, until the packet reaches the node (or each of the set of nodes,
  in the case of multicast) identified in the Destination Address field
  of the IPv6 header.

RFC 8200 4:
  The Hop-by-Hop Options header is not inserted or deleted, but may be
  examined or processed by any node along a packet's delivery path,
  until the packet reaches the node (or each of the set of nodes, in
  the case of multicast) identified in the Destination Address field of
  the IPv6 header.  The Hop-by-Hop Options header, when present, must
  immediately follow the IPv6 header.  Its presence is indicated by the
  value zero in the Next Header field of the IPv6 header.
-/
/-- A transit router processes only the IPv6 header and, when configured, the
Hop-by-Hop header (RFC 8200 4). It must not inspect subsequent destination-only
headers. The same option ordering and actions apply as at a destination. -/
def ipv6TransitErrors (cfg : Ipv6Config) (inspectHopByHop : Bool) (b : Bytes) : List Ipv6Error :=
  if b.length < 40 then [.truncated]
  else if v6Version b ≠ 6 then [.badVersion]
  else if inspectHopByHop ∧ (v6EarlyHbhError cfg b).isSome then
    (v6EarlyHbhError cfg b).toList
  else if b.length < 40 + v6PacketPayloadLength b then [.truncated]
  else if inspectHopByHop ∧ v6NextHeader b = nhHopByHop then
    let l := if v6PayloadLength b = 0 ∧ v6ValidJumboField b = none then b.drop 40 else v6Payload b
    if v6PayloadLength b = 0 ∧ v6ValidJumboField b = none ∧ l.length < 8 then [.jumboMalformed 4]
    else if l.length < 2 then [.extOverrun 6]
    else if 8 + 8 * byteAt l 1 > l.length then [.extOverrun 41]
    else
      let w := walkOptions cfg true 40 (v6PayloadLength b) 42 (slice l 2 (6 + 8 * byteAt l 1))
      w.soft ++ w.stop.toList ++
        (if v6PayloadLength b = 0 ∧ v6ValidJumboField b = none ∧ w.stop = none then
          [.jumboMalformed 4] else [])
  else if v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none then
    [.jumboMalformed 4]
  else []

/- RFC text (verbatim):
RFC 8200 3:
  Hop Limit           8-bit unsigned integer.  Decremented by 1 by
                      each node that forwards the packet.  When
                      forwarding, the packet is discarded if Hop
                      Limit was zero when received or is decremented
                      to zero.  A node that is the destination of a
                      packet should not discard a packet with Hop
                      Limit equal to zero; it should process the
                      packet normally.

RFC 8200 4:
  Extension headers (except for the Hop-by-Hop Options header) are not
  processed, inserted, or deleted by any node along a packet's delivery
  path, until the packet reaches the node (or each of the set of nodes,
  in the case of multicast) identified in the Destination Address field
  of the IPv6 header.
-/
/-- Forwarding preserves exactly the IP packet, excluding link padding, and
performs configured Hop-by-Hop processing before forwarding (RFC 8200 3-4).
The outgoing IPv6 link MTU is at least 1280 (section 5). -/
def Ipv6Forward (cfg : Ipv6Config) (inspectHopByHop : Bool)
    (link : Ipv6OutLink) (b : Bytes) (o : Ipv6ForwardOutcome) : Prop :=
  let scop0 := v6IsMulticast (v6Dst b) = true ∧ v6MulticastScope (v6Dst b) = 0
  let errors := ipv6TransitErrors cfg inspectHopByHop b
  link.mtu ≥ 1280 ∧
  match o with
  | .headerError e => e ∈ errors ∧ ¬ scop0
  | .discard => Ipv6MustNotForward link b
  | o =>
    (∀ e ∈ errors, e.mandatory = false) ∧
    match o with
    | .timeExceeded => v6HopLimit b ≤ 1 ∧ ¬ scop0
    | .packetTooBig m => m = link.mtu ∧ 40 + v6PacketPayloadLength b > link.mtu ∧ ¬ scop0
    | .addressUnreachable => Ipv6PointToPointLoop link b ∧ ¬ scop0
    | .forward out =>
      v6HopLimit b ≥ 2 ∧ 40 + v6PacketPayloadLength b ≤ link.mtu ∧ ¬ Ipv6MustNotForward link b ∧
      out = overwrite (b.take (40 + v6PacketPayloadLength b)) 7 [UInt8.ofNat (v6HopLimit b - 1)]
    | _ => False

/-! ## The upper-layer pseudo-header (RFC 8200 8.1) -/

/- RFC text (verbatim):
RFC 8200 8.1:
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                                                               |
  +                                                               +
  |                                                               |
  +                         Source Address                        +
  |                                                               |
  +                                                               +
  |                                                               |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                                                               |
  +                                                               +
  |                                                               |
  +                      Destination Address                      +
  |                                                               |
  +                                                               +
  |                                                               |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                   Upper-Layer Packet Length                   |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                      zero                     |  Next Header  |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
-/
/-- Source Address, Destination Address (the final destination), Upper-Layer
Packet Length (32 bits), three zero octets, Next Header. -/
def pseudoHeader6 (src dst : BitVec 128) (len nh : Nat) : Bytes :=
  natBytes 16 src.toNat ++ natBytes 16 dst.toNat ++ natBytes 4 len ++ [0, 0, 0, UInt8.ofNat nh]

/- RFC text (verbatim):
RFC 8200 8.1:
  o  The Next Header value in the pseudo-header identifies the
     upper-layer protocol (e.g., 6 for TCP or 17 for UDP).  It will
     differ from the Next Header value in the IPv6 header if there
     are extension headers between the IPv6 header and the upper-
     layer header.
  o  The Upper-Layer Packet Length in the pseudo-header is the
     length of the upper-layer header and data (e.g., TCP header
     plus TCP data).  Some upper-layer protocols carry their own
     length information (e.g., the Length field in the UDP header);
     for such protocols, that is the length used in the pseudo-
     header.  Other protocols (such as TCP) do not carry their own
     length information, in which case the length used in the
     pseudo-header is the Payload Length from the IPv6 header, minus
     the length of any extension headers present between the IPv6
     header and the upper-layer header.

RFC 8200 8.1:
  o  If the IPv6 packet contains a Routing header, the Destination
     Address used in the pseudo-header is that of the final
     destination.  At the originating node, that address will be in
     the last element of the Routing header; at the recipient(s),
     that address will be in the Destination Address field of the
     IPv6 header.

RFC 8200 8.1:
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                                                               |
  +                                                               +
  |                                                               |
  +                         Source Address                        +
  |                                                               |
  +                                                               +
  |                                                               |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                                                               |
  +                                                               +
  |                                                               |
  +                      Destination Address                      +
  |                                                               |
  +                                                               +
  |                                                               |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                   Upper-Layer Packet Length                   |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
  |                      zero                     |  Next Header  |
  +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
-/
/-- The pseudo-header at the final recipient (RFC 8200 8.1). UDP supplies its
own length; other covered upper layers use the payload remaining after extension
headers. A fragment must first be reassembled. Active routing-header formats
are handled by their own specifications, which must supply the final destination
to `pseudoHeader6` at the source. -/
def ipv6ReceivedPseudoHeader (p : Ipv6Packet) : Option Bytes :=
  match p.tail with
  | .upper nh _ =>
    let len := if nh = 17 ∧ be16 p.body 4 ≠ 0 then be16 p.body 4 else p.body.length
    if nh = 17 ∧ (p.body.length < 8 ∨ len < 8 ∨ len > p.body.length) then none
    else some (pseudoHeader6 p.header.src p.header.dst len nh)
  | _ => none

/- RFC text (verbatim):
RFC 8200 8.1:
  o  Unlike IPv4, the default behavior when UDP packets are
     originated by an IPv6 node is that the UDP checksum is not
     optional.  That is, whenever originating a UDP packet, an IPv6
     node must compute a UDP checksum over the packet and the
     pseudo-header, and, if that computation yields a result of
     zero, it must be changed to hex FFFF for placement in the UDP
     header.  IPv6 receivers must discard UDP packets containing a
     zero checksum and should log the error.

RFC 8200 8.1:
  o  As an exception to the default behavior, protocols that use UDP
     as a tunnel encapsulation may enable zero-checksum mode for a
     specific port (or set of ports) for sending and/or receiving.
     Any node implementing zero-checksum mode must follow the
     requirements specified in "Applicability Statement for the Use
     of IPv6 UDP Datagrams with Zero Checksums" [RFC6936].
-/
/-- Default IPv6 UDP receive rule (RFC 8200 8.1): a zero checksum is discarded,
and the nonzero checksum covers the UDP length, not trailing IP padding. The
tunnel-only zero-checksum exception is `Ipv6UdpReceiveChecksum`. -/
def Ipv6UdpDefaultChecksum (p : Ipv6Packet) : Prop :=
  ∃ off ph, p.tail = .upper 17 off ∧ ipv6ReceivedPseudoHeader p = some ph ∧
    be16 p.body 6 ≠ 0 ∧ ChecksumVerifies
      (ph ++ p.body.take (if be16 p.body 4 = 0 then p.body.length else be16 p.body 4))

/- RFC text (verbatim):
RFC 8200 8.1:
  o  Unlike IPv4, the default behavior when UDP packets are
     originated by an IPv6 node is that the UDP checksum is not
     optional.  That is, whenever originating a UDP packet, an IPv6
     node must compute a UDP checksum over the packet and the
     pseudo-header, and, if that computation yields a result of
     zero, it must be changed to hex FFFF for placement in the UDP
     header.  IPv6 receivers must discard UDP packets containing a
     zero checksum and should log the error.
-/
/-- Default IPv6 UDP send checksum, including conversion of a computed zero to
hex FFFF (RFC 8200 8.1). -/
def Ipv6UdpDefaultSendChecksum (p : Ipv6Packet) : Prop :=
  ∃ off ph, p.tail = .upper 17 off ∧ ipv6ReceivedPseudoHeader p = some ph ∧
    be16 p.body 4 = (if p.body.length > 65535 then 0 else p.body.length) ∧
    let sum := Wire.internetChecksum (toWire (ph ++ overwrite p.body 6 [0, 0]))
    be16 p.body 6 = (if sum = 0 then 65535 else sum)

/- RFC text (verbatim):
RFC 8200 8.1:
  o  As an exception to the default behavior, protocols that use UDP
     as a tunnel encapsulation may enable zero-checksum mode for a
     specific port (or set of ports) for sending and/or receiving.
     Any node implementing zero-checksum mode must follow the
     requirements specified in "Applicability Statement for the Use
     of IPv6 UDP Datagrams with Zero Checksums" [RFC6936].
-/
/-- RFC 8200 8.1: "As an exception to the default behavior, protocols that use
UDP as a tunnel encapsulation may enable zero-checksum mode for a specific
port (or set of ports) for sending and/or receiving." The two sets are the
UDP destination ports the mode is enabled for, one for each direction. "Any
node implementing zero-checksum mode must follow the requirements specified
in" (RFC 8200 8.1) RFC 6936, which is outside this file's list. -/
structure Ipv6UdpZeroChecksum where
  receive : Nat → Bool
  send : Nat → Bool

/- RFC text (verbatim):
RFC 8200 8.1:
  o  As an exception to the default behavior, protocols that use UDP
     as a tunnel encapsulation may enable zero-checksum mode for a
     specific port (or set of ports) for sending and/or receiving.
     Any node implementing zero-checksum mode must follow the
     requirements specified in "Applicability Statement for the Use
     of IPv6 UDP Datagrams with Zero Checksums" [RFC6936].
-/
/-- The default: the mode is enabled for no port. -/
def Ipv6UdpZeroChecksum.off : Ipv6UdpZeroChecksum :=
  { receive := fun _ => false, send := fun _ => false }

/- RFC text (verbatim):
RFC 8200 8.1:
  o  As an exception to the default behavior, protocols that use UDP
     as a tunnel encapsulation may enable zero-checksum mode for a
     specific port (or set of ports) for sending and/or receiving.
     Any node implementing zero-checksum mode must follow the
     requirements specified in "Applicability Statement for the Use
     of IPv6 UDP Datagrams with Zero Checksums" [RFC6936].

RFC 768 Fields:
  Checksum is the 16-bit one's complement of the one's complement sum of a
  pseudo header of information from the IP header, the UDP header, and the
  data,  padded  with zero octets  at the end (if  necessary)  to  make  a
  multiple of two octets.
-/
/-- A well-formed UDP datagram whose checksum field is zero, to destination
port `port` (RFC 768: the Destination Port is the second 16-bit field). -/
def Ipv6UdpZeroChecksumTo (p : Ipv6Packet) (port : Nat) : Prop :=
  ∃ off ph, p.tail = .upper 17 off ∧ ipv6ReceivedPseudoHeader p = some ph ∧
    be16 p.body 6 = 0 ∧ be16 p.body 2 = port

/- RFC text (verbatim):
RFC 8200 8.1:
  o  Unlike IPv4, the default behavior when UDP packets are
     originated by an IPv6 node is that the UDP checksum is not
     optional.  That is, whenever originating a UDP packet, an IPv6
     node must compute a UDP checksum over the packet and the
     pseudo-header, and, if that computation yields a result of
     zero, it must be changed to hex FFFF for placement in the UDP
     header.  IPv6 receivers must discard UDP packets containing a
     zero checksum and should log the error.
-/
/-- The IPv6 UDP receive rule with the exception (RFC 8200 8.1): the default
rule, or a zero checksum on a port zero-checksum mode is enabled for
receiving on. "IPv6 receivers must discard UDP packets containing a zero
checksum" everywhere else. -/
def Ipv6UdpReceiveChecksum (mode : Ipv6UdpZeroChecksum) (p : Ipv6Packet) : Prop :=
  Ipv6UdpDefaultChecksum p ∨
    ∃ port, mode.receive port = true ∧ Ipv6UdpZeroChecksumTo p port

/- RFC text (verbatim):
RFC 8200 8.1:
  o  As an exception to the default behavior, protocols that use UDP
     as a tunnel encapsulation may enable zero-checksum mode for a
     specific port (or set of ports) for sending and/or receiving.
     Any node implementing zero-checksum mode must follow the
     requirements specified in "Applicability Statement for the Use
     of IPv6 UDP Datagrams with Zero Checksums" [RFC6936].
-/
/-- The IPv6 UDP send rule with the exception (RFC 8200 8.1): the default
checksum, or a zero checksum to a port zero-checksum mode is enabled for
sending on. -/
def Ipv6UdpSendChecksum (mode : Ipv6UdpZeroChecksum) (p : Ipv6Packet) : Prop :=
  Ipv6UdpDefaultSendChecksum p ∨
    ∃ port, mode.send port = true ∧ Ipv6UdpZeroChecksumTo p port ∧
      be16 p.body 4 = (if p.body.length > 65535 then 0 else p.body.length)

/-- With the mode off, the receive rule is the default rule. -/
theorem ipv6UdpReceiveChecksum_default (p : Ipv6Packet) :
    Ipv6UdpReceiveChecksum .off p ↔ Ipv6UdpDefaultChecksum p := by
  simp [Ipv6UdpReceiveChecksum, Ipv6UdpZeroChecksum.off]

/-- With the mode off, the send rule is the default rule. -/
theorem ipv6UdpSendChecksum_default (p : Ipv6Packet) :
    Ipv6UdpSendChecksum .off p ↔ Ipv6UdpDefaultSendChecksum p := by
  simp [Ipv6UdpSendChecksum, Ipv6UdpZeroChecksum.off]

/- RFC text (verbatim):
RFC 2675 5.1:
  When determining what MSS value to send, if the MTU of the directly
  attached interface minus 60 [IPv6, Section 8.3] is greater than or
  equal to 65,535, then set the MSS value to 65,535.
-/
/-- RFC 2675 section 5.1: advertise 65535 when the directly attached MTU
minus the ordinary IPv6/TCP headers reaches that value. -/
def JumboTcpMssSent (interfaceMtu mss : Nat) : Prop :=
  mss = min 65535 (interfaceMtu - 60)

/- RFC text (verbatim):
RFC 8200 8.3:
  When computing the maximum payload size available for upper-layer
  data, an upper-layer protocol must take into account the larger size
  of the IPv6 header relative to the IPv4 header.  For example, in
  IPv4, TCP's Maximum Segment Size (MSS) option is computed as the
  maximum packet size (a default value or a value learned through Path
  MTU Discovery) minus 40 octets (20 octets for the minimum-length IPv4
  header and 20 octets for the minimum-length TCP header).  When using
  TCP over IPv6, the MSS must be computed as the maximum packet size
  minus 60 octets, because the minimum-length IPv6 header (i.e., an
  IPv6 header with no extension headers) is 20 octets longer than a
  minimum-length IPv4 header.

RFC 2675 5.1:
  When an MSS value of 65,535 is received, it is to be treated as
  infinity.  The actual MSS is determined by subtracting 60 from the
  value learned by performing Path MTU Discovery [MTU-DISC] over the
  path to the TCP peer.
-/
/-- RFC 2675 section 5.1: received MSS 65535 is infinity; the effective data
limit then comes from PMTU minus the ordinary sixty header octets. Extensions
and TCP options consume additional space under RFC 8200 section 8.3. -/
def JumboTcpMssReceived (advertised pathMtu effective : Nat) : Prop :=
  effective = if advertised = 65535 then pathMtu - 60 else min advertised (pathMtu - 60)

/- RFC text (verbatim):
RFC 2675 5.2:
  When a TCP packet is to be sent with an Urgent Pointer (i.e., the URG
  bit set), first calculate the offset from the Sequence Number to the
  Urgent Pointer.  If the offset is less than 65,535, fill in the
  Urgent field and continue with the normal TCP processing.  If the
  offset is greater than 65,535, and the offset is greater than or
  equal to the length of the TCP data, fill in the Urgent Pointer with
  65,535 and continue with the normal TCP processing.  Otherwise, the
  TCP packet must be split into two pieces.  The first piece contains
  data up to, but not including the data pointed to by the Urgent
  Pointer, and the Urgent field is set to 65,535 to indicate that the
  Urgent Pointer is beyond the end of this packet.  The second piece
  can then be sent with the Urgent field set normally.

RFC 2675 2:
  Opt Data Len          8-bit value 4.

  Jumbo Payload Length  32-bit unsigned integer.  Length of the IPv6
                        packet in octets, excluding the IPv6 header
                        but including the Hop-by-Hop Options header
                        and any other extension headers present.
                        Must be greater than 65,535.
-/
/-- RFC 2675 section 5.2, in its three cases. An offset "less than 65,535" is
sent as it is. An offset at least 65,535 and "greater than or equal to the
length of the TCP data" (including `urgentOffset = 65535` when `dataLength ≤ 65535`,
such as a zero-payload ACK where the urgent byte lies beyond this segment) is
sent as the 65,535 sentinel without splitting. "Otherwise" (an offset of at
least 65,535 strictly inside the data) "the TCP packet must be split into two
pieces": the first piece, sent with the sentinel, holds data up to, but not
including, the octet the Urgent Pointer names, and "It can be shorter, just as
long as it ends within 65,534 bytes of the Urgent Pointer". `firstPiece = none`
means no split; `some first` is the first piece's length. The wire field here is
for the first piece; the second piece's ordinary urgent field is
`urgentOffset - first`. -/
def JumboTcpUrgentSend (urgentOffset dataLength wirePointer : Nat)
    (firstPiece : Option Nat) : Prop :=
  if urgentOffset < 65535 then firstPiece = none ∧ wirePointer = urgentOffset
  else if 65535 ≤ urgentOffset ∧ dataLength ≤ urgentOffset then
    firstPiece = none ∧ wirePointer = 65535
  else ∃ first, firstPiece = some first ∧ first ≤ urgentOffset ∧
    first ≤ dataLength ∧ urgentOffset - first ≤ 65534 ∧ wirePointer = 65535

/- RFC text (verbatim):
RFC 2675 5.2:
  For TCP input processing, when a TCP packet is received with the URG
  bit set and an Urgent field of 65,535, the Urgent Pointer is
  calculated using an offset equal to the length of the TCP data,
  rather than the offset in the Urgent field.
-/
def jumboTcpUrgentReceived (wirePointer dataLength : Nat) : Nat :=
  if wirePointer = 65535 then dataLength else wirePointer

/- RFC text (verbatim):
RFC 8200 8.3:
  When computing the maximum payload size available for upper-layer
  data, an upper-layer protocol must take into account the larger size
  of the IPv6 header relative to the IPv4 header.  For example, in
  IPv4, TCP's Maximum Segment Size (MSS) option is computed as the
  maximum packet size (a default value or a value learned through Path
  MTU Discovery) minus 40 octets (20 octets for the minimum-length IPv4
  header and 20 octets for the minimum-length TCP header).  When using
  TCP over IPv6, the MSS must be computed as the maximum packet size
  minus 60 octets, because the minimum-length IPv6 header (i.e., an
  IPv6 header with no extension headers) is 20 octets longer than a
  minimum-length IPv4 header.
-/
/-- Maximum upper-layer data for a chosen packet size accounts for the forty
octet IPv6 header and all extension and upper-layer headers (RFC 8200 8.3).
For TCP without options or extensions this subtracts sixty octets, not forty. -/
def Ipv6UpperPayloadFits (packetSize extensionLength upperHeaderLength dataLength : Nat) : Prop :=
  40 + extensionLength + upperHeaderLength + dataLength ≤ packetSize

/- RFC text (verbatim):
RFC 8200 8.4:
  When an upper-layer protocol sends one or more packets in response to
  a received packet that included a Routing header, the response
  packet(s) must not include a Routing header that was automatically
  derived by "reversing" the received Routing header UNLESS the
  integrity and authenticity of the received Source Address and Routing
  header have been verified (e.g., via the use of an Authentication
  header in the received packet).  In other words, only the following
  kinds of packets are permitted in response to a received packet
  bearing a Routing header:

RFC 8200 8.4:
  o  Response packets that carry Routing headers that were derived
     by reversing the Routing header of the received packet IF AND
     ONLY IF the integrity and authenticity of the Source Address
     and Routing header from the received packet have been verified
     by the responder.
-/
/-- Response Routing headers may be derived by reversing a received route only
after authenticating the received source and route (RFC 8200 8.4). Derivation
provenance and authentication are results of route construction and the security
protocol, not facts inferable from equal output bytes; callers must supply those
actual results. Locally configured routes remain permitted. -/
def Ipv6ResponseRouting (cfg : Ipv6Config) (out : Bytes)
    (reversedReceivedRoute sourceAndRouteAuthenticated : Bool) : Prop :=
  ∃ p, ipv6Meaning cfg out = some p ∧
    ((∃ e ∈ p.exts, ∃ t s d, e.ext = .routing t s d) →
      reversedReceivedRoute = true → sourceAndRouteAuthenticated = true)

/-! # Part 4. ICMPv6 (RFC 4443) -/

/- RFC text (verbatim):
RFC 4443 3.1:
  Unused         This field is unused for all code values.
                 It must be initialized to zero by the originator
                 and ignored by the receiver.
  Description

RFC 4443 3.2:
  Type           2

  Code           Set to 0 (zero) by the originator and ignored by the
                 receiver.
-/
/-- The decoded messages (RFC 4443 sections 3 and 4). -/
inductive Icmp6Message where
  /-- Type 1. Codes 0-6 (and later codes, carried as received). Second word
  "unused ... initialized to zero by the originator and ignored by the
  receiver". -/
  | destinationUnreachable (code : BitVec 8) (invoking : Bytes)
  /-- Type 2. Code "Set to 0 (zero) by the originator and ignored by the
  receiver", so not part of the meaning. -/
  | packetTooBig (mtu : BitVec 32) (invoking : Bytes)
  /-- Type 3. Codes 0-1. -/
  | timeExceeded (code : BitVec 8) (invoking : Bytes)
  /-- Type 4. Codes 0-2 (RFC 4443), 3 (RFC 7112). Pointer: 32 bits. -/
  | parameterProblem (code : BitVec 8) (pointer : BitVec 32) (invoking : Bytes)
  /-- Type 128. -/
  | echoRequest (code : BitVec 8) (identifier sequence : BitVec 16) (data : Bytes)
  /-- Type 129. -/
  | echoReply (code : BitVec 8) (identifier sequence : BitVec 16) (data : Bytes)
  /-- Any other type below 128 (an error message). -/
  | otherError (type code : BitVec 8) (body : Bytes)
  /-- Any other type from 128 (an informational message). -/
  | otherInformational (type code : BitVec 8) (body : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4443 2.4:
  (b) If an ICMPv6 informational message of unknown type is received,
      it MUST be silently discarded.
-/
def icmp6IsKnown (t : Nat) : Bool := t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 128 ∨ t = 129

/- RFC text (verbatim):
RFC 4443 2.3:
  The checksum is the 16-bit one's complement of the one's complement
  sum of the entire ICMPv6 message, starting with the ICMPv6 message
  type field, and prepended with a "pseudo-header" of IPv6 header
  fields, as specified in [IPv6, Section 8.1].  The Next Header value
  used in the pseudo-header is 58.  (The inclusion of a pseudo-header
  in the ICMPv6 checksum is a change from IPv4; see [IPv6] for the
  rationale for this change.)
-/
inductive Icmp6Error where
  /-- Fewer than 8 octets for a type of this document (type, code, checksum and a
  32-bit field), fewer than 4 for any other type. -/
  | truncated
  /-- Checksum over the pseudo-header and message does not verify (RFC 4443 2.3). -/
  | badChecksum
  /-- Echo Request / Reply with a code other than 0 (4.1, 4.2: "Code 0").
  May-reject. -/
  | undefinedCode
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4443 2.3:
  The checksum is the 16-bit one's complement of the one's complement
  sum of the entire ICMPv6 message, starting with the ICMPv6 message
  type field, and prepended with a "pseudo-header" of IPv6 header
  fields, as specified in [IPv6, Section 8.1].  The Next Header value
  used in the pseudo-header is 58.  (The inclusion of a pseudo-header
  in the ICMPv6 checksum is a change from IPv4; see [IPv6] for the
  rationale for this change.)
-/
def Icmp6Error.mandatory : Icmp6Error → Bool
  | .undefinedCode => false
  | _ => true

/- RFC text (verbatim):
RFC 4443 2.3:
  The checksum is the 16-bit one's complement of the one's complement
  sum of the entire ICMPv6 message, starting with the ICMPv6 message
  type field, and prepended with a "pseudo-header" of IPv6 header
  fields, as specified in [IPv6, Section 8.1].  The Next Header value
  used in the pseudo-header is 58.  (The inclusion of a pseudo-header
  in the ICMPv6 checksum is a change from IPv4; see [IPv6] for the
  rationale for this change.)
-/
/-- The checksum covers “the entire ICMPv6 message, starting with the ICMPv6
message type field, and prepended with a "pseudo-header" ... The Next Header
value used in the pseudo-header is 58” (RFC 4443 2.3). At a receiver the
destination is the IPv6 header's Destination Address (RFC 8200 8.1). -/
def Icmp6ChecksumVerifies (src dst : BitVec 128) (m : Bytes) : Prop :=
  ChecksumVerifies (pseudoHeader6 src dst m.length nhIcmpv6 ++ m)

/- RFC text (verbatim):
RFC 4443 2.3:
  The checksum is the 16-bit one's complement of the one's complement
  sum of the entire ICMPv6 message, starting with the ICMPv6 message
  type field, and prepended with a "pseudo-header" of IPv6 header
  fields, as specified in [IPv6, Section 8.1].  The Next Header value
  used in the pseudo-header is 58.  (The inclusion of a pseudo-header
  in the ICMPv6 checksum is a change from IPv4; see [IPv6] for the
  rationale for this change.)
-/
def Icmp6HasError (src dst : BitVec 128) (m : Bytes) : Icmp6Error → Prop
  | .truncated => m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
  | .badChecksum => m.length ≥ 4 ∧ ¬ Icmp6ChecksumVerifies src dst m
  | .undefinedCode => m.length ≥ 2 ∧ (icmpType m = 128 ∨ icmpType m = 129) ∧ icmpCode m ≠ 0

/- RFC text (verbatim):
RFC 4443 2.1:
  ICMPv6 messages are grouped into two classes: error messages and
  informational messages.  Error messages are identified as such by a
  zero in the high-order bit of their message Type field values.  Thus,
  error messages have message types from 0 to 127; informational
  messages have message types from 128 to 255.
-/
def icmp6Meaning (m : Bytes) : Option Icmp6Message :=
  let t := icmpType m
  let c := BitVec.ofNat 8 (icmpCode m)
  if m.length < (if icmp6IsKnown t then 8 else 4) then none
  else if t = 1 then some (.destinationUnreachable c (m.drop 8))
  else if t = 2 then some (.packetTooBig (BitVec.ofNat 32 (be32 m 4)) (m.drop 8))
  else if t = 3 then some (.timeExceeded c (m.drop 8))
  else if t = 4 then some (.parameterProblem c (BitVec.ofNat 32 (be32 m 4)) (m.drop 8))
  else if t = 128 then
    some (.echoRequest c (BitVec.ofNat 16 (be16 m 4)) (BitVec.ofNat 16 (be16 m 6)) (m.drop 8))
  else if t = 129 then
    some (.echoReply c (BitVec.ofNat 16 (be16 m 4)) (BitVec.ofNat 16 (be16 m 6)) (m.drop 8))
  else if t < 128 then some (.otherError (BitVec.ofNat 8 t) c (m.drop 4))
  else some (.otherInformational (BitVec.ofNat 8 t) c (m.drop 4))

/- RFC text (verbatim):
RFC 4443 2.4:
  (a) If an ICMPv6 error message of unknown type is received at its
      destination, it MUST be passed to the upper-layer process that
      originated the packet that caused the error, where this can be
      identified (see Section 2.4, (d)).

RFC 4443 2.4:
  (b) If an ICMPv6 informational message of unknown type is received,
      it MUST be silently discarded.
-/
structure Icmp6ReceiverContract
    (dec : BitVec 128 → BitVec 128 → Bytes → Except Icmp6Error Icmp6Message) : Prop where
  rejects_for_real_errors : ∀ s d m e, dec s d m = .error e → Icmp6HasError s d m e
  rejects_when_required : ∀ s d m e, Icmp6HasError s d m e → e.mandatory = true →
    ∃ e', dec s d m = .error e'
  accepts_with_meaning : ∀ s d m x, dec s d m = .ok x → icmp6Meaning m = some x
  accepts_valid : ∀ s d m, (∀ e, ¬ Icmp6HasError s d m e) → ∃ x, dec s d m = .ok x

/- RFC text (verbatim):
RFC 4443 2.3:
  The checksum is the 16-bit one's complement of the one's complement
  sum of the entire ICMPv6 message, starting with the ICMPv6 message
  type field, and prepended with a "pseudo-header" of IPv6 header
  fields, as specified in [IPv6, Section 8.1].  The Next Header value
  used in the pseudo-header is 58.  (The inclusion of a pseudo-header
  in the ICMPv6 checksum is a change from IPv4; see [IPv6] for the
  rationale for this change.)
-/
/-- `m` is exactly what an originator sends from `src` to final destination `dst`
for message `x`: meaning `x`, unused second word zero (Destination Unreachable,
Time Exceeded), Packet Too Big code zero, Echo code zero, checksum computed over
pseudo-header and message with the field zeroed. -/
def Icmp6Encodes (src dst : BitVec 128) (x : Icmp6Message) (m : Bytes) : Prop :=
  (∀ e, ¬ Icmp6HasError src dst m e) ∧ icmp6Meaning m = some x ∧
  (pseudoHeader6 src dst m.length nhIcmpv6 ++ m) =
    withChecksum (pseudoHeader6 src dst m.length nhIcmpv6 ++ m) 42 ∧
  ((icmpType m = 1 ∨ icmpType m = 3) → be32 m 4 = 0) ∧
  (icmpType m = 2 → icmpCode m = 0) ∧
  (icmpType m = 1 → icmpCode m ≤ 6) ∧
  (icmpType m = 3 → icmpCode m ≤ 1) ∧
  (icmpType m = 4 → icmpCode m ≤ 3)

/-! ## ICMPv6 processing rules (RFC 4443 2.2, 2.4) -/

/- RFC text (verbatim):
RFC 4443 2.4:
  (e.3) A packet destined to an IPv6 multicast address.  (There are
        two exceptions to this rule: (1) the Packet Too Big Message
        (Section 3.2) to allow Path MTU discovery to work for IPv6
        multicast, and (2) the Parameter Problem Message, Code 2
        (Section 3.4) reporting an unrecognized IPv6 option (see
        Section 4.2 of [IPv6]) that has the Option Type highest-
        order two bits set to 10).

RFC 4443 2.4:
  (e.4) A packet sent as a link-layer multicast (the exceptions
        from e.3 apply to this case, too).

RFC 4443 2.4:
  (e.5) A packet sent as a link-layer broadcast (the exceptions
        from e.3 apply to this case, too).

RFC 4443 2.4:
  (e.6) A packet whose source address does not uniquely identify a
        single node -- e.g., the IPv6 Unspecified Address, an IPv6
        multicast address, or an address known by the ICMP message
        originator to be an IPv6 anycast address.
-/
/-- How the invoking packet arrived. -/
structure Ipv6Arrival where
  packet : Bytes
  /-- The frame was a link-layer multicast or broadcast: the one group flag
  the link hands up with an IPv6 packet (`StackBoundary.IpInput.ipv6`), since
  (e.4) and (e.5) treat the two alike. -/
  linkGroup : Bool
  /-- Whether the source is known to the originator as an anycast address. -/
  srcKnownAnycast : Bool
  /-- Whether the packet arrived on the node's internal loopback interface
  (RFC 4291 2.5.3: `::1` must never appear outside a single node). -/
  onLoopback : Bool := false

/- RFC text (verbatim):
RFC 4443 2.4:
  (c) Every ICMPv6 error message (type < 128) MUST include as much of
      the IPv6 offending (invoking) packet (the packet that caused the
      error) as possible without making the error message packet exceed
      the minimum IPv6 MTU [IPv6].

RFC 4443 2.4:
  (e) An ICMPv6 error message MUST NOT be originated as a result of
      receiving the following:

      (e.1) An ICMPv6 error message.

      (e.2) An ICMPv6 redirect message [IPv6-DISC].
-/
/-- The length of an invoking IPv6 packet inspected for RFC 4443 2.4 (e.1)-(e.2)
suppression and quoted under 2.4 (c): when `Payload Length = 0` with Hop-by-Hop
and no valid Jumbo Payload option, there is no declared payload bound, so the
received packet is preserved rather than truncated to 40 octets. -/
def v6ErrorInspectLength (b : Bytes) : Nat :=
  if v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ (v6ValidJumboField b).isNone then
    b.length
  else min b.length (40 + v6PacketPayloadLength b)

/-- The packet carries an ICMPv6 error message or a Redirect (type 137) as its
upper layer. Rules (e.1) and (e.2) have no exception for packets that fail other
checks, and the packets that trigger errors usually do not decode, so the
upper-layer header is found by skipping extension headers by their lengths
(`chainUpperAt`) over `v6ErrorInspectLength b`, not by the full decode: the
ICMPv6 type is the first octet of the upper-layer header, when that octet is
within the inspected packet. -/
def carriesIcmp6ErrorOrRedirect (a : Ipv6Arrival) : Prop :=
  let b := a.packet
  let lim := v6ErrorInspectLength b
  ∃ off, chainUpperAt (v6NextHeader b) 40 (slice b 40 (lim - 40)) = some (nhIcmpv6, off) ∧
    off < lim ∧ off < b.length ∧
    (byteAt b off < 128 ∨ byteAt b off = 137)

/- RFC text (verbatim):
RFC 4443 2.4:
  (e.3) A packet destined to an IPv6 multicast address.  (There are
        two exceptions to this rule: (1) the Packet Too Big Message
        (Section 3.2) to allow Path MTU discovery to work for IPv6
        multicast, and (2) the Parameter Problem Message, Code 2
        (Section 3.4) reporting an unrecognized IPv6 option (see
        Section 4.2 of [IPv6]) that has the Option Type highest-
        order two bits set to 10).
-/
/-- RFC 4443 2.4 (e): "An ICMPv6 error message MUST NOT be originated as a result
of receiving the following: (e.1) An ICMPv6 error message. (e.2) An ICMPv6
redirect message [IPv6-DISC]. (e.3) A packet destined to an IPv6 multicast address. (There
are two exceptions to this rule: (1) the Packet Too Big Message ... and (2) the
Parameter Problem Message, Code 2 ... reporting an unrecognized IPv6 option ...
that has the Option Type highest-order two bits set to 10). (e.4) A packet sent as
a link-layer multicast (the exceptions from e.3 apply to this case, too). (e.5) A
packet sent as a link-layer broadcast (the exceptions from e.3 apply to this case,
too). (e.6) A packet whose source address does not uniquely identify a single
node -- e.g., the IPv6 Unspecified Address, an IPv6 multicast address, or an
address known by the ICMP message originator to be an IPv6 anycast address."

`isMulticastException` says the error is Packet Too Big or a Parameter Problem
code 2 for an option with action bits 10. -/
/- RFC text (verbatim):
RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.
-/
def Icmp6ErrorForbidden (a : Ipv6Arrival) (isMulticastException : Bool) : Prop :=
  carriesIcmp6ErrorOrRedirect a ∨
  (v6IsMulticast (v6Dst a.packet) = true ∧ v6MulticastScope (v6Dst a.packet) = 0) ∨
  (isMulticastException = false ∧
    (v6IsMulticast (v6Dst a.packet) = true ∨ a.linkGroup = true)) ∨
  v6Src a.packet = 0 ∨ v6IsMulticast (v6Src a.packet) = true ∨ a.srcKnownAnycast = true ∨
  (a.onLoopback = false ∧ v6Src a.packet = v6Loopback)

/- RFC text (verbatim):
RFC 4443 2.4:
  (f) Finally, in order to limit the bandwidth and forwarding costs
      incurred by originating ICMPv6 error messages, an IPv6 node MUST
      limit the rate of ICMPv6 error messages it originates.  This
      situation may occur when a source sending a stream of erroneous
      packets fails to heed the resulting ICMPv6 error messages.
-/
/-- RFC 4443 2.4 (f): "an IPv6 node MUST limit the rate of ICMPv6 error messages
it originates". The limit is the node's choice (a token bucket of burst `burst`
and rate `perSecond` is recommended); `times` are origination times in seconds. In
every window of `w` seconds at most `burst + perSecond * w` errors leave. -/
def Icmp6RateLimited (burst perSecond : Nat) (times : List Nat) : Prop :=
  ∀ t w, (times.filter (fun x => t ≤ x ∧ x < t + w)).length ≤ burst + perSecond * w

/- RFC text (verbatim):
RFC 4443 2.4:
  (c) Every ICMPv6 error message (type < 128) MUST include as much of
      the IPv6 offending (invoking) packet (the packet that caused the
      error) as possible without making the error message packet exceed
      the minimum IPv6 MTU [IPv6].
-/
/-- RFC 4443 2.4 (c): "Every ICMPv6 error message (type < 128) MUST include as much
of the IPv6 offending (invoking) packet (the packet that caused the error) as
possible without making the error message packet exceed the minimum IPv6 MTU".
`extLen` is the length of extension headers on the error packet itself. -/
def Icmp6Quote (extLen : Nat) (invoking quote : Bytes) : Prop :=
  40 + extLen + 8 ≤ ipv6MinMtu ∧
  quote = invoking.take (ipv6MinMtu - 40 - extLen - 8)

/- RFC text (verbatim):
RFC 4443 2.2:
  - a multicast group address,
  - an anycast address implemented by the node, or
  - a unicast address that does not belong to the node

RFC 4443 2.4:
  (e.6) A packet whose source address does not uniquely identify a
        single node -- e.g., the IPv6 Unspecified Address, an IPv6
        multicast address, or an address known by the ICMP message
        originator to be an IPv6 anycast address.

RFC 4443 2.2:
  (a) If the message is a response to a message sent to one of the
      node's unicast addresses, the Source Address of the reply MUST be
      that same address.
-/
/-- The invoking packet was sent to one of the node's unicast addresses (not one
of its anycast addresses, not a multicast group). -/
def Ipv6NodeAddresses.unicastDst (n : Ipv6NodeAddresses) (dst : BitVec 128) : Prop :=
  (n.ownUnicast dst ∨ dst.toNat = v6Loopback) ∧
  ¬ n.ownAnycast dst ∧ dst.toNat ≠ 0 ∧ v6IsMulticast dst.toNat = false

/- RFC text (verbatim):
RFC 4443 2.2:
  (a) If the message is a response to a message sent to one of the
      node's unicast addresses, the Source Address of the reply MUST be
      that same address.

RFC 4443 2.2:
  the Source Address of the ICMPv6 packet MUST be a unicast address
  belonging to the node.  The address SHOULD be chosen according to
  the rules that would be used to select the source address for any
  other packet originated by the node, given the destination address
  of the packet.  However, it MAY be selected in an alternative way
  if this would lead to a more informative choice of address
  reachable from the destination of the ICMPv6 packet.

RFC 4443 2.2:
  - a multicast group address,
  - an anycast address implemented by the node, or
  - a unicast address that does not belong to the node
-/
/-- Source address of an originated ICMPv6 message (RFC 4443 2.2): "(a) If the
message is a response to a message sent to one of the node's unicast addresses,
the Source Address of the reply MUST be that same address. (b) If the message is
a response to a message sent to any other address, such as - a multicast group
address, - an anycast address implemented by the node, or - a unicast address
that does not belong to the node the Source Address of the ICMPv6 packet MUST be
a unicast address belonging to the node." In (b) the anycast addresses are listed
apart from the node's unicast addresses, so the source chosen in (b) is a unicast
address of the node that is not one of its anycast addresses. -/
def Icmp6SourceAddress (n : Ipv6NodeAddresses) (invokingDst src : BitVec 128) : Prop :=
  src.toNat ≠ 0 ∧ v6IsMulticast src.toNat = false ∧
  (n.unicastDst invokingDst → src = invokingDst) ∧
  (¬ n.unicastDst invokingDst → n.ownUnicast src ∧ ¬ n.ownAnycast src)

/- RFC text (verbatim):
RFC 4443 3.1:
  If the reason for the failure to deliver is lack of a matching entry
  in the forwarding node's routing table, the Code field is set to 0.

RFC 4443 3.1:
  If the reason for the failure to deliver is administrative
  prohibition (e.g., a "firewall filter"), the Code field is set to 1.

RFC 4443 3.1:
  If the reason for the failure to deliver cannot be mapped to any of
  other codes, the Code field is set to 3.  Example of such cases are
  an inability to resolve the IPv6 destination address into a
  corresponding link address, or a link-specific problem of some sort.

RFC 4443 3.1:
  A destination node SHOULD originate a Destination Unreachable message
  with Code 4 in response to a packet for which the transport protocol
  (e.g., UDP) has no listener, if that transport protocol has no
  alternative means to inform the sender.

RFC 4443 3.1:
  If the reason for the failure to deliver is that the packet with this
  source address is not allowed due to ingress or egress filtering
  policies, the Code field is set to 5.

RFC 4443 3.1:
  If the reason for the failure to deliver is that the route to the
  destination is a reject route, the Code field is set to 6.  This may
  occur if the router has been configured to reject all the traffic for
  a specific prefix.

RFC 4443 3.2:
  Description

  A Packet Too Big MUST be sent by a router in response to a packet
  that it cannot forward because the packet is larger than the MTU of
  the outgoing link.  The information in this message is used as part
  of the Path MTU Discovery process [PMTU].

RFC 8200 3:
  Hop Limit           8-bit unsigned integer.  Decremented by 1 by
                      each node that forwards the packet.  When
                      forwarding, the packet is discarded if Hop
                      Limit was zero when received or is decremented
                      to zero.  A node that is the destination of a
                      packet should not discard a packet with Hop
                      Limit equal to zero; it should process the
                      packet normally.

RFC 4443 3.3:
  An ICMPv6 Time Exceeded message with Code 1 is used to report
  fragment reassembly timeout, as specified in [IPv6, Section 4.5].
-/
/-- Why an ICMPv6 error is originated (RFC 4443 3.1-3.4, RFC 7112 5). -/
inductive Icmp6Cause where
  /-- Destination Unreachable code 0: "lack of a matching entry in the forwarding
  node's routing table". -/
  | noRoute
  /-- Code 1: "administrative prohibition (e.g., a "firewall filter")". -/
  | adminProhibited
  /-- Code 2: "the destination is beyond the scope of the source address". -/
  | beyondScope
  /-- Code 3: any other reason "that cannot be mapped to any of other codes", e.g.
  "inability to resolve the IPv6 destination address into a corresponding link
  address". -/
  | addressUnreachable
  /-- Code 4: "the transport protocol (e.g., UDP) has no listener", at a
  destination node, when "that transport protocol has no alternative means to
  inform the sender". -/
  | portUnreachable
  /-- Code 5: the packet is "not allowed due to ingress or egress filtering
  policies". -/
  | sourcePolicyFailed
  /-- Code 6: "the route to the destination is a reject route". -/
  | rejectRoute
  /-- Packet Too Big: the router "cannot forward because the packet is larger than
  the MTU of the outgoing link"; `mtu` is that link's MTU. -/
  | tooBig (mtu : Nat)
  /-- Time Exceeded code 0: Hop Limit "zero when received or ... decremented to
  zero" at a router. -/
  | hopLimitExceeded
  /-- Time Exceeded code 1: "fragment reassembly timeout" (when it may be sent:
  `Ipv6ReassemblyReport`). -/
  | reassemblyTimeout
  /-- Parameter Problem for a header error of the invoking packet. -/
  | headerError (e : Ipv6Error)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4443 3.1:
  Type           1

  Code           0 - No route to destination
                 1 - Communication with destination
                       administratively prohibited
                 2 - Beyond scope of source address
                 3 - Address unreachable
                 4 - Port unreachable
                 5 - Source address failed ingress/egress policy
                 6 - Reject route to destination
-/
def Icmp6Cause.unreachableCode : Icmp6Cause → Option Nat
  | .noRoute => some 0
  | .adminProhibited => some 1
  | .beyondScope => some 2
  | .addressUnreachable => some 3
  | .portUnreachable => some 4
  | .sourcePolicyFailed => some 5
  | .rejectRoute => some 6
  | _ => none

/- RFC text (verbatim):
RFC 4443 3.2:
  MTU            The Maximum Transmission Unit of the next-hop link.

RFC 8200 4.5:
  o  If insufficient fragments are received to complete reassembly
     of a packet within 60 seconds of the reception of the first-
     arriving fragment of that packet, reassembly of that packet
     must be abandoned and all the fragments that have been received
     for that packet must be discarded.  If the first fragment
     (i.e., the one with a Fragment Offset of zero) has been
     received, an ICMP Time Exceeded -- Fragment Reassembly Time
     Exceeded message should be sent to the source of that fragment.
-/
/-- The message an error for `cause` about invoking packet `inv` must be (RFC 4443
3.1-3.4): Destination Unreachable with the code of the cause; Packet Too Big
carrying "The Maximum Transmission Unit of the next-hop link" (RFC 4443 3.2), for a packet larger
than it; Time Exceeded code 0 for a packet whose Hop Limit is 0 or 1 (it reaches
zero when decremented), code 1 for a reassembly timeout, about the first fragment
(a fragment with offset 0 and M = 1; RFC 8200 4.5: sent "If the first fragment
(i.e., the one with a Fragment Offset of zero) has been received"); Parameter
Problem with the code and pointer of an error the invoking packet really has. The
quote is checked by `Icmp6ErrorResponse`. -/
def Icmp6ErrorFor (cfg : Ipv6Config) (inv : Bytes) (cause : Icmp6Cause) (x : Icmp6Message) : Prop :=
  match cause with
  | .tooBig mtu => 0 < mtu ∧ mtu < 2 ^ 32 ∧ 40 + v6PacketPayloadLength inv > mtu ∧
    ∃ q, x = .packetTooBig (BitVec.ofNat 32 mtu) q
  | .hopLimitExceeded => v6HopLimit inv ≤ 1 ∧ ∃ q, x = .timeExceeded 0 q
  | .reassemblyTimeout =>
    (∃ e ∈ (ipv6Walk cfg inv).exts, ∃ i, e.ext = .fragment 0 true i) ∧
    ∃ q, x = .timeExceeded 1 q
  | .headerError e =>
    Ipv6HasError cfg inv e ∧
    match e.report with
    | .parameterProblem c p => ∃ q, x = .parameterProblem (BitVec.ofNat 8 c) (BitVec.ofNat 32 p) q
    | .silent => False
  | c =>
    match c.unreachableCode with
    | some k => ∃ q, x = .destinationUnreachable (BitVec.ofNat 8 k) q
    | none => False

/- RFC text (verbatim):
RFC 4443 3.1:
  Destination Address

  Copied from the Source Address field of the invoking
  packet.
-/
/-- An originated ICMPv6 error packet `out` about arrival `a`, for `cause`: not
forbidden; its destination is "Copied from the Source Address field of the
invoking packet"; source per 2.2; extension headers are allowed and their actual
length is subtracted from the quote budget; the message encodes `x` and is the
message for the cause (`Icmp6ErrorFor`, so
only the codes RFC 4443 and RFC 7112 define: Destination Unreachable 0-6, Time
Exceeded 0-1, Parameter Problem 0-3, with the pointer of the reported error), and
quotes as much as fits. The Parameter Problem may report an option with action
bits 10 to a multicast destination (the e.3 exception) only for code 2 with the
pointer at that option's type. -/
def Icmp6ErrorResponse (cfg : Ipv6Config) (n : Ipv6NodeAddresses) (a : Ipv6Arrival)
    (cause : Icmp6Cause) (out : Bytes) (x : Icmp6Message) : Prop :=
  let src := BitVec.ofNat 128 (v6Src out)
  let dst := BitVec.ofNat 128 (v6Dst out)
  let exception := match x with
    | .packetTooBig .. => true
    | .parameterProblem c p _ =>
      decide (c.toNat = 2 ∧ optionAction (byteAt a.packet p.toNat) = 2)
    | _ => false
  a.packet.length ≥ 40 ∧ v6Version a.packet = 6 ∧
  ¬ Icmp6ErrorForbidden a exception ∧
  (cause = .portUnreachable →
    Ipv6DestinedForNode n true (BitVec.ofNat 128 (v6Dst a.packet)) ∧
    ∃ p nh off, ipv6Meaning cfg a.packet = some p ∧ p.tail = .upper nh off) ∧
  Icmp6ErrorFor cfg a.packet cause x ∧
  (∃ p off, Ipv6Encodes cfg p out ∧
    Ipv6NodeMaySend n (!a.onLoopback) p.header ∧
    p.tail = .upper nhIcmpv6 off ∧
    Icmp6Encodes src dst x p.body ∧
    match x with
    | .destinationUnreachable _ q | .packetTooBig _ q | .timeExceeded _ q
    | .parameterProblem _ _ q => Icmp6Quote (off - 40)
        (a.packet.take (v6ErrorInspectLength a.packet)) q
    | _ => False) ∧
  v6Dst out = v6Src a.packet ∧
  Icmp6SourceAddress n (BitVec.ofNat 128 (v6Dst a.packet)) src

/- RFC text (verbatim):
RFC 4443 2.4:
  (e.3) A packet destined to an IPv6 multicast address.  (There are
        two exceptions to this rule: (1) the Packet Too Big Message
        (Section 3.2) to allow Path MTU discovery to work for IPv6
        multicast, and (2) the Parameter Problem Message, Code 2
        (Section 3.4) reporting an unrecognized IPv6 option (see
        Section 4.2 of [IPv6]) that has the Option Type highest-
        order two bits set to 10).
-/
/-- Whether an error has the multicast exception of RFC 4443 2.4(e.3).
This is derived from its actual cause rather than supplied by the caller. -/
def Icmp6Cause.multicastException : Icmp6Cause → Bool
  | .tooBig _ => true
  | .headerError (.optionUnrecognized _ 2) => true
  | _ => false

/- RFC text (verbatim):
RFC 4443 2.4:
  (f) Finally, in order to limit the bandwidth and forwarding costs
      incurred by originating ICMPv6 error messages, an IPv6 node MUST
      limit the rate of ICMPv6 error messages it originates.  This
      situation may occur when a source sending a stream of erroneous
      packets fails to heed the resulting ICMPv6 error messages.

RFC 4443 2.4:
  Rate-limiting mechanisms that cannot cope with bursty traffic
  (e.g., traceroute) are not recommended; for example, a simple
  timer-based implementation, allowing an error message every T
  milliseconds (even with low values for T), is not reasonable.

RFC 4443 2.4:
  A recommended method for implementing the rate-limiting function
  is a token bucket, limiting the average rate of transmission to
  N, where N can be either packets/second or a fraction of the
  attached link's bandwidth, but allowing up to B error messages to
  be transmitted in a burst, as long as the long-term average is
  not exceeded.
-/
/-- The actual report for a forwarding or parsing decision. Mandatory errors
are suppressed only by RFC 4443 2.4(e) or the fixed rate limit in 2.4(f), tested
against the prior emission times with this emission appended. A caller cannot
claim rate exhaustion with a free Boolean. Parameters are positive finite
limits chosen for the node, and the supplied history consists of past sends. -/
def Icmp6ReportFor (cfg : Ipv6Config) (n : Ipv6NodeAddresses) (a : Ipv6Arrival)
    (cause : Icmp6Cause) (required : Prop) (burst perSecond now : Nat) (past : List Nat)
    (report : Option (Bytes × Icmp6Message)) : Prop :=
  burst > 0 ∧ perSecond > 0 ∧ (∀ t ∈ past, t ≤ now) ∧
  Icmp6RateLimited burst perSecond past ∧
  match report with
  | some (out, x) =>
    Icmp6RateLimited burst perSecond (past ++ [now]) ∧ Icmp6ErrorResponse cfg n a cause out x
  | none => ¬ required ∨ Icmp6ErrorForbidden a cause.multicastException ∨
    ¬ Icmp6RateLimited burst perSecond (past ++ [now])

/- RFC text (verbatim):
RFC 8200 4.4:
  If, after processing a Routing header of a received packet, an
  intermediate node determines that the packet is to be forwarded onto
  a link whose link MTU is less than the size of the packet, the node
  must discard the packet and send an ICMP Packet Too Big message to
  the packet's Source Address.

RFC 4443 3.2:
  Originating a Packet Too Big Message makes an exception to one of the
  rules as to when to originate an ICMPv6 error message.  Unlike other
  messages, it is sent in response to a packet received with an IPv6
  multicast destination address, or with a link-layer multicast or
  link-layer broadcast address.
-/
/-- Connect IPv6 forwarding decisions to the messages actually emitted (RFC
4443 3.2 and 3.3). Option and routing errors use RFC 8200 4.2 and 4.4's report
requirements. Forwarded packets and silent address discards generate no error. -/
def Icmp6ForwardReport (cfg : Ipv6Config) (inspectHopByHop : Bool)
    (n : Ipv6NodeAddresses) (link : Ipv6OutLink) (a : Ipv6Arrival)
    (outcome : Ipv6ForwardOutcome) (burst perSecond now : Nat) (past : List Nat)
    (report : Option (Bytes × Icmp6Message)) : Prop :=
  Ipv6Forward cfg inspectHopByHop link a.packet outcome ∧
  match outcome with
  | .timeExceeded => Icmp6ReportFor cfg n a .hopLimitExceeded True burst perSecond now past report
  | .packetTooBig mtu => Icmp6ReportFor cfg n a (.tooBig mtu) True burst perSecond now past report
  | .addressUnreachable => Icmp6ReportFor cfg n a .addressUnreachable False burst perSecond now past report
  | .headerError e => Icmp6ReportFor cfg n a (.headerError e)
      (¬ e.AllowedReport (v6IsMulticast (v6Dst a.packet)) .silent) burst perSecond now past report
  | _ => report = none

/- RFC text (verbatim):
RFC 8200 4:
  If, as a result of processing a header, the destination node is
  required to proceed to the next header but the Next Header value in
  the current header is unrecognized by the node, it should discard the
  packet and send an ICMP Parameter Problem message to the source of
  the packet, with an ICMP Code value of 1 ("unrecognized Next Header
  type encountered") and the ICMP Pointer field containing the offset
  of the unrecognized value within the original packet.  The same
  action should be taken if a node encounters a Next Header value of
  zero in any header other than an IPv6 header.

RFC 8200 4.2:
  The Option Type identifiers are internally encoded such that their
  highest-order 2 bits specify the action that must be taken if the
  processing IPv6 node does not recognize the Option Type:

RFC 8200 4.4:
  If Segments Left is non-zero, the node must discard the packet and
  send an ICMP Parameter Problem, Code 0, message to the packet's
  Source Address, pointing to the unrecognized Routing Type.

RFC 8200 4.5:
  o  If the length of a fragment, as derived from the fragment
     packet's Payload Length field, is not a multiple of 8 octets
     and the M flag of that fragment is 1, then that fragment must
     be discarded and an ICMP Parameter Problem, Code 0, message
     should be sent to the source of the fragment, pointing to the
     Payload Length field of the fragment packet.
-/
/-- Connect a destination's rejected packet to its required/optional report
(RFC 8200 4, 4.2, 4.4 and 4.5; RFC 4443 2.4). -/
def Icmp6RejectionReport (cfg : Ipv6Config) (n : Ipv6NodeAddresses) (a : Ipv6Arrival)
    (e : Ipv6Error) (burst perSecond now : Nat) (past : List Nat)
    (report : Option (Bytes × Icmp6Message)) : Prop :=
  Ipv6HasError cfg a.packet e ∧
  Icmp6ReportFor cfg n a (.headerError e)
    (¬ e.AllowedReport (v6IsMulticast (v6Dst a.packet)) .silent) burst perSecond now past report

/- RFC text (verbatim):
RFC 4443 2.4:
  (d) In cases where the internet-layer protocol is required to pass an
      ICMPv6 error message to the upper-layer process, the upper-layer
      protocol type is extracted from the original packet (contained in
      the body of the ICMPv6 error message) and used to select the
      appropriate upper-layer process to handle the error.

RFC 4443 2.4:
  (a) If an ICMPv6 error message of unknown type is received at its
      destination, it MUST be passed to the upper-layer process that
      originated the packet that caused the error, where this can be
      identified (see Section 2.4, (d)).

RFC 4443 2.4:
  In cases where it is not possible to retrieve the upper-layer
  protocol type from the ICMPv6 message, the ICMPv6 message is
  silently dropped after any IPv6-layer processing.  One example of
  such a case is an ICMPv6 message with an unusually large amount
  of extension headers that does not have the upper-layer protocol
  type due to truncation of the original packet to meet the minimum
  IPv6 MTU [IPv6] limit.  Another example is an ICMPv6 message with
  an ESP extension header for which it is not possible to decrypt
  the original packet due to either truncation or the
  unavailability of the state necessary to decrypt the packet.
-/
/-- What a node does with a received, accepted ICMPv6 message. -/
inductive Icmp6Action where
  | discard
  /-- Pass to the upper-layer process identified from the invoking packet. -/
  | toUpperLayer (protocol : Nat) (x : Icmp6Message)
  /-- Pass to processes receiving ICMP messages / the ICMPv6 user. -/
  | toIcmpUser (x : Icmp6Message)
  /-- Hand to the protocol that defines this type (ND, MLD, ...). -/
  | toTypeHandler (x : Icmp6Message)
  | reply (out : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4443 2.4:
  (d) In cases where the internet-layer protocol is required to pass an
      ICMPv6 error message to the upper-layer process, the upper-layer
      protocol type is extracted from the original packet (contained in
      the body of the ICMPv6 error message) and used to select the
      appropriate upper-layer process to handle the error.

RFC 4443 2.4:
  In cases where it is not possible to retrieve the upper-layer
  protocol type from the ICMPv6 message, the ICMPv6 message is
  silently dropped after any IPv6-layer processing.  One example of
  such a case is an ICMPv6 message with an unusually large amount
  of extension headers that does not have the upper-layer protocol
  type due to truncation of the original packet to meet the minimum
  IPv6 MTU [IPv6] limit.  Another example is an ICMPv6 message with
  an ESP extension header for which it is not possible to decrypt
  the original packet due to either truncation or the
  unavailability of the state necessary to decrypt the packet.
-/
/-- The upper-layer protocol of an invoking packet, from its header chain (RFC
4443 2.4 (d): "the upper-layer protocol type is extracted from the original
packet ... In cases where it is not possible to retrieve the upper-layer protocol
type from the ICMPv6 message, the ICMPv6 message is silently dropped"). -/
def invokingProtocol (q : Bytes) : Option Nat :=
  if q.length < 40 ∨ v6Version q ≠ 6 then none else chainUpper (v6NextHeader q) (q.drop 40)

/- RFC text (verbatim):
RFC 4443 4.2:
  The data received in the ICMPv6 Echo Request message MUST be returned
  entirely and unmodified in the ICMPv6 Echo Reply message.

RFC 4443 4.2:
  Code           0

  Identifier     The identifier from the invoking Echo Request message.

RFC 4443 4.2:
  Destination Address

  Copied from the Source Address field of the invoking
  Echo Request packet.

RFC 4443 4.2:
  The source address of an Echo Reply sent in response to a unicast
  Echo Request message MUST be the same as the destination address of
  that Echo Request message.

RFC 4443 4.2:
  An Echo Reply SHOULD be sent in response to an Echo Request message
  sent to an IPv6 multicast or anycast address.  In this case, the
  source address of the reply MUST be a unicast address belonging to
  the interface on which the Echo Request message was received.
-/
/-- The Echo Reply to an Echo Request `req` from `reqSrc` to `reqDst`: "The data
received in the ICMPv6 Echo Request message MUST be returned entirely and
unmodified"; identifier and sequence "from the invoking Echo Request"; destination
"Copied from the Source Address field of the invoking Echo Request packet" (RFC
4443 4.2). "The source address of an Echo Reply sent in response to a unicast
Echo Request message MUST be the same as the destination address of that Echo
Request message", whichever interface that address is on; for a multicast or
anycast request "the source address of the reply MUST be a unicast address
belonging to the interface on which the Echo Request message was received" (one
that is not an anycast address, as in 2.2 (b)). An Echo Request delivered to this
node with a destination that is neither multicast nor one of its anycast
addresses was sent to one of its unicast addresses. -/
/- RFC text (verbatim):
RFC 4291 2.7:
  Multicast addresses must not be used as source addresses in IPv6
  packets or appear in any Routing header.

RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.
-/
def Icmp6EchoReplyFor (cfg : Ipv6Config) (n : Ipv6NodeAddresses) (reqSrc reqDst : BitVec 128)
    (req : Bytes) (out : Bytes) (onLoopback : Bool := false) : Prop :=
  reqSrc.toNat ≠ v6Unspecified ∧
  v6IsMulticast reqSrc.toNat = false ∧
  (onLoopback = false → reqSrc.toNat ≠ v6Loopback) ∧
  ∃ c id sq data, icmp6Meaning req = some (.echoRequest c id sq data) ∧
    let src := BitVec.ofNat 128 (v6Src out)
    (∃ p off, Ipv6Encodes cfg p out ∧
      Ipv6NodeMaySend n (!onLoopback) p.header ∧
      p.tail = .upper nhIcmpv6 off ∧
      Icmp6Encodes src reqSrc (.echoReply 0 id sq data) p.body) ∧
    BitVec.ofNat 128 (v6Dst out) = reqSrc ∧
    ((v6IsMulticast reqDst.toNat = true ∨ n.ownAnycast reqDst) →
       n.ownUnicastOnIface src ∧ n.ownUnicast src ∧ ¬ n.ownAnycast src ∧
       src.toNat ≠ 0 ∧ v6IsMulticast src.toNat = false) ∧
    (¬ (v6IsMulticast reqDst.toNat = true ∨ n.ownAnycast reqDst) → src = reqDst)

/- RFC text (verbatim):
RFC 4443 2.4:
  (a) If an ICMPv6 error message of unknown type is received at its
      destination, it MUST be passed to the upper-layer process that
      originated the packet that caused the error, where this can be
      identified (see Section 2.4, (d)).

RFC 4443 3.1:
  Upper Layer Notification

  A node receiving the ICMPv6 Destination Unreachable message MUST
  notify the upper-layer process if the relevant process can be
  identified (see Section 2.4, (d)).

RFC 4443 2.4:
  In cases where it is not possible to retrieve the upper-layer
  protocol type from the ICMPv6 message, the ICMPv6 message is
  silently dropped after any IPv6-layer processing.  One example of
  such a case is an ICMPv6 message with an unusually large amount
  of extension headers that does not have the upper-layer protocol
  type due to truncation of the original packet to meet the minimum
  IPv6 MTU [IPv6] limit.  Another example is an ICMPv6 message with
  an ESP extension header for which it is not possible to decrypt
  the original packet due to either truncation or the
  unavailability of the state necessary to decrypt the packet.

RFC 4443 2.4:
  (b) If an ICMPv6 informational message of unknown type is received,
      it MUST be silently discarded.

RFC 4443 4.1:
  Description

  Every node MUST implement an ICMPv6 Echo responder function that
  receives Echo Requests and originates corresponding Echo Replies.  A
  node SHOULD also implement an application-layer interface for
  originating Echo Requests and receiving Echo Replies, for diagnostic
  purposes.

RFC 4443 4.2:
  An Echo Reply SHOULD be sent in response to an Echo Request message
  sent to an IPv6 multicast or anycast address.  In this case, the
  source address of the reply MUST be a unicast address belonging to
  the interface on which the Echo Request message was received.

RFC 4443 4.2:
  Upper Layer Notification

  Echo Reply messages MUST be passed to the process that originated an
  Echo Request message.  An Echo Reply message MAY be passed to
  processes that did not originate the Echo Request message.
-/
/- RFC text (verbatim):
RFC 6980 5:
  Nodes MUST silently ignore the following Neighbor Discovery and
  SEcure Neighbor Discovery messages if the packets carrying them
  include an IPv6 Fragmentation Header:

  o  Neighbor Solicitation

  o  Neighbor Advertisement

  o  Router Solicitation

  o  Router Advertisement

  o  Redirect

  o  Certification Path Solicitation
-/
/-- ICMPv6 types that RFC 6980 section 5 forbids accepting in any packet that
included an IPv6 Fragmentation Header (NS 135, NA 136, RS 133, RA 134,
Redirect 137, CPS 148). -/
def icmp6NdNoFragmentType (t : Nat) : Bool :=
  (133 ≤ t && t ≤ 137) || t == 148

/-- Allowed actions for a received ICMPv6 message (RFC 4443 2.4, 3, 4):

* (a) an error message of unknown type "MUST be passed to the upper-layer process
  that originated the packet that caused the error, where this can be
  identified"; every known error type: "MUST notify the upper-layer process if
  the relevant process can be identified"; otherwise (d) "silently dropped".
* (b) "If an ICMPv6 informational message of unknown type is received, it MUST
  be silently discarded" (types recognized by another spec at this node go to
  it).
* Echo Request: "Every node MUST implement an ICMPv6 Echo responder function" (4.1);
  "An Echo Reply SHOULD be sent in response to an Echo Request message sent to an
  IPv6 multicast or anycast address" (4.2), so discarding is allowed only for a
  multicast destination or one of the node's anycast addresses.
* Echo Reply: "MUST be passed to the process that originated an Echo Request".
* A message breaking a may-reject rule may instead be rejected by the decoder
  (`Icmp6ReceiverContract`). -/
def Icmp6MessageAction (cfg : Ipv6Config) (recognizesType : Nat → Bool) (n : Ipv6NodeAddresses)
    (reqSrc reqDst : BitVec 128) (m : Bytes) (x : Icmp6Message) (act : Icmp6Action)
    (onLoopback : Bool := false) (hadFragmentHeader : Bool := false) : Prop :=
  icmp6Meaning m = some x ∧
  if hadFragmentHeader = true ∧ icmp6NdNoFragmentType (icmpType m) = true then
    act = .discard
  else
  match x with
  | .destinationUnreachable _ q | .packetTooBig _ q | .timeExceeded _ q
  | .parameterProblem _ _ q =>
    match invokingProtocol q with
    | some p => act = .toUpperLayer p x
    | none => act = .discard
  | .otherError t _ b =>
    -- `b` starts at octet 4; every ICMPv6 error format (RFC 4443 3.1-3.4) has a
    -- 32-bit type-specific field at octets 4-7 and the invoking packet from octet
    -- 8, so the protocol is "extracted from the original packet" (RFC 4443 2.4) at `b.drop 4`
    if recognizesType t.toNat then act = .toTypeHandler x
    else match invokingProtocol (b.drop 4) with
      | some p => act = .toUpperLayer p x
      | none => act = .discard
  | .echoRequest .. =>
    (∃ out, act = .reply out ∧ Icmp6EchoReplyFor cfg n reqSrc reqDst m out onLoopback) ∨
    (act = .discard ∧ (v6IsMulticast reqDst.toNat = true ∨ n.ownAnycast reqDst ∨
      reqSrc.toNat = v6Unspecified ∨ v6IsMulticast reqSrc.toNat = true ∨
      (onLoopback = false ∧ reqSrc.toNat = v6Loopback)))
  | .echoReply .. => act = .toIcmpUser x
  | .otherInformational t _ _ =>
    if recognizesType t.toNat then act = .toTypeHandler x else act = .discard

/- RFC text (verbatim):
RFC 8201 4:
  If a node receives a Packet Too Big message reporting a next-hop MTU
  that is less than the IPv6 minimum link MTU, it must discard it.  A
  node must not reduce its estimate of the Path MTU below the IPv6
  minimum link MTU on receipt of a Packet Too Big message.

RFC 8201 4:
  Nodes should appropriately validate the payload of ICMPv6 PTB
  messages to ensure these are received in response to transmitted
  traffic (i.e., a reported error condition that corresponds to an IPv6
  packet actually sent by the application) per [ICMPv6].
-/
/-- The allowed actions for a received ICMPv6 message at a node: those of RFC
4443 (`Icmp6MessageAction`), and one more for a Packet Too Big at a node that
does Path MTU Discovery. RFC 8201 4: "If a node receives a Packet Too Big
message reporting a next-hop MTU that is less than the IPv6 minimum link MTU,
it must discard it", and "Nodes should appropriately validate the payload of
ICMPv6 PTB messages to ensure these are received in response to transmitted
traffic". `tooBigRefused` is that node's verdict on this message: it reports
less than 1280 octets or quotes nothing the node sent. Such a message is
discarded and reaches no upper layer. -/
def Icmp6AllowedAction (cfg : Ipv6Config) (recognizesType : Nat → Bool) (tooBigRefused : Bool)
    (n : Ipv6NodeAddresses) (reqSrc reqDst : BitVec 128) (m : Bytes) (x : Icmp6Message)
    (act : Icmp6Action) (onLoopback : Bool := false) (hadFragmentHeader : Bool := false) : Prop :=
  match x with
  | .packetTooBig mtu _ =>
    if mtu.toNat < ipv6MinMtu ∨ tooBigRefused = true then
      icmp6Meaning m = some x ∧ act = .discard
    else
      Icmp6MessageAction cfg recognizesType n reqSrc reqDst m x act onLoopback hadFragmentHeader
  | _ => Icmp6MessageAction cfg recognizesType n reqSrc reqDst m x act onLoopback hadFragmentHeader

/- RFC text (verbatim):
RFC 4443 3.1:
  A Destination Unreachable message SHOULD be generated by a router, or
  by the IPv6 layer in the originating node, in response to a packet
  that cannot be delivered to its destination address for reasons other
  than congestion.  (An ICMPv6 message MUST NOT be generated if a
  packet is dropped due to congestion.)
-/
/-- "An ICMPv6 message MUST NOT be generated if a packet is dropped due to
congestion" (RFC 4443 3.1). -/
def Icmp6NotForCongestion (droppedForCongestion : Bool) (originated : Bool) : Prop :=
  droppedForCongestion = true → originated = false

/- The following boundary facts exercise the RFC obligations independently of
any codec implementation. -/

/-- RFC 2113 section 2.1: Router Alert carries a network-order value and is
copied into fragments. Reserved values retain their meaning as unknown values. -/
example : decodeIpv4Option (.tlv 148 4 [255, 255]) = .routerAlert (BitVec.ofNat 16 65535) ∧
    ipv4OptionCopied 148 = true := by decide

/-- RFC 2675 section 3: recognition cannot admit Jumbo with nonzero base length. -/
example (cfg : Ipv6Config) :
    (walkOptions cfg true 40 8 42 [194, 4, 0, 1, 0, 0]).stop = some (.jumboMalformed 42) := by
  rw [walkOptions]
  rfl

/-- RFC 2675 section 3: a Jumbo length of 65535 points at the length field. -/
example (cfg : Ipv6Config) :
    (walkOptions cfg true 40 0 42 [194, 4, 0, 0, 255, 255]).stop = some (.jumboMalformed 44) := by
  rw [walkOptions]
  rfl

/-- RFC 2675 section 3: even an atomic Fragment header is forbidden in Jumbo. -/
example (cfg : Ipv6Config) :
    (walkChain cfg 65536 44 6 true 40 [59, 0, 0, 0, 0, 0, 0, 1]).result =
      .error [.jumboMalformed 40] := by
  rw [walkChain]
  rfl

/-- RFC 2675 section 5.2: a large urgent offset inside the segment needs a split. -/
example : ¬ JumboTcpUrgentSend 70000 80000 65535 none := by
  simp [JumboTcpUrgentSend]

/-- RFC 4302 section 2.2: an eight-octet AH omits mandatory fixed fields. -/
example : ahMeaning true [59, 0, 0, 0, 0, 0, 1, 0] = none := by rfl

/-- RFC 4302 section 2.3: nonzero reserved bits remain receivable and are
preserved for integrity verification rather than silently zeroed. -/
example : ((ahMeaning true [59, 2, 1, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0]).map
    (fun p => p.reserved.toNat)) = some 258 := by rfl

/-- RFC 8200 section 4 and RFC 4303 section 2: configuration cannot bypass
the security boundary by declaring ESP to be an ordinary upper protocol. -/
example (cfg : Ipv6Config) :
    (walkChain cfg 8 50 6 true 40 [0, 0, 1, 0, 0, 0, 0, 1]).result =
      .ok (.ipsec 50 40) := by
  have present : (espMeaning [0, 0, 1, 0, 0, 0, 0, 1]).isSome = true := by decide
  rw [walkChain]
  simp [nhNoNext, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth, present]

/-- RFC 8200 4.5 and RFC 9293 3.1: configuration cannot make an empty TCP
header into a complete first-fragment header. -/
example (cfg : Ipv6Config) : chainComplete cfg 6 [] = false := by
  simp [chainComplete, chainHeaderSize, upperHeaderSize, nhNoNext, nhHopByHop, nhRouting,
    nhDestination, nhFragment, nhAuth, byteAt]

/-- RFC 9293 3.1: TCP options count toward the whole header. -/
example (cfg : Ipv6Config) :
    upperHeaderSize cfg 6 (List.replicate 12 0 ++ [0x60]) = 24 := by rfl

/-- RFC 4443 section 2: base ICMPv6 demultiplexing cannot be disabled by the
upper-protocol recognition callback. -/
example (cfg : Ipv6Config) :
    (walkChain cfg 0 nhIcmpv6 6 true 40 []).result = .ok (.upper nhIcmpv6 40) := by
  simp [walkChain, nhIcmpv6, nhNoNext, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth]

/-- RFC 6633 section 3: no octets encode an originated Source Quench. -/
example (c : BitVec 8) (q m : Bytes) : ¬ Icmp4Encodes (.sourceQuench c q) m := by
  simp [Icmp4Encodes]

/-- RFC 4443 2.4(c): extension headers cannot consume more than the entire
error packet's MTU budget while satisfying the quotation obligation. -/
example (q inv : Bytes) : ¬ Icmp6Quote 1233 inv q := by
  simp [Icmp6Quote, ipv6MinMtu]

/-! ## Multi-part ICMP messages (RFC 4884)

RFC 4884 3: "An ICMP Extension Structure MAY be appended to ICMPv4 Destination
Unreachable, Time Exceeded, and Parameter Problem messages", and "to ICMPv6
Destination Unreachable, and Time Exceeded messages". These messages get "a
length attribute for the 'original datagram' field", taken "from reserved
octets, whose value was previously required to be zero". A message without the
structure is the one RFC 792 and RFC 4443 define (`Icmp4Encodes`,
`Icmp6Encodes`): its length attribute is zero, and 5.4 has a compliant
receiver read that as no extensions. "Any ICMP implementation can send a
message that does not include extensions" (section 5). -/

/- RFC text (verbatim):
RFC 4884 8:
  Each extension object contains one or more 32-bit words, representing
  an object header and payload.  All object headers share a common
  format.  Figure 7 depicts the object header and payload.

RFC 4884 8:
  Length: 16 bits

  Length of the object, measured in octets, including the object
  header and object payload.

RFC 4884 1:
  The current memo does not define any ICMP extension objects.  It
  defines only the extension header and a common header that all
  extension objects share.  [UNNUMBERED], [ROUTING-INST], and
  [MPLS-ICMP] provide sample applications of the ICMP Extension Object.
-/
/-- RFC 4884 8: an extension object, "an object header and payload". The
header's Length is "measured in octets, including the object header and object
payload", then Class-Num and C-Type. "Each extension object contains one or
more 32-bit words". RFC 4884 "does not define any ICMP extension objects", so
the payload is opaque here. -/
structure IcmpExtensionObject where
  classNum : BitVec 8
  cType : BitVec 8
  payload : Bytes
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4884 10:
  The ICMP Extension Object header contains two 8-bit fields: The
  Class-Num identifies the object class, and the C-Type identifies the
  class sub-type.  Sub-type values are defined relative to a specific
  object class value, and are defined per class.
-/
/-- The object on the wire: Length (16 bits), Class-Num, C-Type, payload. -/
def IcmpExtensionObject.bytes (o : IcmpExtensionObject) : Bytes :=
  natBytes 2 (4 + o.payload.length) ++
    [UInt8.ofNat o.classNum.toNat, UInt8.ofNat o.cType.toNat] ++ o.payload

/- RFC text (verbatim):
RFC 4884 7:
  The Extension Structure contains exactly one Extension Header
  followed by one or more objects.  Having received an ICMP message
  with extensions, application software MAY process selected objects
  while ignoring others.  The presence of an unrecognized object does
  not imply that an ICMP message is malformed.
-/
/-- RFC 4884 7: "The Extension Structure contains exactly one Extension Header
followed by one or more objects." -/
structure IcmpExtension where
  objects : List IcmpExtensionObject
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4884 7:
  Version: 4 bits

RFC 4884 7:
  Version: 4 bits

  ICMP extension version number.  This is version 2.
-/
/-- The structure with its checksum field zero: "Version: 4 bits ... This is
version 2", "Reserved: 12 bits Must be set to 0", Checksum, then the objects
in order. -/
def IcmpExtension.body (x : IcmpExtension) : Bytes :=
  [32, 0, 0, 0] ++ x.objects.foldr (fun o rest => o.bytes ++ rest) []

/- RFC text (verbatim):
RFC 4884 7:
  Checksum: 16 bits

  The one's complement of the one's complement sum of the data
  structure, with the checksum field replaced by zero for the
  purpose of computing the checksum.  An all-zero value means that
  no checksum was transmitted.  See Section 5.2 for a description of
  how this field is used.
-/
/-- `e` is what a sender appends for the structure `x`. It has at least one
object, each a whole number of 32-bit words whose length fits the 16-bit
field. The checksum is "The one's complement of the one's complement sum of
the data structure, with the checksum field replaced by zero for the purpose
of computing the checksum. An all-zero value means that no checksum was
transmitted", so the field holds that sum or zero. -/
def IcmpExtensionEncodes (x : IcmpExtension) (e : Bytes) : Prop :=
  x.objects ≠ [] ∧
  (∀ o ∈ x.objects, o.payload.length % 4 = 0 ∧ 4 + o.payload.length ≤ 65535) ∧
  (e = withChecksum x.body 2 ∨ e = x.body)

/- RFC text (verbatim):
RFC 4884 9:
  Upon receipt of an ICMP message, application software must check it
  for syntactic correctness.  The extension checksum must be verified.
  Improperly specified length attributes and other syntax problems may
  result in buffer overruns.
-/
/-- The objects in the octets `l` after the Extension Header, each taken by
its Length. `none` when a Length is below the 4-octet object header, is not a
whole number of 32-bit words, or runs past the end (RFC 4884 9: "Improperly
specified length attributes and other syntax problems may result in buffer
overruns"). Every object is at least 4 octets, so `l.length` steps reach the
end. -/
def icmpExtensionObjects : Nat → Bytes → Option (List IcmpExtensionObject)
  | 0, l => if l.length = 0 then some [] else none
  | fuel + 1, l =>
    if l.length = 0 then some []
    else
      let n := be16 l 0
      if n < 4 ∨ n % 4 ≠ 0 ∨ l.length < n then none
      else
        (icmpExtensionObjects fuel (l.drop n)).map (fun rest =>
          ⟨BitVec.ofNat 8 (byteAt l 2), BitVec.ofNat 8 (byteAt l 3), slice l 4 (n - 4)⟩ :: rest)

/- RFC text (verbatim):
RFC 4884 Abstract:
  This document further redefines the above mentioned ICMP messages by
  specifying a length attribute.  All of the currently defined ICMP
  messages to which an extension structure can be appended include an
  "original datagram" field.  The "original datagram" field contains
  the initial octets of the datagram that elicited the ICMP error
  message.  Although the original datagram field is of variable length,
  the ICMP message does not include a field that specifies its length.
  Therefore, in order to facilitate message parsing, this document
  allocates eight previously reserved bits to reflect the length of the
  "original datagram" field.

RFC 4884 9:
  Upon receipt of an ICMP message, application software must check it
  for syntactic correctness.  The extension checksum must be verified.
  Improperly specified length attributes and other syntax problems may
  result in buffer overruns.

RFC 4884 5.2:
  The 144-octet sum is derived from 8 octets for the first two words of
  the ICMPv4 Time Exceeded message, 128 octets for the "original
  datagram" field, 4 octets for the ICMP Extension Header, and 4 octets
  for a single ICMP Object header.  All of these octets would be
  required if extensions were present.

RFC 4884 7:
  Reserved: 12 bits

  Must be set to 0.

RFC 4884 7:
  The Extension Structure contains exactly one Extension Header
  followed by one or more objects.  Having received an ICMP message
  with extensions, application software MAY process selected objects
  while ignoring others.  The presence of an unrecognized object does
  not imply that an ICMP message is malformed.
-/
/-- What a receiver reads from the octets `e` after the "original datagram"
field. RFC 4884 9: "Upon receipt of an ICMP message, application software
must check it for syntactic correctness. The extension checksum must be
verified." So: an Extension Header and at least one object header are there
(RFC 4884 5.2 counts "4 octets for the ICMP Extension Header, and 4 octets for a single
ICMP Object header"), the version is 2, a transmitted (nonzero) checksum
verifies, and the objects parse. The Reserved bits bind the sender ("Must be
set to 0") and are not read. "The presence of an unrecognized object does not
imply that an ICMP message is malformed", so every Class-Num and C-Type is
kept. -/
def icmpExtensionMeaning (e : Bytes) : Option IcmpExtension :=
  if e.length < 8 then none
  else if byteAt e 0 / 16 ≠ 2 then none
  else if be16 e 2 ≠ 0 ∧ Wire.onesSum (toWire e) ≠ 65535 then none
  else (icmpExtensionObjects e.length (e.drop 4)).map (fun objects => ⟨objects⟩)

/- RFC text (verbatim):
RFC 4884 4.6:
  - ICMPv6 Time Exceeded

  The ICMP Extension Structure MUST NOT be appended to any of the other
  ICMP messages mentioned in Section 4.  Extensions were not defined
  for the ICMPv6 "Packet Too Big" and "Parameter Problem" messages
  because these messages lack space for a length attribute.
-/
/-- RFC 4884 4.6: the ICMPv4 types the structure may be appended to:
Destination Unreachable, Time Exceeded, Parameter Problem. "The ICMP Extension
Structure MUST NOT be appended to any of the other ICMP messages mentioned in
Section 4." -/
def icmp4Extensible (type : Nat) : Bool := type = 3 ∨ type = 11 ∨ type = 12

/- RFC text (verbatim):
RFC 4884 4.6:
  - ICMPv6 Time Exceeded

  The ICMP Extension Structure MUST NOT be appended to any of the other
  ICMP messages mentioned in Section 4.  Extensions were not defined
  for the ICMPv6 "Packet Too Big" and "Parameter Problem" messages
  because these messages lack space for a length attribute.
-/
/-- RFC 4884 4.6: the ICMPv6 types: Destination Unreachable and Time Exceeded.
"Extensions were not defined for the ICMPv6 'Packet Too Big' and 'Parameter
Problem' messages because these messages lack space for a length attribute." -/
def icmp6Extensible (type : Nat) : Bool := type = 1 ∨ type = 3

/- RFC text (verbatim):
RFC 4884 4:
  For ICMPv4 messages, the length attribute represents 32-bit words.
  When the length attribute is specified, the "original datagram" field
  MUST be zero padded to the nearest 32-bit boundary.  Because the
  sixth octet of each of the impacted ICMPv4 messages was reserved for
  future use, this octet was selected as the location of the length
  attribute in ICMPv4.

RFC 4884 4:
  For ICMPv6 messages, the length attribute represents 64-bit words.
  When the length attribute is specified, the "original datagram" field
  MUST be zero padded to the nearest 64-bit boundary.  Because the
  fifth octet of each of the impacted ICMPv6 messages was reserved for
  future use, this octet was selected as the location of the length
  attribute in ICMPv6.
-/
/-- The octet that holds the length attribute (RFC 4884 4): "the sixth octet
of each of the impacted ICMPv4 messages", "the fifth octet of each of the
impacted ICMPv6 messages". -/
def icmpLengthOctet (ipv6 : Bool) : Nat := if ipv6 then 4 else 5

/- RFC text (verbatim):
RFC 4884 4:
  For ICMPv4 messages, the length attribute represents 32-bit words.
  When the length attribute is specified, the "original datagram" field
  MUST be zero padded to the nearest 32-bit boundary.  Because the
  sixth octet of each of the impacted ICMPv4 messages was reserved for
  future use, this octet was selected as the location of the length
  attribute in ICMPv4.

RFC 4884 4:
  For ICMPv6 messages, the length attribute represents 64-bit words.
  When the length attribute is specified, the "original datagram" field
  MUST be zero padded to the nearest 64-bit boundary.  Because the
  fifth octet of each of the impacted ICMPv6 messages was reserved for
  future use, this octet was selected as the location of the length
  attribute in ICMPv6.
-/
/-- The length attribute's unit in octets (RFC 4884 4): "For ICMPv4 messages,
the length attribute represents 32-bit words", "For ICMPv6 messages, the
length attribute represents 64-bit words". -/
def icmpLengthUnit (ipv6 : Bool) : Nat := if ipv6 then 8 else 4

/- RFC text (verbatim):
RFC 4884 Abstract:
  This document further redefines the above mentioned ICMP messages by
  specifying a length attribute.  All of the currently defined ICMP
  messages to which an extension structure can be appended include an
  "original datagram" field.  The "original datagram" field contains
  the initial octets of the datagram that elicited the ICMP error
  message.  Although the original datagram field is of variable length,
  the ICMP message does not include a field that specifies its length.
  Therefore, in order to facilitate message parsing, this document
  allocates eight previously reserved bits to reflect the length of the
  "original datagram" field.

RFC 4884 3:
  When the ICMP Extension Structure is appended to an ICMPv4 message
  and that ICMPv4 message contains an "original datagram" field, the
  "original datagram" field MUST be zero padded to the nearest
  32-bit boundary.

RFC 4884 3:
  When the ICMP Extension Structure is appended to an ICMPv6 message
  and that ICMPv6 message contains an "original datagram" field, the
  "original datagram" field MUST be zero padded to the nearest
  64-bit boundary.
-/
/-- The "original datagram" field as it is sent with an extension structure
(RFC 4884 4): “the "original datagram" field MUST contain at least 128 octets.
If the original datagram did not contain 128 octets, the "original datagram"
field MUST be zero padded to 128 octets”, and it "MUST be zero padded to the
nearest 32-bit boundary" (ICMPv4) or "64-bit boundary" (ICMPv6). `q` is the
field without an extension. -/
def icmpPaddedOriginal (ipv6 : Bool) (q : Bytes) : Bytes :=
  let unit := icmpLengthUnit ipv6
  q ++ List.replicate (max 128 ((q.length + unit - 1) / unit * unit) - q.length) 0

/- RFC text (verbatim):
RFC 4884 Abstract:
  This document further redefines the above mentioned ICMP messages by
  specifying a length attribute.  All of the currently defined ICMP
  messages to which an extension structure can be appended include an
  "original datagram" field.  The "original datagram" field contains
  the initial octets of the datagram that elicited the ICMP error
  message.  Although the original datagram field is of variable length,
  the ICMP message does not include a field that specifies its length.
  Therefore, in order to facilitate message parsing, this document
  allocates eight previously reserved bits to reflect the length of the
  "original datagram" field.
-/
/-- An error message as a compliant receiver divides it: the "original
datagram" field, and the octets of the extension structure when there is
one. -/
structure IcmpParts where
  original : Bytes
  extension : Option Bytes
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4884 5.5:
  When a compliant application receives an ICMP message, it examines
  the length attribute that is associated with the "original datagram"
  field.  If the length attribute is zero, the compliant application
  MUST determine that the message contains no extensions.  In this
  case, that determination is technically correct, but not backwards
  compatible with the non-compliant implementation that originated the
  ICMP message.

RFC 4884 5.4:
  When a compliant application receives an ICMP message, it examines
  the length attribute that is associated with the "original datagram"
  field.  If the length attribute is zero, the compliant application
  MUST determine that the message contains no extensions.
-/
/-- How a compliant receiver divides the ICMP or ICMPv6 message `m` (RFC 4884
5.4, 5.5): it “examines the length attribute that is associated with the
"original datagram" field. If the length attribute is zero, the compliant
application MUST determine that the message contains no extensions.” A type
outside 4.6 has no length attribute and no extensions. Otherwise the field is
the attribute's count of words after the 8-octet header and the structure is
what follows; nothing following means no structure was appended. `none` when
the attribute runs past the message, an improperly specified length attribute
(section 9). -/
def icmpMultipart (ipv6 : Bool) (m : Bytes) : Option IcmpParts :=
  let extensible := if ipv6 then icmp6Extensible (icmpType m) else icmp4Extensible (icmpType m)
  let n := byteAt m (icmpLengthOctet ipv6) * icmpLengthUnit ipv6
  if extensible = false ∨ byteAt m (icmpLengthOctet ipv6) = 0 then some ⟨m.drop 8, none⟩
  else if m.length < 8 + n then none
  else if m.length = 8 + n then some ⟨m.drop 8, none⟩
  else some ⟨slice m 8 n, some (m.drop (8 + n))⟩

/- RFC text (verbatim):
RFC 4884 Abstract:
  This document further redefines the above mentioned ICMP messages by
  specifying a length attribute.  All of the currently defined ICMP
  messages to which an extension structure can be appended include an
  "original datagram" field.  The "original datagram" field contains
  the initial octets of the datagram that elicited the ICMP error
  message.  Although the original datagram field is of variable length,
  the ICMP message does not include a field that specifies its length.
  Therefore, in order to facilitate message parsing, this document
  allocates eight previously reserved bits to reflect the length of the
  "original datagram" field.

RFC 4884 4.1:
  Figure 1: ICMPv4 Destination Unreachable

  The syntax and semantics of all fields are unchanged from RFC 792.
  However, a length attribute is added to the second word.  The length
  attribute represents length of the padded "original datagram" field,
  measured in 32-bit words.
-/
/- RFC text (verbatim):
RFC 1812 4.3.2.3:
  Therefore, the ICMP datagram SHOULD contain as much of the original
  datagram as possible without the length of the ICMP datagram
  exceeding 576 bytes.
-/
/-- `m` is what a sender emits for the ICMPv4 message `x` with the extension
structure `ext` appended (RFC 4884 3, 4, 4.1-4.3, 4.6, 7), carried inside an
IPv4 header of `ipHeaderLen` octets (at least 20). `base` is the message
without it (`Icmp4Encodes`), of a type that takes extensions. `m` is `base`'s
8-octet header with the length attribute written in its sixth octet, the padded
"original datagram" field, and the structure; "The syntax and semantics of all
fields are unchanged from RFC 792", so nothing else differs and the ICMP
checksum covers the whole message. "the total length of the ICMP message,
including extensions, MUST NOT exceed the minimum reassembly buffer size"
(RFC 4884 7), 576 octets for the whole IPv4 datagram (RFC 1812 4.3.2.3, RFC 4884 4, 7). -/
def Icmp4ExtendedEncodes (x : Icmp4Message) (ext : IcmpExtension) (m : Bytes)
    (ipHeaderLen : Nat := 20) : Prop :=
  20 ≤ ipHeaderLen ∧
  ∃ base e, Icmp4Encodes x base ∧ icmp4Extensible (icmpType base) = true ∧
    IcmpExtensionEncodes ext e ∧
    let padded := icmpPaddedOriginal false (base.drop 8)
    padded.length / 4 ≤ 255 ∧
    m = withChecksum
      (overwrite (base.take 8) 5 [UInt8.ofNat (padded.length / 4)] ++ padded ++ e) 2 ∧
    ipHeaderLen + m.length ≤ 576

/- RFC text (verbatim):
RFC 4884 4:
  - ICMPv6 Parameter Problem (type = 4)

  These messages contain an "original datagram" field which represents
  the leading octets of the datagram to which the ICMP message is a
  response.  RFC 792 defines the "original datagram" field for ICMPv4
  messages.  In RFC 792, the "original datagram" field includes the IP
  header plus the next eight octets of the original datagram.
  [RFC1812] extends the "original datagram" field to contain as many
  octets as possible without causing the ICMP message to exceed the
  minimum IPv4 reassembly buffer size (i.e., 576 octets).  RFC 4443
  defines the "original datagram" field for ICMPv6 messages.  In RFC
  4443, the "original datagram" field always contained as many octets
  as possible without causing the ICMP message to exceed the minimum
  IPv6 MTU (i.e., 1280 octets).

RFC 4884 7:
  As stated above, the total length of the ICMP message, including
  extensions, MUST NOT exceed the minimum reassembly buffer size.
  Figure 6 depicts the ICMP Extension Header.

RFC 4884 3:
  When the ICMP Extension Structure is appended to an ICMPv6 message
  and that ICMPv6 message contains an "original datagram" field, the
  "original datagram" field MUST be zero padded to the nearest
  64-bit boundary.
-/
/- RFC text (verbatim):
RFC 4443 2.4:
  (c) Every ICMPv6 error message (type < 128) MUST include as much of
      the IPv6 offending (invoking) packet (the packet that caused the
      error) as possible without making the error message packet exceed
      the minimum IPv6 MTU [IPv6].
-/
/-- `m` is what an originator sends from `src` to `dst` for the ICMPv6 message
`x` with the extension structure `ext` appended (RFC 4884 3, 4, 4.4, 4.5, 4.6,
7), carried behind an IPv6 header and extension headers of `ipHeaderLen` octets
(at least 40): as `Icmp4ExtendedEncodes`, with the length attribute in the fifth
octet counting 64-bit words, the ICMPv6 pseudo-header checksum, and 1280 octets
as the minimum IPv6 MTU for the whole IPv6 packet (RFC 4443 2.4 (c), RFC 4884 4,
7). -/
def Icmp6ExtendedEncodes (src dst : BitVec 128) (x : Icmp6Message) (ext : IcmpExtension)
    (m : Bytes) (ipHeaderLen : Nat := 40) : Prop :=
  40 ≤ ipHeaderLen ∧
  ∃ base e, Icmp6Encodes src dst x base ∧ icmp6Extensible (icmpType base) = true ∧
    IcmpExtensionEncodes ext e ∧
    let padded := icmpPaddedOriginal true (base.drop 8)
    let body := overwrite (base.take 8) 4 [UInt8.ofNat (padded.length / 8)] ++ padded ++ e
    padded.length / 8 ≤ 255 ∧
    pseudoHeader6 src dst body.length nhIcmpv6 ++ m =
      withChecksum (pseudoHeader6 src dst body.length nhIcmpv6 ++ body) 42 ∧
    ipHeaderLen + m.length ≤ 1280

/-- A 28-octet quote (a 20-octet header and 8 data octets) is padded to 128
octets, 32 words of 32 bits or 16 of 64; a 131-octet one to 132 for ICMPv4 and
136 for ICMPv6. -/
example :
    (icmpPaddedOriginal false (List.replicate 28 7)).length = 128 ∧
    (icmpPaddedOriginal true (List.replicate 28 7)).length = 128 ∧
    (icmpPaddedOriginal false (List.replicate 131 7)).length = 132 ∧
    (icmpPaddedOriginal true (List.replicate 131 7)).length = 136 := by decide +kernel

/-- A Time Exceeded with a zero length attribute has no extensions, whatever
its length (RFC 4884 5.4). With the attribute 32 and one four-octet object
after 128 octets of original datagram, a receiver finds that object. -/
example :
    icmpMultipart false ([11, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 200 9) =
      some ⟨List.replicate 200 9, none⟩ ∧
    (icmpMultipart false ([11, 0, 0, 0, 0, 32, 0, 0] ++ List.replicate 128 9 ++
        [32, 0, 0, 0, 0, 4, 1, 1])).bind (fun parts => parts.extension.bind icmpExtensionMeaning) =
      some ⟨[⟨1, 1, []⟩]⟩ ∧
    icmpMultipart false ([11, 0, 0, 0, 0, 33, 0, 0] ++ List.replicate 128 9) = none ∧
    icmpMultipart true ([2, 0, 0, 0, 16, 0, 0, 0] ++ List.replicate 200 9) =
      some ⟨List.replicate 200 9, none⟩ := by decide +kernel

/-! ## RFC examples and rejection checks

The RFC diagrams leave addresses, payload octets and checksum values open.
These fixtures choose documentation addresses, zero TOS and explicit data.
Declared lengths, identifiers, TTLs, offsets and option boundaries come from
the diagrams. The checks use the spec's interpretation and error predicates.
-/

namespace RfcExamples

set_option maxRecDepth 4096

/- RFC text (verbatim):
  None: this definition states no RFC rule (boundary accessor).
-/
def header (ihl total flags ttl protocol : Nat) (options : Bytes := []) : Bytes :=
  withChecksum
    ([UInt8.ofNat (64 + ihl), 0] ++ natBytes 2 total ++ [0, 111] ++
      natBytes 2 flags ++ [UInt8.ofNat ttl, UInt8.ofNat protocol, 0, 0,
        192, 0, 2, 1, 198, 51, 100, 2] ++ options) 10

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
/-- RFC 791 Appendix A, example one, figure five. -/
def minimal : Bytes := header 5 21 0 123 1 ++ [42]

example : ChecksumVerifies (minimal.take 20) ∧
    v4Ihl minimal = 5 ∧ v4TotalLength minimal = 21 ∧
    v4Identification minimal = 111 ∧ v4Ttl minimal = 123 ∧
    v4Protocol minimal = 1 ∧ v4MF minimal = false ∧ v4FragmentOffset minimal = 0 := by
  unfold ChecksumVerifies
  decide +kernel

example : ipv4Meaning minimal = some
    ⟨⟨5, 0, 21, 111, false, false, false, 0, 123, 1, 0x5342,
      0xc0000201, 0xc6336402, []⟩, [42]⟩ := by decide +kernel

example : Ipv4Valid minimal := by
  have empty (e : Ipv4Error) : ¬ Ipv4OptionsError [] e := by
    simp [Ipv4OptionsError, frameIpv4Options]
  have area : slice minimal 20 (v4HeaderLen minimal - 20) = [] := by decide +kernel
  intro e
  cases e <;>
    simp only [Ipv4HasError, area, empty, and_false, not_false_eq_true,
      V4HeaderTrusted, ChecksumVerifies] <;>
    decide +kernel

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
/-- RFC 791 Appendix A, example two, figures six through eight. The
fragments follow forwarding from TTL 123 to 119 before the split. -/
def original : Bytes := header 5 472 0 123 6 ++ List.replicate 452 42
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def forwarded : Bytes := header 5 472 0 119 6 ++ List.replicate 452 42
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def first : Bytes := header 5 276 8192 119 6 ++ List.replicate 256 42
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def last : Bytes := header 5 216 32 119 6 ++ List.replicate 196 42

example : (ipv4Meaning original).map (fun d => (d.header.totalLength.toNat,
    d.payload.length, d.header.ttl.toNat)) = some (472, 452, 123) := by decide +kernel

example : (ipv4Meaning first).map (fun d => (d.header.totalLength.toNat,
    d.payload.length, d.header.mf, fragStart d, d.header.ttl.toNat)) =
      some (276, 256, true, 0, 119) := by decide +kernel

example : (ipv4Meaning last).map (fun d => (d.header.totalLength.toNat,
    d.payload.length, d.header.mf, fragStart d, d.header.ttl.toNat)) =
      some (216, 196, false, 256, 119) := by decide +kernel

example : ChecksumVerifies (original.take 20) ∧ ChecksumVerifies (first.take 20) ∧
    ChecksumVerifies (last.take 20) ∧
    slice first 20 256 ++ slice last 20 196 = slice original 20 452 ∧
    first.length ≤ 280 ∧ last.length ≤ 280 := by
  unfold ChecksumVerifies
  decide +kernel

example : match ipv4Meaning original, ipv4Meaning forwarded with
    | some a, some b => Ipv4TtlForward (some 4) a b
    | _, _ => False := by
  have a : (ipv4Meaning original).map (fun d => d.header.ttl.toNat) = some 123 := by
    decide +kernel
  have b : (ipv4Meaning forwarded).map (fun d => d.header.ttl.toNat) = some 119 := by
    decide +kernel
  cases ha : ipv4Meaning original with
  | none => simp [ha] at a
  | some x =>
    cases hb : ipv4Meaning forwarded with
    | none => simp [hb] at b
    | some y =>
      simp only [ha, Option.map_some, Option.some.injEq] at a
      simp only [hb, Option.map_some, Option.some.injEq] at b
      simp only [Ipv4TtlForward, a, b]
      decide

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
/-- RFC 791 Appendix A, example three, figure nine: x and y are opaque
types; x is repeated with different lengths, followed by NOP and EOL. -/
def withOptions : Bytes :=
  header 8 576 0 123 6 [30, 3, 42, 30, 4, 1, 2, 1, 158, 3, 7, 0] ++
    List.replicate 544 42

example : (ipv4Meaning withOptions).map (fun d =>
    (d.header.ihl.toNat, d.header.totalLength.toNat, d.header.options, d.payload.length)) =
    some (8, 576, [.other 30 [42], .other 30 [1, 2], .noOperation,
      .other 158 [7], .endOfList], 544) := by decide +kernel

/-- RFC 1122 section 3.2.1.8(c), correct form A and incorrect form B,
instantiated with S=1, D=9, and gateways 2,3,4. -/
example : OriginatedSourceRoute [2, 3, 4] 9 2 4 [3, 4, 9] := by
  exact ⟨2, [3, 4], rfl, rfl, rfl, rfl⟩

example : ¬ OriginatedSourceRoute [2, 3, 4] 9 2 8 [1, 3, 4, 9] := by
  simp [OriginatedSourceRoute]

example : ReturnSourceRoute 1 [2, 3, 4] 4 [3, 2, 1] ∧
    ReturnSourceRoute 1 [1, 2, 3, 4] 4 [3, 2, 1] := by
  simp [ReturnSourceRoute]

/- RFC text (verbatim):
RFC 8200 4.4:
  If Segments Left is zero, the node must ignore the Routing header
  and proceed to process the next header in the packet, whose type
  is identified by the Next Header field in the Routing header.

RFC 8200 4.4:
  If, while processing a received packet, a node encounters a Routing
  header with an unrecognized Routing Type value, the required behavior
  of the node depends on the value of the Segments Left field, as
  follows:

RFC 8200 4.4:
  If Segments Left is non-zero, the node must discard the packet and
  send an ICMP Parameter Problem, Code 0, message to the packet's
  Source Address, pointing to the unrecognized Routing Type.
-/
/-- RFC 8200 section 4's three header-chain diagrams. Routing Type zero
has Segments Left zero, as required by RFC 5095 for an accepted packet. -/
def config6 : Ipv6Config := ⟨fun _ => false, fun n => n == 6, fun _ => 0⟩
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def tcp : Bytes := List.replicate 12 0 ++ [0x50] ++ List.replicate 7 0

example : (walkChain config6 20 6 6 true 40 tcp).result = .ok (.upper 6 40) := by
  rw [walkChain]
  rfl

example : (walkChain config6 28 43 6 true 40 ([6, 0, 0, 0, 0, 0, 0, 0] ++ tcp)).result =
    .ok (.upper 6 48) := by
  rw [walkChain]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, byteAt, slice, tcp]
  rw [walkChain]
  rfl

example : (walkChain config6 40 43 6 true 40
    ([44, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 1, 0, 0, 0, 111] ++
      tcp ++ [1, 2, 3, 4])).result = .ok (.fragmentData 56) := by
  rw [walkChain]
  simp [nhNoNext, nhHopByHop, nhDestination, nhRouting, byteAt, slice, tcp]
  rw [walkChain]
  rfl

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
/-- RFC 8200 Appendix A, examples one, two and both layouts of three.
X=30 and Y=31 are skippable opaque types; data octets are arbitrary. -/
def optionX : Bytes := [30, 12] ++ List.replicate 12 0
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def optionY : Bytes := [31, 7] ++ List.replicate 7 0
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def optionsX : Bytes := optionX
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def optionsY : Bytes := [0] ++ optionY ++ [1, 2, 0, 0]
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def optionsXY : Bytes := optionX ++ [1, 1, 0] ++ optionY ++ [1, 2, 0, 0]
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def optionsYX : Bytes := [0] ++ optionY ++ [1, 4, 0, 0, 0, 0] ++ optionX

example : (walkOptions config6 true 40 16 42 optionsX).options =
    [.other 30 (List.replicate 12 0)] ∧
    (walkOptions config6 true 40 16 42 optionsX).stop = none := by decide +kernel

example : (walkOptions config6 true 40 16 42 optionsY).options =
    [.pad1, .other 31 (List.replicate 7 0), .padN [0, 0]] ∧
    (walkOptions config6 true 40 16 42 optionsY).stop = none := by decide +kernel

example : (walkOptions config6 true 40 32 42 optionsXY).options =
    [.other 30 (List.replicate 12 0), .padN [0],
      .other 31 (List.replicate 7 0), .padN [0, 0]] ∧
    (walkOptions config6 true 40 32 42 optionsXY).stop = none := by decide +kernel

example : (walkOptions config6 true 40 32 42 optionsYX).options =
    [.pad1, .other 31 (List.replicate 7 0), .padN [0, 0, 0, 0],
      .other 30 (List.replicate 12 0)] ∧
    (walkOptions config6 true 40 32 42 optionsYX).stop = none := by decide +kernel

example : extSize 0 1 = 16 ∧ extSize 60 3 = 32 ∧
    optionsX.length + 2 = 16 ∧ optionsY.length + 2 = 16 ∧
    optionsXY.length + 2 = 32 ∧ optionsYX.length + 2 = 32 ∧
    (2 + 2 + 4) % 8 = 0 ∧ (3 + 2 + 1) % 2 = 0 ∧ (3 + 2 + 1 + 2) % 4 = 0 ∧
    (19 + 2 + 1 + 2) % 4 = 0 ∧ (18 + 2 + 4) % 8 = 0 := by decide +kernel

/-- RFC 4303 section 2.6: a dummy can carry opaque payload bytes while
retaining the ESP fixed header and plaintext trailer. The tag bytes here are
opaque; cryptographic validity belongs to the SA provider. -/
example :
    EspPlaintextEncodes false 0 4 true ⟨[42, 43], [], 59⟩ [42, 43, 0, 59] ∧
    EspEncodes ⟨256, 1, [42, 43, 0, 59, 0, 0, 0, 0]⟩
      [0, 0, 1, 0, 0, 0, 0, 1, 42, 43, 0, 59, 0, 0, 0, 0] := by
  unfold EspPlaintextEncodes EspEncodes
  decide +kernel

/-- A dummy still needs Pad Length and Next Header. -/
example : espPlaintextMeaning [] = none ∧ espPlaintextMeaning [59] = none := by
  decide +kernel

/-- Rejection list: short headers, wrong version, checksum corruption,
IHL below five, and an option overrun (RFC 791 and RFC 1122). -/
example : Ipv4HasError [] .truncated ∧
    Ipv4HasError (overwrite minimal 0 [0x65]) .badVersion ∧
    Ipv4HasError (overwrite minimal 10 [0, 0]) .badChecksum ∧
    Ipv4HasError (overwrite minimal 0 [0x44]) .badIhl := by
  unfold Ipv4HasError ChecksumVerifies
  decide +kernel

example : (frameIpv4Options 20 [30, 4, 42]).error = some (.optionBadLength 21) := by
  decide +kernel

example : Ipv4MustReject [] ∧
    Ipv4MustReject (overwrite minimal 0 [0x65]) ∧
    Ipv4MustReject (overwrite minimal 10 [0, 0]) := by
  refine ⟨⟨.truncated, ?_, rfl⟩, ⟨.badVersion, ?_, rfl⟩, ⟨.badChecksum, ?_, rfl⟩⟩
  all_goals
    unfold Ipv4HasError ChecksumVerifies
    decide +kernel

/-- Rejection list: misplaced Hop-by-Hop, unknown Routing Type with
Segments Left, unknown-option discard and first-error ordering (RFC 8200). -/
example : (walkChain config6 8 0 40 false 48 [6, 0, 0, 0, 0, 0, 0, 0]).result =
    .error [.hopByHopMisplaced 40] ∧
    (walkChain config6 8 43 6 true 40 [6, 0, 0, 1, 0, 0, 0, 0]).result =
      .error [.routingUnrecognized 42] := by
  constructor
  · rw [walkChain]; rfl
  · rw [walkChain]; rfl

example : (walkOptions config6 true 40 8 42 [64, 0, 128, 0]).stop =
    some (.optionUnrecognized 42 1) ∧
    (walkOptions config6 true 40 8 42 [128, 0]).stop =
      some (.optionUnrecognized 42 2) ∧
    (walkOptions config6 true 40 8 42 [192, 0]).stop =
      some (.optionUnrecognized 42 3) := by decide +kernel

/- RFC text (verbatim):
RFC 8200 4.2:
  The third-highest-order bit of the Option Type specifies whether or
  not the Option Data of that option can change en route to the
  packet's final destination.  When an Authentication header is present
  in the packet, for any option whose data may change en route, its
  entire Option Data field must be treated as zero-valued octets when
  computing or verifying the packet's authenticating value.

RFC 4302 3.3.3.1.2.1:
  Immutable
          Version
          Payload Length
          Next Header
          Source Address
          Destination Address (without Routing Extension Header)
-/
/-- RFC 8200 4.2; RFC 4302 3.3.3.1.2.1, 3.3.3.1.2.2: an IPv6 packet with
Traffic Class 0xB8, Flow Label 0x12345 and Hop Limit 64, whose Hop-by-Hop
header carries a Quick-Start option (type 0x26, data may change en route; RFC
4782), an RSVP Router Alert (type 5, immutable) and PadN, followed by AH. As AH
authenticates it, the Traffic Class, Flow Label and Hop Limit are zeros and so
is the Quick-Start data; Version, Payload Length, Next Header, the addresses
and the Router Alert are kept. -/
def ahBase (traffic flow : Bytes) (hopLimit : UInt8) : Bytes :=
  traffic ++ flow ++ [0, 24, 0, hopLimit] ++ List.replicate 32 1

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def ahHopByHop (quickStart : Bytes) : Bytes :=
  [51, 1, 0x26, 6] ++ quickStart ++ [5, 2, 0, 1, 1, 0]

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def ahStart : Bytes := [6, 1, 0, 0, 0, 0, 1, 0]

example : ahZeroMutable true (ahBase [0x6B, 0x81] [0x23, 0x45] 64 ++
      ahHopByHop [1, 2, 3, 4, 5, 6] ++ ahStart) =
    ahBase [0x60, 0] [0, 0] 0 ++ ahHopByHop [0, 0, 0, 0, 0, 0] ++ ahStart := by
  decide +kernel

/- RFC text (verbatim):
RFC 4302 3.3.3.1.1.1:
  Immutable
          Version
          Internet Header Length
          Total Length
          Identification
          Protocol (This should be the value for AH.)
          Source Address
          Destination Address (without loose or strict source routing)

RFC 4302 3.3.3.1.1.2:
  For IPv4 (unlike IPv6), there is no mechanism for tagging options as
  mutable in transit.  Hence the IPv4 options are explicitly listed in
  Appendix A and classified as immutable, mutable but predictable, or
  mutable.  For IPv4, the entire option is viewed as a unit; so even
  though the type and length fields within most options are immutable
  in transit, if an option is classified as mutable, the entire option
  is zeroed for ICV computation purposes.

RFC 4302 3.3.3.1.1.1:
  Mutable (zeroed prior to ICV calculation)
          Differentiated Services Code Point (DSCP)
             (6 bits, see RFC 2474 [NBBB98])
          Explicit Congestion Notification (ECN)
             (2 bits, see RFC 3168 [RFB01])
          Flags
          Fragment Offset
          Time to Live (TTL)
          Header Checksum
-/
/-- RFC 4302 3.3.3.1.1.1, 3.3.3.1.1.2, Appendix A1: an IPv4 AH datagram with
DSCP and ECN set, DF set, TTL 64 and a checksum, whose options are a Router
Alert (148, immutable), a Record Route (7, mutable) and End of Options List.
As AH authenticates it, DSCP, ECN, Flags, TTL and the checksum are zeros and
the whole Record Route option is zeros, type and length included; Version,
IHL, Total Length, Identification, Protocol, the addresses, the Router Alert
and End of Options List are kept. -/
def ah4Header (tos flags ttl checksum recordRoute : Bytes) : Bytes :=
  [0x48] ++ tos ++ [0, 44, 0x12, 0x34] ++ flags ++ ttl ++ [51] ++ checksum ++
    [192, 0, 2, 1, 198, 51, 100, 7] ++ [148, 4, 0, 0] ++ recordRoute ++ [0]

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def ah4Start : Bytes := [6, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]

example : ahZeroMutable false
      (ah4Header [0xB9] [0x40, 0] [64] [0xAB, 0xCD] [7, 7, 8, 10, 0, 0, 1] ++ ah4Start) =
    ah4Header [0] [0, 0] [0] [0, 0] [0, 0, 0, 0, 0, 0, 0] ++ ah4Start := by
  decide +kernel

/-- RFC 4302 3.3.3.1: "If the IPsec implementation encounters an IPv4 option
that it does not recognize, it should zero the whole option, using the second
byte of the option as the length." Type 30 is not in Appendix A1; its four
octets become zeros and the No Operation after it is kept. -/
example : zeroMutableIpv4Options [30, 4, 9, 9, 1, 148, 4, 0, 0] =
    [0, 0, 0, 0, 1, 148, 4, 0, 0] := by
  decide +kernel

/-- RFC 1122 3.2.2.8(a), (b): a value on a 60 Hz clock, 16 ms behind the
operator-set clock within the same 64 ms step, is standard; one a full step
behind is not. -/
example : StandardTimestamp 3600050 3600034 ∧ ¬ StandardTimestamp 3600050 3599986 := by
  unfold StandardTimestamp
  decide

/-- RFC 1122 3.2.1.8(e): a node whose time is a full 64 ms step behind its
operator-set clock may not stamp a Timestamp option with it when forwarding. -/
example (sr : Ipv4Option) (after : List Ipv4Option) :
    ¬ Ipv4ForwardedOptions
      { outgoingAddress := 0, timestampTime := some 3599986, clockMs := 3600050,
        residenceSeconds := none, arrivalInterface := 0, outgoingInterface := 0 }
      sr [.timestamp 5 0 0 [0, 0, 0, 0]] after := by
  rintro ⟨hlen, hall⟩
  match after, hlen with
  | [op'], _ =>
    have h := hall 0 (.timestamp 5 0 0 [0, 0, 0, 0]) op' rfl rfl
    simp only [Ipv4Option.isSourceRoute] at h
    obtain ⟨_, _, _, _, _, hs, _⟩ := h
    exact absurd (hs 3599986 rfl) (by unfold StandardTimestamp; decide)

/-- RFC 1122 3.2.1.8(e), originating host: a composed flag 0 Timestamp option
(pointer 5, one empty slot) leaves with the host's nonstandard timestamp
(high bit set) in the slot and the pointer at 9. -/
example : Ipv4OriginatedOptions 0x0A000001 0 none
    [.timestamp 5 0 0 [0, 0, 0, 0]] [.timestamp 9 0 0 [128, 0, 0, 0]] := by
  refine ⟨fun _ h => (nomatch h), rfl, ?_⟩
  intro i op op' h1 h2
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2
    exact ⟨9, 0, [128, 0, 0, 0], 0x80000000, rfl, by unfold TimestampValue; decide,
      by unfold TimestampStep; decide⟩
  | _ + 1 => simp at h1

/-- RFC 1122 3.2.1.8(e), destination host: a received Timestamp option with
room for a stamp may not be passed up unstamped. -/
example (d : Ipv4Datagram) (h : d.header.options = [.timestamp 5 0 0 [0, 0, 0, 0]]) :
    ¬ Ipv4DestinationOptions 0x0A000001 0 none d [.timestamp 5 0 0 [0, 0, 0, 0]] := by
  rintro ⟨-, stamped, hlen, hall, hpass⟩
  rw [h] at hlen hall
  match stamped, hlen with
  | [op'], _ =>
    have hop : op' = .timestamp 5 0 0 [0, 0, 0, 0] := by
      have key : ∀ (p : Ipv4Option → Bool) (x y : Ipv4Option), [y] = [x].filter p → x = y := by
        intro p x y hxy
        by_cases hx : p x = true
        · simp [hx] at hxy; exact hxy.symm
        · simp [hx] at hxy
      exact key _ _ _ hpass
    subst hop
    rcases hall 0 _ _ rfl rfl with ⟨_, _, _, _, heq, _, hstep⟩ | ⟨hnone, -⟩
    · cases heq
      unfold TimestampStep at hstep
      simp at hstep
    · exact hnone ⟨_, 9, 0, [128, 0, 0, 0], 0x80000000, rfl, by unfold TimestampValue; decide,
        by unfold TimestampStep; decide⟩

/- RFC text (verbatim):
RFC 4302 3.3.3.1.1.1:
  Immutable
          Version
          Internet Header Length
          Total Length
          Identification
          Protocol (This should be the value for AH.)
          Source Address
          Destination Address (without loose or strict source routing)

RFC 4302 3.3.3.1.1.1:
  Mutable but predictable
          Destination Address (with loose or strict source routing)
-/
/-- RFC 4302 3.3.3.1.1.1, Appendix A1: an AH sender's IPv4 header with a loose
source route via 10.0.0.1 and 10.0.0.2 to 10.0.0.3. In the form the ICV
covers, the Destination Address is the final 10.0.0.3, as at the receiver;
TOS, TTL and the checksum are zeros, and so is the whole source route option;
End of Options List is kept. -/
def ahLsrr4 (tos ttl checksum dst lsrr : Bytes) : Bytes :=
  [0x48] ++ tos ++ [0, 60, 0x12, 0x34, 0, 0] ++ ttl ++ [51] ++ checksum ++
    [192, 0, 2, 1] ++ dst ++ lsrr ++ [0]

example : ahSendForm false
      (ahLsrr4 [0xB8] [64] [0xAB, 0xCD] [10, 0, 0, 1] [131, 11, 4, 10, 0, 0, 2, 10, 0, 0, 3]) =
    ahLsrr4 [0] [0] [0, 0] [10, 0, 0, 3] (List.replicate 11 0) := by
  decide +kernel

/- RFC text (verbatim):
RFC 4302 A2:
  Note that on the receive side, the IP implementation could leave a
  Fragmentation Extension Header in place when it does re-assembly.  If
  this happens, then when AH receives the packet, before doing ICV
  processing, AH MUST "remove" (or skip over) this header and change
  the previous header's "Next Header" field to be the "Next Header"
  field in the Fragmentation Extension Header.
-/
/-- RFC 4302 A2, send side: an IPv6 header chain of Hop-by-Hop (PadN) and an
atomic Fragment header (offset 0, M 0) before AH. The Fragment header is
removed, the Hop-by-Hop Next Header becomes the Fragment header's (51, AH),
and Payload Length loses eight octets. A Fragment header with M set is not
atomic and is kept. -/
def ahFrag6 (payloadLength : Nat) : Bytes :=
  [0x60, 0, 0, 0, 0, UInt8.ofNat payloadLength, 0, 64] ++ List.replicate 16 1 ++
    List.replicate 16 2

example : skipAtomicFragment6 (ahFrag6 32 ++ [44, 0, 1, 4, 0, 0, 0, 0] ++
      [51, 0, 0, 0, 0, 0, 0, 7]) =
    ahFrag6 24 ++ [51, 0, 1, 4, 0, 0, 0, 0] ∧
    skipAtomicFragment6 (ahFrag6 32 ++ [44, 0, 1, 4, 0, 0, 0, 0] ++
      [51, 0, 0, 1, 0, 0, 0, 7]) =
    ahFrag6 32 ++ [44, 0, 1, 4, 0, 0, 0, 0] ++ [51, 0, 0, 1, 0, 0, 0, 7] := by
  decide +kernel

/- RFC text (verbatim):
RFC 4302 3.3.3.1.2.1:
  Mutable but predictable
          Destination Address (with Routing Extension Header)

RFC 4302 3.3.3.1.2.1:
  Immutable
          Version
          Payload Length
          Next Header
          Source Address
          Destination Address (without Routing Extension Header)
-/
/-- RFC 4302 3.3.3.1.2.1, A2, Routing (Type 0): sent to the first hop A with a
Type 0 header listing the final destination B and Segments Left 1, the packet
arrives at B with B as its Destination Address, Segments Left 0 and A in the
header, which is the form the sender's ICV covers. -/
def ahRouting6 (dst : Bytes) : Bytes :=
  [0x60, 0, 0, 0, 0, 24, 43, 64] ++ List.replicate 16 1 ++ dst

example : ahPredict6 (ahRouting6 (List.replicate 16 2) ++
      [51, 2, 0, 1, 0, 0, 0, 0] ++ List.replicate 16 3) =
    ahRouting6 (List.replicate 16 3) ++ [51, 2, 0, 0, 0, 0, 0, 0] ++ List.replicate 16 2 := by
  decide +kernel


/-! RFC 1812 3.2 and 4.3.2.7: the same IPv4 octets, a unicast UDP datagram,
arriving in a link-layer unicast frame and in a link-layer multicast frame.
A router may report an error about the first only; a host's list is the
RFC 1122 3.2.2 one, which names link broadcast but not link multicast. -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def udpDatagram : Bytes := header 5 28 0 64 17 ++ List.replicate 8 0
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def viaLinkUnicast : Ipv4Arrival := ⟨udpDatagram, .unicast, false⟩
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def viaLinkMulticast : Ipv4Arrival := ⟨udpDatagram, .multicast, false⟩

example : ¬ Icmp4ErrorSuppressed true (fun _ => False) viaLinkUnicast ∧
    Icmp4ErrorSuppressed true (fun _ => False) viaLinkMulticast ∧
    ¬ Icmp4ErrorSuppressed false (fun _ => False) viaLinkMulticast := by
  simp only [Icmp4ErrorSuppressed, Icmp4ErrorForbidden, v4IsMulticast, v4IsLimitedBroadcast,
    v4IsLoopback, v4IsClassE, v4IsThisNetwork, Ipv4Arrival.linkLayerBroadcast,
    Ipv4Arrival.linkLayerMulticast]
  decide +kernel

/-- RFC 1812 4.3.2.7: a router sends no ICMP error about a packet that
arrived as a link-layer multicast, whatever the cause. -/
theorem router_link_multicast_unanswered (ctx : Icmp4ErrorContext) (a : Ipv4Arrival)
    (router : ctx.isRouter = true) (multicast : a.linkLayerMulticast = true)
    (cause : Icmp4Cause) (out : Ipv4Datagram) (x : Icmp4Message) :
    ¬ Icmp4ErrorResponse ctx a cause out x :=
  fun h => h.2.2.1 (Or.inr ⟨router, multicast⟩)

end RfcExamples

/-! ## ICMP and ICMPv6 senders

What a sender of ICMP and ICMPv6 messages must produce: an encoding that meets
the wire relation (`Icmp4Encodes`, `Icmp6Encodes`), for every message that has
one. With the receiver contracts above, a message sent is received as itself.
-/

/- RFC text (verbatim):
RFC 792 Destination Unreachable Message:
  Checksum

  The checksum is the 16-bit ones's complement of the one's
  complement sum of the ICMP message starting with the ICMP Type.
  For computing the checksum , the checksum field should be zero.
  This checksum may be replaced in the future.
-/
/-- The ICMP sender produces the existing wire relation and cannot refuse a
representable message. In particular, Source Quench remains unrepresentable. -/
def Icmp4EncoderContract (encode : Icmp4Message → Option Bytes) : Prop :=
  (∀ x b, encode x = some b → Icmp4Encodes x b) ∧
  (∀ x, (∃ b, Icmp4Encodes x b) → ∃ b, encode x = some b)

/- RFC text (verbatim):
RFC 4443 2.3:
  The checksum is the 16-bit one's complement of the one's complement
  sum of the entire ICMPv6 message, starting with the ICMPv6 message
  type field, and prepended with a "pseudo-header" of IPv6 header
  fields, as specified in [IPv6, Section 8.1].  The Next Header value
  used in the pseudo-header is 58.  (The inclusion of a pseudo-header
  in the ICMPv6 checksum is a change from IPv4; see [IPv6] for the
  rationale for this change.)
-/
def Icmp6EncoderContract
    (encode : BitVec 128 → BitVec 128 → Icmp6Message → Option Bytes) : Prop :=
  (∀ s d x b, encode s d x = some b → Icmp6Encodes s d x b) ∧
  (∀ s d x, (∃ b, Icmp6Encodes s d x b) → ∃ b, encode s d x = some b)

/-- Every ICMP encoding a sender meeting `Icmp4EncoderContract` returns is
received by a receiver meeting `Icmp4ReceiverContract` as the same message,
including its entire quotation. The receiver may not silently lose an
error. -/
theorem icmp4_roundtrip {decode : Bytes → Except Icmp4Error Icmp4Message}
    {encode : Icmp4Message → Option Bytes} (receiver : Icmp4ReceiverContract decode)
    (sender : Icmp4EncoderContract encode) {x b}
    (encoded : encode x = some b) : decode b = .ok x := by
  obtain ⟨noErrors, meaning, _⟩ := sender.1 x b encoded
  obtain ⟨decoded, accepted⟩ := receiver.accepts_valid b noErrors
  have same := (receiver.accepts_with_meaning b decoded accepted).symm.trans meaning
  cases Option.some.inj same
  exact accepted

theorem icmp6_roundtrip {decode : BitVec 128 → BitVec 128 → Bytes → Except Icmp6Error Icmp6Message}
    {encode : BitVec 128 → BitVec 128 → Icmp6Message → Option Bytes}
    (receiver : Icmp6ReceiverContract decode) (sender : Icmp6EncoderContract encode) {s d x b}
    (encoded : encode s d x = some b) : decode s d b = .ok x := by
  obtain ⟨noErrors, meaning, _⟩ := sender.1 s d x b encoded
  obtain ⟨decoded, accepted⟩ := receiver.accepts_valid s d b noErrors
  have same := (receiver.accepts_with_meaning s d b decoded accepted).symm.trans meaning
  cases Option.some.inj same
  exact accepted

end FictionetSpec.Ip
