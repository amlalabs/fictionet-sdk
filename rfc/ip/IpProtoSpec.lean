import WirePrelude

/-!
# IPv4, IPv6, ICMP and ICMPv6: the wire format and its rules

## MUST and MUST NOT index

The table indexes mandatory requirements, including lowercase requirements in
the older RFCs. Sender duties do not become mandatory receive errors. Names
are in `FictionetSpec.Ip` unless prefixed with `IpSpec` (the engine). Requirements
about state already present here are indexed in place; this addition moves none.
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
| 1122 3.2.1.3 | Support subnet masks and use an assigned source address | `IpSpec.Config.mask4`, `IpSpec.sameNet4`, `Ipv4HostMaySend` |
| 1122 3.2.1.4 | Implement reassembly | `Ipv4ReassemblyContract`, `Ipv4TimedReassemblyContract` |
| 1122 3.2.1.5; 6864 4.2, 4.3 | Non-atomic sends, including retransmitted copies, do not reuse IDs within one maximum datagram lifetime | `Ipv4IdentificationUnique` |
| 1122 3.2.1.6 | Let transports select TOS | `Ipv4Header.tos`, `IpSpec.Send.tos` |
| 1122 3.2.1.7 | Never originate TTL zero; support transport selection and a configurable default; do not reject local delivery merely for low TTL | `Ipv4HostMaySend`, `Ipv4HostAccepts`, `IpSpec.Transition.setTtl` |
| 1122 3.2.1.8 | Let transports supply options; pass all but NOP/EOL upward and interpret options relevant to IP | `ipv4OptionsPassedUp`, `Ipv4DestinationOptions`, `IpSpec.Send.options`, `Ipv4ForwardedOptions` |
| 1122 3.2.1.8(b) | Ignore received Stream Identifier | `decodeIpv4Option`, `IpSpec.Clean4` (no behavioral effect) |
| 1122 3.2.1.8(c) | Originate and terminate source routes; pass completed routes upward; correctly reverse even a route recording the source; never send multiple source routes | `OriginatedSourceRoute`, `Ipv4HostAccepts`, `ipv4OptionsPassedUp`, `ReturnSourceRoute`, `Ipv4Encodes` |
| 1122 3.2.1.8(e) | When Timestamp is implemented, the originating host records a timestamp in a Timestamp option whose addresses are not pre-specified or whose first pre-specified address is its interface address | `Ipv4OriginatedOptions` (one `TimestampStamped` step on every option with pointer 5), `TimestampStep`, `TimestampValue` |
| 1122 3.2.1.8(e) | When Timestamp is implemented, the destination host adds the current timestamp (if possible) before passing the option to the transport or to ICMP | `Ipv4DestinationOptions` (one `TimestampStamped` step whenever a step exists, then `ipv4OptionsPassedUp`'s filter), `TimestampStep`, `TimestampValue` |
| 1122 3.2.1.8(e) | A timestamp value follows the ICMP Timestamp rules of 3.2.2.8 | `StandardTime`, required by `Ipv4OriginatedOptions`, `Ipv4DestinationOptions` and `Ipv4ForwardedOptions` (of `ctx.timestampTime` against `ctx.clockMs`), `TimestampValue` |
| 1122 3.2.2 | Discard unknown ICMP types; preserve received quotation bytes and demultiplex errors using the quoted protocol | `Icmp4AllowedAction`, `quotedProtocol`, `icmp4Meaning` |
| 1122 3.2.2 | Never send an ICMP error about another error, broadcast/multicast traffic, link broadcast, noninitial fragment or nonspecific source | `Icmp4ErrorForbidden`, `Icmp4ErrorResponse` |
| 1812 3.2, 4.3.2.7 | A router never sends an ICMP error about a packet sent as a link-layer multicast; the arrival carries the link classification | `Ipv4Arrival.linkLayerMulticast`, `Icmp4ErrorSuppressed`, `Icmp4ErrorResponse` |
| 1122 3.2.2.1, 3.2.2.4, 3.2.2.5 | Deliver Destination Unreachable, Time Exceeded and Parameter Problem to the originating transport | `Icmp4AllowedAction` |
| 1122 3.2.2.1 | Report a received Destination Unreachable, Port Unreachable included, to the transport (which must accept Port Unreachable even with its own mechanism, e.g. TCP); codes 0, 1 and 5 are only a hint, never proof of a dead gateway | `Icmp4AllowedAction`, `IpSpec.reportReceived` (every code reaches the quoted protocol as `IpSpec.TransportError`; its effect leaves `failed` unchanged), `IpSpec.Machine.markFailed` (reached only from `IpSpec.Transition.adviseNegative`) |
| 1122 3.2.2.2 | Accept Host and Network Redirects and update routing state | `Icmp4AllowedAction`, `IpSpec.Machine.redirect` |
| 1122 3.2.2.6 | Implement Echo server; reply from the specific destination; preserve data, ID and sequence, truncating only without fragmentation support | `Icmp4AllowedAction`, `EchoReplyFor` |
| 1122 3.2.2.6 | Pass Echo Reply to the ICMP user; reverse a request's source route for its reply | `Icmp4AllowedAction`, `ReturnRouteRule` |
| 1122 3.2.2.8 | If Timestamp service is supported, reply with specific source, reversed route and timestamps; pass replies to the user | `TimestampReplyFor`, `Icmp4AllowedAction`, `TimestampValue` |
| 1122 3.2.2.8(a), (b) | A standard value updates at least fifteen times per second (at most six undefined low-order bits) and approximates operator-set clock accuracy | `StandardTimestamp`, `StandardTime`, required by `Ipv4OriginatedOptions` and `Ipv4DestinationOptions` (of their time against `clockMs`), by `Ipv4ForwardedOptions` (of `Ipv4SourceRouteContext.timestampTime` against `clockMs`) and by `TimestampReplyFor` (of `receivedAt` and `transmittedAt` against `receivedClock` and `transmittedClock`) |
| 1122 3.3.2 | Positive finite reassembly timeout; discard expired data and report timeout if fragment zero arrived, subject to ICMP suppression | `Ipv4ReassemblyContract`, `Ipv4TimedReassemblyContract`, `Ipv4ReassemblyTimeoutReport` |
| 1122 3.3.3, 3.4 | Let transports control DF and query receive/send limits; never send beyond the limit without local fragmentation | `IpSpec.Send.dontFragment`, `IpSpec.Transition.maxSizes`, `IpSpec.maxSizes`, `IpSpec.Sendable4` |
| 1122 3.3.5 | Source-route forwarding obeys gateway TTL and option rules, with a switch defaulting off for nonlocal forwarding | `Ipv4IncompleteRouteAllowed`, `Ipv4ForwardedOptions`, `Ipv4SourceRouteContext` |
| 1122 3.3.6 | Recognize legal broadcasts and the all-zeros form; link-broadcast sends have IP broadcast or multicast destinations | `Ipv4HostConfig.directedBroadcast`, `v4IsZeroBroadcast`, `Ipv4DestinedForHost`, `Ipv4HostMaySend` |
| 792 message formats | Checksum includes the complete message, odd data zero padded; preserve ID/sequence/data and ignore received unused fields | `Wire.words16`, `Icmp4HasError`, `icmp4Meaning`, `Icmp4Encodes` |
| 792 error formats | Quote the original header and at least the first eight data octets; unused sender fields are zero; use the correct type/code and pointer | `Icmp4Quote`, `Icmp4Encodes`, `Icmp4ErrorFor` |
| 1191 4 | DF/oversize errors include next-hop MTU and zero high unused half | `Ipv4DfDiscardReport`, `Icmp4ErrorFor`, `Icmp4Encodes` |
| 1812 5.2.2, 5.2.7.1 | Only permitted header-length errors may generate reports; use defined unreachable codes | `V4BadIhlReportable`, `Ipv4Error.AllowedReport`, `Icmp4Cause.unreachableCode` |
| 6633 3 | Never originate Source Quench | `Icmp4Encodes` |
| 6633 3, 8 | Hosts silently discard received Source Quench; the IP layer may do so itself | `IpSpec.ValidIcmp`, `IpSpec.Dispatch4.icmpBad` (the engine discards it at the IP layer); `Icmp4AllowedAction` also admits transport handoff, which section 3 permits because transports must then discard it (sections 3, 5 and 6) |
| 6864 4, 4.1 | Use ID only for fragmentation; atomic datagrams ignore ID and do not disturb reassembly | `Ipv4Atomic`, `Ipv4WholeProcessing` |
| 6864 4.3 | Never clear DF in transit or fragment DF packets; constrain non-atomic output by ID lifetime | `Ipv4Fragmentation`, `Ipv4MustNotFragment`, `Ipv4IdentificationUnique` |
| 3168 5.3 | Preserve CE on reassembly; discard CE mixed with Not-ECT | `EcnReassembly`, `Ipv4Reassembly`, `Ipv6Reassembly` |
| 2113 2.1, 2.2 | Router Alert has length four, is copied to fragments, and unknown values are ignored | `ipv4OptionErrors`, `ipv4OptionCopied`, `Ipv4RouterAlertAction` |
| 4302 2.1-2.6 | AH length, next header, SPI and sequence are correctly encoded; sender reserved bits zero, received bits retained; IPv6 alignment is eight octets | `ahMeaning`, `AhEncodes`, `IpsecHeaderContract` |
| 4302 2.4; 4303 2.1 | Never transmit reserved SPIs; SPI zero is invalid on receipt | `ahMeaning`, `AhEncodes`, `espMeaning`, `EspEncodes` |
| 4303 2.2-2.6 | ESP carries sequence, protected contents and trailer; default padding is incremental; honor block and ICV alignment | `EspEncodes`, `espPlaintextMeaning`, `EspPlaintextEncodes` |
| 4303 2.6 | Use Next Header 59 for dummy packets; transmitters must support generating them | `EspPlaintext.nextHeader`, `EspPlaintextEncodes`, `IpsecHeaderContract.esp_complete`, `IpSpec.IpsecServiceContract.sends_dummy`, `IpSpec.IpsecServiceContract.sends` |
| 4303 2.6 | Dummy packets retain SPI, Sequence Number, Padding, Pad Length, Next Header and ICV; other plaintext payload need not be well formed | `EspEncodes`, `EspPlaintextEncodes`; SA-dependent ICV is supplied by `IpSpec.IpsecTransforms` |
| 4303 2.6 | Discard received dummy packets without indicating an error | `IpSpec.IpsecOpenResult`, `IpSpec.IpsecReceive`, `IpSpec.IpsecCleartext.discard` |
| 4302 3.4.1; 4303 3.4.1 | Reassemble before security processing; never deliver protected contents without security acceptance | `Ipv6Tail.ipsec`, `Ipv4Reassembly`, `IpSpec.Dispatch4` (a reassembled datagram arrives with `IpSpec.reassembled4`), `IpSpec.Dispatch6`, `IpSpec.IpsecServiceContract` |
| 8200 3 | Version six, fixed header fields and payload length have their specified meaning; a local Hop Limit of zero is not a discard reason | `Ipv6HasError`, `ipv6Meaning`, `Ipv6Encodes`, `Ipv6HostDelivery` |
| 8200 4, 4.1 | Process extension headers strictly in order; accept arbitrary order/repetition except Hop-by-Hop immediately after the base header | `walkChain`, `Ipv6ReceiverContract`; `Ipv6RecommendedOrder` is advisory |
| 8200 4.2 | Process options in order and use all eight type bits; unknown actions skip, discard or report as encoded | `walkOptions`, `optionAction`, `Ipv6Error.AllowedReport` |
| 8200 4.2 | Recognize Pad1 and PadN; padding is zero on send; honor option alignment | `walkOptions`, `Ipv6Encodes` |
| 8200 4.2; 4302 3.3.3.1.2.2 | With AH, treat the data of options that may change en route as zero-valued octets when verifying the ICV | `optionMayChange`, `zeroMutableOptionData`, `zeroMutableExtOptions`, `ahZeroMutable6`, `IpSpec.IpsecServiceContract.ah_zeroes_mutable` |
| 4302 3.3.3.1, 3.3.3.1.2.1 | With AH over IPv6, zero DSCP, ECN, Flow Label and Hop Limit when verifying the ICV; keep the immutable fields and the predicted destination | `ahZeroIpv6Base`, `ahZeroMutable6`, `ahZeroMutable`, `IpSpec.IpsecServiceContract.ah_zeroes_mutable` |
| 4302 3.3.3.1, 3.3.3.1.1.1 | With AH over IPv4, zero DSCP, ECN, Flags, Fragment Offset, TTL and Header Checksum when verifying the ICV; keep the immutable fields and the predicted destination | `ahZeroIpv4Base`, `ahZeroMutable4`, `ahZeroMutable`, `IpSpec.IpsecServiceContract.ah_zeroes_mutable` |
| 4302 3.3.3.1, 3.3.3.1.1.2, A1 | With AH over IPv4, zero every mutable or unrecognized option whole, by its length octet, when verifying the ICV; keep the immutable options | `ipv4OptionImmutable`, `zeroMutableIpv4Options`, `ahZeroMutable4`, `IpSpec.IpsecServiceContract.ah_zeroes_mutable` |
| 4302 3.3.3, 3.3.3.1, 3.3.3.1.1, 3.3.3.1.2 | The AH sender computes the ICV over the IP header with every mutable field zeroed and every mutable but predictable field set to its value at the receiver | `ahSendForm`, `ahPredict4` (`sourceRouteFinal`), `ahPredict6` (`ahPredictExt`, `routing0Arrival`), `ahZeroMutable`, `IpSpec.IpsecServiceContract.ah_seals_send_form` |
| 4302 A2 (send side) | Before computing the ICV, AH removes (or skips over) an atomic Fragment header handed down by IP and puts its Next Header in the previous header | `skipAtomicFragmentExt`, `skipAtomicFragment6`, `ahSendForm`, `IpSpec.IpsecServiceContract.ah_seals_send_form` |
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
| 8200 5 | Link MTU at least 1280; accept link-sized packets and reassemble at least 1500 | `ipv6MinMtu`, `ipv6MinReassembly`, `Ipv6ReassemblyContract`, `IpSpec.Config.Valid` |
| 8200 8.1 | Pseudo-header uses the final destination, upper length and protocol; IPv6 UDP has a mandatory nonzero checksum (zero maps to all ones) | `pseudoHeader6`, `ipv6ReceivedPseudoHeader`, `Ipv6UdpDefaultChecksum`, `Ipv6UdpDefaultSendChecksum` |
| 8200 8.3 | Account for extension headers when calculating upper-layer payload/MSS | `Ipv6UpperPayloadFits` |
| 8200 8.4 | Do not automatically reverse a received Routing header into a response | `Ipv6ResponseRouting` |
| 2675 2, 3 | Jumbo length exceeds 65535; base length zero, Hop-by-Hop placement, alignment and no Fragment header; report defined malformed cases | `v6JumboField`, `v6PacketPayloadLength`, `walkOptions`, `walkChain`, `Ipv6Encodes` |
| 2675 3 | Jumbo pseudo-header uses actual upper-layer length | `ipv6ReceivedPseudoHeader`, `pseudoHeader6` |
| 2675 5.1, 5.2 | Apply Jumbo MSS and urgent-pointer rules, splitting unrepresentable in-segment urgent offsets | `JumboTcpMssSent`, `JumboTcpMssReceived`, `JumboTcpUrgentSend`, `jumboTcpUrgentReceived` |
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
| 4443 2.4(f) | Rate-limit originated errors | `Icmp6RateLimited`, `IpSpec.ErrorAction`, `IpSpec.Machine.tick` |
| 4443 3.1 | No ICMP for congestion; prevent point-to-point reflection; notify upper layer of Destination Unreachable | `Icmp6NotForCongestion`, `Ipv6PointToPointLoop`, `Ipv6Forward`, `Icmp6AllowedAction` |
| 4443 3.2 | Router sends Packet Too Big with MTU for oversize transit traffic; receiver passes it upward | `Icmp6ForwardReport`, `Icmp6ErrorFor`, `Icmp6AllowedAction` |
| 4443 3.3 | Discard expired forwarded Hop Limit; pass received Time Exceeded upward | `Ipv6Forward`, `Icmp6AllowedAction` |
| 4443 3.4 | Discard packets with header problems; Parameter Problem has the correct code/pointer and notifies the upper layer | `Ipv6Error.report`, `Icmp6ErrorFor`, `Icmp6AllowedAction` |
| 4443 3.1, 3.3, 4.1, 4.2 | Initialize unused/reserved fields and Echo code to zero; ignore received reserved fields | `Icmp6Encodes`, `icmp6Meaning`, `Icmp6HasError` |
| 4443 4.1, 4.2 | Implement Echo responder; preserve identifier, sequence and all data even across fragmentation; select a unicast reply source; pass replies to originator | `Icmp6EchoReplyFor`, `Icmp6AllowedAction` |
| 1122 3.3.2 | The reassembly timeout is a fixed value, recommended between 60 and 120 seconds (SHOULD) | `Ipv4ReassemblyTimeoutRecommended`; the engine requires it (`IpSpec.Config.Valid.timeout4`) |
| 8200 4.2 | Pad more than one octet with PadN, not several Pad1 options (SHOULD, sender) | `Ipv6PaddingPreferred`, `Ipv6PacketPaddingPreferred` |
| 8200 4.5, erratum 5945 | Fragment Offset counts from the first octet after the Per-Fragment headers: the Extension and Upper-Layer headers are part of the Fragmentable Part | `Ipv6Fragmentation`, `Ipv6Reassembly`, `walkChain` |
| 8200 8.1 | Zero-checksum mode is an exception enabled per port for UDP tunnel protocols, for sending and/or receiving; everything else keeps the default | `Ipv6UdpZeroChecksum`, `Ipv6UdpReceiveChecksum`, `Ipv6UdpSendChecksum`, `ipv6UdpReceiveChecksum_default`, `ipv6UdpSendChecksum_default` |
| 8021 4; 8201 4; 8200 Appendix B | Ignore a Packet Too Big reporting less than 1280 octets; no rule makes a source generate atomic fragments (RFC 8200 removed the RFC 2460 section 5 one) | `Icmp6AllowedAction` (`tooBigRefused`), `Ipv6Fragmentation` (at least two fragment packets), `IpSpec.receivedPmtu` |
| 4884 3, 4, 4.6 | An extension structure goes only on ICMPv4 Destination Unreachable, Time Exceeded and Parameter Problem and on ICMPv6 Destination Unreachable and Time Exceeded; with it the length attribute is set, and the original datagram is at least 128 octets, zero padded to a 32-bit (ICMPv4) or 64-bit (ICMPv6) boundary | `icmp4Extensible`, `icmp6Extensible`, `icmpPaddedOriginal`, `Icmp4ExtendedEncodes`, `Icmp6ExtendedEncodes` |
| 4884 5.4, 5.5, 9 | A zero length attribute means no extensions; a receiver checks the length attribute and the structure's syntax and verifies its checksum | `icmpMultipart`, `icmpExtensionMeaning`, `icmpExtensionObjects` |
| 4884 7, 8 | The structure is one header (version 2, reserved zero, checksum or zero) and one or more objects of whole 32-bit words; the whole message stays within the minimum reassembly buffer size | `IcmpExtension`, `IcmpExtensionObject`, `IcmpExtensionEncodes`, `Icmp4ExtendedEncodes`, `Icmp6ExtendedEncodes` |
| 6040 4.1 | A tunnel ingress forwards the inner ECN field unchanged and, in normal mode, copies it to the outer header; compatibility mode clears the outer field | `TunnelIngressMode`, `tunnelIngressEcn`, `TunnelIngress` |
| 6040 4.2 | A tunnel egress sets the outgoing ECN field from the arriving inner and outer fields (Figure 4), never propagating a mark onto a Not-ECT inner packet and dropping CE over Not-ECT | `tunnelEgressEcn`, `tunnelEgress`, `withEcn`, `IpSpec.IpsecOpenResult` |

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
  discard"), RFC 6864 (Updates: 791, 1122, 2003; the Identification field of
  atomic datagrams), RFC 6918 (Updates: 792, 950; "formally deprecates"
  Information Request/Reply and other types, with no RFC 2119 requirement, so
  no rule here changes: RFC 1122 3.2.2.7 already lets a host ignore them), and
  RFC 6814 (deprecates the Stream ID option, with no Updates line and no RFC 2119
  requirement, so no rule here changes: RFC 1122 3.2.1.8(b) already says it
  "SHOULD NOT be sent" and "MUST be silently ignored" on receipt).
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
  "padding is zero", "SHOULD discard ... MAY accept") and RFC 791 section 3.2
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
  Association lookup, sequence allocation and replay state belong to the IP
  engine. A syntactically decoded security header never authorizes delivery
  of its protected contents.
* Routing header types other than 0 (type 2 Mobile IPv6, type 3 RPL, type 4
  segment routing): each is defined by its own RFC outside this list. Every
  routing type is therefore unrecognized here, which RFC 8200 section 4.4 fully
  specifies (and RFC 5095 requires for type 0). For the same reason the RFC
  4291 rules that multicast and unspecified addresses must not "appear in any
  Routing header" (2.7, 2.5.2) have no field to apply to: RFC 8200 4.4 gives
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
  ("Multi-part ICMP messages").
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

Path MTU discovery and routing are included at the host-state boundary in
`engines/ip/verification/IpEngineSpec.lean`: `PathMtu`, `receivedPmtu`, `ProbeAllowed`,
`pmtuAgeDue`, `NextHop`, `Machine.redirect` and `Transition.adviseNegative`.
RFC 1191 sections 3 and 6, RFC 8201 sections 4-5, and RFC 1122 sections
3.3.1.2-3.3.1.5 govern those caches, timers and updates. Their wire fields and
per-message validity remain here; they are not excluded endpoint obligations.
-/

namespace FictionetSpec.Ip

/-! ## Octets and numbers -/

/-- Octets on the wire, first octet first. -/
abbrev Bytes := List UInt8

/-- The octet at offset `i` as a number (0 past the end; every use is guarded by a
length check). -/
def byteAt (b : Bytes) (i : Nat) : Nat := ((b[i]?).map UInt8.toNat).getD 0

/-- Big-endian unsigned integer of `n` octets at offset `i` (network byte order,
RFC 791 Appendix B). -/
def beNat (b : Bytes) (i n : Nat) : Nat :=
  (List.range n).foldl (fun acc k => acc * 256 + byteAt b (i + k)) 0

def be16 (b : Bytes) (i : Nat) : Nat := beNat b i 2
def be32 (b : Bytes) (i : Nat) : Nat := beNat b i 4

/-- `len` octets starting at `off`. -/
def slice (b : Bytes) (off len : Nat) : Bytes := (b.drop off).take len

/-- The `n`-octet big-endian encoding of `x mod 256^n`. -/
def natBytes (n x : Nat) : Bytes :=
  (List.range n).map (fun k => UInt8.ofNat ((x / 256 ^ (n - 1 - k)) % 256))

/-- Replace the octets at `off ..< off + v.length` with `v`. -/
def overwrite (b : Bytes) (off : Nat) (v : Bytes) : Bytes :=
  b.take off ++ v ++ b.drop (off + v.length)

/-! ## The Internet checksum

RFC 791 section 3.1 (Header Checksum), RFC 792 (every message: "the 16-bit ones's
complement of the one's complement sum of the ICMP message starting with the ICMP
Type ... If the total length is odd, the received data is padded with one octet of
zeros"), RFC 4443 section 2.3, RFC 8200 section 8.1. The words, the one's
complement sum and the checksum a sender writes (computed with the checksum
field set to zero) are the wire prelude's `Wire.words16`, `Wire.onesSum` and
`Wire.internetChecksum`. -/

/-- The same octets as the prelude's bytes. -/
def toWire (b : Bytes) : Wire.Bytes := b.map (fun x => ⟨x.toBitVec⟩)

/-- A received checksum verifies when the one's complement sum over the covered
octets, checksum field included, is all ones. -/
def ChecksumVerifies (b : Bytes) : Prop := Wire.onesSum (toWire b) = 65535

/-- `b` with the 16-bit checksum field at `off` set to the value a sender writes. -/
def withChecksum (b : Bytes) (off : Nat) : Bytes :=
  let z := overwrite b off [0, 0]
  overwrite z off (natBytes 2 (Wire.internetChecksum (toWire z)))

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

def v4Version (b : Bytes) : Nat := byteAt b 0 / 16
/-- Internet Header Length in 32-bit words. -/
def v4Ihl (b : Bytes) : Nat := byteAt b 0 % 16
def v4Tos (b : Bytes) : Nat := byteAt b 1
def v4TotalLength (b : Bytes) : Nat := be16 b 2
def v4Identification (b : Bytes) : Nat := be16 b 4
/-- Flags bit 0: reserved, must be zero. -/
def v4ReservedFlag (b : Bytes) : Bool := (byteAt b 6 / 128) % 2 = 1
/-- Flags bit 1: DF, 1 = Don't Fragment. -/
def v4DF (b : Bytes) : Bool := (byteAt b 6 / 64) % 2 = 1
/-- Flags bit 2: MF, 1 = More Fragments. -/
def v4MF (b : Bytes) : Bool := (byteAt b 6 / 32) % 2 = 1
/-- Fragment Offset, in units of 8 octets (13 bits). -/
def v4FragmentOffset (b : Bytes) : Nat := be16 b 6 % 8192
def v4Ttl (b : Bytes) : Nat := byteAt b 8
def v4Protocol (b : Bytes) : Nat := byteAt b 9
def v4Checksum (b : Bytes) : Nat := be16 b 10
def v4Src (b : Bytes) : Nat := be32 b 12
def v4Dst (b : Bytes) : Nat := be32 b 16

/-- Header length in octets. "the minimum value for a correct header is 5"
(RFC 791 3.1, IHL); the maximum, with IHL = 15, is 60 octets. -/
def v4HeaderLen (b : Bytes) : Nat := v4Ihl b * 4

/-! ## IPv4 errors -/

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

/-- Must-reject (true) or may-reject (false). -/
def Ipv4Error.mandatory : Ipv4Error → Bool
  | .optionDuplicate _ => false
  | .fragmentMisaligned => false
  | .twoSourceRoutes _ => false
  | .nonzeroPadding _ => false
  | .reservedFlag => false
  | _ => true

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

/-- A receiver that rejects with error `e` may send `e.report` or nothing
(Parameter Problem is a SHOULD, RFC 1122 3.2.2.5), subject to the rules on when
ICMP errors must not be sent (`Icmp4ErrorForbidden`). -/
def Ipv4Error.AllowedReport (e : Ipv4Error) (r : ErrorReport) : Prop :=
  r = .silent ∨ r = e.report

/-! ## IPv4 options (RFC 791 section 3.1 "Options"; RFC 1122 3.2.1.8) -/

/-- An option as framed on the wire: Case 1, a single octet of option-type
(End of Option List = 0, No Operation = 1); Case 2, type, length, data, where
"the option-length octet counts the option-type octet and the option-length
octet as well as the option-data octets". -/
inductive RawOption where
  | single (type : Nat)
  | tlv (type len : Nat) (data : Bytes)
  deriving DecidableEq, Repr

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

/-- The copied flag (bit 0 of the type octet): "this option is copied into all
fragments on fragmentation". -/
def ipv4OptionCopied (type : Nat) : Bool := type / 128 = 1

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

/-- Addresses from route data. -/
def addrList (d : Bytes) : List (BitVec 32) :=
  (List.range (d.length / 4)).map (fun k => BitVec.ofNat 32 (be32 d (4 * k)))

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
pointer alignment checks remain in both modes. -/
def ipv4OptionErrors (pos : Nat) (option : RawOption) (sending : Bool := false) : List Ipv4Error :=
  match option with
  | .single _ => []
  | .tlv t len d =>
    if t = 68 then
      if len < 4 then [.optionBadLength (pos + 1)]
      else
        let ptr := byteAt d 0
        let flag := byteAt d 1 % 16
        let flagOk := flag = 0 ∨ flag = 1 ∨ flag = 3
        let entry := if flag = 0 then 4 else 8
        (if ptr < 5 then [.optionBadPointer (pos + 2)] else []) ++
        (if flagOk then [] else [.optionBadFlag (pos + 3)]) ++
        (if flagOk ∧ ptr ≥ 5 ∧ ptr ≤ len ∧ (ptr - 5) % entry ≠ 0 then
          [.optionBadPointer (pos + 2)] else []) ++
        (if sending = false ∧ flagOk ∧ ptr ≥ 5 ∧ ptr ≤ len ∧ ptr + entry - 1 > len then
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

def interpretIpv4Option (pos : Nat) (r : RawOption) (sending : Bool := false) : Except Ipv4Error Ipv4Option :=
  match ipv4OptionErrors pos r sending with
  | [] => .ok (decodeIpv4Option r)
  | e :: _ => .error e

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

def Ipv4Option.isSourceRoute : Ipv4Option → Bool
  | .looseSourceRoute .. => true
  | .strictSourceRoute .. => true
  | _ => false

/-- Interpret all framed options, keeping their offsets; the first framed option
that does not interpret yields its error. -/
def interpretAll (items : List (Nat × RawOption)) (sending : Bool := false) :
    Except Ipv4Error (List (Nat × Ipv4Option)) :=
  match items with
  | [] => .ok []
  | (p, r) :: rest => do
    let o ← interpretIpv4Option p r sending
    let os ← interpretAll rest sending
    pure ((p, o) :: os)

/-- Option-level errors of the options area that starts at header offset 20 and
has the given octets. Framing errors stop reading; every framed option before
the framing error is still checked. The kind of an option for the at-most-once
rules is read from its type and length (`decodeIpv4Option`), whether or not its
other fields are well formed. -/
def Ipv4OptionsError (area : Bytes) (e : Ipv4Error) (sending : Bool := false) : Prop :=
  let f := frameIpv4Options 20 area
  f.error = some e
  ∨ (∃ p r, (p, r) ∈ f.items ∧ e ∈ ipv4OptionErrors p r sending)
  ∨ (∃ (i j : Nat) (pi pj : Nat) (ri rj : RawOption) (k : Nat),
      i < j ∧ f.items[i]? = some (pi, ri) ∧ f.items[j]? = some (pj, rj) ∧
      (decodeIpv4Option ri).onceKind = some k ∧ (decodeIpv4Option rj).onceKind = some k ∧
      e = .optionDuplicate pj)
  ∨ (∃ (i j : Nat) (pi pj : Nat) (ri rj : RawOption),
      i < j ∧ f.items[i]? = some (pi, ri) ∧ f.items[j]? = some (pj, rj) ∧
      (decodeIpv4Option ri).isSourceRoute ∧ (decodeIpv4Option rj).isSourceRoute ∧
      (decodeIpv4Option ri).onceKind ≠ (decodeIpv4Option rj).onceKind ∧
      e = .twoSourceRoutes pj)
  ∨ (∃ k, k < f.padding.length ∧ byteAt f.padding k ≠ 0 ∧ e = .nonzeroPadding (f.padStart + k))

/-! ## IPv4 receive rules -/

/-- The header is long enough to read, has version 4 and IHL of at least 5, and
its checksum verifies: only then may anything be reported about it by ICMP. -/
def V4HeaderTrusted (b : Bytes) : Prop :=
  b.length ≥ 20 ∧ v4Version b = 4 ∧ v4Ihl b ≥ 5 ∧ b.length ≥ v4HeaderLen b ∧
  ChecksumVerifies (b.take (v4HeaderLen b))

/-- The router exception permitting a Parameter Problem for IHL four (RFC
1812 5.2.2): version and checksum must be correct, and both lengths at least
sixteen. Smaller IHLs still cannot be reported. -/
def V4BadIhlReportable (b : Bytes) : Prop :=
  b.length ≥ 16 ∧ v4Version b = 4 ∧ v4Ihl b = 4 ∧ v4TotalLength b ≥ 16 ∧
  ChecksumVerifies (b.take 16)

/-- `Ipv4HasError b e`: the octets `b` delivered by the link layer break the rule
behind `e`. Octets beyond Total Length are link-layer padding and are not part of
the datagram (RFC 791 3.1, Total Length). -/
def Ipv4HasError (b : Bytes) (e : Ipv4Error) (sending : Bool := false) : Prop :=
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
  | e => V4HeaderTrusted b ∧ Ipv4OptionsError (slice b 20 (v4HeaderLen b - 20)) e sending

/-- `b` must be rejected. -/
def Ipv4MustReject (b : Bytes) : Prop := ∃ e, Ipv4HasError b e ∧ e.mandatory = true

/-- `b` breaks no rule at all. -/
def Ipv4Valid (b : Bytes) (sending : Bool := false) : Prop := ∀ e, ¬ Ipv4HasError b e sending

/-! ## The meaning of an IPv4 datagram -/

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

structure Ipv4Datagram where
  header : Ipv4Header
  /-- The data: octets IHL*4 ..< Total Length. -/
  payload : Bytes
  deriving DecidableEq, Repr

/-- The meaning of `b`, defined whenever `b` breaks no must-reject rule. -/
def ipv4Meaning (b : Bytes) (sending : Bool := false) : Option Ipv4Datagram :=
  let hl := v4HeaderLen b
  let tl := v4TotalLength b
  let f := frameIpv4Options 20 (slice b 20 (hl - 20))
  if b.length ≥ 20 ∧ v4Ihl b ≥ 5 ∧ hl ≤ tl ∧ tl ≤ b.length ∧ f.error = none then
    match interpretAll f.items sending with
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

/-- What an IPv4 receiver must do with the octets `b` (header-level checks; the
host-level address checks are `Ipv4HostAccepts`). A decoder `dec` meets it when:
it rejects only for a rule `b` really breaks; it rejects whenever a must-reject
rule is broken; what it accepts it decodes to exactly `ipv4Meaning b`; and it
accepts every valid datagram. RFC 791 3.2: "careful to send well-formed
datagrams, but must accept any datagram that it can interpret". -/
structure Ipv4ReceiverContract (dec : Bytes → Except Ipv4Error Ipv4Datagram) : Prop where
  rejects_for_real_errors : ∀ b e, dec b = .error e → Ipv4HasError b e
  rejects_when_required : ∀ b, Ipv4MustReject b → ∃ e, dec b = .error e
  accepts_with_meaning : ∀ b d, dec b = .ok d → ipv4Meaning b = some d
  accepts_valid : ∀ b, Ipv4Valid b → ∃ d, dec b = .ok d

/-! ## IPv4 sending rules -/

/-- The sixteen Security field encodings in RFC 791 3.1, Security option.
The last eight are reserved encodings; assignments of the other three fields
come from the authorities named in that section. -/
def Ipv4SecurityLevel (s : BitVec 16) : Prop :=
  s.toNat = 0x0000 ∨ s.toNat = 0xf135 ∨ s.toNat = 0x789a ∨ s.toNat = 0xbc4d ∨
  s.toNat = 0x5e26 ∨ s.toNat = 0xaf13 ∨ s.toNat = 0xd788 ∨ s.toNat = 0x6bc5 ∨
  s.toNat = 0x35e2 ∨ s.toNat = 0x9af1 ∨ s.toNat = 0x4d78 ∨ s.toNat = 0x24bd ∨
  s.toNat = 0x135e ∨ s.toNat = 0x89af ∨ s.toNat = 0xc4d6 ∨ s.toNat = 0xe26b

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

/-- An encoder meets the contract when it produces exactly the octets
`Ipv4Encodes` describes, for every datagram it agrees to send. -/
def Ipv4EncoderContract (enc : Ipv4Datagram → Option Bytes) : Prop :=
  (∀ d b, enc d = some b → ∃ d', Ipv4Encodes d' b ∧
    d' = { d with header := { d.header with checksum := d'.header.checksum } }) ∧
  (∀ d, (∃ b d', Ipv4Encodes d' b ∧
    d' = { d with header := { d.header with checksum := d'.header.checksum } }) →
    ∃ b, enc d = some b)

/-! ## IPv4 addresses at a host (RFC 1122 3.2.1.3) -/

def v4IsMulticast (a : BitVec 32) : Prop := a.toNat / 2 ^ 28 = 14
def v4IsLimitedBroadcast (a : BitVec 32) : Prop := a.toNat = 2 ^ 32 - 1
def v4IsLoopback (a : BitVec 32) : Prop := a.toNat / 2 ^ 24 = 127
def v4IsClassE (a : BitVec 32) : Prop := a.toNat / 2 ^ 28 = 15 ∧ ¬ v4IsLimitedBroadcast a
/-- {0, 0} and {0, Host-number}: "this network". -/
def v4IsThisNetwork (a : BitVec 32) : Prop := a.toNat / 2 ^ 24 = 0
/-- {0, 0} as a destination: the non-standard form of the limited broadcast
used by hosts "substituting 0 for -1" (RFC 1122 3.3.6). -/
def v4IsZeroBroadcast (a : BitVec 32) : Prop := a.toNat = 0

/-- What a host knows about its own addressing. -/
structure Ipv4HostConfig where
  ownAddress : BitVec 32 → Prop
  /-- Directed broadcast addresses valid for the connected networks, cases (d),
  (e), (f) of RFC 1122 3.2.1.3. -/
  directedBroadcast : BitVec 32 → Prop
  /-- Multicast groups joined on the arrival interface. -/
  memberOf : BitVec 32 → Prop

/-- Source addresses a host must discard: "A host MUST silently discard an
incoming datagram containing an IP source address that is invalid by the rules
of this section": limited broadcast (c), directed broadcast (d)-(f), loopback from
outside the host (g: "MUST NOT appear outside a host"), multicast ("not a
broadcast or multicast address"), and Class E. A source "MUST be one of its
own IP addresses" (3.2.1.3) and Class E addresses are "reserved", so no host
has one; 3.2.2 names "a Class E address" among the sources that do "not define
a single host"; and RFC 1812 5.3.7 states the rule outright: "An IP source
address is invalid if it is a special IP address ... or is not a unicast
address." -/
def Ipv4SourceInvalid (cfg : Ipv4HostConfig) (arrivedFromNetwork : Bool) (src : BitVec 32) : Prop :=
  v4IsLimitedBroadcast src ∨ cfg.directedBroadcast src ∨ v4IsMulticast src ∨
  (arrivedFromNetwork ∧ v4IsLoopback src) ∨ v4IsClassE src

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

/-- Number of route-data octets in a route option with these addresses. -/
def routeLen (route : List (BitVec 32)) : Nat := 3 + 4 * route.length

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

def Ipv4IncompleteSourceRoute (d : Ipv4Datagram) : Prop :=
  ∃ o ∈ d.header.options, o.incompleteRoute = true

/-- The datagram may be delivered locally: it is destined for the host, its
source is valid, and it carries no incomplete source route (such a datagram is
not at its final destination; `Ipv4IncompleteRouteAction` says what the host
does with it). "A host MUST NOT discard a datagram just because it was received
with TTL less than 2" (RFC 1122 3.2.1.7): TTL plays no part. -/
def Ipv4HostAccepts (cfg : Ipv4HostConfig) (arrivedFromNetwork : Bool) (d : Ipv4Datagram) : Prop :=
  Ipv4DestinedForHost cfg arrivedFromNetwork d.header.dst ∧
  ¬ Ipv4SourceInvalid cfg arrivedFromNetwork d.header.src ∧
  ¬ Ipv4IncompleteSourceRoute d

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

/-- Received options a host passes up: "All IP options (except NOP or
END-OF-LIST) received in datagrams MUST be passed to the transport layer (or to
ICMP processing when the datagram is an ICMP message)" (RFC 1122 3.2.1.8). -/
def ipv4OptionsPassedUp (d : Ipv4Datagram) : List Ipv4Option :=
  d.header.options.filter (fun o => o.type ≠ 0 ∧ o.type ≠ 1)

/-- RFC 2113 section 2.2: hosts ignore Router Alert; supporting transit
routers inspect value zero. Unknown values are silently ignored. The copied
bit is part of type 148, so the existing fragment-copy rule includes it. -/
def Ipv4RouterAlertAction (isHost recognizesOption : Bool) (value : BitVec 16)
    (inspect : Bool) : Prop :=
  inspect = (isHost = false && recognizesOption && value.toNat == 0)

/-! ## IPv4 forwarding: TTL (RFC 791 3.1 and 3.2 Time to Live) -/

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
  d'.header.ttl.toNat + max 1 (residenceSeconds.getD 0) ≤ d.header.ttl.toNat

/-- The datagram must be destroyed at a gateway: no TTL above zero remains after
accounting for the known elapsed time and decreasing by at least one. A Time
Exceeded code 0 may then be sent (RFC 792;
`Icmp4Cause.ttlExpired`). -/
def Ipv4TtlExpires (residenceSeconds : Option Nat) (d : Ipv4Datagram) : Prop :=
  d.header.ttl.toNat ≤ max 1 (residenceSeconds.getD 0)

/-! ## IPv4 option processing at a node (RFC 791 3.1) -/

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

/-- Strict source routing (RFC 791 3.1, Strict Source and Record Route): "the
gateway or host IP must send the datagram directly to the next address in the
source route through only the directly connected network indicated in the next
address to reach the next gateway or host specified in the route". `onLink a`
says that address `a` is on a network this node is directly connected to (so it
can be the link-layer destination of the datagram). The next hop is reachable
only when it is on such a network. -/
def StrictNextHopReachable (onLink : BitVec 32 → Prop) (next : BitVec 32) : Prop :=
  onLink next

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

/-- A timestamp value: "a right-justified, 32-bit timestamp in milliseconds since
midnight UT. If the time is not available in milliseconds or cannot be provided
with respect to midnight UT then any time may be inserted as a timestamp provided
the high order bit of the timestamp field is set to one". The same rule holds for
ICMP Timestamp (RFC 792) and RFC 1122 3.2.1.8(e) applies it to the option. -/
def TimestampValue (msSinceMidnightUT : Option Nat) (v : BitVec 32) : Prop :=
  match msSinceMidnightUT with
  | some ms => v.toNat = ms ∧ ms < 86400000
  | none => v.toNat ≥ 2 ^ 31

/-- RFC 1122 3.2.2.8, the rules for a "standard value" (milliseconds since
midnight UT), which 3.2.1.8(e) applies to the Timestamp option: "(a) A
'standard value' MUST be updated at least 15 times per second (i.e., at most
the six low-order bits of the value may be undefined). (b) The accuracy of a
'standard value' MUST approximate that of operator-set CPU clocks". `clockMs`
is the host's operator-set clock, read as milliseconds since midnight UT when
the value is taken; the value agrees with it in every bit above the six
low-order bits. -/
def StandardTimestamp (clockMs value : Nat) : Prop :=
  clockMs < 86400000 ∧ value < 86400000 ∧ value / 64 = clockMs / 64

/-- A stamped time, with `clockMs` the operator-set clock reading when it is
taken: a standard value present follows the rules above. RFC 1122 3.2.1.8(e):
"A timestamp value MUST follow the rules given in Section 3.2.2.8 for the ICMP
Timestamp message". `Ipv4ForwardedOptions` requires it of
`Ipv4SourceRouteContext.timestampTime`, and `TimestampReplyFor` of its
`receivedAt` and `transmittedAt`. -/
def StandardTime (clockMs : Nat) (time : Option Nat) : Prop :=
  ∀ ms, time = some ms → StandardTimestamp clockMs ms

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

/-- Originating a source route (RFC 1122 3.2.1.8(c), case (A), "CORRECT"): to
reach `final` via gateways `g1 :: gs`, the datagram goes to `g1` with route data
`gs ++ [final]` and pointer 4. -/
def OriginatedSourceRoute (hops : List (BitVec 32)) (final : BitVec 32)
    (dst : BitVec 32) (ptr : Nat) (route : List (BitVec 32)) : Prop :=
  ∃ g1 gs, hops = g1 :: gs ∧ dst = g1 ∧ route = gs ++ [final] ∧ ptr = 4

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

/-- The return route rule for a reply `out` to request `req` (RFC 1122 3.2.2.6 for
Echo, 3.2.2.8 for Timestamp: "If a Source Route option is received in an ICMP
[Echo / Timestamp] Request, the return route MUST be reversed and used as a Source
Route option for the [Echo / Timestamp] Reply message"). A return route is built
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
      out.header.dst = dst' ∧ Ipv4Option.looseSourceRoute 4 route' ∈ out.header.options
  | some (.strictSourceRoute ptr route) =>
    ptr > routeLen route ∧
    ∃ dst' route', ReturnSourceRoute req.header.src route dst' route' ∧
      out.header.dst = dst' ∧ Ipv4Option.strictSourceRoute 4 route' ∈ out.header.options
  | _ => out.header.dst = req.header.src

/-- "The originating host must compose this option with a large enough route data
area to hold all the address expected ... The intitial contents of the route data
area must be zero." (Record Route) and, for Timestamp, "The intitial contents of
the timestamp data area must be zero or internet address/zero pairs." This is
the option as composed. When Timestamp is implemented, the originating host
then records its own timestamp in it (`Ipv4OriginatedOptions`, RFC 1122
3.2.1.8(e)). -/
def OriginatedRecordRoute (ptr : Nat) (route : List (BitVec 32)) : Prop :=
  ptr = 4 ∧ ∀ a ∈ route, a.toNat = 0

def OriginatedTimestamp (ptr : Nat) (oflw : BitVec 4) (flag : Nat) (area : Bytes) : Prop :=
  ptr = 5 ∧ oflw.toNat = 0 ∧
  (if flag = 3 then ∀ k, 8 * k + 8 ≤ area.length → be32 area (8 * k + 4) = 0
   else ∀ k, k < area.length → byteAt area k = 0)

/-- One Timestamp option `op` stamped as `op'` by a node whose address is `me`,
at time `time` (`TimestampValue`, `TimestampStep`). Every other option has no
stamped form. -/
def TimestampStamped (me : BitVec 32) (time : Option Nat) (op op' : Ipv4Option) : Prop :=
  match op with
  | .timestamp ptr oflw flag area =>
    ∃ ptr' oflw' area' ts, op' = .timestamp ptr' oflw' flag area' ∧
      TimestampValue time ts ∧ TimestampStep ptr oflw flag area me ts ptr' oflw' area'
  | _ => False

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

/-- Options a non-first fragment carries: the copied ones, in order. No Operation
and End of Option List "May be copied, introduced, or deleted on fragmentation",
so they are ignored in the comparison. -/
def substantive (os : List Ipv4Option) : List Ipv4Option :=
  os.filter (fun o => o.type ≠ 0 ∧ o.type ≠ 1)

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

/-- When a datagram larger than the MTU has DF set, "the gateway must discard the
datagram and may return a destination unreachable message" with code 4
(RFC 792), carrying the next-hop MTU; RFC 1191 section 4 makes the message
required (`Ipv4DfDiscardReport`). -/
def Ipv4MustNotFragment (mtu : Nat) (d : Ipv4Datagram) : Prop :=
  d.header.df = true ∧ d.header.totalLength.toNat > mtu

/-- "Every internet module must be able to forward a datagram of 68 octets
without further fragmentation" (RFC 791 3.2): no link MTU below 68. -/
def ipv4MinMtu : Nat := 68

/-! ## IPv4 reassembly (RFC 791 3.2, RFC 1122 3.3.2) -/

/-- The reassembly key: "the concatenation of the source, destination, protocol,
and identification fields". -/
def SameIpv4Datagram (a c : Ipv4Datagram) : Prop :=
  a.header.src = c.header.src ∧ a.header.dst = c.header.dst ∧
  a.header.protocol = c.header.protocol ∧ a.header.identification = c.header.identification

def fragStart (f : Ipv4Datagram) : Nat := f.header.fragmentOffset.toNat * 8
def fragEnd (f : Ipv4Datagram) : Nat := fragStart f + f.payload.length

/-- A whole datagram: "both the fragment offset and the more fragments fields are
zero"; it is delivered as it is, and "any reassembly resources associated with
this buffer identifier are released". -/
def Ipv4Whole (d : Ipv4Datagram) : Prop := d.header.fragmentOffset.toNat = 0 ∧ d.header.mf = false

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

/-- The ECN field of an IPv4 or IPv6 header. The IPv6 Traffic Class is the low
half of octet 0 and the high half of octet 1 (RFC 8200 3), so its low two
bits are bits 5 and 4 of octet 1. -/
def ecnField (ipv6 : Bool) (b : Bytes) : Nat :=
  if ipv6 then byteAt b 1 / 16 % 4 else v4Tos b % 4

/-- `b` with its ECN field set to `code`. Nothing else changes, except that
"the IPv4 header checksum also changes whenever the ECN field is changed"
(RFC 6040 4.1): it is the one a sender writes over the new header. -/
def withEcn (ipv6 : Bool) (b : Bytes) (code : Nat) : Bytes :=
  if ipv6 then
    overwrite b 1 [UInt8.ofNat (byteAt b 1 / 64 * 64 + code % 4 * 16 + byteAt b 1 % 16)]
  else
    let marked := overwrite b 1 [UInt8.ofNat (byteAt b 1 / 4 * 4 + code % 4)]
    withChecksum (marked.take (v4HeaderLen marked)) 10 ++ marked.drop (v4HeaderLen marked)

/-- RFC 6040 4.1: "Two modes of encapsulation are defined here; a REQUIRED
'normal mode' and a 'compatibility mode', which is for backward compatibility
with tunnel decapsulators that do not understand ECN." -/
inductive TunnelIngressMode where
  | normal
  | compatibility
  deriving DecidableEq, Repr

/-- RFC 6040 4.1, Figure 3, the departing outer header's ECN field: "In normal
mode, an encapsulator compliant with this specification MUST construct the
outer encapsulating IP header by copying the two-bit ECN field of the incoming
IP header. In compatibility mode, it clears the ECN field in the outer header
to the Not-ECT codepoint". -/
def tunnelIngressEcn (mode : TunnelIngressMode) (incoming : Nat) : Nat :=
  match mode with
  | .normal => incoming
  | .compatibility => 0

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

/-- `r` is an allowed reassembly of `fs`. RFC 791's procedure: all share the key;
the total data length comes from a last fragment ("IF MF = 0 THEN TDL <-
TL-(IHL*4)+(FO*8)"); every octet below it has arrived ("all RCVBT bits from 0 to
(TDL+7)/8 are set"); the header is that of a fragment with offset 0 ("IF FO = 0
THEN put header in header buffer") with MF and offset zero and "TL <-
TDL+(IHL*4)" (its checksum is recomputed, so it is not compared). Each data octet
comes from a fragment covering it: where overlapping fragments disagree, RFC
791's example takes "the more recently arrived copy" and RFC 1122 3.3.2 notes that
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

/-- "EMTU_R MUST be greater than or equal to 576" (RFC 1122 3.3.2; RFC 791 3.1:
"All hosts must be prepared to accept datagrams of up to 576 octets (whether they
arrive whole or in fragments)"): a complete set of fragments reassembling to at
most 576 octets must be delivered. -/
def ipv4MinReassembly : Nat := 576

/-- The reassembly timeout (RFC 1122 3.3.2): "There MUST be a reassembly timeout.
The reassembly timeout value SHOULD be a fixed value, not set from the remaining
TTL. It is recommended that the value lie between 60 seconds and 120 seconds. If
this timeout expires, the partially-reassembled datagram MUST be discarded". The
timer starts when the first fragment of the datagram to arrive allocates the
buffer (RFC 791 3.2 procedure: "TIMER <- TLB"), and RFC 1122 replaces the
procedure's extension from the TTL ("TIMER <- MAX(TIMER,TTL)") with a recommended
fixed value. The following predicate describes that fixed-timeout profile;
`Ipv4TimedReassemblyContract` also permits dynamic finite deadlines. A datagram can be reassembled
only from fragments that all arrived before the timeout, counted from the
earliest of them, expired. `fs` lists (arrival time in seconds, fragment);
`timeout` is the implementation's timeout in seconds. In this profile it is a
fixed positive number; the recommended range is
`Ipv4ReassemblyTimeoutRecommended`. -/
def Ipv4WithinTimeout (timeout : Nat) (fs : List (Nat × Ipv4Datagram)) : Prop :=
  ∀ a ∈ fs, ∀ c ∈ fs, c.1 < a.1 + timeout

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

/-- "the sender must choose the Identifier to be unique for this source,
destination pair and protocol for the time the datagram (or any fragment of it)
could be alive in the internet". `sent` lists (send time, datagram); `lifetime`
is the maximum datagram lifetime. `sent` lists datagrams as the sender's IP layer
originated them, before any fragmentation (fragments of one datagram share its
Identification).

RFC 6864 (which updates RFC 791 and RFC 1122) narrows and tightens this.
"Atomic datagrams: (DF==1)&&(MF==0)&&(frag_offset==0)" (section 4), and
"Originating sources MAY set the IPv4 ID field of atomic datagrams to any value"
(4.1), so the rule covers only non-atomic datagrams: "Sources emitting non-atomic
datagrams MUST NOT repeat IPv4 ID values within one MDL ... for a given source
address/destination address/protocol tuple" (4.3). "The IPv4 ID of non-atomic
datagrams MUST NOT be reused when sending a copy of an earlier non-atomic
datagram" (4.2) replaces the RFC 1122 3.2.1.5 permission to keep the
Identification in an identical copy, so two distinct sends (positions `i ≠ j`)
never share it, even with equal contents. On the receive side, "All devices that
examine IPv4 headers MUST ignore the IPv4 ID field of atomic datagrams" (4.1): no
rule in this spec reads it for an atomic datagram, since reassembly applies only
to datagrams with MF set or a nonzero offset. -/
def Ipv4Atomic (d : Ipv4Datagram) : Prop :=
  d.header.df = true ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0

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

def icmpType (m : Bytes) : Nat := byteAt m 0
def icmpCode (m : Bytes) : Nat := byteAt m 1

/-- The decoded messages. Fields RFC 792 labels "unused" are not part of the
meaning: they "must be zero when sent, but receivers should not use these fields
(except to include them in the checksum)". -/
inductive Icmp4Message where
  /-- Type 0. -/
  | echoReply (code : BitVec 8) (identifier sequence : BitVec 16) (data : Bytes)
  /-- Type 3. Codes 0-5 (RFC 792), 6-12 (RFC 1122 3.2.2.1), 13-15 (RFC 1812
  5.2.7.1) and any other code, carried as received. For code 4 the low 16 bits of
  the second word are the Next-Hop MTU (RFC 1191 4; 0 from routers that predate
  it). `original` is the "Internet Header + 64 bits of Original Data Datagram". -/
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

/-- The fixed length of each message type: 8 octets of header for every type
(RFC 792 formats), 20 for Timestamp and Timestamp Reply (three 32-bit
timestamps), exactly 8 for Information Request and Reply, and at least 4 (type,
code, checksum) for an unknown type. -/
def icmp4MinLength (type : Nat) : Nat :=
  if type = 13 ∨ type = 14 then 20
  else if type = 0 ∨ type = 3 ∨ type = 4 ∨ type = 5 ∨ type = 8 ∨ type = 11 ∨ type = 12 ∨
          type = 15 ∨ type = 16 then 8
  else 4

/-- Types with a fixed total length (no trailing data). -/
def icmp4FixedLength (type : Nat) : Bool :=
  type = 13 ∨ type = 14 ∨ type = 15 ∨ type = 16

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

def Icmp4Error.mandatory : Icmp4Error → Bool
  | .truncated => true
  | .badChecksum => true
  | _ => false

def icmp4CodeZeroTypes (type : Nat) : Bool :=
  type = 0 ∨ type = 8 ∨ type = 13 ∨ type = 14 ∨ type = 15 ∨ type = 16 ∨ type = 4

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

structure Icmp4ReceiverContract (dec : Bytes → Except Icmp4Error Icmp4Message) : Prop where
  rejects_for_real_errors : ∀ m e, dec m = .error e → Icmp4HasError m e
  rejects_when_required : ∀ m e, Icmp4HasError m e → e.mandatory = true → ∃ e', dec m = .error e'
  accepts_with_meaning : ∀ m x, dec m = .ok x → icmp4Meaning m = some x
  accepts_valid : ∀ m, (∀ e, ¬ Icmp4HasError m e) → ∃ x, dec m = .ok x

/-- Octets RFC 792 calls unused, per type, as offsets into the message: the
second word of Destination Unreachable (except the Next-Hop MTU of code 4, RFC
1191), Source Quench and Time Exceeded, and octets 5-7 of Parameter Problem. -/
def icmp4UnusedOctets (type code : Nat) : List Nat :=
  if type = 3 then (if code = 4 then [4, 5] else [4, 5, 6, 7])
  else if type = 4 ∨ type = 11 then [4, 5, 6, 7]
  else if type = 12 then [5, 6, 7]
  else []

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

/-- The error-message types (RFC 1122 3.2.2). -/
def icmp4IsErrorType (type : Nat) : Bool :=
  type = 3 ∨ type = 4 ∨ type = 5 ∨ type = 11 ∨ type = 12

/-- How the offending datagram arrived. Every rule about it is read from the
received octets themselves, so that it applies also to datagrams whose options
fail to decode (the ones the IPv4 receive rules answer with Parameter Problem). -/
structure Ipv4Arrival where
  /-- The offending datagram's octets as received, up to Total Length (all of
  them when Total Length is larger than what arrived). -/
  octets : Bytes
  /-- Whether the frame was a link-layer broadcast. -/
  linkLayerBroadcast : Bool
  /-- Whether the frame was a link-layer multicast. The link layer passes up
  "The classification of the packet's destination physical address as a Link
  Layer unicast, broadcast, or multicast" (RFC 1812 3.2), so an IPv4 unicast
  datagram in a link multicast frame is told apart from one in a unicast
  frame. -/
  linkLayerMulticast : Bool
  /-- Whether the destination field is an IP broadcast address for the arrival
  network. -/
  dstIsBroadcast : Bool

/-- "An ICMP error message MUST NOT be sent as the result of receiving: an ICMP
error message, or a datagram destined to an IP broadcast or IP multicast address,
or a datagram sent as a link-layer broadcast, or a non-initial fragment, or a
datagram whose source address does not define a single host -- e.g., a zero
address, a loopback address, a broadcast address, a multicast address, or a Class
E address" (RFC 1122 3.2.2; RFC 792: "ICMP messages are only sent about errors in
handling fragment zero"). "THESE RESTRICTIONS TAKE PRECEDENCE OVER ANY
REQUIREMENT ELSEWHERE". The fields are read from the received octets: the
Protocol field (offset 9), the first data octet (at IHL*4, the ICMP type), the
Fragment Offset, and the source and destination addresses. -/
def Icmp4ErrorForbidden (srcIsBroadcast : BitVec 32 → Prop) (a : Ipv4Arrival) : Prop :=
  let b := a.octets
  let src := BitVec.ofNat 32 (v4Src b)
  let dst := BitVec.ofNat 32 (v4Dst b)
  (v4Protocol b = 1 ∧ b.length > v4HeaderLen b ∧
    icmp4IsErrorType (byteAt b (v4HeaderLen b)) = true) ∨
  a.dstIsBroadcast = true ∨ v4IsMulticast dst ∨ v4IsLimitedBroadcast dst ∨
  a.linkLayerBroadcast = true ∨
  v4FragmentOffset b ≠ 0 ∨
  v4IsThisNetwork src ∨ v4IsLoopback src ∨ srcIsBroadcast src ∨
  v4IsLimitedBroadcast src ∨ v4IsMulticast src ∨ v4IsClassE src

/-- The quoted part of an error message: "Every ICMP error message includes the
Internet header and at least the first 8 data octets of the datagram that
triggered the error; more than 8 octets MAY be sent; this header and data MUST be
unchanged from the received datagram" (RFC 1122 3.2.2). `orig` is the offending
datagram's octets as received (up to Total Length). -/
def Icmp4Quote (orig : Bytes) (quote : Bytes) : Prop :=
  quote <+: orig ∧ quote.length ≥ min orig.length (v4HeaderLen orig + 8)

/-- When the node must not send an ICMP error about arrival `a`. A host
applies the RFC 1122 3.2.2 list (`Icmp4ErrorForbidden`). A router's list
(RFC 1812 4.3.2.7: "An ICMP error message MUST NOT be sent as the result of
receiving: ... A packet sent as a Link Layer broadcast or multicast")
adds link-layer multicast; its other items are already in the host list. -/
def Icmp4ErrorSuppressed (isRouter : Bool) (srcIsBroadcast : BitVec 32 → Prop)
    (a : Ipv4Arrival) : Prop :=
  Icmp4ErrorForbidden srcIsBroadcast a ∨ (isRouter = true ∧ a.linkLayerMulticast = true)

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
  active" (RFC 792); "when the designated transport protocol is not supported"
  (RFC 1122 3.2.2.1). -/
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
  /-- Code 5, "source route failed": a datagram with an incomplete source route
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

/-- A router that discards a datagram because it has DF set and is larger than the
next-hop MTU (`Ipv4MustNotFragment`): "the router is required to return an ICMP
Destination Unreachable message to the source of the datagram, with the Code
indicating "fragmentation needed and DF set"" (RFC 1191 4, which makes RFC 792's
"may return" a requirement for routers that support Path MTU Discovery, the
technique RFC 1191 specifies). `report` is the error datagram and message sent,
or `none`. It must be sent unless the RFC 1122 3.2.2 restrictions forbid it,
which "TAKE PRECEDENCE OVER ANY REQUIREMENT ELSEWHERE"; then it must not be. -/
def Ipv4DfDiscardReport (ctx : Icmp4ErrorContext) (a : Ipv4Arrival) (mtu : Nat)
    (report : Option (Ipv4Datagram × Icmp4Message)) : Prop :=
  match report with
  | some (out, x) => Icmp4ErrorResponse ctx a (.fragNeeded mtu) out x
  | none => ¬ V4HeaderTrusted a.octets ∨ Icmp4ErrorSuppressed ctx.isRouter ctx.srcIsBroadcast a

/-- When the reassembly timeout expires (RFC 1122 3.3.2): "the
partially-reassembled datagram MUST be discarded and an ICMP Time Exceeded
message sent to the source host (if fragment zero has been received)". `fs` are
the discarded fragments as they arrived; `report` is the fragment the Time
Exceeded code 1 is about, with the datagram and message sent, or `none`.

The RFC 1122 3.2.2 restrictions "TAKE PRECEDENCE OVER ANY REQUIREMENT
ELSEWHERE": a Time Exceeded about a fragment zero that carries an ICMP error, that
was sent to a broadcast or multicast address or as a link-layer broadcast, or whose
source does not define a single host, or, at a router, that was sent as a link-layer
multicast (RFC 1812 4.3.2.7), must not be sent (`Icmp4ErrorResponse` includes
`¬ Icmp4ErrorSuppressed`). So a report is sent about a received fragment
zero, and one must be sent exactly when some received fragment zero is not
forbidden. -/
def Ipv4ReassemblyTimeoutReport (ctx : Icmp4ErrorContext) (fs : List Ipv4Arrival)
    (report : Option (Ipv4Arrival × Ipv4Datagram × Icmp4Message)) : Prop :=
  match report with
  | some (f, out, x) => f ∈ fs ∧ Icmp4ErrorResponse ctx f .reassemblyTimeout out x
  | none =>
    ∀ f ∈ fs, V4HeaderTrusted f.octets → v4FragmentOffset f.octets = 0 → v4MF f.octets = true →
      Icmp4ErrorSuppressed ctx.isRouter ctx.srcIsBroadcast f

/-! ## ICMP receive actions (RFC 792, RFC 1122 3.2.2.x) -/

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

/-- The quoted header is complete enough to name the protocol (RFC 1122 3.2.2:
the protocol number is extracted "from the original header"). Without it the
error cannot be delivered and is dropped. -/
def quotedProtocol (q : Bytes) : Option Nat :=
  if q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 then some (v4Protocol q) else none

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
  ∃ c id sq data data', icmp4Meaning req.payload = some (.echo c id sq data) ∧
    out.header.src = specific ∧ out.header.protocol.toNat = 1 ∧
    Icmp4Encodes (.echoReply 0 id sq data') out.payload ∧
    (match emtuS with
     | none => data' = data
     | some n =>
       if out.header.ihl.toNat * 4 + 8 + data.length ≤ n then data' = data
       else data' <+: data ∧ out.header.totalLength.toNat = n) ∧
    ReturnRouteRule req out

/-- The Timestamp Reply: addresses reversed, type 14, "The data received (a
timestamp) in the message is returned in the reply together with an additional
timestamp": originate copied, receive and transmit stamped by this host (each a
`TimestampValue`), identifier and sequence returned. Each stamped time is a
standard value of the operator-set clock when it is taken (`receivedClock`,
`transmittedClock`; `StandardTime`, RFC 1122 3.2.2.8(a), (b)). RFC 1122
3.2.2.8: "The IP source address in an ICMP Timestamp Reply MUST be the same as
the specific-destination address of the corresponding Timestamp Request
message"; "If a Source-route option is received in an ICMP Timestamp Request,
the return route MUST be reversed and used as a Source Route option for the
Timestamp Reply message" (`ReturnRouteRule`). -/
def TimestampReplyFor (specific : BitVec 32) (receivedAt transmittedAt : Option Nat)
    (receivedClock transmittedClock : Nat) (req : Ipv4Datagram)
    (out : Ipv4Datagram) : Prop :=
  (∃ b, Ipv4Encodes out b) ∧
  Ipv4Whole out ∧
  out.header.ttl.toNat > 0 ∧
  ¬ v4IsThisNetwork req.header.src ∧ ¬ v4IsThisNetwork out.header.dst ∧
  StandardTime receivedClock receivedAt ∧ StandardTime transmittedClock transmittedAt ∧
  ∃ c id sq o r t, icmp4Meaning req.payload = some (.timestamp c id sq o r t) ∧
    ∃ r' t', TimestampValue receivedAt r' ∧ TimestampValue transmittedAt t' ∧
      out.header.src = specific ∧ ReturnRouteRule req out ∧
      out.header.protocol.toNat = 1 ∧
      Icmp4Encodes (.timestampReply 0 id sq o r' t') out.payload

/-- Fill a zero network number using this interface's classful network number
for the historical Information Reply (RFC 792, Information Request/Reply;
RFC 791 3.2, Addressing). Already specified addresses remain unchanged. -/
def informationReplyDestination (iface source : BitVec 32) : BitVec 32 :=
  let hostRange := if iface.toNat < 2 ^ 31 then 2 ^ 24
                   else if iface.toNat < 3 * 2 ^ 30 then 2 ^ 16 else 2 ^ 8
  if source.toNat < hostRange then
    BitVec.ofNat 32 (iface.toNat / hostRange * hostRange + source.toNat)
  else source

/-- The allowed actions for a received ICMP message `x` in datagram `d`, at a host
whose specific-destination address for `d` is `specific`.

* Echo: "Every host MUST implement an ICMP Echo server function"; "An ICMP Echo
  Request destined to an IP broadcast or IP multicast address MAY be silently
  discarded".
* Echo Reply: "MUST be passed to the ICMP user interface".
* Destination Unreachable, Time Exceeded, Parameter Problem: "MUST be reported
  to the transport layer" (3.2.2.1, 3.2.2.4, 3.2.2.5), when the quoted header
  names the protocol.
* Source Quench: RFC 6633 3 replaces the RFC 1122 3.2.2.3 report rule: "If a
  Source Quench message is received, the IP layer MAY silently discard it." So
  discard, or pass it to the transport named in the quote. A transport that gets
  it "MUST silently discard" it (TCP, RFC 6633 3; UDP, DCCP, SCTP, section 5; any
  other transport "MUST be silently ignored", section 6): it changes no
  transport state.
* Redirect: "MUST update its routing information"; it "SHOULD be silently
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
    (currentGateway : BitVec 32 → Option (BitVec 32)) (specific : BitVec 32) (emtuS : Option Nat)
    (receivedAt transmittedAt : Option Nat) (receivedClock transmittedClock : Nat)
    (timestampImplemented : Bool)
    (ipEchoRequests : List (BitVec 16 × BitVec 16 × BitVec 32))
    (d : Ipv4Datagram) (x : Icmp4Message) (act : Icmp4Action) : Prop :=
  let dstIsBroadcastOrMulticast := v4IsLimitedBroadcast d.header.dst ∨
    v4IsZeroBroadcast d.header.dst ∨
    host.directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst
  host.ownAddress specific ∧
  (¬ dstIsBroadcastOrMulticast ∧ ¬ v4IsThisNetwork d.header.dst → specific = d.header.dst) ∧
  icmp4Meaning d.payload = some x ∧
  match x with
  | .echo .. =>
    (∃ out, act = .reply out ∧ EchoReplyFor specific emtuS d out) ∨
    (act = .discard ∧ (dstIsBroadcastOrMulticast ∨ v4IsThisNetwork d.header.src))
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
      currentGateway (BitVec.ofNat 32 (v4Dst q)) ≠ some d.header.src) ∧ act = .discard) ∨
    ((quotedProtocol q = none ∨ c.toNat > 3) ∧ act = .discard)
  | .timestamp .. =>
    (timestampImplemented = true ∧ ∃ out, act = .reply out ∧
      TimestampReplyFor specific receivedAt transmittedAt receivedClock transmittedClock d out) ∨
    (act = .discard ∧ (timestampImplemented = false ∨ dstIsBroadcastOrMulticast ∨
      v4IsThisNetwork d.header.src))
  | .timestampReply .. => act = .toIcmpUser x
  | .informationRequest _ id sq =>
    act = .discard ∨
    (∃ out, act = .reply out ∧ out.header.src = specific ∧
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
| Reassembly before security; no unauthenticated upper delivery | `Ipv6Tail.ipsec`, engine security dispatch | RFC 4302 section 3.4.1; RFC 4303 section 3.4.1 |

An AH length is not an eight-octet IPv6 extension length. ESP's Next Header is
in its protected trailer; a chain walker cannot discover it by reading the first
octet of ESP. SA-selected IV, integrity length, encryption and ICV computation
are inputs from the cryptographic provider, not inferences from these octets.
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

def AhEncodes (ipv6 : Bool) (p : AhPacket) (b : Bytes) : Prop :=
  ahMeaning ipv6 b = some p ∧ p.reserved.toNat = 0 ∧
  p.spi.toNat ≥ 256 ∧
  b = [UInt8.ofNat p.nextHeader.toNat, UInt8.ofNat ((12 + p.integrity.length) / 4 - 2), 0, 0] ++
    natBytes 4 p.spi.toNat ++ natBytes 4 p.sequence.toNat ++ p.integrity ++ p.payload

structure EspPacket where
  spi : BitVec 32
  sequence : BitVec 32
  /-- SA-dependent IV, ciphertext, padding/trailer and integrity tag. -/
  sealed : Bytes
  deriving DecidableEq, Repr

/-- Only the eight-octet fixed header is inspectable without the SA. The SA
provider must additionally check its IV, ciphertext and tag lengths. -/
def espMeaning (b : Bytes) : Option EspPacket :=
  if b.length ≥ 8 ∧ be32 b 0 ≠ 0 then
    some ⟨BitVec.ofNat 32 (be32 b 0), BitVec.ofNat 32 (be32 b 4), b.drop 8⟩
  else none

def EspEncodes (p : EspPacket) (b : Bytes) : Prop :=
  espMeaning b = some p ∧ p.spi.toNat ≥ 256 ∧ p.sealed.length ≥ 2 ∧
  b = natBytes 4 p.spi.toNat ++ natBytes 4 p.sequence.toNat ++ p.sealed

structure EspPlaintext where
  payload : Bytes
  padding : Bytes
  nextHeader : BitVec 8
  deriving DecidableEq, Repr

/-- Applies after successful SA processing has separated IV and tag and opened
the protected body (RFC 4303 sections 2.4-2.6, 3.4.3). Next Header 59 is a dummy
packet to discard, not a transport delivery (section 2.6). -/
def espPlaintextMeaning (b : Bytes) : Option EspPlaintext :=
  let padding := byteAt b (b.length - 2)
  if b.length ≥ 2 ∧ padding + 2 ≤ b.length then
    some ⟨b.take (b.length - padding - 2),
      slice b (b.length - padding - 2) padding, BitVec.ofNat 8 (byteAt b (b.length - 1))⟩
  else none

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

/-- Structural codecs cannot be implemented by always failing. Integrity, SA
policy, replay checks and sequence generation are separate engine obligations. -/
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

def v6Version (b : Bytes) : Nat := byteAt b 0 / 16
def v6TrafficClass (b : Bytes) : Nat := (be16 b 0 / 16) % 256
def v6FlowLabel (b : Bytes) : Nat := be32 b 0 % 2 ^ 20
def v6PayloadLength (b : Bytes) : Nat := be16 b 4
def v6NextHeader (b : Bytes) : Nat := byteAt b 6
def v6HopLimit (b : Bytes) : Nat := byteAt b 7
def v6Src (b : Bytes) : Nat := beNat b 8 16
def v6Dst (b : Bytes) : Nat := beNat b 24 16

/-- Locate the first Jumbo Payload field inside a bounded Hop-by-Hop options
area. The ordinary option walk still checks errors and actions in wire order.
This preliminary lookup supplies the packet bound when the base length is zero
(RFC 2675 sections 2-3), without treating link padding as IP payload. -/
def findJumboPayload (pos : Nat) : Bytes → Option (Nat × Nat)
  | [] => none
  | t :: rest =>
    if t.toNat = 0 then findJumboPayload (pos + 1) rest
    else match rest with
      | [] => none
      | len :: data =>
        if len.toNat > data.length then none
        else if t.toNat = 194 then some (pos, be32 data 0)
        else findJumboPayload (pos + 2 + len.toNat) (data.drop len.toNat)
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals omega

def v6JumboField (b : Bytes) : Option (Nat × Nat) :=
  if v6NextHeader b = 0 ∧ b.length ≥ 48 + 8 * byteAt b 41 then
    findJumboPayload 42 (slice b 42 (6 + 8 * byteAt b 41))
  else none

/-- The Jumbo Payload field when it is a valid length. RFC 2675 3: "the Jumbo
Payload Length is less than or equal to 65,535" is an error, so such a field
declares no length for the packet. -/
def v6ValidJumboField (b : Bytes) : Option (Nat × Nat) :=
  (v6JumboField b).filter (fun j => 65535 < j.2)

def v6PacketPayloadLength (b : Bytes) : Nat :=
  if v6PayloadLength b = 0 then ((v6JumboField b).map Prod.snd).getD 0 else v6PayloadLength b

/-- Multicast addresses: high-order octet 0xFF (RFC 4291 section 2.7, which RFC
8200 section 3 cites for addresses). -/
def v6IsMulticast (a : Nat) : Bool := a / 2 ^ 120 = 255

/-- Next Header values for the extension headers defined in RFC 8200, and No Next
Header. -/
def nhHopByHop : Nat := 0
def nhRouting : Nat := 43
def nhFragment : Nat := 44
def nhDestination : Nat := 60
def nhNoNext : Nat := 59
def nhIcmpv6 : Nat := 58
/-- Authentication Header (RFC 4302). -/
def nhAuth : Nat := 51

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

def Ipv6Error.mandatory : Ipv6Error → Bool
  | .padNonzero _ => false
  | .firstFragmentIncomplete => false
  | .optionFormat _ => false
  | _ => true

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
  | .routingUnrecognized _ => r = e.report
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

/-- RFC 2711 section 2.2: the final recipient ignores Router Alert, as does a
transit router that does not recognize its value. The interested protocol owns
the subsequent inspection; its definition mandates Router Alert origination
(section 3). Router rate policy permitted by section 4 is engine state. -/
def Ipv6RouterAlertAction (finalDestination recognizesValue : Bool) (inspect : Bool) : Prop :=
  inspect = (!finalDestination && recognizesValue)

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

def Ipv6RouterAlertRequired (protocol : Nat) (options : List Ipv6Option) : Prop :=
  protocol = 46 → Ipv6Option.routerAlert (BitVec.ofNat 16 1) ∈ options

/-- The action an unrecognized option type demands: its two high-order bits. -/
def optionAction (type : Nat) : Nat := type / 64

/-- "The third-highest-order bit of the Option Type specifies whether or not the
Option Data of that option can change en route". -/
def optionMayChange (type : Nat) : Bool := (type / 32) % 2 = 1

/-- Result of processing an options area in order. -/
structure OptionsWalk where
  options : List Ipv6Option
  /-- May-reject errors met (PadN data not zero). -/
  soft : List Ipv6Error
  /-- The error that stops processing, if any. -/
  stop : Option Ipv6Error
  deriving Repr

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

structure Ipv6ExtEntry where
  /-- Packet offset of the header's first octet. -/
  pos : Nat
  ext : Ipv6Ext
  /-- The header's own Next Header field. -/
  nextHeader : Nat
  deriving DecidableEq, Repr

/-- Where the header chain ends. -/
inductive Ipv6Tail where
  /-- An upper-layer header of this protocol starts at `offset`. -/
  | upper (protocol : Nat) (offset : Nat)
  /-- AH or ESP requires SA processing before any protected content is used.
  The engine resumes the chain only after successful security processing. -/
  | ipsec (protocol : Nat) (offset : Nat)
  /-- No Next Header: "those octets must be ignored and passed on unchanged if the
  packet is forwarded" (RFC 8200 4.7). -/
  | noNext (offset : Nat)
  /-- A fragment (not an atomic fragment): the octets from `offset` are a fragment
  of the Fragmentable Part, held for reassembly. -/
  | fragmentData (offset : Nat)
  deriving DecidableEq, Repr

structure ChainWalk where
  exts : List Ipv6ExtEntry
  soft : List Ipv6Error
  /-- The chain's end, or the errors that stop processing at one point (more than
  one when one header breaks several rules at once). -/
  result : Except (List Ipv6Error) Ipv6Tail
  deriving Repr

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

/-- An options area as AH authenticates it (RFC 8200 4.2: "for any option whose
data may change en route, its entire Option Data field must be treated as
zero-valued octets when computing or verifying the packet's authenticating
value"; RFC 4302 3.3.3.1.2.2: "The Option Type and Opt Data Len are included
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

/-- An IPv6 packet, or its header chain, as AH computes and verifies its ICV
(RFC 4302 3.3.3.1): the mutable base fields zeroed (`ahZeroIpv6Base`,
3.3.3.1.2.1) and the data of every option that may change en route zeroed
(`zeroMutableExtOptions`; RFC 8200 4.2, RFC 4302 3.3.3.1.2.2). The chain starts
at the base header's Next Header field. -/
def ahZeroMutable6 (p : Bytes) : Bytes :=
  ahZeroIpv6Base (p.take 40) ++ zeroMutableExtOptions (p.getD 6 0).toNat (p.drop 40)

/-- RFC 4302 Appendix A1, "IMMUTABLE -- included in ICV calculation": End of
Options List (0), No Operation (1), Security (130), Extended Security (133),
Commercial Security (134), Router Alert (148) and Sender Directed
Multi-Destination Delivery (149). Every other option type is zeroed: those the
appendix lists as mutable or as experimental and superseded, and any the
implementation does not recognize (3.3.3.1: "it should zero the whole
option"). -/
def ipv4OptionImmutable (t : Nat) : Bool :=
  t == 0 || t == 1 || t == 130 || t == 133 || t == 134 || t == 148 || t == 149

/-- An IPv4 options area as AH computes and verifies its ICV (RFC 4302
3.3.3.1.1.2: "if an option is classified as mutable, the entire option is
zeroed for ICV computation purposes"; 3.3.3.1: "using the second byte of the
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

/-- An IPv4 datagram, or its header, as AH computes and verifies its ICV (RFC
4302 3.3.3.1.1): the mutable base fields zeroed (`ahZeroIpv4Base`) and every
mutable option zeroed whole (`zeroMutableIpv4Options`). The options run from
octet 20 to the end of the header (IHL 32-bit words); the octets after the
header are kept. -/
def ahZeroMutable4 (p : Bytes) : Bytes :=
  let size := max 20 ((p.getD 0 0).toNat % 16 * 4)
  ahZeroIpv4Base (p.take 20) ++ zeroMutableIpv4Options ((p.take size).drop 20) ++ p.drop size

/-- An IP packet, or its header, with every field that may change in transit
zeroed, as AH computes and verifies its ICV (RFC 4302 3.3.3.1: "If a field may
be modified during transit, the value of the field is set to zero for purposes
of the ICV computation"). -/
def ahZeroMutable (ipv6 : Bool) (p : Bytes) : Bytes :=
  if ipv6 then ahZeroMutable6 p else ahZeroMutable4 p

/-- The extension headers from Next Header `nh` at the start of `l`, with the
first atomic Fragment header removed (RFC 4302 A2, send side: "the IP
implementation could give the IPsec code a packet with a Fragmentation
Extension Header with Offset of 0 (first fragment) and a More Fragments Flag of
0 (last fragment). If this happens, then before doing ICV processing, AH MUST
first 'remove' (or skip over) this header and change the previous header's
'Next Header' field to be the 'Next Header' field in the Fragmentation
Extension Header"). The walk passes Hop-by-Hop, Destination Options and Routing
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

/-- An IPv4 header with its mutable but predictable field set to its value at
the receiver (RFC 4302 3.3.3.1: "If a field is mutable, but its value at the
(IPsec) receiver is predictable, then that value is inserted into the field for
purposes of the ICV calculation"; 3.3.3.1.1.1: "Mutable but predictable:
Destination Address (with loose or strict source routing)"). With a source
route the Destination Address becomes the route's final destination
(`sourceRouteFinal`). The source route option itself is mutable and zeroed
(`ipv4OptionImmutable`). -/
def ahPredict4 (p : Bytes) : Bytes :=
  match sourceRouteFinal ((p.take (max 20 (byteAt p 0 % 16 * 4))).drop 20) with
  | some final => p.take 16 ++ final ++ p.drop 20
  | none => p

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

/-- An IPv6 header chain with its mutable but predictable fields set to their
values at the receiver (RFC 4302 3.3.3.1.2.1: "Mutable but predictable:
Destination Address (with Routing Extension Header)"; A2, Routing (Type 0)):
`ahPredictExt` from the base header's Destination Address. -/
def ahPredict6 (p : Bytes) : Bytes :=
  let r := ahPredictExt ((p.take 40).drop 24) (byteAt p 6) (p.drop 40)
  p.take 24 ++ r.1 ++ r.2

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

/-- The upper-layer protocol alone. -/
def chainUpper (nh : Nat) (l : Bytes) : Option Nat := (chainUpperAt nh 0 l).map Prod.fst

/-- Walk the header chain of a fragment's data to check that it holds every header
through the upper-layer header (RFC 7112 section 5; RFC 8200 4.5): starting from
Next Header `nh` at the start of `l`, extension headers are skipped by their
lengths (Hop-by-Hop, Routing, Destination, Fragment: 8 + 8 * Hdr Ext Len, the
Fragment header 8; Authentication Header: (Payload Len + 2) * 4, RFC 4302 2.2);
ESP and every other value is the upper-layer header ("if an Encapsulating
Security Payload (ESP) header appears in the header chain, it is considered to be
an Upper-Layer Header"), which must have `upperHeaderSize` octets present; No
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

def chainComplete (cfg : Ipv6Config) (nh : Nat) (l : Bytes) : Bool :=
  (chainHeaderSize cfg nh l).isSome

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
          (if (if offset = 0 then pos - 40 else 0) + 8 * offset + fragLen > 65535 then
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

/-- The payload of `b`, bounded by the ordinary or Jumbo Payload length.
Octets beyond that declared IP length are link padding, not packet data. -/
def v6Payload (b : Bytes) : Bytes := slice b 40 (v6PacketPayloadLength b)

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

/-- `Ipv6HasError cfg b e`: packet `b` breaks the rule behind `e`. -/
def Ipv6HasError (cfg : Ipv6Config) (b : Bytes) (e : Ipv6Error) : Prop :=
  match e with
  | .truncated => b.length < 40 ∨ b.length < 40 + v6PacketPayloadLength b
  | .badVersion => b.length ≥ 1 ∧ v6Version b ≠ 6
  | e =>
    b.length ≥ 40 + v6PacketPayloadLength b ∧ v6Version b = 6 ∧
    (e ∈ (ipv6Walk cfg b).soft ∨
     ∃ es, (ipv6Walk cfg b).result = .error es ∧ e ∈ es)

def Ipv6MustReject (cfg : Ipv6Config) (b : Bytes) : Prop :=
  ∃ e, Ipv6HasError cfg b e ∧ e.mandatory = true

def Ipv6Valid (cfg : Ipv6Config) (b : Bytes) : Prop := ∀ e, ¬ Ipv6HasError cfg b e

/-! ## The meaning of an IPv6 packet -/

structure Ipv6Header where
  trafficClass : BitVec 8
  flowLabel : BitVec 20
  payloadLength : BitVec 16
  nextHeader : BitVec 8
  hopLimit : BitVec 8
  src : BitVec 128
  dst : BitVec 128
  deriving DecidableEq, Repr

structure Ipv6Packet where
  header : Ipv6Header
  /-- The extension headers processed, in order. -/
  exts : List Ipv6ExtEntry
  tail : Ipv6Tail
  /-- The octets from the tail offset to the end of the payload: the upper-layer
  header and data, the fragment data, or the octets after No Next Header. -/
  body : Bytes
  deriving DecidableEq, Repr

def Ipv6Tail.offset : Ipv6Tail → Nat
  | .upper _ o => o
  | .ipsec _ o => o
  | .noNext o => o
  | .fragmentData o => o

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
128-bit address of the originator of the packet. See [RFC4291]", "Destination
Address 128-bit address of the intended recipient of the packet (possibly not the
ultimate recipient, if a Routing header is present). See [RFC4291]". The rules
RFC 4291 puts on those fields are stated here, as RFC 1122 3.2.1.3 is for IPv4. -/

/-- "The address 0:0:0:0:0:0:0:0 is called the unspecified address" (2.5.2). -/
def v6Unspecified : Nat := 0
/-- "The unicast address 0:0:0:0:0:0:0:1 is called the loopback address" (2.5.3). -/
def v6Loopback : Nat := 1
/-- Link-Local unicast addresses: the 10-bit prefix 1111111010 (FE80::/10, 2.5.6). -/
def v6IsLinkLocal (a : Nat) : Bool := a / 2 ^ 118 = 1018
/-- The 4-bit scop field of a multicast address: the low half of its second octet
(2.7: "|11111111|flgs|scop|"). Value 0 is reserved. -/
def v6MulticastScope (a : Nat) : Nat := (a / 2 ^ 112) % 16
/-- The All-Nodes multicast addresses FF01:0:0:0:0:0:0:1 and FF02:0:0:0:0:0:0:1
(2.7.1). -/
def v6IsAllNodes (a : Nat) : Prop := a = 0xff01 * 2 ^ 112 + 1 ∨ a = 0xff02 * 2 ^ 112 + 1
/-- The Solicited-Node multicast address of unicast or anycast address `u`:
"formed by taking the low-order 24 bits of an address (unicast or anycast) and
appending those bits to the prefix FF02:0:0:0:0:1:FF00::/104" (2.7.1). -/
def v6SolicitedNode (u : Nat) : Nat := 0xff02 * 2 ^ 112 + 2 ^ 32 + 0xff * 2 ^ 24 + u % 2 ^ 24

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

/-- The node's delivery decision for a decoded packet (`deliver = true`: the
packet is processed as addressed to this node, its extension headers and upper
layer; `false`: discarded). Only a packet for this node is delivered (RFC 8200 4:
extension headers "are not processed by any node along a packet's delivery path,
until the packet reaches the node (or each of the set of nodes, in the case of
multicast) identified in the Destination Address field"; RFC 4291 2.5.3 and 2.7
for the dropped destinations). A packet for this node may be discarded only when
its source breaks a sender rule (`Ipv6SourceInvalid`). Hop Limit plays no part
(RFC 8200 3: the destination "should process the packet normally"). -/
def Ipv6HostDelivery (n : Ipv6NodeAddresses) (arrivedFromNetwork : Bool) (h : Ipv6Header)
    (deliver : Bool) : Prop :=
  if deliver then Ipv6DestinedForNode n arrivedFromNetwork h.dst
  else ¬ Ipv6DestinedForNode n arrivedFromNetwork h.dst ∨ Ipv6SourceInvalid arrivedFromNetwork h.src

/-- Address rules for a packet this node originates, handed to an interface
(`toNetwork = true`) or looped back inside the node (`false`):

* The source is "the originator of the packet" (RFC 8200 3): one of this node's
  addresses; or the unspecified address, used by "an initializing host before it
  has learned its own address" (2.5.2); or, inside the node, the loopback address
  ("It may be used by a node to send an IPv6 packet to itself", 2.5.3).
* "Multicast addresses must not be used as source addresses" (2.7).
* "The unspecified address must not be used as the destination address" (2.5.2).
* "Nodes must not originate a packet to a multicast address whose scop field
  contains the reserved value 0" (2.7).
* "The loopback address must not be used as the source address in IPv6 packets
  that are sent outside of a single node. An IPv6 packet with a destination
  address of loopback must never be sent outside of a single node" (2.5.3).
* "Nodes should not originate a packet to a multicast address whose scop field
  contains the reserved value F" is a "should", so not part of this predicate. -/
def Ipv6NodeMaySend (n : Ipv6NodeAddresses) (toNetwork : Bool) (h : Ipv6Header) : Prop :=
  let s := h.src.toNat
  let d := h.dst.toNat
  (n.ownUnicast h.src ∨ s = v6Unspecified ∨ (toNetwork = false ∧ s = v6Loopback)) ∧
  v6IsMulticast s = false ∧
  d ≠ v6Unspecified ∧
  ¬ (v6IsMulticast d = true ∧ v6MulticastScope d = 0) ∧
  (toNetwork = true → s ≠ v6Loopback ∧ d ≠ v6Loopback)

/-! ## IPv6 sending rules -/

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

/-- RFC 8200 4.2: "The Pad1 option is used to insert 1 octet of padding into
the Options area of a header. If more than one octet of padding is required,
the PadN option, described next, should be used, rather than multiple Pad1
options." So in an options area a sender writes, no Pad1 follows a Pad1. A
SHOULD on the sender: a receiver accepts any run of Pad1 (`walkOptions`). -/
def Ipv6PaddingPreferred (options : List Ipv6Option) : Prop :=
  ∀ i : Nat, options[i]? = some .pad1 → options[i + 1]? ≠ some .pad1

/-- `Ipv6PaddingPreferred` in every options header of a packet. -/
def Ipv6PacketPaddingPreferred (p : Ipv6Packet) : Prop :=
  ∀ e ∈ p.exts, match e.ext with
    | .hopByHop opts | .destination opts => Ipv6PaddingPreferred opts
    | _ => True

/-- The encoder must produce a permitted wire representation of every
representable packet, and may reject only unrepresentable input (RFC 8200
sections 3 and 4). This rules out an encoder that always returns none. -/
def Ipv6EncoderContract (cfg : Ipv6Config) (enc : Ipv6Packet → Option Bytes) : Prop :=
  (∀ p b, enc p = some b → Ipv6Encodes cfg p b) ∧
  (∀ p, (∃ b, Ipv6Encodes cfg p b) → ∃ b, enc p = some b)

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

/-- "IPv6 requires that every link in the Internet have an MTU of 1280 octets or
greater" (RFC 8200 5). -/
def ipv6MinMtu : Nat := 1280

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

def Ipv6Fragment.start (f : Ipv6Fragment) : Nat := 8 * f.offset
def Ipv6Fragment.stop (f : Ipv6Fragment) : Nat := 8 * f.offset + f.data.length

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

/-- Reconstruct the received fragment's packet from its recorded fields (RFC
8200 4.5). `Ipv6FragmentOf` must hold, so truncating Nat encodings cannot make
out-of-range offsets or lengths into valid reassembly records. -/
def Ipv6Fragment.wire (f : Ipv6Fragment) : Bytes :=
  f.perFragment ++ [UInt8.ofNat f.nextHeader, 0] ++
    natBytes 2 (8 * f.offset + if f.more then 1 else 0) ++
    natBytes 4 f.ident.toNat ++ f.data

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

/-- "An original packet is reassembled only from fragment packets that have the
same Source Address, Destination Address, and Fragment Identification." -/
def SameIpv6Packet (a c : Ipv6Fragment) : Prop :=
  a.src = c.src ∧ a.dst = c.dst ∧ a.ident = c.ident

/-- Two fragments overlap: some octet of the Fragmentable Part lies in both. A
fragment with no data holds no octet and overlaps nothing. Exact duplicates
may be dropped instead of treated as overlapping ("an implementation may
choose to detect this case and drop exact duplicate fragments"), so
`dropDuplicates` selects which reading applies. A duplicate is the same
fragment of the original packet: the same offset, data and M flag (RFC 5722
3 speaks of "overlapping fragments" by the data they carry). The headers
before the Fragment header are not compared; a retransmitted copy can arrive
with another Hop Limit or ECN codepoint. -/
def Ipv6Overlap (dropDuplicates : Bool) (a c : Ipv6Fragment) : Prop :=
  a.start < a.stop ∧ c.start < c.stop ∧ a.start < c.stop ∧ c.start < a.stop ∧
  ¬ (dropDuplicates = true ∧ a.offset = c.offset ∧ a.data = c.data ∧ a.more = c.more)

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

/-- "If insufficient fragments are received to complete reassembly ... within 60
seconds ... If the first fragment (i.e., the one with a Fragment Offset of zero)
has been received, an ICMP Time Exceeded -- Fragment Reassembly Time Exceeded
message should be sent"; after an overlap, "no ICMP error messages should be
sent". -/
def ipv6ReassemblyTimeout : Nat := 60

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

/-- The ICMPv6 report allowed when reassembly of fragments `fs` is abandoned
(RFC 8200 4.5). `report` is the fragment quoted as the invoking packet of the
ICMPv6 error sent (on a timeout, a Time Exceeded code 1), or `none` when nothing
is sent. On a timeout, "If the first
fragment (i.e., the one with a Fragment Offset of zero) has been received, an ICMP
Time Exceeded -- Fragment Reassembly Time Exceeded message should be sent to the
source of that fragment": the report may only be about a received offset-zero
fragment (a "should", so sending nothing is also allowed). On an overlap, "no ICMP
error messages should be sent": a "should" too, read as every lowercase "should"
in RFC 8200 is read here (RFC 8200 does not use RFC 2119 keywords), so sending
nothing is the recommended choice and a report about one of the received
fragments is still allowed. Either report must also meet `Icmp6ErrorResponse`
for its cause. -/
def Ipv6ReassemblyReport (fs : List Ipv6Fragment) (why : Ipv6ReassemblyAbandon)
    (report : Option Ipv6Fragment) : Prop :=
  match why, report with
  | _, none => True
  | .timeout, some f => f ∈ fs ∧ f.offset = 0
  | .overlap, some f => f ∈ fs

/-- "A node must be able to accept a fragmented packet that, after reassembly, is
as large as 1500 octets" (RFC 8200 5). -/
def ipv6MinReassembly : Nat := 1500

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

/-- A router must not return a packet onto the point-to-point arrival link
when its destination is another address on that link's subnet (RFC 4443 3.1).
Destination Unreachable code three is an allowed response. -/
def Ipv6PointToPointLoop (link : Ipv6OutLink) (b : Bytes) : Prop :=
  link.arrivalPointToPoint = true ∧ link.sameAsArrival = true ∧
  link.destinationOnArrivalSubnet (BitVec.ofNat 128 (v6Dst b)) = true ∧
  link.ownAddress (BitVec.ofNat 128 (v6Dst b)) = false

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

/-- A router's decision for a packet it forwards on `link`. "the packet is
discarded if Hop Limit was zero when received or is decremented to zero" (RFC 8200
3) and the router "MUST discard the packet and originate an ICMPv6 Time Exceeded
message with Code 0" (RFC 4443 3.3); "A Packet Too Big MUST be sent by a router in
response to a packet that it cannot forward because the packet is larger than the
MTU of the outgoing link", with "MTU: The Maximum Transmission Unit of the next-hop
link" (3.2). Routers never fragment (RFC 8200 4.5: "fragmentation in IPv6 is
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
/-- A transit router processes only the IPv6 header and, when configured, the
Hop-by-Hop header (RFC 8200 4). It must not inspect subsequent destination-only
headers. The same option ordering and actions apply as at a destination. -/
def ipv6TransitErrors (cfg : Ipv6Config) (inspectHopByHop : Bool) (b : Bytes) : List Ipv6Error :=
  if b.length < 40 ∨ b.length < 40 + v6PacketPayloadLength b then [.truncated]
  else if v6Version b ≠ 6 then [.badVersion]
  else if inspectHopByHop ∧ v6NextHeader b = nhHopByHop then
    let l := if v6PayloadLength b = 0 ∧ v6JumboField b = none then b.drop 40 else v6Payload b
    if v6PayloadLength b = 0 ∧ v6JumboField b = none ∧ l.length < 8 then [.jumboMalformed 4]
    else if l.length < 2 then [.extOverrun 6]
    else if 8 + 8 * byteAt l 1 > l.length then [.extOverrun 41]
    else
      let w := walkOptions cfg true 40 (v6PayloadLength b) 42 (slice l 2 (6 + 8 * byteAt l 1))
      w.soft ++ w.stop.toList ++
        (if v6PayloadLength b = 0 ∧ v6JumboField b = none ∧ w.stop = none then
          [.jumboMalformed 4] else [])
  else []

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

/-- Source Address, Destination Address (the final destination), Upper-Layer
Packet Length (32 bits), three zero octets, Next Header. -/
def pseudoHeader6 (src dst : BitVec 128) (len nh : Nat) : Bytes :=
  natBytes 16 src.toNat ++ natBytes 16 dst.toNat ++ natBytes 4 len ++ [0, 0, 0, UInt8.ofNat nh]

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

/-- Default IPv6 UDP receive rule (RFC 8200 8.1): a zero checksum is discarded,
and the nonzero checksum covers the UDP length, not trailing IP padding. The
tunnel-only zero-checksum exception is `Ipv6UdpReceiveChecksum`. -/
def Ipv6UdpDefaultChecksum (p : Ipv6Packet) : Prop :=
  ∃ off ph, p.tail = .upper 17 off ∧ ipv6ReceivedPseudoHeader p = some ph ∧
    be16 p.body 6 ≠ 0 ∧ ChecksumVerifies
      (ph ++ p.body.take (if be16 p.body 4 = 0 then p.body.length else be16 p.body 4))

/-- Default IPv6 UDP send checksum, including conversion of a computed zero to
hex FFFF (RFC 8200 8.1). -/
def Ipv6UdpDefaultSendChecksum (p : Ipv6Packet) : Prop :=
  ∃ off ph, p.tail = .upper 17 off ∧ ipv6ReceivedPseudoHeader p = some ph ∧
    be16 p.body 4 = (if p.body.length > 65535 then 0 else p.body.length) ∧
    let sum := Wire.internetChecksum (toWire (ph ++ overwrite p.body 6 [0, 0]))
    be16 p.body 6 = (if sum = 0 then 65535 else sum)

/-- RFC 8200 8.1: "As an exception to the default behavior, protocols that use
UDP as a tunnel encapsulation may enable zero-checksum mode for a specific
port (or set of ports) for sending and/or receiving." The two sets are the
UDP destination ports the mode is enabled for, one for each direction. "Any
node implementing zero-checksum mode must follow the requirements specified
in" RFC 6936, which is outside this file's list. -/
structure Ipv6UdpZeroChecksum where
  receive : Nat → Bool
  send : Nat → Bool

/-- The default: the mode is enabled for no port. -/
def Ipv6UdpZeroChecksum.off : Ipv6UdpZeroChecksum :=
  { receive := fun _ => false, send := fun _ => false }

/-- A well-formed UDP datagram whose checksum field is zero, to destination
port `port` (RFC 768: the Destination Port is the second 16-bit field). -/
def Ipv6UdpZeroChecksumTo (p : Ipv6Packet) (port : Nat) : Prop :=
  ∃ off ph, p.tail = .upper 17 off ∧ ipv6ReceivedPseudoHeader p = some ph ∧
    be16 p.body 6 = 0 ∧ be16 p.body 2 = port

/-- The IPv6 UDP receive rule with the exception (RFC 8200 8.1): the default
rule, or a zero checksum on a port zero-checksum mode is enabled for
receiving on. "IPv6 receivers must discard UDP packets containing a zero
checksum" everywhere else. -/
def Ipv6UdpReceiveChecksum (mode : Ipv6UdpZeroChecksum) (p : Ipv6Packet) : Prop :=
  Ipv6UdpDefaultChecksum p ∨
    ∃ port, mode.receive port = true ∧ Ipv6UdpZeroChecksumTo p port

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

/-- RFC 2675 section 5.1: advertise 65535 when the directly attached MTU
minus the ordinary IPv6/TCP headers reaches that value. -/
def JumboTcpMssSent (interfaceMtu mss : Nat) : Prop :=
  mss = min 65535 (interfaceMtu - 60)

/-- RFC 2675 section 5.1: received MSS 65535 is infinity; the effective data
limit then comes from PMTU minus the ordinary sixty header octets. Extensions
and TCP options consume additional space under RFC 8200 section 8.3. -/
def JumboTcpMssReceived (advertised pathMtu effective : Nat) : Prop :=
  effective = if advertised = 65535 then pathMtu - 60 else min advertised (pathMtu - 60)

/-- RFC 2675 section 5.2: 65535 is the end-of-this-segment sentinel. An urgent
offset that cannot be represented and points inside the data requires a split;
the first piece ends before that byte and leaves a representable second offset.
`firstPiece = none` means no split. The wire field here is for the first piece;
the second piece's ordinary urgent field is `urgentOffset - firstPiece`. -/
def JumboTcpUrgentSend (urgentOffset dataLength wirePointer : Nat)
    (firstPiece : Option Nat) : Prop :=
  if urgentOffset < 65535 then firstPiece = none ∧ wirePointer = urgentOffset
  else if urgentOffset ≥ dataLength then firstPiece = none ∧ wirePointer = 65535
  else ∃ first, firstPiece = some first ∧ 0 < first ∧ first ≤ urgentOffset ∧
    first < dataLength ∧ urgentOffset - first < 65535 ∧ wirePointer = 65535

def jumboTcpUrgentReceived (wirePointer dataLength : Nat) : Nat :=
  if wirePointer = 65535 then dataLength else wirePointer

/-- Maximum upper-layer data for a chosen packet size accounts for the forty
octet IPv6 header and all extension and upper-layer headers (RFC 8200 8.3).
For TCP without options or extensions this subtracts sixty octets, not forty. -/
def Ipv6UpperPayloadFits (packetSize extensionLength upperHeaderLength dataLength : Nat) : Prop :=
  40 + extensionLength + upperHeaderLength + dataLength ≤ packetSize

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

def icmp6IsKnown (t : Nat) : Bool := t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 128 ∨ t = 129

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

def Icmp6Error.mandatory : Icmp6Error → Bool
  | .undefinedCode => false
  | _ => true

/-- The checksum covers "the entire ICMPv6 message, starting with the ICMPv6
message type field, and prepended with a "pseudo-header" ... The Next Header
value used in the pseudo-header is 58" (RFC 4443 2.3). At a receiver the
destination is the IPv6 header's Destination Address (RFC 8200 8.1). -/
def Icmp6ChecksumVerifies (src dst : BitVec 128) (m : Bytes) : Prop :=
  ChecksumVerifies (pseudoHeader6 src dst m.length nhIcmpv6 ++ m)

def Icmp6HasError (src dst : BitVec 128) (m : Bytes) : Icmp6Error → Prop
  | .truncated => m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
  | .badChecksum => m.length ≥ 4 ∧ ¬ Icmp6ChecksumVerifies src dst m
  | .undefinedCode => m.length ≥ 2 ∧ (icmpType m = 128 ∨ icmpType m = 129) ∧ icmpCode m ≠ 0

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

structure Icmp6ReceiverContract
    (dec : BitVec 128 → BitVec 128 → Bytes → Except Icmp6Error Icmp6Message) : Prop where
  rejects_for_real_errors : ∀ s d m e, dec s d m = .error e → Icmp6HasError s d m e
  rejects_when_required : ∀ s d m e, Icmp6HasError s d m e → e.mandatory = true →
    ∃ e', dec s d m = .error e'
  accepts_with_meaning : ∀ s d m x, dec s d m = .ok x → icmp6Meaning m = some x
  accepts_valid : ∀ s d m, (∀ e, ¬ Icmp6HasError s d m e) → ∃ x, dec s d m = .ok x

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

/-- How the invoking packet arrived. -/
structure Ipv6Arrival where
  packet : Bytes
  linkLayerMulticast : Bool
  linkLayerBroadcast : Bool
  /-- Whether the source is known to the originator as an anycast address. -/
  srcKnownAnycast : Bool

/-- The packet carries an ICMPv6 error message or a Redirect (type 137) as its
upper layer. Rules (e.1) and (e.2) have no exception for packets that fail other
checks, and the packets that trigger errors usually do not decode, so the
upper-layer header is found by skipping extension headers by their lengths
(`chainUpperAt`), not by the full decode: the ICMPv6 type is the first octet of
the upper-layer header, when that octet is within the payload. -/
def carriesIcmp6ErrorOrRedirect (a : Ipv6Arrival) : Prop :=
  let b := a.packet
  ∃ off, chainUpperAt (v6NextHeader b) 40 (v6Payload b) = some (nhIcmpv6, off) ∧
    off < 40 + v6PacketPayloadLength b ∧ off < b.length ∧
    (byteAt b off < 128 ∨ byteAt b off = 137)

/-- RFC 4443 2.4 (e): "An ICMPv6 error message MUST NOT be originated as a result
of receiving the following: (e.1) An ICMPv6 error message. (e.2) An ICMPv6
redirect message. (e.3) A packet destined to an IPv6 multicast address. (There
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
def Icmp6ErrorForbidden (a : Ipv6Arrival) (isMulticastException : Bool) : Prop :=
  carriesIcmp6ErrorOrRedirect a ∨
  (v6IsMulticast (v6Dst a.packet) = true ∧ v6MulticastScope (v6Dst a.packet) = 0) ∨
  (isMulticastException = false ∧
    (v6IsMulticast (v6Dst a.packet) = true ∨ a.linkLayerMulticast = true ∨
     a.linkLayerBroadcast = true)) ∨
  v6Src a.packet = 0 ∨ v6IsMulticast (v6Src a.packet) = true ∨ a.srcKnownAnycast = true

/-- RFC 4443 2.4 (f): "an IPv6 node MUST limit the rate of ICMPv6 error messages
it originates". The limit is the node's choice (a token bucket of burst `burst`
and rate `perSecond` is recommended); `times` are origination times in seconds. In
every window of `w` seconds at most `burst + perSecond * w` errors leave. -/
def Icmp6RateLimited (burst perSecond : Nat) (times : List Nat) : Prop :=
  ∀ t w, (times.filter (fun x => t ≤ x ∧ x < t + w)).length ≤ burst + perSecond * w

/-- RFC 4443 2.4 (c): "Every ICMPv6 error message (type < 128) MUST include as much
of the IPv6 offending (invoking) packet (the packet that caused the error) as
possible without making the error message packet exceed the minimum IPv6 MTU".
`extLen` is the length of extension headers on the error packet itself. -/
def Icmp6Quote (extLen : Nat) (invoking quote : Bytes) : Prop :=
  40 + extLen + 8 ≤ ipv6MinMtu ∧
  quote = invoking.take (ipv6MinMtu - 40 - extLen - 8)

/-- The invoking packet was sent to one of the node's unicast addresses (not one
of its anycast addresses, not a multicast group). -/
def Ipv6NodeAddresses.unicastDst (n : Ipv6NodeAddresses) (dst : BitVec 128) : Prop :=
  (n.ownUnicast dst ∨ dst.toNat = v6Loopback) ∧
  ¬ n.ownAnycast dst ∧ dst.toNat ≠ 0 ∧ v6IsMulticast dst.toNat = false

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

def Icmp6Cause.unreachableCode : Icmp6Cause → Option Nat
  | .noRoute => some 0
  | .adminProhibited => some 1
  | .beyondScope => some 2
  | .addressUnreachable => some 3
  | .portUnreachable => some 4
  | .sourcePolicyFailed => some 5
  | .rejectRoute => some 6
  | _ => none

/-- The message an error for `cause` about invoking packet `inv` must be (RFC 4443
3.1-3.4): Destination Unreachable with the code of the cause; Packet Too Big
carrying "The Maximum Transmission Unit of the next-hop link", for a packet larger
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
    Ipv6NodeMaySend n (decide (dst.toNat ≠ v6Loopback)) p.header ∧
    p.tail = .upper nhIcmpv6 off ∧
    Icmp6Encodes src dst x p.body ∧
    match x with
    | .destinationUnreachable _ q | .packetTooBig _ q | .timeExceeded _ q
    | .parameterProblem _ _ q => Icmp6Quote (off - 40)
        (a.packet.take (40 + v6PacketPayloadLength a.packet)) q
    | _ => False) ∧
  v6Dst out = v6Src a.packet ∧
  Icmp6SourceAddress n (BitVec.ofNat 128 (v6Dst a.packet)) src

/-- Whether an error has the multicast exception of RFC 4443 2.4(e.3).
This is derived from its actual cause rather than supplied by the caller. -/
def Icmp6Cause.multicastException : Icmp6Cause → Bool
  | .tooBig _ => true
  | .headerError (.optionUnrecognized _ 2) => true
  | _ => false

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

/-- Connect a destination's rejected packet to its required/optional report
(RFC 8200 4, 4.2, 4.4 and 4.5; RFC 4443 2.4). -/
def Icmp6RejectionReport (cfg : Ipv6Config) (n : Ipv6NodeAddresses) (a : Ipv6Arrival)
    (e : Ipv6Error) (burst perSecond now : Nat) (past : List Nat)
    (report : Option (Bytes × Icmp6Message)) : Prop :=
  Ipv6HasError cfg a.packet e ∧
  Icmp6ReportFor cfg n a (.headerError e)
    (¬ e.AllowedReport (v6IsMulticast (v6Dst a.packet)) .silent) burst perSecond now past report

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

/-- The upper-layer protocol of an invoking packet, from its header chain (RFC
4443 2.4 (d): "the upper-layer protocol type is extracted from the original
packet ... In cases where it is not possible to retrieve the upper-layer protocol
type from the ICMPv6 message, the ICMPv6 message is silently dropped"). -/
def invokingProtocol (q : Bytes) : Option Nat :=
  if q.length < 40 ∨ v6Version q ≠ 6 then none else chainUpper (v6NextHeader q) (q.drop 40)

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
def Icmp6EchoReplyFor (cfg : Ipv6Config) (n : Ipv6NodeAddresses) (reqSrc reqDst : BitVec 128)
    (req : Bytes) (out : Bytes) : Prop :=
  reqSrc.toNat ≠ v6Unspecified ∧
  ∃ c id sq data, icmp6Meaning req = some (.echoRequest c id sq data) ∧
    let src := BitVec.ofNat 128 (v6Src out)
    (∃ p off, Ipv6Encodes cfg p out ∧
      Ipv6NodeMaySend n (decide (reqSrc.toNat ≠ v6Loopback)) p.header ∧
      p.tail = .upper nhIcmpv6 off ∧
      Icmp6Encodes src reqSrc (.echoReply 0 id sq data) p.body) ∧
    BitVec.ofNat 128 (v6Dst out) = reqSrc ∧
    ((v6IsMulticast reqDst.toNat = true ∨ n.ownAnycast reqDst) →
       n.ownUnicastOnIface src ∧ n.ownUnicast src ∧ ¬ n.ownAnycast src ∧
       src.toNat ≠ 0 ∧ v6IsMulticast src.toNat = false) ∧
    (¬ (v6IsMulticast reqDst.toNat = true ∨ n.ownAnycast reqDst) → src = reqDst)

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
    (reqSrc reqDst : BitVec 128) (m : Bytes) (x : Icmp6Message) (act : Icmp6Action) : Prop :=
  icmp6Meaning m = some x ∧
  match x with
  | .destinationUnreachable _ q | .packetTooBig _ q | .timeExceeded _ q
  | .parameterProblem _ _ q =>
    match invokingProtocol q with
    | some p => act = .toUpperLayer p x
    | none => act = .discard
  | .otherError t _ b =>
    -- `b` starts at octet 4; every ICMPv6 error format (RFC 4443 3.1-3.4) has a
    -- 32-bit type-specific field at octets 4-7 and the invoking packet from octet
    -- 8, so the protocol is "extracted from the original packet" at `b.drop 4`
    if recognizesType t.toNat then act = .toTypeHandler x
    else match invokingProtocol (b.drop 4) with
      | some p => act = .toUpperLayer p x
      | none => act = .discard
  | .echoRequest .. =>
    (∃ out, act = .reply out ∧ Icmp6EchoReplyFor cfg n reqSrc reqDst m out) ∨
    (act = .discard ∧ (v6IsMulticast reqDst.toNat = true ∨ n.ownAnycast reqDst ∨
      reqSrc.toNat = v6Unspecified))
  | .echoReply .. => act = .toIcmpUser x
  | .otherInformational t _ _ =>
    if recognizesType t.toNat then act = .toTypeHandler x else act = .discard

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
    (act : Icmp6Action) : Prop :=
  Icmp6MessageAction cfg recognizesType n reqSrc reqDst m x act ∨
  (tooBigRefused = true ∧ icmp6Meaning m = some x ∧ (∃ mtu q, x = .packetTooBig mtu q) ∧
    act = .discard)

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

/-- The object on the wire: Length (16 bits), Class-Num, C-Type, payload. -/
def IcmpExtensionObject.bytes (o : IcmpExtensionObject) : Bytes :=
  natBytes 2 (4 + o.payload.length) ++
    [UInt8.ofNat o.classNum.toNat, UInt8.ofNat o.cType.toNat] ++ o.payload

/-- RFC 4884 7: "The Extension Structure contains exactly one Extension Header
followed by one or more objects." -/
structure IcmpExtension where
  objects : List IcmpExtensionObject
  deriving DecidableEq, Repr

/-- The structure with its checksum field zero: "Version: 4 bits ... This is
version 2", "Reserved: 12 bits Must be set to 0", Checksum, then the objects
in order. -/
def IcmpExtension.body (x : IcmpExtension) : Bytes :=
  [32, 0, 0, 0] ++ x.objects.foldr (fun o rest => o.bytes ++ rest) []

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

/-- What a receiver reads from the octets `e` after the "original datagram"
field. RFC 4884 9: "Upon receipt of an ICMP message, application software
must check it for syntactic correctness. The extension checksum must be
verified." So: an Extension Header and at least one object header are there
(5.2 counts "4 octets for the ICMP Extension Header, and 4 octets for a single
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

/-- RFC 4884 4.6: the ICMPv4 types the structure may be appended to:
Destination Unreachable, Time Exceeded, Parameter Problem. "The ICMP Extension
Structure MUST NOT be appended to any of the other ICMP messages mentioned in
Section 4." -/
def icmp4Extensible (type : Nat) : Bool := type = 3 ∨ type = 11 ∨ type = 12

/-- RFC 4884 4.6: the ICMPv6 types: Destination Unreachable and Time Exceeded.
"Extensions were not defined for the ICMPv6 'Packet Too Big' and 'Parameter
Problem' messages because these messages lack space for a length attribute." -/
def icmp6Extensible (type : Nat) : Bool := type = 1 ∨ type = 3

/-- The octet that holds the length attribute (RFC 4884 4): "the sixth octet
of each of the impacted ICMPv4 messages", "the fifth octet of each of the
impacted ICMPv6 messages". -/
def icmpLengthOctet (ipv6 : Bool) : Nat := if ipv6 then 4 else 5

/-- The length attribute's unit in octets (RFC 4884 4): "For ICMPv4 messages,
the length attribute represents 32-bit words", "For ICMPv6 messages, the
length attribute represents 64-bit words". -/
def icmpLengthUnit (ipv6 : Bool) : Nat := if ipv6 then 8 else 4

/-- The "original datagram" field as it is sent with an extension structure
(RFC 4884 4): "the 'original datagram' field MUST contain at least 128 octets.
If the original datagram did not contain 128 octets, the 'original datagram'
field MUST be zero padded to 128 octets", and it "MUST be zero padded to the
nearest 32-bit boundary" (ICMPv4) or "64-bit boundary" (ICMPv6). `q` is the
field without an extension. -/
def icmpPaddedOriginal (ipv6 : Bool) (q : Bytes) : Bytes :=
  let unit := icmpLengthUnit ipv6
  q ++ List.replicate (max 128 ((q.length + unit - 1) / unit * unit) - q.length) 0

/-- An error message as a compliant receiver divides it: the "original
datagram" field, and the octets of the extension structure when there is
one. -/
structure IcmpParts where
  original : Bytes
  extension : Option Bytes
  deriving DecidableEq, Repr

/-- How a compliant receiver divides the ICMP or ICMPv6 message `m` (RFC 4884
5.4, 5.5): it "examines the length attribute that is associated with the
'original datagram' field. If the length attribute is zero, the compliant
application MUST determine that the message contains no extensions." A type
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

/-- `m` is what a sender emits for the ICMPv4 message `x` with the extension
structure `ext` appended (RFC 4884 3, 4, 4.1-4.3, 4.6, 7). `base` is the
message without it (`Icmp4Encodes`), of a type that takes extensions. `m` is
`base`'s 8-octet header with the length attribute written in its sixth octet,
the padded "original datagram" field, and the structure; "The syntax and
semantics of all fields are unchanged from RFC 792", so nothing else differs
and the ICMP checksum covers the whole message. "The total length of the ICMP
message, including extensions, MUST NOT exceed the minimum reassembly buffer
size", 576 octets for ICMPv4 (5.3). -/
def Icmp4ExtendedEncodes (x : Icmp4Message) (ext : IcmpExtension) (m : Bytes) : Prop :=
  ∃ base e, Icmp4Encodes x base ∧ icmp4Extensible (icmpType base) = true ∧
    IcmpExtensionEncodes ext e ∧
    let padded := icmpPaddedOriginal false (base.drop 8)
    padded.length / 4 ≤ 255 ∧
    m = withChecksum
      (overwrite (base.take 8) 5 [UInt8.ofNat (padded.length / 4)] ++ padded ++ e) 2 ∧
    m.length ≤ 576

/-- `m` is what an originator sends from `src` to `dst` for the ICMPv6 message
`x` with the extension structure `ext` appended (RFC 4884 3, 4, 4.4, 4.5, 4.6,
7): as `Icmp4ExtendedEncodes`, with the length attribute in the fifth octet
counting 64-bit words, the ICMPv6 pseudo-header checksum, and 1280 octets as
the minimum reassembly buffer size (5.3). -/
def Icmp6ExtendedEncodes (src dst : BitVec 128) (x : Icmp6Message) (ext : IcmpExtension)
    (m : Bytes) : Prop :=
  ∃ base e, Icmp6Encodes src dst x base ∧ icmp6Extensible (icmpType base) = true ∧
    IcmpExtensionEncodes ext e ∧
    let padded := icmpPaddedOriginal true (base.drop 8)
    let body := overwrite (base.take 8) 4 [UInt8.ofNat (padded.length / 8)] ++ padded ++ e
    padded.length / 8 ≤ 255 ∧
    pseudoHeader6 src dst body.length nhIcmpv6 ++ m =
      withChecksum (pseudoHeader6 src dst body.length nhIcmpv6 ++ body) 42 ∧
    m.length ≤ 1280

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

def header (ihl total flags ttl protocol : Nat) (options : Bytes := []) : Bytes :=
  withChecksum
    ([UInt8.ofNat (64 + ihl), 0] ++ natBytes 2 total ++ [0, 111] ++
      natBytes 2 flags ++ [UInt8.ofNat ttl, UInt8.ofNat protocol, 0, 0,
        192, 0, 2, 1, 198, 51, 100, 2] ++ options) 10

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

/-- RFC 791 Appendix A, example two, figures six through eight. The
fragments follow forwarding from TTL 123 to 119 before the split. -/
def original : Bytes := header 5 472 0 123 6 ++ List.replicate 452 42
def forwarded : Bytes := header 5 472 0 119 6 ++ List.replicate 452 42
def first : Bytes := header 5 276 8192 119 6 ++ List.replicate 256 42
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

/-- RFC 8200 section 4's three header-chain diagrams. Routing Type zero
has Segments Left zero, as required by RFC 5095 for an accepted packet. -/
def config6 : Ipv6Config := ⟨fun _ => false, fun n => n == 6, fun _ => 0⟩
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

/-- RFC 8200 Appendix A, examples one, two and both layouts of three.
X=30 and Y=31 are skippable opaque types; data octets are arbitrary. -/
def optionX : Bytes := [30, 12] ++ List.replicate 12 0
def optionY : Bytes := [31, 7] ++ List.replicate 7 0
def optionsX : Bytes := optionX
def optionsY : Bytes := [0] ++ optionY ++ [1, 2, 0, 0]
def optionsXY : Bytes := optionX ++ [1, 1, 0] ++ optionY ++ [1, 2, 0, 0]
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

/-- RFC 8200 4.2; RFC 4302 3.3.3.1.2.1, 3.3.3.1.2.2: an IPv6 packet with
Traffic Class 0xB8, Flow Label 0x12345 and Hop Limit 64, whose Hop-by-Hop
header carries a Quick-Start option (type 0x26, data may change en route; RFC
4782), an RSVP Router Alert (type 5, immutable) and PadN, followed by AH. As AH
authenticates it, the Traffic Class, Flow Label and Hop Limit are zeros and so
is the Quick-Start data; Version, Payload Length, Next Header, the addresses
and the Router Alert are kept. -/
def ahBase (traffic flow : Bytes) (hopLimit : UInt8) : Bytes :=
  traffic ++ flow ++ [0, 24, 0, hopLimit] ++ List.replicate 32 1

def ahHopByHop (quickStart : Bytes) : Bytes :=
  [51, 1, 0x26, 6] ++ quickStart ++ [5, 2, 0, 1, 1, 0]

def ahStart : Bytes := [6, 1, 0, 0, 0, 0, 1, 0]

example : ahZeroMutable true (ahBase [0x6B, 0x81] [0x23, 0x45] 64 ++
      ahHopByHop [1, 2, 3, 4, 5, 6] ++ ahStart) =
    ahBase [0x60, 0] [0, 0] 0 ++ ahHopByHop [0, 0, 0, 0, 0, 0] ++ ahStart := by
  decide +kernel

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

def udpDatagram : Bytes := header 5 28 0 64 17 ++ List.replicate 8 0
def viaLinkUnicast : Ipv4Arrival := ⟨udpDatagram, false, false, false⟩
def viaLinkMulticast : Ipv4Arrival := ⟨udpDatagram, false, true, false⟩

example : ¬ Icmp4ErrorSuppressed true (fun _ => False) viaLinkUnicast ∧
    Icmp4ErrorSuppressed true (fun _ => False) viaLinkMulticast ∧
    ¬ Icmp4ErrorSuppressed false (fun _ => False) viaLinkMulticast := by
  simp only [Icmp4ErrorSuppressed, Icmp4ErrorForbidden, v4IsMulticast, v4IsLimitedBroadcast,
    v4IsLoopback, v4IsClassE, v4IsThisNetwork]
  decide +kernel

/-- RFC 1812 4.3.2.7: a router sends no ICMP error about a packet that
arrived as a link-layer multicast, whatever the cause. -/
theorem router_link_multicast_unanswered (ctx : Icmp4ErrorContext) (a : Ipv4Arrival)
    (router : ctx.isRouter = true) (multicast : a.linkLayerMulticast = true)
    (cause : Icmp4Cause) (out : Ipv4Datagram) (x : Icmp4Message) :
    ¬ Icmp4ErrorResponse ctx a cause out x :=
  fun h => h.2.2.1 (Or.inr ⟨router, multicast⟩)

end RfcExamples

/-! ## Implementation interface

These functions are the stateless Rust codec boundary. A receive call consumes
one complete link payload, including any link padding, or one complete ICMP
body. It returns the existing semantic value or an existing error. No caller
must establish packet validity. IPv6 recognition policy is explicit configuration;
ICMPv6 takes the source and final destination used in its pseudo-header.

Senders return `none` exactly when no representation satisfying the existing
wire relation exists. IPv4 encoding fills the checksum rather than requiring
the caller to predict it. Fragmentation takes an MTU and preserves the existing
source fragmentation rules. Reassembly, routing and security association state
are engine responsibilities, not hidden state in a codec.
-/

namespace Interface

structure Codec where
  decode4 : Bytes → Except Ipv4Error Ipv4Datagram
  encode4 : Ipv4Datagram → Option Bytes
  decode6 : Ipv6Config → Bytes → Except Ipv6Error Ipv6Packet
  encode6 : Ipv6Config → Ipv6Packet → Option Bytes
  decodeIcmp4 : Bytes → Except Icmp4Error Icmp4Message
  encodeIcmp4 : Icmp4Message → Option Bytes
  decodeIcmp6 : BitVec 128 → BitVec 128 → Bytes → Except Icmp6Error Icmp6Message
  encodeIcmp6 : BitVec 128 → BitVec 128 → Icmp6Message → Option Bytes
  fragment4 : Nat → Ipv4Datagram → Option (List Ipv4Datagram)
  fragment6 : Ipv6Config → Nat → BitVec 32 → Bytes → Option (List Bytes)
  decodeAh : Bool → Bytes → Option AhPacket
  encodeAh : Bool → AhPacket → Option Bytes
  decodeEsp : Bytes → Option EspPacket
  encodeEsp : EspPacket → Option Bytes
  decodePlaintext : Bytes → Option EspPlaintext
  encodePlaintext : Bool → Nat → Nat → Bool → EspPlaintext → Option Bytes

/-- The ICMP sender produces the existing wire relation and cannot refuse a
representable message. In particular, Source Quench remains unrepresentable. -/
def Icmp4EncoderContract (encode : Icmp4Message → Option Bytes) : Prop :=
  (∀ x b, encode x = some b → Icmp4Encodes x b) ∧
  (∀ x, (∃ b, Icmp4Encodes x b) → ∃ b, encode x = some b)

def Icmp6EncoderContract
    (encode : BitVec 128 → BitVec 128 → Icmp6Message → Option Bytes) : Prop :=
  (∀ s d x b, encode s d x = some b → Icmp6Encodes s d x b) ∧
  (∀ s d x, (∃ b, Icmp6Encodes s d x b) → ∃ b, encode s d x = some b)

/-- Every returned ICMP encoding decodes back to the exact semantic message,
including its entire quotation. The decoder may not silently lose an error. -/
theorem icmp4_roundtrip (c : Codec) (receiver : Icmp4ReceiverContract c.decodeIcmp4)
    (sender : Icmp4EncoderContract c.encodeIcmp4) {x b}
    (encoded : c.encodeIcmp4 x = some b) : c.decodeIcmp4 b = .ok x := by
  obtain ⟨noErrors, meaning, _⟩ := sender.1 x b encoded
  obtain ⟨decoded, accepted⟩ := receiver.accepts_valid b noErrors
  have same := (receiver.accepts_with_meaning b decoded accepted).symm.trans meaning
  cases Option.some.inj same
  exact accepted

theorem icmp6_roundtrip (c : Codec) (receiver : Icmp6ReceiverContract c.decodeIcmp6)
    (sender : Icmp6EncoderContract c.encodeIcmp6) {s d x b}
    (encoded : c.encodeIcmp6 s d x = some b) : c.decodeIcmp6 s d b = .ok x := by
  obtain ⟨noErrors, meaning, _⟩ := sender.1 s d x b encoded
  obtain ⟨decoded, accepted⟩ := receiver.accepts_valid s d b noErrors
  have same := (receiver.accepts_with_meaning s d b decoded accepted).symm.trans meaning
  cases Option.some.inj same
  exact accepted

/-- The spec owns these obligations. Each field must be proved for the actual
codec implementation, with conversion of Rust values only at the boundary.
The MUST-table contracts for reassembly, host acceptance, the ICMP responders,
ICMPv6 rate limiting and Identification uniqueness describe stateful endpoint
behavior. They are not fields here, and the engine's `IpSpec.Interface.Obligations`
does not reach them either: see the engine spec's implementation interface. -/
structure Obligations (c : Codec) : Prop where
  receive4 : Ipv4ReceiverContract c.decode4
  send4 : Ipv4EncoderContract c.encode4
  receive6 : ∀ cfg, Ipv6ReceiverContract cfg (c.decode6 cfg)
  send6 : ∀ cfg, Ipv6EncoderContract cfg (c.encode6 cfg)
  receiveIcmp4 : Icmp4ReceiverContract c.decodeIcmp4
  sendIcmp4 : Icmp4EncoderContract c.encodeIcmp4
  receiveIcmp6 : Icmp6ReceiverContract c.decodeIcmp6
  sendIcmp6 : Icmp6EncoderContract c.encodeIcmp6
  fragment4_sound : ∀ mtu packet fragments, c.fragment4 mtu packet = some fragments →
    Ipv4Fragmentation mtu packet fragments
  fragment4_complete : ∀ mtu packet, (∃ fragments, Ipv4Fragmentation mtu packet fragments) →
    ∃ fragments, c.fragment4 mtu packet = some fragments
  fragment6 : ∀ cfg, Ipv6FragmenterContract cfg (c.fragment6 cfg)
  securityHeaders : IpsecHeaderContract c.decodeAh c.encodeAh c.decodeEsp c.encodeEsp
  plaintext_decode : ∀ b, c.decodePlaintext b = espPlaintextMeaning b
  plaintext_encode : ∀ v iv block padding p b,
    c.encodePlaintext v iv block padding p = some b → EspPlaintextEncodes v iv block padding p b
  plaintext_complete : ∀ v iv block padding p,
    (∃ b, EspPlaintextEncodes v iv block padding p b) →
    ∃ b, c.encodePlaintext v iv block padding p = some b

end Interface

end FictionetSpec.Ip
