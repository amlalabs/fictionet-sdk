import RfcRequirements.Command
import Ip.Facts.HostPaths
import Ip.Facts.HostRules
import Ip.Facts.ProtoSpec
import Ip.Facts.Transport
import TcpProtoSpec
import Udp.Facts.ProtoSpec

/-! # RFC 8200

IPv6: every sentence with must, shall or should (the RFC does not use BCP 14 capitals).

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc8200.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 8200" "rfc8200.txt" "lower"

#rfc_requirement "RFC 8200" "§front s14"
  "Code Components extracted from this document must include Simplified BSD License text as described in Section 4.e of the Trust Legal Provisions and are provided without warranty as described in the Simplified BSD License." => not_applicable "RFC 8200 Copyright Notice: a condition on anyone who extracts Code Components from the document ('Code Components extracted from this document must include Simplified BSD License text'), not a requirement on a protocol implementation"

#rfc_requirement "RFC 8200" "§1 s15"
  "Note: As this document obsoletes [RFC2460], any document referenced in this document that includes pointers to RFC 2460 should be interpreted as referencing this document." => not_applicable "RFC 8200 §1: a note on how to read references in other documents ('any document referenced in this document that includes pointers to RFC 2460 should be interpreted as referencing this document'); it places no requirement on an implementation"

#rfc_requirement "RFC 8200" "§2 s17"
  "Such a device must obey the protocol requirements for routers when receiving packets from, and interacting with neighbors over, the former (forwarding) interfaces." => not_applicable "RFC 8200 §2: applies to 'a device with multiple interfaces ... configured to forward non-self-destined packets' on its '(forwarding) interfaces'; a forwarding-node-only requirement, this is a host that forwards on no interface"

#rfc_requirement "RFC 8200" "§2 s18"
  "It must obey the protocol requirements for hosts when receiving packets from, and interacting with neighbors over, the latter (non-forwarding) interfaces." => not_applicable "RFC 8200 §2: 'Such a device' is one 'configured to forward non-self-destined packets arriving from some set (fewer than all) of its interfaces'; this host forwards on no interface, so it is not such a device"

#rfc_requirement "RFC 8200" "§3 s16"
  "A node that is the destination of a packet should not discard a packet with Hop Limit equal to zero; it should process the packet normally." => stated FictionetSpec.Ip.Ipv6HostDelivery FictionetSpec.Ip.Ipv6ReceiverContract

#rfc_requirement "RFC 8200" "§4 s12"
  "The Hop-by-Hop Options header, when present, must immediately follow the IPv6 header." => stated FictionetSpec.Ip.Ipv6Encodes FictionetSpec.Ip.Ipv6HasError

#rfc_requirement "RFC 8200" "§4 s14"
  "NOTE: While [RFC2460] required that all nodes must examine and process the Hop-by-Hop Options header, it is now expected that nodes along a packet's delivery path only examine and process the Hop-by-Hop Options header if explicitly configured to do so." => not_applicable "RFC 8200 §4: concerns 'nodes along a packet's delivery path' (forwarding nodes) and records what '[RFC2460] required'; a forwarding-node-only expectation, this host forwards no IPv6 packets"

#rfc_requirement "RFC 8200" "§4 s17"
  "Therefore, extension headers must be processed strictly in the order they appear in the packet; a receiver must not, for example, scan through a packet looking for a particular kind of extension header and process that header prior to processing all preceding ones." => stated FictionetSpec.Ip.Ipv6HasError FictionetSpec.Ip.Ipv6ReceiverContract

-- partial: FictionetSpec.Ip.Ipv6HasError and FictionetSpec.Ip.Ipv6ReceiverContract state the discard (nextHeaderUnrecognized is must-reject) and FictionetSpec.Ip.Icmp6RejectionReport allows the Parameter Problem code 1 pointing at the unrecognized Next Header value; that the message should be sent is not stated (FictionetSpec.Ip.Ipv6Error.AllowedReport lets it be omitted)
#rfc_requirement "RFC 8200" "§4 s18"
  "If, as a result of processing a header, the destination node is required to proceed to the next header but the Next Header value in the current header is unrecognized by the node, it should discard the packet and send an ICMP Parameter Problem message to the source of the packet, with an ICMP Code value of 1 (\"unrecognized Next Header type encountered\") and the ICMP Pointer field containing the offset of the unrecognized value within the original packet." => missing

-- partial: FictionetSpec.Ip.Ipv6HasError and FictionetSpec.Ip.Ipv6ReceiverContract state the discard (hopByHopMisplaced is must-reject) and FictionetSpec.Ip.Icmp6RejectionReport allows the Parameter Problem code 1 pointing at that Next Header value; that the message should be sent is not stated (FictionetSpec.Ip.Ipv6Error.AllowedReport lets it be omitted)
#rfc_requirement "RFC 8200" "§4 s19"
  "The same action should be taken if a node encounters a Next Header value of zero in any header other than an IPv6 header." => missing

#rfc_requirement "RFC 8200" "§4.1 s5"
  "Each extension header should occur at most once, except for the Destination Options header, which should occur at most twice (once before a Routing header and once before the upper-layer header)." => stated FictionetSpec.Ip.Ipv6RecommendedOrder

#rfc_requirement "RFC 8200" "§4.1 s7"
  "If and when other extension headers are defined, their ordering constraints relative to the above listed headers must be specified." => not_applicable "RFC 8200 §4.1: a requirement on future specifications ('If and when other extension headers are defined, their ordering constraints relative to the above listed headers must be specified'), not on an implementation"

-- note: `Ipv6ReceiverContract` enforces the receive option limits in both
-- `rejects_when_required` and `accepts_valid` (`ipv6OptionLimitAt cfg 8 b`:
-- at most 8 non-padding options per options header, at most 7 consecutive
-- padding octets, all-zero PadN data; Linux `net/ipv6/exthdrs.c`
-- `ip6_parse_tlv`, `include/net/ipv6.h`, RFC 8504 §5.3, RFC 4942 §2.1.9.5,
-- documented in `rfc/ip/DEVIATIONS.md`).
#rfc_requirement "RFC 8200" "§4.1 s8"
  "IPv6 nodes must accept and attempt to process extension headers in any order and occurring any number of times in the same packet, except for the Hop-by-Hop Options header, which is restricted to appear immediately after an IPv6 header only." => stated FictionetSpec.Ip.Ipv6ReceiverContract FictionetSpec.Ip.Ipv6HasError

#rfc_requirement "RFC 8200" "§4.2 s8"
  "The sequence of options within a header must be processed strictly in the order they appear in the header; a receiver must not, for example, scan through the header looking for a particular kind of option and process that option prior to processing all preceding ones." => stated FictionetSpec.Ip.Ipv6HasError FictionetSpec.Ip.Ipv6ReceiverContract

#rfc_requirement "RFC 8200" "§4.2 s9"
  "The Option Type identifiers are internally encoded such that their highest-order 2 bits specify the action that must be taken if the processing IPv6 node does not recognize the Option Type:" => stated FictionetSpec.Ip.Ipv6HasError FictionetSpec.Ip.Ipv6ReceiverContract FictionetSpec.Ip.Ipv6Error.AllowedReport FictionetSpec.Ip.Icmp6RejectionReport

#rfc_requirement "RFC 8200" "§4.2 s15"
  "When an Authentication header is present in the packet, for any option whose data may change en route, its entire Option Data field must be treated as zero-valued octets when computing or verifying the packet's authenticating value." => not_applicable "RFC 8200 §4.2: applies only 'when computing or verifying the packet's authenticating value' of an Authentication header; this host implements no IPsec (no AH processing, RFC 4302), so it never computes or verifies one and discards AH packets as having no Security Association"

#rfc_requirement "RFC 8200" "§4.2 s21"
  "The alignment requirement of an option is specified using the notation xn+y, meaning the Option Type must appear at an integer multiple of x octets from the start of the header, plus y octets." => stated FictionetSpec.Ip.Ipv6Encodes FictionetSpec.Ip.Ipv6HasError

#rfc_requirement "RFC 8200" "§4.2 s26"
  "These padding options must be recognized by all IPv6 implementations:" => stated FictionetSpec.Ip.Ipv6ReceiverContract FictionetSpec.Ip.Ipv6HasError

#rfc_requirement "RFC 8200" "§4.2 s31"
  "If more than one octet of padding is required, the PadN option, described next, should be used, rather than multiple Pad1 options." => stated FictionetSpec.Ip.Ipv6PaddingPreferred FictionetSpec.Ip.Ipv6PacketPaddingPreferred

#rfc_requirement "RFC 8200" "§4.4 s15"
  "If Segments Left is zero, the node must ignore the Routing header and proceed to process the next header in the packet, whose type is identified by the Next Header field in the Routing header." => stated FictionetSpec.Ip.Ipv6HasError FictionetSpec.Ip.Ipv6ReceiverContract

#rfc_requirement "RFC 8200" "§4.4 s16"
  "If Segments Left is non-zero, the node must discard the packet and send an ICMP Parameter Problem, Code 0, message to the packet's Source Address, pointing to the unrecognized Routing Type." => stated FictionetSpec.Ip.Ipv6HasError FictionetSpec.Ip.Ipv6ReceiverContract FictionetSpec.Ip.Ipv6Error.AllowedReport FictionetSpec.Ip.Icmp6RejectionReport

#rfc_requirement "RFC 8200" "§4.4 s17"
  "If, after processing a Routing header of a received packet, an intermediate node determines that the packet is to be forwarded onto a link whose link MTU is less than the size of the packet, the node must discard the packet and send an ICMP Packet Too Big message to the packet's Source Address." => not_applicable "RFC 8200 §4.4: applies to 'an intermediate node' that 'determines that the packet is to be forwarded onto a link'; a forwarding-node-only requirement, this is a host"

-- The host is held to `Ipv6IdentificationCounted`, the low reuse frequency by which RFC 8200 4.5 lets a source meet this (rfc/ip/DEVIATIONS.md, "IPv6 Identification repeats once its counter wraps").
#rfc_requirement "RFC 8200" "§4.5 s19"
  "The Identification must be different than that of any other fragmented packet sent recently* with the same Source Address and Destination Address." => stated FictionetSpec.Ip.Ipv6IdentificationUnique

#rfc_requirement "RFC 8200" "§4.5 s28"
  "The Per-Fragment headers must consist of the IPv6 header plus any extension headers that must be processed by nodes en route to the destination, that is, all headers up to and including the Routing header if present, else the Hop-by-Hop Options header if present, else no extension headers." => stated FictionetSpec.Ip.Ipv6Split FictionetSpec.Ip.Ipv6Fragmentation

#rfc_requirement "RFC 8200" "§4.5 s35"
  "The lengths of the fragments must be chosen such that the resulting fragment packets fit within the MTU of the path to the packet's destination(s)." => stated FictionetSpec.Ip.Ipv6Fragmentation

#rfc_requirement "RFC 8200" "§4.5 s52"
  "These headers must be in the first fragment." => stated FictionetSpec.Ip.Ipv6Fragmentation FictionetSpec.Ip.Ipv6Split

#rfc_requirement "RFC 8200" "§4.5 s63"
  "Fragments must not be created that overlap with any other fragments created from the original packet." => stated FictionetSpec.Ip.Ipv6Fragmentation

#rfc_requirement "RFC 8200" "§4.5 s81"
  "If the fragment is a whole datagram (that is, both the Fragment Offset field and the M flag are zero), then it does not need any further reassembly and should be processed as a fully reassembled packet (i.e., updating Next Header, adjust Payload Length, removing the Fragment header, etc.)." => stated FictionetSpec.Ip.Ipv6AtomicProcessing

#rfc_requirement "RFC 8200" "§4.5 s82"
  "Any other fragments that match this packet (i.e., the same IPv6 Source Address, IPv6 Destination Address, and Fragment Identification) should be processed independently." => stated FictionetSpec.Ip.Ipv6AtomicProcessing

-- partial: FictionetSpec.Ip.Ipv6Reassembly allows a reassembly only from fragments that arrived within 60 seconds of each other; abandoning the packet and discarding all the fragments received for it is not stated
#rfc_requirement "RFC 8200" "§4.5 s84"
  "o If insufficient fragments are received to complete reassembly of a packet within 60 seconds of the reception of the first- arriving fragment of that packet, reassembly of that packet must be abandoned and all the fragments that have been received for that packet must be discarded." => missing

-- partial: FictionetSpec.Ip.Ipv6ReassemblyReport allows a Time Exceeded only about a received offset-zero fragment; that the message should be sent is not stated (sending nothing is equally allowed)
#rfc_requirement "RFC 8200" "§4.5 s85"
  "If the first fragment (i.e., the one with a Fragment Offset of zero) has been received, an ICMP Time Exceeded -- Fragment Reassembly Time Exceeded message should be sent to the source of that fragment." => missing

-- partial: FictionetSpec.Ip.Ipv6HasError and FictionetSpec.Ip.Ipv6ReceiverContract state the discard (fragmentMisaligned is must-reject) and FictionetSpec.Ip.Icmp6RejectionReport allows the Parameter Problem code 0 pointing at the Payload Length field; that the message should be sent is not stated (FictionetSpec.Ip.Ipv6Error.AllowedReport lets it be omitted)
#rfc_requirement "RFC 8200" "§4.5 s86"
  "o If the length of a fragment, as derived from the fragment packet's Payload Length field, is not a multiple of 8 octets and the M flag of that fragment is 1, then that fragment must be discarded and an ICMP Parameter Problem, Code 0, message should be sent to the source of the fragment, pointing to the Payload Length field of the fragment packet." => missing

-- partial: FictionetSpec.Ip.Ipv6HasError and FictionetSpec.Ip.Ipv6ReceiverContract state the discard (fragmentTooLong is must-reject) and FictionetSpec.Ip.Icmp6RejectionReport allows the Parameter Problem code 0 pointing at the Fragment Offset field; that the message should be sent is not stated (FictionetSpec.Ip.Ipv6Error.AllowedReport lets it be omitted)
#rfc_requirement "RFC 8200" "§4.5 s87"
  "o If the length and offset of a fragment are such that the Payload Length of the packet reassembled from that fragment would exceed 65,535 octets, then that fragment must be discarded and an ICMP Parameter Problem, Code 0, message should be sent to the source of the fragment, pointing to the Fragment Offset field of the fragment packet." => missing

-- partial: FictionetSpec.Ip.Ipv6HasError names firstFragmentIncomplete with a Parameter Problem code 3, pointer 0 report, but as a may-reject error (Ipv6Error.mandatory is false) whose report FictionetSpec.Ip.Ipv6Error.AllowedReport lets be omitted; that the fragment should be discarded and the message should be sent is not stated
#rfc_requirement "RFC 8200" "§4.5 s88"
  "o If the first fragment does not include all headers through an Upper-Layer header, then that fragment should be discarded and an ICMP Parameter Problem, Code 3, message should be sent to the source of the fragment, with the Pointer field set to zero." => missing

-- partial: FictionetSpec.Ip.Ipv6Reassembly forbids a reassembly that includes overlapping fragments and FictionetSpec.Ip.Ipv6ReassemblyReport forbids any ICMP report after an overlap; abandoning the packet and discarding all the fragments received for it is not stated
#rfc_requirement "RFC 8200" "§4.5 s89"
  "o If any of the fragments being reassembled overlap with any other fragments being reassembled for the same packet, reassembly of that packet must be abandoned and all the fragments that have been received for that packet must be discarded, and no ICMP error messages should be sent." => missing

#rfc_requirement "RFC 8200" "§4.5 s90"
  "It should be noted that fragments may be duplicated in the network." => not_applicable "RFC 8200 §4.5: states a fact ('It should be noted that fragments may be duplicated in the network'); it places no requirement on anyone"

#rfc_requirement "RFC 8200" "§4.6 s18"
  "o If any other action is desired, the information must be encoded as an option in the Destination Options header whose Option Type has the value 00, 01, or 10 in its highest-order 2 bits, specifying the desired action (see Section 4.2)." => not_applicable "RFC 8200 §4.6: a rule for whoever defines new optional destination information ('Which approach can be used depends on what action is desired of a destination node that does not understand the optional information'), not for an implementation"

#rfc_requirement "RFC 8200" "§4.7 s2"
  "If the Payload Length field of the IPv6 header indicates the presence of octets past the end of a header whose Next Header field contains 59, those octets must be ignored and passed on unchanged if the packet is forwarded." => stated FictionetSpec.Ip.Ipv6ReceiverContract FictionetSpec.Ip.Host.Recv6

#rfc_requirement "RFC 8200" "§4.8 s2"
  "A proposal to specify a new IPv6 extension header must include a detailed technical explanation of why an existing IPv6 extension header can not be used for the desired new function." => not_applicable "RFC 8200 §4.8 'Defining New Extension Headers and Options': a requirement on 'A proposal to specify a new IPv6 extension header', not on an implementation"

#rfc_requirement "RFC 8200" "§4.8 s4"
  "Note: New extension headers that require hop-by-hop behavior must not be defined because, as specified in Section 4 of this document, the only extension header that has hop-by-hop behavior is the Hop-by-Hop Options header." => not_applicable "RFC 8200 §4.8 'Defining New Extension Headers and Options': a rule on defining new extension headers ('must not be defined'), not on an implementation"

#rfc_requirement "RFC 8200" "§4.8 s8"
  "Instead of defining new extension headers, it is recommended that the Destination Options header is used to carry optional information that must be examined only by a packet's destination node(s), because they provide better handling and backward compatibility." => not_applicable "RFC 8200 §4.8 'Defining New Extension Headers and Options': a recommendation to designers ('Instead of defining new extension headers, it is recommended that the Destination Options header is used'), not a requirement on an implementation"

#rfc_requirement "RFC 8200" "§5 s3"
  "On any link that cannot convey a 1280-octet packet in one piece, link- specific fragmentation and reassembly must be provided at a layer below IPv6." => stated FictionetSpec.Ip.Host.HostConfig.Valid.mtu6

-- partial: FictionetSpec.Ip.Host.HostConfig.Valid.mtu6 states a link MTU of at least 1280 octets; the recommendation of 1500 octets or greater is not stated
#rfc_requirement "RFC 8200" "§5 s4"
  "Links that have a configurable MTU (for example, PPP links [RFC1661]) must be configured to have an MTU of at least 1280 octets; it is recommended that they be configured with an MTU of 1500 octets or greater, to accommodate possible encapsulations (i.e., tunneling) without incurring IPv6-layer fragmentation." => missing

#rfc_requirement "RFC 8200" "§5 s5"
  "From each link to which a node is directly attached, the node must be able to accept packets as large as that link's MTU." => stated FictionetSpec.Ip.Ipv6ReceiverContract FictionetSpec.Ip.Host.HostConfig.Valid.emtu6

#rfc_requirement "RFC 8200" "§5 s10"
  "A node must be able to accept a fragmented packet that, after reassembly, is as large as 1500 octets." => stated FictionetSpec.Ip.Ipv6ReassemblyContract FictionetSpec.Ip.Host.HostConfig.Valid.emtu6

-- partial: Udp.Host.SendAllowed passes the application's receiverLimit assurance down to IP; no rule keeps an IPv6 send that depends on fragmentation at or below 1500 octets without that assurance
#rfc_requirement "RFC 8200" "§5 s12"
  "An upper-layer protocol or application that depends on IPv6 fragmentation to send packets larger than the MTU of a path should not send packets larger than 1500 octets unless it has assurance that the destination is capable of reassembling packets of that larger size." => missing

#rfc_requirement "RFC 8200" "§8.1 s1"
  "Any transport or other upper-layer protocol that includes the addresses from the IP header in its checksum computation must be modified for use over IPv6, to include the 128-bit IPv6 addresses instead of 32-bit IPv4 addresses." => stated FictionetSpec.Ip.Ipv6UdpDefaultChecksum FictionetSpec.Ip.Ipv6UdpDefaultSendChecksum FictionetSpec.Ip.Icmp6ChecksumVerifies TcpProtoSpec.checksumOk

#rfc_requirement "RFC 8200" "§8.1 s12"
  "That is, whenever originating a UDP packet, an IPv6 node must compute a UDP checksum over the packet and the pseudo-header, and, if that computation yields a result of zero, it must be changed to hex FFFF for placement in the UDP header." => stated FictionetSpec.Ip.Ipv6UdpDefaultSendChecksum

#rfc_requirement "RFC 8200" "§8.1 s13"
  "IPv6 receivers must discard UDP packets containing a zero checksum and should log the error." => stated Udp.Receive Udp.ReceiveRecommended

#rfc_requirement "RFC 8200" "§8.1 s15"
  "Any node implementing zero-checksum mode must follow the requirements specified in \"Applicability Statement for the Use of IPv6 UDP Datagrams with Zero Checksums\" [RFC6936]." => stated Udp.MayOmitChecksum Udp.ZeroChecksumPermitted Udp.Receive Udp.ReceiveRecommended Udp.IcmpActAllowed Udp.TunnelRequirements Udp.TunnelRecommendations

#rfc_requirement "RFC 8200" "§8.3 s1"
  "When computing the maximum payload size available for upper-layer data, an upper-layer protocol must take into account the larger size of the IPv6 header relative to the IPv4 header." => stated FictionetSpec.Ip.Ipv6UpperPayloadFits

#rfc_requirement "RFC 8200" "§8.3 s3"
  "When using TCP over IPv6, the MSS must be computed as the maximum packet size minus 60 octets, because the minimum-length IPv6 header (i.e., an IPv6 header with no extension headers) is 20 octets longer than a minimum-length IPv4 header." => stated FictionetSpec.Ip.JumboTcpMssSent

#rfc_requirement "RFC 8200" "§8.4 s1"
  "When an upper-layer protocol sends one or more packets in response to a received packet that included a Routing header, the response packet(s) must not include a Routing header that was automatically derived by \"reversing\" the received Routing header UNLESS the integrity and authenticity of the received Source Address and Routing header have been verified (e.g., via the use of an Authentication header in the received packet)." => stated FictionetSpec.Ip.Ipv6ResponseRouting

#rfc_requirement "RFC 8200" "§10 s19"
  "If received, they should be processed as a reassembled packet." => not_applicable "RFC 8200 §10: one of the changes listed under 'This version of the IPv6 specification resolves a number of security issues that were found with the previous version [RFC2460] ... These include:'; it describes a change to RFC 2460, the requirement itself is stated in §4.5"

#rfc_requirement "RFC 8200" "§10 s20"
  "Any other fragments that match should be processed independently." => not_applicable "RFC 8200 §10: one of the changes listed under 'This version of the IPv6 specification resolves a number of security issues that were found with the previous version [RFC2460] ... These include:'; it describes a change to RFC 2460, the requirement itself is stated in §4.5"

#rfc_requirement "RFC 8200" "§10 s25"
  "o Changed the text to require that IPv6 nodes must not create overlapping fragments." => not_applicable "RFC 8200 §10: one of the changes listed under 'This version of the IPv6 specification resolves a number of security issues that were found with the previous version [RFC2460] ... These include:'; it describes a change to RFC 2460, the requirement itself is stated in §4.5"

#rfc_requirement "RFC 8200" "§10 s26"
  "Also, when reassembling an IPv6 datagram, if one or more of its constituent fragments is determined to be an overlapping fragment, the entire datagram (and any constituent fragments) must be silently discarded." => not_applicable "RFC 8200 §10: one of the changes listed under 'This version of the IPv6 specification resolves a number of security issues that were found with the previous version [RFC2460] ... These include:'; it describes a change to RFC 2460, the requirement itself is stated in §4.5"

#rfc_requirement "RFC 8200" "§10 s27"
  "Includes clarification that no ICMP error message should be sent if overlapping fragments are received." => not_applicable "RFC 8200 §10: one of the changes listed under 'This version of the IPv6 specification resolves a number of security issues that were found with the previous version [RFC2460] ... These include:'; it describes a change to RFC 2460, the requirement itself is stated in §4.5"

#rfc_requirement "RFC 8200" "§A s3"
  "o One desirable feature is that any multi-octet fields within the Option Data area of an option be aligned on their natural boundaries, i.e., fields of width n octets should be placed at an integer multiple of n octets from the start of the Hop-by-Hop or Destination Options header, for n = 1, 2, 4, or 8." => not_applicable "RFC 8200 Appendix A: 'This appendix gives some advice on how to lay out the fields when designing new options'; advice to option designers, not a requirement on an implementation"

#rfc_requirement "RFC 8200" "§B s13"
  "If received, they should be processed as a reassembled packet." => not_applicable "RFC 8200 Appendix B: one of the 'Changes Since RFC 2460' ('This memo has the following changes from RFC 2460'); it describes a change, the requirement itself is stated in §4.5"

#rfc_requirement "RFC 8200" "§B s14"
  "Any other fragments that match should be processed independently." => not_applicable "RFC 8200 Appendix B: one of the 'Changes Since RFC 2460' ('This memo has the following changes from RFC 2460'); it describes a change, the requirement itself is stated in §4.5"

#rfc_requirement "RFC 8200" "§B s16"
  "- Changed the text to require that IPv6 nodes must not create overlapping fragments." => not_applicable "RFC 8200 Appendix B: one of the 'Changes Since RFC 2460' ('This memo has the following changes from RFC 2460'); it describes a change, the requirement itself is stated in §4.5"

#rfc_requirement "RFC 8200" "§B s17"
  "Also, when reassembling an IPv6 datagram, if one or more its constituent fragments is determined to be an overlapping fragment, the entire datagram (and any constituent fragments) must be silently discarded." => not_applicable "RFC 8200 Appendix B: one of the 'Changes Since RFC 2460' ('This memo has the following changes from RFC 2460'); it describes a change, the requirement itself is stated in §4.5"

#rfc_requirement "RFC 8200" "§B s18"
  "Includes a clarification that no ICMP error message should be sent if overlapping fragments are received." => not_applicable "RFC 8200 Appendix B: one of the 'Changes Since RFC 2460' ('This memo has the following changes from RFC 2460'); it describes a change, the requirement itself is stated in §4.5"

#rfc_requirement "RFC 8200" "§B s26"
  "o In Section 4.5, added clarification noting that some fields in the IPv6 header may also vary across the fragments being reassembled, and that other specifications may provide additional instructions for how they should be reassembled." => not_applicable "RFC 8200 Appendix B: one of the 'Changes Since RFC 2460'; it describes an added clarification that other specifications may say how fields should be reassembled, and places no requirement on anyone"

#rfc_requirement "RFC 8200" "§B s45"
  "Erratum ID 4657 [Err4657]: This erratum proposed text that extension headers must never be inserted by any node other than the source of the packet." => not_applicable "RFC 8200 Appendix B: describes how 'Erratum ID 4657' on RFC 2460 was resolved ('This erratum proposed text that ...'); it places no requirement on anyone"

#rfc_requirements "RFC 8200"
