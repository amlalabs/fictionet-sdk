import RfcRequirements.Command
import Ip.Facts.ProtoSpec
import Ip.Facts.HostRules
import Ip.Facts.HostPaths
import Ip.Facts.Transport
import Udp.Facts.HostSpec
import TcpProtoSpec

/-! # RFC 8201

IPv6 Path MTU Discovery: every sentence with must, shall or should (the RFC writes them in lower case).

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc8201.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 8201" "rfc8201.txt" "lower"

#rfc_requirement "RFC 8201" "§front s17"
  "Code Components extracted from this document must include Simplified BSD License text as described in Section 4.e of the Trust Legal Provisions and are provided without warranty as described in the Simplified BSD License." => not_applicable "RFC 8201 front matter: the Trust Legal Provisions license text for code components; places no requirement on an implementation"

#rfc_requirement "RFC 8201" "§1 s7"
  "IPv6 nodes should implement Path MTU Discovery in order to discover and take advantage of paths with PMTU greater than the IPv6 minimum link MTU [RFC8200]." => stated FictionetSpec.Ip.Host.TooBigReceived6 FictionetSpec.Ip.Host.HostConfig.discover6

#rfc_requirement "RFC 8201" "§1 s9"
  "Nodes not implementing Path MTU Discovery must use the IPv6 minimum link MTU defined in [RFC8200] as the maximum packet size." => stated FictionetSpec.Ip.Host.Ipv6InitialPmtu FictionetSpec.Ip.Host.Ipv6SendFitsWithoutDiscovery

#rfc_requirement "RFC 8201" "§3 s13"
  "Therefore, attempts to detect increases in a path's PMTU should be done infrequently." => stated FictionetSpec.Ip.Host.Ipv6PmtuIncreaseAllowed FictionetSpec.Ip.Host.IncreaseAllowed

#rfc_requirement "RFC 8201" "§3 s18"
  "Note that Path MTU Discovery must be performed even in cases where a node \"thinks\" a destination is attached to the same link as itself, as it might have a PMTU lower than the link MTU." => stated FictionetSpec.Ip.Host.TooBigReceived6 FictionetSpec.Ip.Host.HandsLink6

#rfc_requirement "RFC 8201" "§4 s3"
  "Nodes should appropriately validate the payload of ICMPv6 PTB messages to ensure these are received in response to transmitted traffic (i.e., a reported error condition that corresponds to an IPv6 packet actually sent by the application) per [ICMPv6]." => stated FictionetSpec.Ip.Host.TooBigReceived6 FictionetSpec.Ip.Icmp6AllowedAction

#rfc_requirement "RFC 8201" "§4 s4"
  "If a node receives a Packet Too Big message reporting a next-hop MTU that is less than the IPv6 minimum link MTU, it must discard it." => stated FictionetSpec.Ip.Icmp6AllowedAction FictionetSpec.Ip.Host.TooBigReceived6 FictionetSpec.Ip.Host.Ipv6PmtuAfterTooBig

#rfc_requirement "RFC 8201" "§4 s5"
  "A node must not reduce its estimate of the Path MTU below the IPv6 minimum link MTU on receipt of a Packet Too Big message." => stated FictionetSpec.Ip.Host.Ipv6PmtuAfterTooBig

#rfc_requirement "RFC 8201" "§4 s6"
  "When a node receives a Packet Too Big message, it must reduce its estimate of the PMTU for the relevant path, based on the value of the MTU field in the message." => stated FictionetSpec.Ip.Host.TooBigReceived6 FictionetSpec.Ip.Host.Ipv6PmtuAfterTooBig

#rfc_requirement "RFC 8201" "§4 s8"
  "After receiving a Packet Too Big message, a node must attempt to avoid eliciting more such messages in the near future." => stated FictionetSpec.Ip.Host.HandsLink6 FictionetSpec.Ip.Host.SendResultUp6 FictionetSpec.Ip.Host.TooBigReceived6

#rfc_requirement "RFC 8201" "§4 s9"
  "The node must reduce the size of the packets it is sending along the path." => stated FictionetSpec.Ip.Host.HandsLink6 FictionetSpec.Ip.Host.SendResultUp6 FictionetSpec.Ip.Host.TooBigReceived6

#rfc_requirement "RFC 8201" "§4 s11"
  "Because each of these messages (and the dropped packets they respond to) consume network resources, nodes using Path MTU Discovery must detect decreases in PMTU as fast as possible." => stated FictionetSpec.Ip.Host.TooBigReceived6

#rfc_requirement "RFC 8201" "§4 s12"
  "Nodes may detect increases in PMTU, but because doing so requires sending packets larger than the current estimated PMTU, and because the likelihood is that the PMTU will not have increased, this must be done at infrequent intervals." => stated FictionetSpec.Ip.Host.Ipv6PmtuIncreaseAllowed FictionetSpec.Ip.Host.IncreaseAllowed FictionetSpec.Ip.Host.PmtuRaised

#rfc_requirement "RFC 8201" "§4 s13"
  "An attempt to detect an increase (by sending a packet larger than the current estimate) must not be done less than 5 minutes after a Packet Too Big message has been received for the given path." => stated FictionetSpec.Ip.Host.Ipv6PmtuIncreaseAllowed FictionetSpec.Ip.Host.IncreaseAllowed FictionetSpec.Ip.Host.PmtuRaised

#rfc_requirement "RFC 8201" "§4 s15"
  "A node must not increase its estimate of the Path MTU in response to the contents of a Packet Too Big message." => stated FictionetSpec.Ip.Host.Ipv6PmtuAfterTooBig

#rfc_requirement "RFC 8201" "§5 s7"
  "- What must transport and higher layers do?" => not_applicable "RFC 8201 §5: a heading of the list of implementation questions ('- What must transport and higher layers do?'); places no requirement"

#rfc_requirement "RFC 8201" "§5.2 s1"
  "Ideally, a PMTU value should be associated with a specific path traversed by packets exchanged between the source and destination nodes." => not_applicable "RFC 8201 §5.2: states an ideal the next sentences set aside ('Ideally, a PMTU value should be associated with a specific path ... Rather, a node must associate a PMTU value with some local representation of a path'); the requirement is §5.2 s3"

#rfc_requirement "RFC 8201" "§5.2 s3"
  "Rather, a node must associate a PMTU value with some local representation of a path." => stated FictionetSpec.Ip.Host.HostConfig.Valid.pmtuPath6 FictionetSpec.Ip.Host.TooBigReceived6

#rfc_requirement "RFC 8201" "§5.2 s5"
  "For nodes with multiple interfaces, Path MTU information should be maintained for each IPv6 link." => not_applicable "RFC 8201 §5.2: applies 'For nodes with multiple interfaces'; this host has one interface (FictionetSpec.Ip.Host.HostConfig)"

#rfc_requirement "RFC 8201" "§5.2 s7"
  "The local representation of the \"path\" to a multicast destination must represent a potentially large set of paths." => stated FictionetSpec.Ip.Host.TooBigReceived6

-- partial: the path of a quoted packet is read from its IPv6 Destination Address field (rfc-form key6); a Routing header in the quote is not used to find the final destination
#rfc_requirement "RFC 8201" "§5.2 s23"
  "Note: if the original packet contained a Routing header, the Routing header should be used to determine the location of the destination address within the original packet." => missing

-- partial: Udp.Host.IcmpAllowed passes a Packet Too Big to the port that sent the quoted datagram; telling every other packetization layer instance on the path is not stated (cold audit 2 rows 16 and 17; Codex msg472)
#rfc_requirement "RFC 8201" "§5.2 s28"
  "The packetization layers must be notified about decreases in the PMTU." => missing

-- partial: Udp.Host.IcmpAllowed passes a Packet Too Big to the port that sent the quoted datagram; telling every other packetization layer instance on the path is not stated (cold audit 2 rows 16 and 17; Codex msg472)
#rfc_requirement "RFC 8201" "§5.2 s29"
  "Any packetization layer instance (for example, a TCP connection) that is actively using the path must be notified if the PMTU estimate is decreased." => missing

-- partial: no rule tells TCP about a Packet Too Big that quotes a UDP packet (cold audit 2 row 17; Codex msg472)
#rfc_requirement "RFC 8201" "§5.2 s30"
  "Note: even if the Packet Too Big message contains an Original Packet Header that refers to a UDP packet, the TCP layer must be notified if any of its connections use the given path." => missing

#rfc_requirement "RFC 8201" "§5.2 s31"
  "Also, the instance that sent the packet that elicited the Packet Too Big message should be notified that its packet has been dropped, even if the PMTU estimate has not changed, so that it may retransmit the dropped data." => stated Udp.Host.IcmpAllowed FictionetSpec.Ip.Host.RecvIcmp6

#rfc_requirement "RFC 8201" "§5.2 s33"
  "In this approach, when an attempt is made to SEND a packet that is larger than the PMTU estimate, the SEND function should fail and return a suitable error indication." => stated FictionetSpec.Ip.Host.SendResultUp6 FictionetSpec.Ip.Host.Ipv6DontFragmentHonored

-- partial: the immediate notice to the sender of the quoted packet is Udp.Host.IcmpAllowed; the deferred notice to other instances (a failing SEND) is SendResultUp6, but GET_MAXSIZES and other instances on the path are not tied to the lowered estimate (cold audit 2 row 16; Codex msg472)
#rfc_requirement "RFC 8201" "§5.2 s37"
  "The latter should be done as soon as practical (i.e., asynchronously from the point of view of the packetization layer instance), while the former may be delayed until a packetization layer instance wants to create a packet." => missing

-- partial: FictionetSpec.Ip.Host.PmtuRaised permits raising an estimate (aging) under IncreaseAllowed; no rule recommends doing it
#rfc_requirement "RFC 8201" "§5.3 s5"
  "No such mechanism exists for realizing that a stale PMTU value is too small, so an implementation should \"age\" cached values." => missing

-- partial: FictionetSpec.Ip.Host.PmtuRaised permits a probe-driven increase under IncreaseAllowed; no rule recommends probing after about 10 minutes
#rfc_requirement "RFC 8201" "§5.3 s6"
  "When a PMTU value has not been decreased for a while (on the order of 10 minutes), it should probe to find if a larger PMTU is supported." => missing

#rfc_requirement "RFC 8201" "§5.3 s7"
  "Note: an implementation should provide a means for changing the timeout duration, including setting it to \"infinity\"." => missing

#rfc_requirement "RFC 8201" "§5.3 s8"
  "For example, nodes attached to a link with a large MTU that is then attached to the rest of the Internet via a link with a small MTU are never going to discover a new non-local PMTU, so they should not have to put up with dropped packets every 10 minutes." => not_applicable "RFC 8201 §5.3: the reason for the timeout setting of §5.3 s7 ('so they should not have to put up with dropped packets every 10 minutes'); places no separate requirement"

#rfc_requirement "RFC 8201" "§5.4 s1"
  "A packetization layer (e.g., TCP) must use the PMTU for the path(s) in use by a connection; it should not send segments that would result in packets larger than the PMTU, except to probe during PMTU Discovery (this probe packet must not be fragmented to the PMTU)." => stated TcpProtoSpec.PathMtuSendOk

-- partial: TCP's send MSS is rfc/tcp's (RFC 9293 3.7.1, [CLAUDE-sweep-tcp]); not mapped in this IP map
#rfc_requirement "RFC 8201" "§5.4 s5"
  "A TCP implementation must also store the Maximum Segment Size (MSS) value received from its peer, which represents the EMTU_R, the largest packet that can be reassembled by the receiver, and must not send any segment larger than this MSS, regardless of the PMTU." => missing

-- partial: TCP retransmission size after a PMTU decrease is rfc/tcp's (Codex msg472, TCP PMTU from PTB)
#rfc_requirement "RFC 8201" "§5.4 s14"
  "The packet size used in the retransmission should be no larger than the new PMTU." => missing

-- partial: TCP congestion response to a lost probe is rfc/tcp's; not mapped in this IP map
#rfc_requirement "RFC 8201" "§5.4 s19"
  "A loss caused by a PMTU probe indicated by the reception of a Packet Too Big message must not be considered as a congestion notification, and hence the congestion window may not change." => missing

#rfc_requirement "RFC 8201" "§5.5 s4"
  "Subsequent segments, when transmitted for the first time, should be no larger than allowed by the Path MTU." => stated TcpProtoSpec.PathMtuSendOk

#rfc_requirement "RFC 8201" "§5.5 s6"
  "Since then, [RFC7530] states that the supported transport layer between NFS and IP must be an IETF standardized transport protocol that is specified to avoid network congestion; such transports include TCP, Stream Control Transmission Protocol (SCTP) [RFC4960], and the Datagram Congestion Control Protocol (DCCP) [RFC4340]." => not_applicable "RFC 8201 §5.5: reports what RFC 7530 requires of NFS ('[RFC7530] states that the supported transport layer between NFS and IP must be ...'); a requirement on NFS, not on IP"

#rfc_requirement "RFC 8201" "§5.6 s6"
  "The implementation should also provide a way to change the timeout period for aging stale PMTU information." => missing

#rfc_requirement "RFC 8201" "§6 s3"
  "In response, the victim node should never set its PMTU estimate below the IPv6 minimum link MTU." => stated FictionetSpec.Ip.Host.Ipv6PmtuAfterTooBig

#rfc_requirement "RFC 8201" "§6 s8"
  "A node, however, must not raise its estimate of the PMTU based on a Packet Too Big message, so it should not be vulnerable to this attack." => stated FictionetSpec.Ip.Host.Ipv6PmtuAfterTooBig

#rfc_requirement "RFC 8201" "§B s8"
  "o Added clarification in Section 4, \"Protocol Requirements\", that nodes should validate the payload of ICMP PTB messages per RFC 4443, and that nodes should detect decreases in PMTU as fast as possible." => not_applicable "RFC 8201 Appendix B: a list of changes from RFC 1981 ('Added clarification in Section 4 ...'); the requirements are §4's, mapped there"

#rfc_requirement "RFC 8201" "§B s11"
  "o Added clarification in Section 5.2, \"Storing PMTU Information\", that for nodes with multiple interfaces, Path MTU information should be stored for each link." => not_applicable "RFC 8201 Appendix B: a list of changes from RFC 1981 ('Added clarification in Section 5.2 ...'); the requirement is §5.2 s5's, mapped there"

#rfc_requirements "RFC 8201"
