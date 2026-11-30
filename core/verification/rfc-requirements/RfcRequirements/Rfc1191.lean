import RfcRequirements.Command
import Ip.Facts.ProtoSpec
import Ip.Facts.HostRules
import Ip.Facts.HostPaths
import TcpProtoSpec.Endpoint

/-! # RFC 1191

IPv4 Path MTU Discovery: every sentence with an upper-case MUST, SHALL or SHOULD.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc1191.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 1191" "rfc1191.txt" "upper"

#rfc_requirement "RFC 1191" "§3 s1"
  "When a host receives a Datagram Too Big message, it MUST reduce its estimate of the PMTU for the relevant path, based on the value of the Next-Hop MTU field in the message (see section 4)." => stated FictionetSpec.Ip.Host.TooBigReceived4 FictionetSpec.Ip.Host.Ipv4PmtuAfterTooBig

#rfc_requirement "RFC 1191" "§3 s3"
  "We do require that after receiving a Datagram Too Big message, a host MUST attempt to avoid eliciting more such messages in the near future." => stated FictionetSpec.Ip.Host.Ipv4Send FictionetSpec.Ip.Host.TooBigReceived4

#rfc_requirement "RFC 1191" "§3 s5"
  "Clearly, the former strategy may continue to elicit Datagram Too Big messages for a while, but since each of these messages (and the dropped datagrams they respond to) consume Internet resources, the host MUST force the PMTU Discovery process to converge." => stated FictionetSpec.Ip.Host.HostConfig.Valid.oldMtuDescends FictionetSpec.Ip.Host.TooBigReceived4

#rfc_requirement "RFC 1191" "§3 s6"
  "Hosts using PMTU Discovery MUST detect decreases in Path MTU as fast as possible." => stated FictionetSpec.Ip.Host.TooBigReceived4

#rfc_requirement "RFC 1191" "§3 s7"
  "Hosts MAY detect increases in Path MTU, but because doing so requires sending datagrams larger than the current estimated PMTU, and because the likelihood is that the PMTU will not have increased, this MUST be done at infrequent intervals." => stated FictionetSpec.Ip.Host.Ipv4PmtuIncreaseAllowed FictionetSpec.Ip.Host.IncreaseAllowed FictionetSpec.Ip.Host.PmtuRaised FictionetSpec.Ip.Host.Ipv4Send

#rfc_requirement "RFC 1191" "§3 s8"
  "An attempt to detect an increase (by sending a datagram larger than the current estimate) MUST NOT be done less than 5 minutes after a Datagram Too Big message has been received for the given destination, or less than 1 minute after a previous, successful attempted increase." => stated FictionetSpec.Ip.Host.Ipv4PmtuIncreaseAllowed FictionetSpec.Ip.Host.IncreaseAllowed FictionetSpec.Ip.Host.PmtuRaised FictionetSpec.Ip.Host.Ipv4Send

#rfc_requirement "RFC 1191" "§3 s10"
  "Hosts MUST be able to deal with Datagram Too Big messages that do not include the next-hop MTU, since it is not feasible to upgrade all the routers in the Internet in any finite time." => stated FictionetSpec.Ip.Host.TooBigReceived4 FictionetSpec.Ip.Host.HostConfig.Valid.oldMtuDescends

#rfc_requirement "RFC 1191" "§3 s15"
  "A host MUST never reduce its estimate of the Path MTU below 68 octets." => stated FictionetSpec.Ip.Host.Ipv4PmtuAfterTooBig

#rfc_requirement "RFC 1191" "§3 s16"
  "A host MUST not increase its estimate of the Path MTU in response to the contents of a Datagram Too Big message." => stated FictionetSpec.Ip.Host.Ipv4PmtuAfterTooBig

-- partial: the MSS a TCP sends is TCP's rule (rfc/tcp, RFC 9293 3.7.1); no rule forbids lowering it to 576 for an off-net peer
#rfc_requirement "RFC 1191" "§3.1 s11"
  "Moreover, doing this prevents PMTU Discovery from discovering PMTUs larger than 576, so hosts SHOULD no longer lower the value they send Mogul & Deering [page 5]" => missing

#rfc_requirement "RFC 1191" "§4 s2"
  "To support the Path MTU Discovery technique specified in this memo, the router MUST include the MTU of that next-hop network in the low-order 16 bits of the ICMP header field that is labelled \"unused\" in the ICMP specification [7]." => stated FictionetSpec.Ip.Icmp4ErrorFor FictionetSpec.Ip.Ipv4IncompleteRouteAllowed

#rfc_requirement "RFC 1191" "§4 s3"
  "The high-order 16 bits remain unused, and MUST be set to zero." => stated FictionetSpec.Ip.Icmp4Encodes

-- TcpProtoSpec.RetransmitTimingOk: a retransmission needs loss evidence, one RTO with a timer expiry, or the response to a path-MTU reduction below the size of its last transmission; a confirmed increase (Event.pathMtuConfirmed) is none of these
#rfc_requirement "RFC 1191" "§6.3 s11"
  "An upper layer MUST not retransmit datagrams in response to an increase in the PMTU estimate, since this increase never comes in response to an indication of a dropped datagram." => stated TcpProtoSpec.RetransmitTimingOk

-- TcpProtoSpec.RetransmitTimingOk: an immediate retransmission answers a path-MTU reduction (IP's validated Datagram Too Big for this connection) only when it is below the size the position was last sent at, so a second notice of the same size allows no second one (cold audit row 8)
#rfc_requirement "RFC 1191" "§6.4 s12"
  "Note: One MUST not retransmit in response to every Datagram Too Big message, since a burst of several oversized segments will give rise to several such messages and hence several retransmissions of the same data." => stated TcpProtoSpec.RetransmitTimingOk

#rfc_requirements "RFC 1191"
