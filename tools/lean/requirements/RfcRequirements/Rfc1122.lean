import RfcRequirements.Command
import Ip.Facts.HostPaths
import Ip.Facts.HostRules
import Ip.Facts.ProtoSpec
import Ip.Facts.Transport
import Link.Facts.HostRules
import Link.Facts.NdHost
import Link.Facts.Core
import Sockets.Spec.Core
import TcpProtoSpec
import TcpProtoSpec.Endpoint
import Udp.Facts.HostSpec
import Udp.Facts.ProtoSpec

/-! # RFC 1122

Host requirements: the rows of the summary tables of sections 2.5 (link), 3.5 (IP), 4.1.5 (UDP) and 4.2.5 (TCP) marked MUST, SHOULD, SHOULD NOT or MUST NOT.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc1122.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 1122" "rfc1122.txt" "table" "2.5" "3.5" "4.1.5" "4.2.5"

#rfc_requirement "RFC 1122" "table 2.5 row 3"
  "Send Trailers by default without negotiation |2.3.1 | | | | |x|" => stated Link.Eth.SendsIpv4 Link.Eth.Ipv4Encodes

-- partial: Link.Arp.FlushOk states that at least one flush mechanism (timeout, unicast poll, link-layer or higher-layer advice) is provided; no rule states the effect of any mechanism on the translation table, that an out-of-date entry is removed
#rfc_requirement "RFC 1122" "table 2.5 row 5"
  "Flush out-of-date ARP cache entries |2.3.2.1|x| | | | |" => missing

#rfc_requirement "RFC 1122" "table 2.5 row 6"
  "Prevent ARP floods |2.3.2.1|x| | | | |" => stated Link.Arp.RequestSpacing

-- partial: Link.Arp.FlushOk admits a timeout mechanism with any positive value; no rule states that the timeout value can be configured
#rfc_requirement "RFC 1122" "table 2.5 row 7"
  "Cache timeout configurable |2.3.2.1| |x| | | |" => missing

-- partial: Link.Nd.Host.QueueCapacity requires a queue of at least one (Link.Arp.saveLatest is a function, not a rule); no rule states that the IPv4/ARP send path saves the latest packet (Link.Eth.SendsIpv4 lets it be thrown away) or transmits it once resolved
#rfc_requirement "RFC 1122" "table 2.5 row 8"
  "Save at least one (latest) unresolved pkt |2.3.2.2| |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 2.5 row 11"
  "Send & receive RFC-894 encapsulation |2.3.3 |x| | | | |" => stated Link.Eth.SendsIpv4 Link.Eth.Ipv4Encodes Link.Eth.HandsUpClient

#rfc_requirement "RFC 1122" "table 2.5 row 12"
  "Receive RFC-1042 encapsulation |2.3.3 | |x| | | |" => stated Link.Eth.HandsUpRecommended

#rfc_requirement "RFC 1122" "table 2.5 row 14"
  "Then config. sw. to select, RFC-894 dflt |2.3.3 |x| | | | |" => not_applicable "RFC 1122 §2.3.3: the switch is required of 'An Internet host that implements sending both the RFC-894 and the RFC-1042 encapsulations'; sending RFC-1042 is a MAY ('MAY be able to send packets using RFC-1042 encapsulation') and this stack sends RFC-894 only (Link.Eth.SendsIpv4; LinkWireSpec Scope)"

#rfc_requirement "RFC 1122" "table 2.5 row 15"
  "Send K1=6 encapsulation |2.3.3 | | | | |x|" => stated Link.Eth.SendsIpv4 Link.Eth.Ipv4Encodes Link.Arp.EthFrameFor Link.Nd.EthFrameOk

#rfc_requirement "RFC 1122" "table 2.5 row 16"
  "Use ARP on Ethernet and IEEE 802 nets |2.3.3 |x| | | | |" => stated Link.Eth.SendsIpv4 Link.Arp.Resolves

#rfc_requirement "RFC 1122" "table 2.5 row 17"
  "Link layer report b'casts to IP layer |2.4 |x| | | | |" => stated Link.Eth.HandsUpClient Link.Eth.HandsUp

#rfc_requirement "RFC 1122" "table 2.5 row 18"
  "IP layer pass TOS to link layer |2.4 |x| | | | |" => stated Link.Eth.SendsIpv4

#rfc_requirement "RFC 1122" "table 2.5 row 19"
  "No ARP cache entry treated as Dest. Unreach. |2.4 | | | | |x|" => stated Link.Eth.SendsIpv4

#rfc_requirement "RFC 1122" "table 3.5 row 2"
  "Implement IP and ICMP |3.1 |x| | | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 3"
  "Handle remote multihoming in application layer |3.1 |x| | | | |" => not_applicable "RFC 1122 §3.1: 'At present, remote multihoming MUST be handled at the application layer, as discussed in the companion RFC [INTRO:1]'; a requirement on the application layer, not on the IP layer implementation"

-- partial: FictionetSpec.Ip.Ipv4IncompleteRouteAllowed (with Ipv4TtlForward, Ipv4ForwardedOptions) states the gateway TTL and option rules for a host forwarding a source-routed datagram; meeting the rest of the gateway requirements RFC [INTRO:2] is not stated
#rfc_requirement "RFC 1122" "table 3.5 row 5"
  "Meet gateway specs if forward datagrams |3.1 |x| | | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 6"
  "Configuration switch for embedded gateway |3.1 |x| | | | |1" => not_applicable "RFC 1122 §3.1: 'An Internet host that includes embedded gateway code MUST have a configuration switch'; table footnote (1) 'Only if feature is implemented'; this stack is a host without embedded gateway code (its IPv4 spec forwards only source-routed datagrams, which §3.1 excludes from gateway mode: 'unless it is source-routed')"

#rfc_requirement "RFC 1122" "table 3.5 row 7"
  "Config switch default to non-gateway |3.1 |x| | | | |1" => not_applicable "RFC 1122 §3.1: the embedded gateway switch 'MUST default to the non-gateway mode'; table footnote (1) 'Only if feature is implemented'; this stack is a host without embedded gateway code (its IPv4 spec forwards only source-routed datagrams, which §3.1 excludes from gateway mode)"

#rfc_requirement "RFC 1122" "table 3.5 row 8"
  "Auto-config based on number of interfaces |3.1 | | | | |x|1" => not_applicable "RFC 1122 §3.1: 'The host software MUST NOT automatically move into gateway mode if the host has more than one interface'; table footnote (1) 'Only if feature is implemented'; this stack is a host without embedded gateway code and has one interface (HostConfig)"

#rfc_requirement "RFC 1122" "table 3.5 row 9"
  "Able to log discarded datagrams |3.1 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 10"
  "Record in counter |3.1 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 11"
  "Silently discard Version != 4 |3.2.1.1 |x| | | | |" => stated FictionetSpec.Ip.Ipv4MustReject FictionetSpec.Ip.Ipv4Error.AllowedReport FictionetSpec.Ip.Icmp4ErrorResponse

#rfc_requirement "RFC 1122" "table 3.5 row 12"
  "Verify IP checksum, silently discard bad dgram |3.2.1.2 |x| | | | |" => stated FictionetSpec.Ip.Ipv4MustReject FictionetSpec.Ip.Ipv4Error.AllowedReport FictionetSpec.Ip.Icmp4ErrorResponse

#rfc_requirement "RFC 1122" "table 3.5 row 13"
  "Subnet addressing (RFC-950) |3.2.1.3 |x| | | | |" => stated FictionetSpec.Ip.Host.sameNet4 FictionetSpec.Ip.Host.connected4 FictionetSpec.Ip.Ipv4DestinedForHost

#rfc_requirement "RFC 1122" "table 3.5 row 14"
  "Src address must be host's own IP address |3.2.1.3 |x| | | | |" => stated FictionetSpec.Ip.Ipv4HostMaySend

-- note: FictionetSpec.Ip.Host.Recv4 and Ipv4HostDelivery pass up only a datagram destined for the host; Icmp4ErrorFor's Protocol and Port Unreachable require Ipv4HostAccepts. Icmp4ErrorResponse alone admits other codes, but the whole host (core/verification/rfc-form RfcFormIpHost.Step) originates IPv4 errors only for a handed-back accepted datagram (handBack4) and for the reassembly timeout of fragments addressed to it (expireReasm4, Addressed4), so the discard is silent
#rfc_requirement "RFC 1122" "table 3.5 row 15"
  "Silently discard datagram with bad dest addr |3.2.1.3 |x| | | | |" => stated FictionetSpec.Ip.Host.Recv4 FictionetSpec.Ip.Ipv4HostDelivery FictionetSpec.Ip.Icmp4ErrorFor

#rfc_requirement "RFC 1122" "table 3.5 row 16"
  "Silently discard datagram with bad src addr |3.2.1.3 |x| | | | |" => stated FictionetSpec.Ip.Ipv4HostDelivery FictionetSpec.Ip.Ipv4SourceInvalid FictionetSpec.Ip.Icmp4ErrorForbidden

#rfc_requirement "RFC 1122" "table 3.5 row 17"
  "Support reassembly |3.2.1.4 |x| | | | |" => stated FictionetSpec.Ip.Ipv4TimedReassemblyContract

#rfc_requirement "RFC 1122" "table 3.5 row 19"
  "Allow transport layer to set TOS |3.2.1.6 |x| | | | |" => stated FictionetSpec.Ip.Host.Ipv4Built

#rfc_requirement "RFC 1122" "table 3.5 row 20"
  "Pass received TOS up to transport layer |3.2.1.6 | |x| | | |" => stated FictionetSpec.Ip.Host.Recv4

#rfc_requirement "RFC 1122" "table 3.5 row 21"
  "Use RFC-795 link-layer mappings for TOS |3.2.1.6 | | | |x| |" => stated Link.Eth.SendsIpv4

#rfc_requirement "RFC 1122" "table 3.5 row 22"
  "Send packet with TTL of 0 |3.2.1.7 | | | | |x|" => stated FictionetSpec.Ip.Ipv4HostMaySend

#rfc_requirement "RFC 1122" "table 3.5 row 23"
  "Discard received packets with TTL < 2 |3.2.1.7 | | | | |x|" => stated FictionetSpec.Ip.Ipv4HostDelivery FictionetSpec.Ip.Host.Recv4

#rfc_requirement "RFC 1122" "table 3.5 row 24"
  "Allow transport layer to set TTL |3.2.1.7 |x| | | | |" => stated FictionetSpec.Ip.Host.Ipv4Built

#rfc_requirement "RFC 1122" "table 3.5 row 25"
  "Fixed TTL is configurable |3.2.1.7 |x| | | | |" => stated FictionetSpec.Ip.Host.DefaultTtlSet FictionetSpec.Ip.Host.Ipv4Built

#rfc_requirement "RFC 1122" "table 3.5 row 26"
  "Allow transport layer to send IP options |3.2.1.8 |x| | | | |" => stated FictionetSpec.Ip.Host.Ipv4Built

#rfc_requirement "RFC 1122" "table 3.5 row 27"
  "Pass all IP options rcvd to higher layer |3.2.1.8 |x| | | | |" => stated FictionetSpec.Ip.Host.Recv4

#rfc_requirement "RFC 1122" "table 3.5 row 28"
  "IP layer silently ignore unknown options |3.2.1.8 |x| | | | |" => stated FictionetSpec.Ip.Ipv4OptionsError FictionetSpec.Ip.Ipv4ReceiverContract

#rfc_requirement "RFC 1122" "table 3.5 row 30"
  "Send Stream Identifier option |3.2.1.8b| | | |x| |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 31"
  "Silently ignore Stream Identifer option |3.2.1.8b|x| | | | |" => stated FictionetSpec.Ip.Ipv4OptionsError FictionetSpec.Ip.Ipv4ReceiverContract

#rfc_requirement "RFC 1122" "table 3.5 row 34"
  "Originate & terminate Source Route options |3.2.1.8c|x| | | | |" => stated FictionetSpec.Ip.Host.Ipv4Built FictionetSpec.Ip.OriginatedSourceRoute FictionetSpec.Ip.Ipv4HostAccepts

#rfc_requirement "RFC 1122" "table 3.5 row 35"
  "Datagram with completed SR passed up to TL |3.2.1.8c|x| | | | |" => stated FictionetSpec.Ip.Host.Recv4 FictionetSpec.Ip.Ipv4HostAccepts

#rfc_requirement "RFC 1122" "table 3.5 row 36"
  "Build correct (non-redundant) return route |3.2.1.8c|x| | | | |" => stated FictionetSpec.Ip.ReturnSourceRoute

#rfc_requirement "RFC 1122" "table 3.5 row 37"
  "Send multiple SR options in one header |3.2.1.8c| | | | |x|" => stated FictionetSpec.Ip.Ipv4Encodes FictionetSpec.Ip.Ipv4OptionsError

#rfc_requirement "RFC 1122" "table 3.5 row 38"
  "Silently discard ICMP msg with unknown type |3.2.2 |x| | | | |" => stated FictionetSpec.Ip.Icmp4AllowedAction

#rfc_requirement "RFC 1122" "table 3.5 row 40"
  "Included octets same as received |3.2.2 |x| | | | |" => stated FictionetSpec.Ip.Icmp4Quote FictionetSpec.Ip.Icmp4ErrorResponse

#rfc_requirement "RFC 1122" "table 3.5 row 41"
  "Demux ICMP Error to transport protocol |3.2.2 |x| | | | |" => stated FictionetSpec.Ip.Icmp4AllowedAction FictionetSpec.Ip.Host.RecvIcmp4

#rfc_requirement "RFC 1122" "table 3.5 row 42"
  "Send ICMP error message with TOS=0 |3.2.2 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 43"
  "- ICMP error msg |3.2.2 | | | | |x|" => stated FictionetSpec.Ip.Icmp4ErrorForbidden FictionetSpec.Ip.Icmp4ErrorResponse

#rfc_requirement "RFC 1122" "table 3.5 row 44"
  "- IP b'cast or IP m'cast |3.2.2 | | | | |x|" => stated FictionetSpec.Ip.Icmp4ErrorForbidden FictionetSpec.Ip.Icmp4ErrorResponse

#rfc_requirement "RFC 1122" "table 3.5 row 45"
  "- Link-layer b'cast |3.2.2 | | | | |x|" => stated FictionetSpec.Ip.Icmp4ErrorForbidden FictionetSpec.Ip.Icmp4ErrorResponse

#rfc_requirement "RFC 1122" "table 3.5 row 46"
  "- Non-initial fragment |3.2.2 | | | | |x|" => stated FictionetSpec.Ip.Icmp4ErrorForbidden FictionetSpec.Ip.Icmp4ErrorResponse

#rfc_requirement "RFC 1122" "table 3.5 row 47"
  "- Datagram with non-unique src address |3.2.2 | | | | |x|" => stated FictionetSpec.Ip.Icmp4ErrorForbidden FictionetSpec.Ip.Icmp4ErrorResponse

-- partial: FictionetSpec.Ip.Ipv4ReassemblyTimeoutReport requires the reassembly-timeout Time Exceeded; Ipv4Error.AllowedReport and Icmp4ErrorFor only permit the other errors (Parameter Problem, Destination Unreachable), so returning them on detection of an error is not required
#rfc_requirement "RFC 1122" "table 3.5 row 48"
  "Return ICMP error msgs (when not prohibited) |3.3.8 |x| | | | |" => missing

-- partial: Udp.Host.ArrivalRecommended states code 3 for UDP (UDP asks IP for Port Unreachable when no port takes a datagram); FictionetSpec.Ip.Icmp4ErrorFor only permits code 2, no rule requires Protocol Unreachable for an unsupported transport protocol
#rfc_requirement "RFC 1122" "table 3.5 row 49"
  "Generate Dest Unreachable (code 2/3) |3.2.2.1 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 50"
  "Pass ICMP Dest Unreachable to higher layer |3.2.2.1 |x| | | | |" => stated FictionetSpec.Ip.Icmp4AllowedAction FictionetSpec.Ip.Host.RecvIcmp4

-- partial: TcpProtoSpec.IcmpOk states TCP reporting soft errors to the user and Udp.Host.IcmpAllowed UDP passing errors up; no rule states the transport acting on hard errors (RFC 1122 4.2.3.9: Destination Unreachable codes 2-4 SHOULD abort the connection; AbortCloseOk only permits it)
#rfc_requirement "RFC 1122" "table 3.5 row 51"
  "Higher layer act on Dest Unreach |3.2.2.1 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 52"
  "Interpret Dest Unreach as only hint |3.2.2.1 |x| | | | |" => stated FictionetSpec.Ip.Host.UnreachableReceived4 TcpProtoSpec.IcmpOk

#rfc_requirement "RFC 1122" "table 3.5 row 53"
  "Host send Redirect |3.2.2.2 | | | |x| |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 54"
  "Update route cache when recv Redirect |3.2.2.2 |x| | | | |" => stated FictionetSpec.Ip.Host.RedirectReceived4 FictionetSpec.Ip.Host.Redirected

#rfc_requirement "RFC 1122" "table 3.5 row 55"
  "Handle both Host and Net Redirects |3.2.2.2 |x| | | | |" => stated FictionetSpec.Ip.Icmp4AllowedAction FictionetSpec.Ip.Host.RedirectReceived4

#rfc_requirement "RFC 1122" "table 3.5 row 56"
  "Discard illegal Redirect |3.2.2.2 | |x| | | |" => stated FictionetSpec.Ip.Host.RedirectDiscardsUnacceptable FictionetSpec.Ip.Host.RedirectAcceptable4

#rfc_requirement "RFC 1122" "table 3.5 row 58"
  "Pass Source Quench to higher layer |3.2.2.3 |x| | | | |" => not_applicable "RFC 6633 (Updates: 1122) §3 replaces this rule: 'If a Source Quench message is received, the IP layer MAY silently discard it', and §8: 'Hosts ... MUST silently discard received ICMP Source Quench packets'; the RFC 1122 3.2.2.3 report requirement no longer applies"

#rfc_requirement "RFC 1122" "table 3.5 row 59"
  "Higher layer act on Source Quench |3.2.2.3 | |x| | | |" => not_applicable "RFC 6633 (Updates: 1122) §3: 'TCP MUST silently discard any received ICMP Source Quench messages', §5 the same for UDP, §6: 'If a Source Quench message is received by any other transport-protocol instance, it MUST be silently ignored'; the RFC 1122 3.2.2.3 response requirement no longer applies"

#rfc_requirement "RFC 1122" "table 3.5 row 60"
  "Time Exceeded: pass to higher layer |3.2.2.4 |x| | | | |" => stated FictionetSpec.Ip.Icmp4AllowedAction FictionetSpec.Ip.Host.RecvIcmp4

-- partial: FictionetSpec.Ip.Ipv4Error.AllowedReport and Icmp4ErrorFor (headerError) define the Parameter Problem a host may send; no rule requires (recommends) sending it: silence is equally allowed
#rfc_requirement "RFC 1122" "table 3.5 row 61"
  "Send Parameter Problem messages |3.2.2.5 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 62"
  "Pass Parameter Problem to higher layer |3.2.2.5 |x| | | | |" => stated FictionetSpec.Ip.Icmp4AllowedAction FictionetSpec.Ip.Host.RecvIcmp4

#rfc_requirement "RFC 1122" "table 3.5 row 64"
  "Echo server and Echo client |3.2.2.6 |x| | | | |" => stated FictionetSpec.Ip.Icmp4AllowedAction FictionetSpec.Ip.EchoReplyFor

-- partial: FictionetSpec.Ip.Icmp4AllowedAction passes Echo Reply to the ICMP user interface; no rule states an application-layer interface for sending an Echo Request
#rfc_requirement "RFC 1122" "table 3.5 row 65"
  "Echo client |3.2.2.6 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 68"
  "Use specific-dest addr as Echo Reply src |3.2.2.6 |x| | | | |" => stated FictionetSpec.Ip.EchoReplyFor FictionetSpec.Ip.Icmp4AllowedAction

#rfc_requirement "RFC 1122" "table 3.5 row 69"
  "Send same data in Echo Reply |3.2.2.6 |x| | | | |" => stated FictionetSpec.Ip.EchoReplyFor

#rfc_requirement "RFC 1122" "table 3.5 row 70"
  "Pass Echo Reply to higher layer |3.2.2.6 |x| | | | |" => stated FictionetSpec.Ip.Icmp4AllowedAction

#rfc_requirement "RFC 1122" "table 3.5 row 71"
  "Reflect Record Route, Time Stamp options |3.2.2.6 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 72"
  "Reverse and reflect Source Route option |3.2.2.6 |x| | | | |" => stated FictionetSpec.Ip.ReturnRouteRule FictionetSpec.Ip.EchoReplyFor

#rfc_requirement "RFC 1122" "table 3.5 row 73"
  "ICMP Information Request or Reply: |3.2.2.7 | | | |x| |" => stated FictionetSpec.Ip.Host.ValidIcmp

#rfc_requirement "RFC 1122" "table 3.5 row 75"
  "Minimize delay variability |3.2.2.8 | |x| | | |1" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 78"
  "Use specific-dest addr as TS Reply src |3.2.2.8 |x| | | | |1" => stated FictionetSpec.Ip.TimestampReplyFor FictionetSpec.Ip.Icmp4AllowedAction

#rfc_requirement "RFC 1122" "table 3.5 row 79"
  "Reflect Record Route, Time Stamp options |3.2.2.6 | |x| | | |1" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 80"
  "Reverse and reflect Source Route option |3.2.2.8 |x| | | | |1" => stated FictionetSpec.Ip.ReturnRouteRule FictionetSpec.Ip.TimestampReplyFor

#rfc_requirement "RFC 1122" "table 3.5 row 81"
  "Pass Timestamp Reply to higher layer |3.2.2.8 |x| | | | |1" => stated FictionetSpec.Ip.Icmp4AllowedAction

#rfc_requirement "RFC 1122" "table 3.5 row 82"
  "Obey rules for \"standard value\" |3.2.2.8 |x| | | | |1" => stated FictionetSpec.Ip.StandardTimestamp FictionetSpec.Ip.StandardTime FictionetSpec.Ip.TimestampReplyFor

#rfc_requirement "RFC 1122" "table 3.5 row 83"
  "Addr Mask source configurable |3.2.2.9 |x| | | | |" => missing

-- partial: FictionetSpec.Ip.Host.sameNet4 uses the configured masks of each local address (HostConfig.masks4, a data field); no rule states setting the mask by static configuration
#rfc_requirement "RFC 1122" "table 3.5 row 84"
  "Support static configuration of addr mask |3.2.2.9 |x| | | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 87"
  "Retransmit Addr Mask Req if no Reply |3.2.2.9 |x| | | | |3" => not_applicable "RFC 1122 §3.2.2.9: applies 'When method (3), the use of Address Mask messages, is enabled', a MAY; table footnote (3) 'Only if feature is implemented and is configured on'; this stack does not have method (3) (rfc/ip: Address Mask types 17 and 18 are not in its message list and decode as unknown)"

#rfc_requirement "RFC 1122" "table 3.5 row 88"
  "Assume default mask if no Reply |3.2.2.9 | |x| | | |3" => not_applicable "RFC 1122 §3.2.2.9 (b): applies 'When method (3), the use of Address Mask messages, is enabled', a MAY; table footnote (3) 'Only if feature is implemented and is configured on'; this stack does not have method (3) (rfc/ip: Address Mask types 17 and 18 decode as unknown)"

#rfc_requirement "RFC 1122" "table 3.5 row 89"
  "Update address mask from first Reply only |3.2.2.9 |x| | | | |3" => not_applicable "RFC 1122 §3.2.2.9 (c): applies 'When method (3), the use of Address Mask messages, is enabled', a MAY; table footnote (3) 'Only if feature is implemented and is configured on'; this stack does not have method (3) (rfc/ip: Address Mask types 17 and 18 decode as unknown)"

#rfc_requirement "RFC 1122" "table 3.5 row 90"
  "Reasonableness check on Addr Mask |3.2.2.9 | |x| | | |" => missing

-- partial: FictionetSpec.Ip.Icmp4AllowedAction allows only discard for a received Address Mask Request (type 17 decodes as unknown), so no reply answers one; no rule forbids originating an Address Mask Reply otherwise
#rfc_requirement "RFC 1122" "table 3.5 row 91"
  "Send unauthorized Addr Mask Reply msgs |3.2.2.9 | | | | |x|" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 92"
  "Explicitly configured to be agent |3.2.2.9 |x| | | | |" => not_applicable "RFC 1122 §3.2.2.9: 'An authoritative agent may be a host or a gateway, but it MUST be explicitly configured as a address mask agent'; a requirement on the address mask agent role, which this stack does not have (rfc/ip has no Address Mask Reply: types 17 and 18 decode as unknown)"

#rfc_requirement "RFC 1122" "table 3.5 row 93"
  "Static config=> Addr-Mask-Authoritative flag |3.2.2.9 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 94"
  "Broadcast Addr Mask Reply when init. |3.2.2.9 |x| | | | |3" => not_applicable "RFC 1122 §3.2.2.9: 'If it is configured as an agent, the host MUST broadcast an Address Mask Reply'; a requirement on the address mask agent role, which this stack does not have (rfc/ip has no Address Mask Reply), and table footnote (3) 'Only if feature is implemented and is configured on'"

#rfc_requirement "RFC 1122" "table 3.5 row 95"
  "Use address mask in local/remote decision |3.3.1.1 |x| | | | |" => stated FictionetSpec.Ip.Host.sameNet4 FictionetSpec.Ip.Host.connected4 FictionetSpec.Ip.Host.FirstHop

#rfc_requirement "RFC 1122" "table 3.5 row 96"
  "Operate with no gateways on conn network |3.3.1.1 |x| | | | |" => stated FictionetSpec.Ip.Host.FirstHop.onLink

#rfc_requirement "RFC 1122" "table 3.5 row 97"
  "Maintain \"route cache\" of next-hop gateways |3.3.1.2 |x| | | | |" => stated FictionetSpec.Ip.Host.CacheAfterSend FictionetSpec.Ip.Host.FirstHop

#rfc_requirement "RFC 1122" "table 3.5 row 98"
  "Treat Host and Net Redirect the same |3.3.1.2 | |x| | | |" => stated FictionetSpec.Ip.Host.Redirected FictionetSpec.Ip.Host.RedirectReceived4

#rfc_requirement "RFC 1122" "table 3.5 row 99"
  "If no cache entry, use default gateway |3.3.1.2 |x| | | | |" => stated FictionetSpec.Ip.Host.FirstHop FictionetSpec.Ip.Host.CacheAfterSend

#rfc_requirement "RFC 1122" "table 3.5 row 100"
  "Support multiple default gateways |3.3.1.2 |x| | | | |" => stated FictionetSpec.Ip.Host.FirstHop FictionetSpec.Ip.Host.Replaceable

#rfc_requirement "RFC 1122" "table 3.5 row 104"
  "Include TOS in route cache |3.3.1.3 | |x| | | |" => stated FictionetSpec.Ip.Host.CacheAfterSend FictionetSpec.Ip.Host.FirstHop

#rfc_requirement "RFC 1122" "table 3.5 row 105"
  "Able to detect failure of next-hop gateway |3.3.1.4 |x| | | | |" => stated FictionetSpec.Ip.Host.AdviceReceived FictionetSpec.Ip.Host.GatewayAdvice FictionetSpec.Ip.Host.LinkFailureReceived FictionetSpec.Ip.Host.Replaceable

#rfc_requirement "RFC 1122" "table 3.5 row 106"
  "Assume route is good forever |3.3.1.4 | | | |x| |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 107"
  "Ping gateways continuously |3.3.1.4 | | | | |x|" => stated FictionetSpec.Ip.Host.GatewayPingAllowed

#rfc_requirement "RFC 1122" "table 3.5 row 108"
  "Ping only when traffic being sent |3.3.1.4 |x| | | | |" => stated FictionetSpec.Ip.Host.GatewayPingAllowed

#rfc_requirement "RFC 1122" "table 3.5 row 109"
  "Ping only when no positive indication |3.3.1.4 |x| | | | |" => stated FictionetSpec.Ip.Host.GatewayPingAllowed

#rfc_requirement "RFC 1122" "table 3.5 row 110"
  "Higher and lower layers give advice |3.3.1.4 | |x| | | |" => stated FictionetSpec.Ip.Host.AdviceReceived FictionetSpec.Ip.Host.LinkFailureReceived

#rfc_requirement "RFC 1122" "table 3.5 row 111"
  "Switch from failed default g'way to another |3.3.1.5 |x| | | | |" => stated FictionetSpec.Ip.Host.FirstHop FictionetSpec.Ip.Host.Replaceable

#rfc_requirement "RFC 1122" "table 3.5 row 112"
  "Manual method of entering config info |3.3.1.6 |x| | | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 113"
  "Able to reassemble incoming datagrams |3.3.2 |x| | | | |" => stated FictionetSpec.Ip.Ipv4TimedReassemblyContract

#rfc_requirement "RFC 1122" "table 3.5 row 114"
  "At least 576 byte datagrams |3.3.2 |x| | | | |" => stated FictionetSpec.Ip.Ipv4TimedReassemblyContract.delivers_576 FictionetSpec.Ip.Host.HostConfig.Valid.emtu4

-- partial: FictionetSpec.Ip.Host.HostConfig.Valid.emtu4 bounds the host's EMTU_R (HostConfig.emtu4, a data field); no rule states that EMTU_R is configurable or indefinite
#rfc_requirement "RFC 1122" "table 3.5 row 115"
  "EMTU_R configurable or indefinite |3.3.2 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 116"
  "Transport layer able to learn MMS_R |3.3.2 |x| | | | |" => stated FictionetSpec.Ip.Host.MaxSizes4

#rfc_requirement "RFC 1122" "table 3.5 row 117"
  "Send ICMP Time Exceeded on reassembly timeout |3.3.2 |x| | | | |" => stated FictionetSpec.Ip.Ipv4ReassemblyTimeoutReport

#rfc_requirement "RFC 1122" "table 3.5 row 118"
  "Fixed reassembly timeout value |3.3.2 | |x| | | |" => stated FictionetSpec.Ip.Ipv4ReassemblyContract FictionetSpec.Ip.Ipv4WithinTimeout

#rfc_requirement "RFC 1122" "table 3.5 row 119"
  "Pass MMS_S to higher layers |3.3.3 |x| | | | |" => stated FictionetSpec.Ip.Host.MaxSizes4

#rfc_requirement "RFC 1122" "table 3.5 row 121"
  "Else don't send bigger than MMS_S |3.3.3 |x| | | | |" => stated FictionetSpec.Ip.Host.Ipv4Send FictionetSpec.Ip.Host.MaxSizes4

#rfc_requirement "RFC 1122" "table 3.5 row 122"
  "Send max 576 to off-net destination |3.3.3 | |x| | | |" => stated FictionetSpec.Ip.Host.Ipv4OffNetSizeRecommended

-- partial: FictionetSpec.Ip.EchoReplyFor and TimestampReplyFor state it for Echo and Timestamp replies; ICMP error responses (Icmp4ErrorResponse: any own address) and other responses are not required to use the request's specific-destination address
#rfc_requirement "RFC 1122" "table 3.5 row 124"
  "Reply with same addr as spec-dest addr |3.3.4.2 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 125"
  "Allow application to choose local IP addr |3.3.4.2 |x| | | | |" => stated Udp.Host.SendAllowed TcpProtoSpec.OpenOk

-- partial: FictionetSpec.Ip.Ipv4IncompleteRouteAllowed states the TTL (Ipv4TtlForward), source route, Record Route and Timestamp (Ipv4ForwardedOptions) gateway rules for source-route forwarding; obeying all the other relevant gateway rules [INTRO:2] is not stated
#rfc_requirement "RFC 1122" "table 3.5 row 129"
  "Obey corresponding gateway rules |3.3.5 |x| | | | |1" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 130"
  "Update TTL by gateway rules |3.3.5 |x| | | | |1" => stated FictionetSpec.Ip.Ipv4IncompleteRouteAllowed FictionetSpec.Ip.Ipv4TtlForward

#rfc_requirement "RFC 1122" "table 3.5 row 131"
  "Able to generate ICMP err code 4, 5 |3.3.5 |x| | | | |1" => stated FictionetSpec.Ip.Icmp4ErrorFor FictionetSpec.Ip.Ipv4IncompleteRouteAllowed

#rfc_requirement "RFC 1122" "table 3.5 row 133"
  "Update Timestamp, Record Route options |3.3.5 |x| | | | |1" => stated FictionetSpec.Ip.Ipv4ForwardedOptions FictionetSpec.Ip.Ipv4IncompleteRouteAllowed

#rfc_requirement "RFC 1122" "table 3.5 row 134"
  "Configurable switch for non-local SRing |3.3.5 |x| | | | |1" => stated FictionetSpec.Ip.Ipv4IncompleteRouteAllowed FictionetSpec.Ip.Ipv4SourceRouteContext.nonLocalForwardingEnabled

#rfc_requirement "RFC 1122" "table 3.5 row 135"
  "Defaults to OFF |3.3.5 |x| | | | |1" => stated FictionetSpec.Ip.Ipv4SourceRouteContext.nonLocalForwardingEnabled

#rfc_requirement "RFC 1122" "table 3.5 row 136"
  "Satisfy gwy access rules for non-local SRing |3.3.5 |x| | | | |1" => missing

-- partial: FictionetSpec.Ip.Ipv4IncompleteRouteAllowed allows the code 5 on a drop and forbids it for an ICMP error datagram; no rule requires (recommends) sending it
#rfc_requirement "RFC 1122" "table 3.5 row 137"
  "If not forward, send Dest Unreach (cd 5) |3.3.5 | |x| | | |2" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 138"
  "Broadcast addr as IP source addr |3.2.1.3 | | | | |x|" => stated FictionetSpec.Ip.Ipv4HostMaySend

#rfc_requirement "RFC 1122" "table 3.5 row 139"
  "Receive 0 or -1 broadcast formats OK |3.3.6 | |x| | | |" => stated FictionetSpec.Ip.Ipv4DestinedForHost FictionetSpec.Ip.Host.broadcastTo4

#rfc_requirement "RFC 1122" "table 3.5 row 141"
  "Default to -1 broadcast |3.3.6 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 142"
  "Recognize all broadcast address formats |3.3.6 |x| | | | |" => stated FictionetSpec.Ip.Ipv4DestinedForHost FictionetSpec.Ip.Host.destined4

#rfc_requirement "RFC 1122" "table 3.5 row 143"
  "Use IP b'cast/m'cast addr in link-layer b'cast |3.3.6 |x| | | | |" => stated FictionetSpec.Ip.Ipv4HostMaySend FictionetSpec.Ip.Host.Ipv4Built

#rfc_requirement "RFC 1122" "table 3.5 row 144"
  "Silently discard link-layer-only b'cast dg's |3.3.6 | |x| | | |" => stated FictionetSpec.Ip.Host.Addressed4 FictionetSpec.Ip.Host.Recv4 FictionetSpec.Ip.Icmp4ErrorForbidden

#rfc_requirement "RFC 1122" "table 3.5 row 145"
  "Use Limited Broadcast addr for connected net |3.3.6 | |x| | | |" => missing

-- partial: FictionetSpec.Ip.Host.direct4 and Link.Eth.SendsIpv4 state sending to a group, Ipv4DestinedForHost receiving for joined groups, Link.Nd.Host.JoinsIpGroups the link joining groups IP asks for; no rule states joining and leaving groups at an upper layer's request
#rfc_requirement "RFC 1122" "table 3.5 row 146"
  "Support local IP multicasting (RFC-1112) |3.3.7 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 148"
  "Join all-hosts group at startup |3.3.7 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 149"
  "Higher layers learn i'face m'cast capability |3.3.7 | |x| | | |" => missing

-- partial: FictionetSpec.Ip.Host.Ipv4Built states transport control of TOS, TTL, options and DF, Host.MaxSizes4 GET_MAXSIZES, Host.AdviceReceived ADVISE_DELIVPROB; SEND_ICMP of query-type messages is not stated, so full access to all IP mechanisms is not
#rfc_requirement "RFC 1122" "table 3.5 row 150"
  "Allow transport layer to use all IP mechanisms |3.4 |x| | | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 151"
  "Pass interface ident up to transport layer |3.4 |x| | | | |" => stated FictionetSpec.Ip.Host.Recv4 FictionetSpec.Ip.Host.SpecDest FictionetSpec.Ip.Host.InterfaceAddresses

#rfc_requirement "RFC 1122" "table 3.5 row 152"
  "Pass all IP options up to transport layer |3.4 |x| | | | |" => stated FictionetSpec.Ip.Host.Recv4

-- partial: Udp.Host.ArrivalAllowedIn states UDP asking IP for a Port Unreachable (StackBoundary.PortUnreachable); no rule lets a transport send query-type ICMP messages
#rfc_requirement "RFC 1122" "table 3.5 row 153"
  "Transport layer can send certain ICMP messages |3.4 |x| | | | |" => missing

#rfc_requirement "RFC 1122" "table 3.5 row 154"
  "Pass spec'd ICMP messages up to transp. layer |3.4 |x| | | | |" => stated FictionetSpec.Ip.Icmp4AllowedAction FictionetSpec.Ip.Host.RecvIcmp4

#rfc_requirement "RFC 1122" "table 3.5 row 155"
  "Include IP hdr+8 octets or more from orig. |3.4 |x| | | | |" => stated FictionetSpec.Ip.Host.RecvIcmp4

#rfc_requirement "RFC 1122" "table 3.5 row 156"
  "Able to leap tall buildings at a single bound |3.5 | |x| | | |" => not_applicable "RFC 1122 §3.5 summary table: 'Able to leap tall buildings at a single bound' has no text in Section 3 or anywhere in the RFC; it is a joke entry that places no requirement on anyone"

#rfc_requirement "RFC 1122" "table 4.1.5 row 3"
  "UDP send Port Unreachable |4.1.3.1 | |x| | | |" => stated Udp.Host.ArrivalRecommended

#rfc_requirement "RFC 1122" "table 4.1.5 row 4"
  "- Pass rcv'd IP options to applic layer |4.1.3.2 |x| | | | |" => stated Udp.Host.ArrivalAllowedIn

#rfc_requirement "RFC 1122" "table 4.1.5 row 5"
  "- Applic layer can specify IP options in Send |4.1.3.2 |x| | | | |" => stated Udp.Host.SendAllowed

#rfc_requirement "RFC 1122" "table 4.1.5 row 6"
  "- UDP passes IP options down to IP layer |4.1.3.2 |x| | | | |" => stated Udp.Host.SendAllowed

-- note: Udp.Host.IcmpAllowed passes every ICMP error up to the receive port that sent the reported datagram except Source Quench, which RFC 6633 (Updates: 1122) section 5 requires UDP to discard: 'UDP endpoints MUST silently discard received ICMP Source Quench messages'
#rfc_requirement "RFC 1122" "table 4.1.5 row 7"
  "Pass ICMP msgs up to applic layer |4.1.3.3 |x| | | | |" => stated Udp.Host.IcmpAllowed

#rfc_requirement "RFC 1122" "table 4.1.5 row 8"
  "- Able to generate/check checksum |4.1.3.4 |x| | | | |" => stated Udp.Encodes Udp.ChecksumMatches Udp.AcceptAllowed

#rfc_requirement "RFC 1122" "table 4.1.5 row 9"
  "- Silently discard bad checksum |4.1.3.4 |x| | | | |" => stated Udp.Host.ArrivalAllowedIn Udp.AcceptAllowed Udp.RejectAllowed

#rfc_requirement "RFC 1122" "table 4.1.5 row 11"
  "- Default is to checksum |4.1.3.4 |x| | | | |" => stated Udp.Encodes Udp.MayOmitChecksum

#rfc_requirement "RFC 1122" "table 4.1.5 row 13"
  "- Pass spec-dest addr to application |4.1.3.5 |x| | | | |" => stated Udp.Host.ArrivalAllowedIn Udp.AcceptAllowed Udp.SpecificDestinationValid

#rfc_requirement "RFC 1122" "table 4.1.5 row 14"
  "- Applic layer can specify Local IP addr |4.1.3.5 |x| | | | |" => stated Udp.Host.BindAllowed Udp.Host.SendAllowed

#rfc_requirement "RFC 1122" "table 4.1.5 row 15"
  "- Applic layer specify wild Local IP addr |4.1.3.5 |x| | | | |" => stated Udp.Host.BindAllowed Udp.Host.SendAllowed

#rfc_requirement "RFC 1122" "table 4.1.5 row 16"
  "- Applic layer notified of Local IP addr used |4.1.3.5 | |x| | | |" => stated Udp.Host.SendRecommended

#rfc_requirement "RFC 1122" "table 4.1.5 row 17"
  "Bad IP src addr silently discarded by UDP/IP |4.1.3.6 |x| | | | |" => stated Udp.Host.ArrivalAllowedIn Udp.AcceptAllowed Udp.Host.InvalidSource

#rfc_requirement "RFC 1122" "table 4.1.5 row 18"
  "Only send valid IP source address |4.1.3.6 |x| | | | |" => stated Udp.Host.SendAllowed Udp.Host.SourceOk

#rfc_requirement "RFC 1122" "table 4.1.5 row 19"
  "Full IP interface of 3.4 for application |4.1.4 |x| | | | |" => stated Udp.Host.Step Udp.Host.QueryAllowed Udp.Host.SendAllowed Udp.Host.IcmpAllowed Udp.Host.ReceiveAllowed

#rfc_requirement "RFC 1122" "table 4.1.5 row 20"
  "- Able to spec TTL, TOS, IP opts when send dg |4.1.4 |x| | | | |" => stated Udp.Host.SendAllowed

#rfc_requirement "RFC 1122" "table 4.2.5 row 3"
  "Sender collapse successive PSH flags |4.2.2.2 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 4.2.5 row 5"
  "If cannot: sender buffer indefinitely |4.2.2.2 | | | | |x|" => stated TcpProtoSpec.NoIndefiniteBuffering

#rfc_requirement "RFC 1122" "table 4.2.5 row 6"
  "If cannot: PSH last segment |4.2.2.2 |x| | | | |" => stated TcpProtoSpec.PushOk

-- partial: TcpProtoSpec.SenderSwsOk lets new data go out only under the four send rules of 4.2.3.4; no rule asks that a sent segment be maximum-sized when the queued data and usable window allow it
#rfc_requirement "RFC 1122" "table 4.2.5 row 8"
  "Send max size segment when possible |4.2.2.2 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 4.2.5 row 9"
  "Treat as unsigned number |4.2.2.3 |x| | | | |" => stated TcpProtoSpec.DataWindowOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 10"
  "Handle as 32-bit number |4.2.2.3 | |x| | | |" => stated TcpProtoSpec.DataWindowOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 11"
  "Shrink window from right |4.2.2.16| | | |x| |" => stated TcpProtoSpec.WindowKeptOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 12"
  "Robust against shrinking window |4.2.2.16|x| | | | |" => stated TcpProtoSpec.DataWindowOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 14"
  "Sender probe zero window |4.2.2.17|x| | | | |" => stated TcpProtoSpec.ZeroWindowProbed TcpProtoSpec.DataWindowOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 15"
  "First probe after RTO |4.2.2.17| |x| | | |" => stated TcpProtoSpec.ProbeTimingOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 16"
  "Exponential backoff |4.2.2.17| |x| | | |" => stated TcpProtoSpec.ProbeTimingOk TcpProtoSpec.EndpointConfig.Recommended

#rfc_requirement "RFC 1122" "table 4.2.5 row 17"
  "Allow window stay zero indefinitely |4.2.2.17|x| | | | |" => stated TcpProtoSpec.TimeoutCloseOk TcpProtoSpec.R2Ok

#rfc_requirement "RFC 1122" "table 4.2.5 row 18"
  "Sender timeout OK conn with zero wind |4.2.2.17| | | | |x|" => stated TcpProtoSpec.TimeoutCloseOk TcpProtoSpec.R2Ok

#rfc_requirement "RFC 1122" "table 4.2.5 row 19"
  "Pointer points to last octet |4.2.2.4 |x| | | | |" => not_applicable "RFC 6093 (Updates: 793, 1011, 1122) §4 replaces this rule: the Urgent Pointer points to the sequence number of the octet following the urgent data; RFC 9293 §3.8.5 MUST-62 states the same"

#rfc_requirement "RFC 1122" "table 4.2.5 row 20"
  "Arbitrary length urgent data sequence |4.2.2.4 |x| | | | |" => stated TcpProtoSpec.SendUrgentOk TcpProtoSpec.UrgentReportOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 21"
  "Inform ALP asynchronously of urgent data |4.2.2.4 |x| | | | |1" => stated TcpProtoSpec.UrgentReportOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 22"
  "ALP can learn if/how much urgent data Q'd |4.2.2.4 |x| | | | |1" => stated TcpProtoSpec.UrgentReportOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 23"
  "Receive TCP option in any segment |4.2.2.5 |x| | | | |" => stated TcpProtoSpec.Received TcpProtoSpec.OptionsTolerated

#rfc_requirement "RFC 1122" "table 4.2.5 row 24"
  "Ignore unsupported options |4.2.2.5 |x| | | | |" => stated TcpProtoSpec.Received TcpProtoSpec.OptionsTolerated

#rfc_requirement "RFC 1122" "table 4.2.5 row 25"
  "Cope with illegal option length |4.2.2.5 |x| | | | |" => stated TcpProtoSpec.Received TcpProtoSpec.HasError

#rfc_requirement "RFC 1122" "table 4.2.5 row 26"
  "Implement sending & receiving MSS option |4.2.2.6 |x| | | | |" => stated TcpProtoSpec.SendRules TcpProtoSpec.SendMss TcpProtoSpec.SendOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 27"
  "Send MSS option unless 536 |4.2.2.6 | |x| | | |" => stated TcpProtoSpec.MssOfferedOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 29"
  "Send-MSS default is 536 |4.2.2.6 |x| | | | |" => stated TcpProtoSpec.SendMss

#rfc_requirement "RFC 1122" "table 4.2.5 row 30"
  "Calculate effective send seg size |4.2.2.6 |x| | | | |" => stated TcpProtoSpec.SegmentSizeOk TcpProtoSpec.SendOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 31"
  "Sender compute checksum |4.2.2.7 |x| | | | |" => stated TcpProtoSpec.Encodes

#rfc_requirement "RFC 1122" "table 4.2.5 row 32"
  "Receiver check checksum |4.2.2.7 |x| | | | |" => stated TcpProtoSpec.Received TcpProtoSpec.HasError

#rfc_requirement "RFC 1122" "table 4.2.5 row 33"
  "Use clock-driven ISN selection |4.2.2.9 |x| | | | |" => stated TcpProtoSpec.IsnClockOk TcpProtoSpec.SendOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 34"
  "Support simultaneous open attempts |4.2.2.10|x| | | | |" => stated TcpProtoSpec.ActionOk TcpProtoSpec.SendRules

#rfc_requirement "RFC 1122" "table 4.2.5 row 35"
  "SYN-RCVD remembers last state |4.2.2.11|x| | | | |" => stated TcpProtoSpec.passiveOpen TcpProtoSpec.SyncedActionOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 36"
  "Passive Open call interfere with others |4.2.2.18| | | | |x|" => stated TcpProtoSpec.HostOpenOk Sockets.Step.bindOk Sockets.Step.listenOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 37"
  "Function: simultan. LISTENs for same port |4.2.2.18|x| | | | |" => stated TcpProtoSpec.HostOpenOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 38"
  "Ask IP for src address for SYN if necc. |4.2.3.7 |x| | | | |" => stated TcpProtoSpec.OpenOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 39"
  "Otherwise, use local addr of conn. |4.2.3.7 |x| | | | |" => stated TcpProtoSpec.LocalAddressOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 40"
  "OPEN to broadcast/multicast IP Address |4.2.3.14| | | | |x|" => stated TcpProtoSpec.OpenOk TcpProtoSpec.RefusedOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 41"
  "Silently discard seg to bcast/mcast addr |4.2.3.14|x| | | | |" => stated TcpProtoSpec.discardsSyn TcpProtoSpec.discardsBroadcast TcpProtoSpec.RecvOk TcpProtoSpec.ClosedOk TcpProtoSpec.ListenOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 42"
  "RST can contain data |4.2.2.12| |x| | | |" => stated TcpProtoSpec.Received TcpProtoSpec.ActionOk TcpProtoSpec.SyncedActionOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 43"
  "Inform application of aborted conn |4.2.2.13|x| | | | |" => stated TcpProtoSpec.CloseReportOk

-- partial: TcpProtoSpec.AbortCloseOk allows an abort when a CLOSE loses received data; no rule asks that a RST be sent to show the data was lost
#rfc_requirement "RFC 1122" "table 4.2.5 row 45"
  "Send RST to indicate data lost |4.2.2.13| |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 4.2.5 row 46"
  "In TIME-WAIT state for 2xMSL seconds |4.2.2.13|x| | | | |" => stated TcpProtoSpec.CloseOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 48"
  "Jacobson Slow Start algorithm |4.2.2.15|x| | | | |" => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.CwndBoundOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 49"
  "Jacobson Congestion-Avoidance algorithm |4.2.2.15|x| | | | |" => stated TcpProtoSpec.CongestionStepOk TcpProtoSpec.CaPerRttOk TcpProtoSpec.CwndBoundOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 51"
  "Karn's algorithm |4.2.3.1 |x| | | | |" => stated TcpProtoSpec.RttSamplesOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 52"
  "Jacobson's RTO estimation alg. |4.2.3.1 |x| | | | |" => stated TcpProtoSpec.RetransmitTimingOk TcpProtoSpec.RttPerRttOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 53"
  "Exponential backoff |4.2.3.1 |x| | | | |" => stated TcpProtoSpec.RetransmitTimingOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 54"
  "SYN RTO calc same as data |4.2.3.1 | |x| | | |" => stated TcpProtoSpec.RetransmitTimingOk

-- partial: TcpProtoSpec.EndpointConfig.Recommended states RFC 6298's initial RTO and floor of at least 1 second; RFC 1122's initial RTT 0 and RTO 3 s, a lower bound in fractions of a second and an upper bound of 240 s are not stated
#rfc_requirement "RFC 1122" "table 4.2.5 row 55"
  "Recommended initial values and bounds |4.2.3.1 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 4.2.5 row 56"
  "Queue out-of-order segments |4.2.2.20| |x| | | |" => stated TcpProtoSpec.RetainOutOfOrderOk TcpProtoSpec.RetainOutOfOrderSendOk

-- partial: TcpProtoSpec.SendRules (with owedReplies) lets one ACK answer every arrival processed before it; no rule forbids an ACK between queued segments
#rfc_requirement "RFC 1122" "table 4.2.5 row 57"
  "Process all Q'd before send ACK |4.2.2.20|x| | | | |" => missing

-- partial: TcpProtoSpec.AckDeadlinesOk allows an ACK to wait up to 0.5 s; no rule recommends delaying ACKs
#rfc_requirement "RFC 1122" "table 4.2.5 row 59"
  "Delayed ACK's |4.2.3.2 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 4.2.5 row 60"
  "Delay < 0.5 seconds |4.2.3.2 |x| | | | |" => stated TcpProtoSpec.AckDeadlinesOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 61"
  "Every 2nd full-sized segment ACK'd |4.2.3.2 |x| | | | |" => stated TcpProtoSpec.AckPromptOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 62"
  "Receiver SWS-Avoidance Algorithm |4.2.3.3 |x| | | | |" => stated TcpProtoSpec.ReceiverSwsOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 63"
  "Configurable TTL |4.2.2.19|x| | | | |" => stated TcpProtoSpec.IpFieldsOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 64"
  "Sender SWS-Avoidance Algorithm |4.2.3.4 |x| | | | |" => stated TcpProtoSpec.SenderSwsOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 65"
  "Nagle algorithm |4.2.3.4 | |x| | | |" => stated TcpProtoSpec.SenderSwsOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 66"
  "Application can disable Nagle algorithm |4.2.3.4 |x| | | | |" => stated TcpProtoSpec.SenderSwsOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 67"
  "Negative advice to IP on R1 retxs |4.2.3.5 |x| | | | |" => stated TcpProtoSpec.R1Ok

#rfc_requirement "RFC 1122" "table 4.2.5 row 68"
  "Close connection on R2 retxs |4.2.3.5 |x| | | | |" => stated TcpProtoSpec.R2Ok TcpProtoSpec.TimeoutCloseOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 69"
  "ALP can set R2 |4.2.3.5 |x| | | | |1" => stated TcpProtoSpec.R2Ok

#rfc_requirement "RFC 1122" "table 4.2.5 row 70"
  "Inform ALP of R1<=retxs<R2 |4.2.3.5 | |x| | | |1" => stated TcpProtoSpec.R1Ok TcpProtoSpec.DeliveryReportOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 71"
  "Recommended values for R1, R2 |4.2.3.5 | |x| | | |" => stated TcpProtoSpec.EndpointConfig.Recommended TcpProtoSpec.R2LongOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 72"
  "Same mechanism for SYNs |4.2.3.5 |x| | | | |" => stated TcpProtoSpec.R1Ok TcpProtoSpec.R2Ok

#rfc_requirement "RFC 1122" "table 4.2.5 row 73"
  "R2 at least 3 minutes for SYN |4.2.3.5 |x| | | | |" => stated TcpProtoSpec.EndpointConfig.Valid TcpProtoSpec.TimeoutCloseOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 75"
  "- Application can request |4.2.3.6 |x| | | | |" => stated TcpProtoSpec.KeepAliveOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 76"
  "- Default is \"off\" |4.2.3.6 |x| | | | |" => stated TcpProtoSpec.KeepAliveOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 77"
  "- Only send if idle for interval |4.2.3.6 |x| | | | |" => stated TcpProtoSpec.KeepAliveOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 78"
  "- Interval configurable |4.2.3.6 |x| | | | |" => stated TcpProtoSpec.KeepAliveOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 79"
  "- Default at least 2 hrs. |4.2.3.6 |x| | | | |" => stated TcpProtoSpec.EndpointConfig.Valid TcpProtoSpec.KeepAliveOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 80"
  "- Tolerant of lost ACK's |4.2.3.6 |x| | | | |" => stated TcpProtoSpec.TimeoutCloseOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 81"
  "Ignore options TCP doesn't understand |4.2.3.8 |x| | | | |" => stated TcpProtoSpec.IpOptionsIgnored TcpProtoSpec.ReturnRouteFromOptionOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 84"
  "ALP can specify |4.2.3.8 |x| | | | |1" => stated TcpProtoSpec.IpFieldsOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 85"
  "Overrides src rt in datagram |4.2.3.8 |x| | | | |" => stated TcpProtoSpec.IpFieldsOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 86"
  "Build return route from src rt |4.2.3.8 |x| | | | |" => stated TcpProtoSpec.IpFieldsOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 87"
  "Later src route overrides |4.2.3.8 | |x| | | |" => stated TcpProtoSpec.IpFieldsRecommendedOk

-- partial: TcpProtoSpec.IcmpOk acts on ICMP errors passed up for the connection (reports soft errors, never aborts on them); RFC 1122's MUST to slow transmission on Source Quench is not stated (the spec discards Source Quench, RFC 9293 MUST-55)
#rfc_requirement "RFC 1122" "table 4.2.5 row 88"
  "Receiving ICMP Messages from IP |4.2.3.9 |x| | | | |" => missing

#rfc_requirement "RFC 1122" "table 4.2.5 row 89"
  "Dest. Unreach (0,1,5) => inform ALP |4.2.3.9 | |x| | | |" => stated TcpProtoSpec.IcmpOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 90"
  "Dest. Unreach (0,1,5) => abort conn |4.2.3.9 | | | | |x|" => stated TcpProtoSpec.IcmpOk

-- partial: TcpProtoSpec.IcmpRecommendedOk aborts on Destination Unreachable codes 2-4 in SYN-SENT and SYN-RECEIVED, with two named deviations: code 4 while path MTU discovery is active (RFC 1191: it is the PMTU signal) and synchronized states (RFC 5927 §5.2 blind-reset defense, as RFC 9293 §3.9.2.2 notes of [35]); RFC 1122 makes neither exception
#rfc_requirement "RFC 1122" "table 4.2.5 row 91"
  "Dest. Unreach (2-4) => abort conn |4.2.3.9 | |x| | | |" => missing

#rfc_requirement "RFC 1122" "table 4.2.5 row 92"
  "Source Quench => slow start |4.2.3.9 | |x| | | |" => not_applicable "RFC 6633 (Updates: 792, 1122, 1812) §3 replaces this rule: 'TCP MUST silently discard any received ICMP Source Quench messages'"

#rfc_requirement "RFC 1122" "table 4.2.5 row 93"
  "Time Exceeded => tell ALP, don't abort |4.2.3.9 | |x| | | |" => stated TcpProtoSpec.IcmpOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 94"
  "Param Problem => tell ALP, don't abort |4.2.3.9 | |x| | | |" => stated TcpProtoSpec.IcmpOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 95"
  "Reject OPEN call to invalid IP address |4.2.3.10|x| | | | |" => stated TcpProtoSpec.OpenOk TcpProtoSpec.RefusedOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 96"
  "Reject SYN from invalid IP address |4.2.3.10|x| | | | |" => stated TcpProtoSpec.discardsSyn TcpProtoSpec.RecvOk TcpProtoSpec.ClosedOk TcpProtoSpec.ListenOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 97"
  "Silently discard SYN to bcast/mcast addr |4.2.3.10|x| | | | |" => stated TcpProtoSpec.discardsSyn TcpProtoSpec.RecvOk TcpProtoSpec.ClosedOk TcpProtoSpec.ListenOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 98"
  "Error Report mechanism |4.2.4.1 |x| | | | |" => stated TcpProtoSpec.IcmpOk TcpProtoSpec.R1Ok TcpProtoSpec.UrgentReportOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 99"
  "ALP can disable Error Report Routine |4.2.4.1 | |x| | | |" => stated TcpProtoSpec.ErrorReportsOffOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 100"
  "ALP can specify TOS for sending |4.2.4.2 |x| | | | |" => stated TcpProtoSpec.IpFieldsRecommendedOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 101"
  "Passed unchanged to IP |4.2.4.2 | |x| | | |" => stated TcpProtoSpec.IpFieldsRecommendedOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 102"
  "ALP can change TOS during connection |4.2.4.2 | |x| | | |" => stated TcpProtoSpec.IpFieldsRecommendedOk

#rfc_requirement "RFC 1122" "table 4.2.5 row 105"
  "Optional local IP addr parm. in OPEN |4.2.4.4 |x| | | | |" => stated TcpProtoSpec.OpenOk

#rfc_requirements "RFC 1122"
