import RfcRequirements.Command
import Ip.Facts.HostPaths
import Ip.Facts.HostRules
import Ip.Facts.ProtoSpec
import Ip.Facts.Transport
import TcpProtoSpec
import Udp.Facts.ProtoSpec

/-! # RFC 791

IPv4: every sentence with must, shall or should (the RFC predates BCP 14).

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc791.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 791" "rfc791.txt" "lower"

#rfc_requirement "RFC 791" "§2.3 s19"
  "Care must be taken in mapping internet addresses to local net addresses; a single physical host must be able to act as if it were several distinct hosts to the extent of using several distinct internet addresses." => stated FictionetSpec.Ip.Ipv4DestinedForHost FictionetSpec.Ip.Ipv4HostMaySend

-- partial: FictionetSpec.Ip.Ipv4DestinedForHost and FictionetSpec.Ip.Ipv4HostMaySend state several internet addresses for one host; several physical interfaces, each with several addresses, are not stated (FictionetSpec.Ip.Host.HostConfig models one interface)
#rfc_requirement "RFC 791" "§2.3 s21"
  "That is, provision must be made for a host to have several physical interfaces to the network with each having several logical internet addresses." => missing

#rfc_requirement "RFC 791" "§2.3 s23"
  "Fragmentation Fragmentation of an internet datagram is necessary when it originates in a local net that allows a large packet size and must traverse a local net that limits packets to a smaller size to reach its destination." => not_applicable "RFC 791 §2.3: states a fact, 'Fragmentation of an internet datagram is necessary when it originates in a local net that allows a large packet size and must traverse a local net that limits packets to a smaller size'; 'must traverse' describes the path, it places no requirement on anyone"

-- The host departs from this sentence, as Linux does (rfc/ip/DEVIATIONS.md, "IPv4 Identification repeats once a counter wraps"): rfc/ip states it (`Ipv4IdentificationUniqueEach`), and the IP theorem names the departure (`Whole.wholeExceptIds4`).
#rfc_requirement "RFC 791" "§2.3 s35"
  "The originating protocol module of an internet datagram sets the identification field to a value that must be unique for that source-destination pair and protocol for the time the datagram will be active in the internet system." => stated FictionetSpec.Ip.Ipv4IdentificationUnique

#rfc_requirement "RFC 791" "§2.3 s38"
  "The data of the long datagram is divided into two portions on a 8 octet (64 bit) boundary (the second portion might not be an integral multiple of 8 octets, but the first must be)." => stated FictionetSpec.Ip.Ipv4Fragmentation

#rfc_requirement "RFC 791" "§3.1 s21"
  "Except for very unusual cases at most two of these three indications should be set." => not_applicable "RFC 791 §3.3: the TOS is an argument the user supplies in 'SEND (src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt => result)', the user being 'the higher level protocol or application program'; which of the delay, throughput and reliability indications are set is the user's choice, not the IP module's"

#rfc_requirement "RFC 791" "§3.1 s31"
  "All hosts must be prepared to accept datagrams of up to 576 octets (whether they arrive whole or in fragments)." => stated FictionetSpec.Ip.Ipv4ReceiverContract FictionetSpec.Ip.Ipv4ReassemblyContract FictionetSpec.Ip.Host.HostConfig.Valid.emtu4

#rfc_requirement "RFC 791" "§3.1 s38"
  "Bit 0: reserved, must be zero Bit 1: (DF) 0 = May Fragment, 1 = Don't Fragment." => stated FictionetSpec.Ip.Ipv4Encodes FictionetSpec.Ip.Ipv4HasError

#rfc_requirement "RFC 791" "§3.1 s45"
  "If this field contains the value zero, then the datagram must be destroyed." => stated FictionetSpec.Ip.Ipv4TtlForward

#rfc_requirement "RFC 791" "§3.1 s47"
  "The time is measured in units of seconds, but since every module that processes a datagram must decrease the TTL by at least one even if it process the datagram in less than a second, the TTL must be thought of only as an upper bound on the time a datagram may exist." => stated FictionetSpec.Ip.Ipv4TtlForward

-- partial: FictionetSpec.Ip.Ipv4ReceiverContract parses every RFC 791 option, and FictionetSpec.Ip.Ipv4IncompleteRouteAllowed, FictionetSpec.Ip.Ipv4OriginatedOptions and FictionetSpec.Ip.Ipv4DestinationOptions act on the source route, record route and timestamp options; acting on the Security option (its security policy and compartments) is not stated
#rfc_requirement "RFC 791" "§3.1 s62"
  "They must be implemented by all IP modules (host and gateways)." => missing

#rfc_requirement "RFC 791" "§3.1 s113"
  "Must be copied on fragmentation." => stated FictionetSpec.Ip.Ipv4Fragmentation FictionetSpec.Ip.ipv4OptionCopied

#rfc_requirement "RFC 791" "§3.1 s126"
  "This procedure of replacing the source route with the recorded route (though it is in the reverse of the order it must be in to be used as a source route) means the option (and the IP header as a whole) remains a constant length as the datagram progresses through the internet." => not_applicable "RFC 791 §3.1: states a fact, 'This procedure of replacing the source route with the recorded route ... means the option (and the IP header as a whole) remains a constant length'; 'must be in' describes the order of a source route, it places no requirement on anyone"

#rfc_requirement "RFC 791" "§3.1 s128"
  "Must be copied on fragmentation." => stated FictionetSpec.Ip.Ipv4Fragmentation FictionetSpec.Ip.ipv4OptionCopied

#rfc_requirement "RFC 791" "§3.1 s141"
  "This procedure of replacing the source route with the recorded route (though it is in the reverse of the order it must be in to be used as a source route) means the option (and the IP header as a whole) remains a constant length as the datagram progresses through the internet." => not_applicable "RFC 791 §3.1: states a fact, 'This procedure of replacing the source route with the recorded route ... means the option (and the IP header as a whole) remains a constant length'; 'must be in' describes the order of a source route, it places no requirement on anyone"

#rfc_requirement "RFC 791" "§3.1 s142"
  "This option is a strict source route because the gateway or host IP must send the datagram directly to the next address in the source route through only the directly connected network indicated in the next address to reach the next gateway or host specified in the route." => stated FictionetSpec.Ip.Ipv4IncompleteRouteAllowed FictionetSpec.Ip.StrictNextHopReachable FictionetSpec.Ip.Host.reachable4

#rfc_requirement "RFC 791" "§3.1 s143"
  "Must be copied on fragmentation." => stated FictionetSpec.Ip.Ipv4Fragmentation FictionetSpec.Ip.ipv4OptionCopied

-- partial: FictionetSpec.Ip.OriginatedRecordRoute states the composed option's pointer and zeroed route data; that the route data area is large enough to hold all the addresses expected is not stated
#rfc_requirement "RFC 791" "§3.1 s154"
  "The originating host must compose this option with a large enough route data area to hold all the address expected." => missing

#rfc_requirement "RFC 791" "§3.1 s156"
  "The intitial contents of the route data area must be zero." => stated FictionetSpec.Ip.OriginatedRecordRoute

#rfc_requirement "RFC 791" "§3.1 s166"
  "Must be copied on fragmentation." => stated FictionetSpec.Ip.Ipv4Fragmentation FictionetSpec.Ip.ipv4OptionCopied

-- partial: FictionetSpec.Ip.OriginatedTimestamp states the composed option's pointer, overflow count and zero (or address/zero) data; that the timestamp data area is large enough to hold all the timestamp information expected is not stated
#rfc_requirement "RFC 791" "§3.1 s179"
  "The originating host must compose this option with a large enough timestamp data area to hold all the timestamp information expected." => missing

#rfc_requirement "RFC 791" "§3.1 s181"
  "The intitial contents of the timestamp data area must be zero or internet address/zero pairs." => stated FictionetSpec.Ip.OriginatedTimestamp

#rfc_requirement "RFC 791" "§3.2 s1"
  "The implementation of a protocol must be robust." => missing

#rfc_requirement "RFC 791" "§3.2 s2"
  "Each implementation must expect to interoperate with others created by different individuals." => missing

-- note: the wire contract (Ipv4ReceiverContract) lets a receiver reject a datagram that breaks only a sender rule, but the host's RECV does not: FictionetSpec.Ip.Host.Recv4 must pass up every datagram that is WellFormed4, Whole4, Addressed4 and Clean4, and none of those reads the reserved flag, padding after End of Option List or a repeated option
#rfc_requirement "RFC 791" "§3.2 s4"
  "In general, an implementation must be conservative in its sending behavior, and liberal in its receiving behavior." => stated FictionetSpec.Ip.Ipv4Encodes FictionetSpec.Ip.Host.Recv4 FictionetSpec.Ip.Host.Clean4 FictionetSpec.Ip.Host.WellFormed4

-- note: the wire contract (Ipv4ReceiverContract) lets a receiver reject a datagram that breaks only a sender rule, but the host's RECV does not: FictionetSpec.Ip.Host.Recv4 must pass up every datagram that is WellFormed4, Whole4, Addressed4 and Clean4, and none of those reads the reserved flag, padding after End of Option List or a repeated option
#rfc_requirement "RFC 791" "§3.2 s5"
  "That is, it must be careful to send well-formed datagrams, but must accept any datagram that it can interpret (e.g., not object to technical errors where the meaning is still clear)." => stated FictionetSpec.Ip.Ipv4Encodes FictionetSpec.Ip.Host.Recv4 FictionetSpec.Ip.Host.Clean4 FictionetSpec.Ip.Host.WellFormed4

#rfc_requirement "RFC 791" "§3.2 s19"
  "The local address, assigned by the local network, must allow for a single physical host to act as several distinct internet hosts." => stated FictionetSpec.Ip.Ipv4DestinedForHost FictionetSpec.Ip.Ipv4HostMaySend

#rfc_requirement "RFC 791" "§3.2 s20"
  "That is, there must be a mapping between internet host addresses and network/host interfaces that allows several internet addresses to correspond to one interface." => stated FictionetSpec.Ip.Ipv4DestinedForHost FictionetSpec.Ip.Ipv4HostMaySend

-- partial: FictionetSpec.Ip.Ipv4DestinedForHost accepts a datagram addressed to any of the host's addresses; several physical interfaces whose datagrams are treated as addressed to a single host are not stated (FictionetSpec.Ip.Host.HostConfig models one interface)
#rfc_requirement "RFC 791" "§3.2 s21"
  "It must also be allowed for a host to have several physical interfaces and to treat the datagrams from several of them as if they were all addressed to a single host." => missing

#rfc_requirement "RFC 791" "§3.2 s29"
  "If an internet datagram is fragmented, its data portion must be broken on 8 octet boundaries." => stated FictionetSpec.Ip.Ipv4Fragmentation

#rfc_requirement "RFC 791" "§3.2 s33"
  "Every internet module must be able to forward a datagram of 68 octets without further fragmentation." => stated FictionetSpec.Ip.Host.HostConfig.Valid.mtu4

#rfc_requirement "RFC 791" "§3.2 s35"
  "Every internet destination must be able to receive a datagram of 576 octets either in one piece or in fragments to be reassembled." => stated FictionetSpec.Ip.Ipv4ReceiverContract FictionetSpec.Ip.Ipv4ReassemblyContract FictionetSpec.Ip.Host.HostConfig.Valid.emtu4

-- The host departs from this sentence, as Linux does (rfc/ip/DEVIATIONS.md, "IPv4 Identification repeats once a counter wraps"): rfc/ip states it (`Ipv4IdentificationUniqueEach`), and the IP theorem names the departure (`Whole.wholeExceptIds4`).
#rfc_requirement "RFC 791" "§3.2 s77"
  "Thus, the sender must choose the Identifier to be unique for this source, destination pair and protocol for the time the datagram (or any fragment of it) could be alive in the internet." => stated FictionetSpec.Ip.Ipv4IdentificationUnique

-- partial: FictionetSpec.Ip.Ipv4TtlForward forbids forwarding a datagram whose TTL cannot drop by at least one; it bounds the decrement by the known residence time but always allows a decrement of one, so a datagram whose time in the system exceeds its TTL may still be forwarded
#rfc_requirement "RFC 791" "§3.2 s101"
  "If the datagram is in the internet system longer than the time to live, then the datagram must be destroyed." => missing

-- partial: FictionetSpec.Ip.Ipv4TtlForward requires a decrease of at least one at each forwarding; a decrease reflecting the known time spent processing is allowed but not required
#rfc_requirement "RFC 791" "§3.2 s102"
  "This field must be decreased at each point that the internet header is processed to reflect the time spent processing the datagram." => missing

#rfc_requirement "RFC 791" "§3.2 s103"
  "Even if no local information is available on the time actually spent, the field must be decremented by 1." => stated FictionetSpec.Ip.Ipv4TtlForward

#rfc_requirement "RFC 791" "§3.2 s106"
  "Since every module that processes a datagram must decrease the TTL by at least one even if it process the datagram in less than a second, the TTL must be thought of only as an upper bound on the time a datagram may exist." => stated FictionetSpec.Ip.Ipv4TtlForward

#rfc_requirement "RFC 791" "§3.2 s111"
  "That is, the presence or absence of an option is the choice of the sender, but each internet module must be able to parse every option." => stated FictionetSpec.Ip.Ipv4ReceiverContract

#rfc_requirement "RFC 791" "§3.2 s114"
  "The internet header must be filled out with octets of zeros." => stated FictionetSpec.Ip.Ipv4Encodes FictionetSpec.Ip.Ipv4OptionsError

-- partial: FictionetSpec.Ip.Ipv4ReceiverContract parses every RFC 791 option, and FictionetSpec.Ip.Ipv4IncompleteRouteAllowed, FictionetSpec.Ip.Ipv4OriginatedOptions and FictionetSpec.Ip.Ipv4DestinationOptions act on the source route, record route and timestamp options; acting on the Security option (its security policy and compartments) is not stated
#rfc_requirement "RFC 791" "§3.2 s116"
  "Every internet module must be able to act on every option." => missing

#rfc_requirement "RFC 791" "§3.3 s2"
  "Consequently, we must warn readers that different IP implementations may have different user interfaces." => not_applicable "RFC 791 §3.3: the authors warn readers ('we must warn readers that different IP implementations may have different user interfaces'); it places no requirement on an implementation"

#rfc_requirement "RFC 791" "§3.3 s3"
  "However, all IPs must provide a certain minimum set of services to guarantee that all IP implementations can support the same protocol hierarchy." => stated FictionetSpec.Ip.Host.Ipv4Send FictionetSpec.Ip.Host.Recv4

#rfc_requirement "RFC 791" "§3.3 s18"
  "On unsuccessful returns, a reasonable report must be made as to the cause of the problem, but the details of such reports are up to individual implementations." => stated FictionetSpec.Ip.Host.SendResultUp4

#rfc_requirement "RFC 791" "§3.3 s26"
  "The internet module must check to see that the source address is one of the legal address for this host." => stated FictionetSpec.Ip.Host.Ipv4Built FictionetSpec.Ip.Ipv4HostMaySend

#rfc_requirements "RFC 791"
