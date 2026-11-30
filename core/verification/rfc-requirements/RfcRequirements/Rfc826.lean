import RfcRequirements.Command
import Ip.Facts.HostRules
import Ip.Facts.ProtoSpec
import Link.Facts.HostRules
import Link.Facts.NdHost
import Link.Facts.Core

/-! # RFC 826

ARP: every sentence with must, shall or should (the RFC predates BCP 14).

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc826.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 826" "rfc826.txt" "lower"

#rfc_requirement "RFC 826" "s3"
  "To actually transmit the Ethernet packet a 48.bit Ethernet address must be generated." => not_applicable "RFC 826 Abstract: states the problem the protocol solves ('To actually transmit the Ethernet packet a 48.bit Ethernet address must be generated', then 'Presented here is a protocol that allows ...'); a statement of fact, no requirement"

#rfc_requirement "RFC 826" "s21"
  "Therefore, special care must be taken with the opcode field (ar$op) described below." => stated Link.Arp.Encodes

#rfc_requirement "RFC 826" "s23"
  "Until an official authority exists, requests should be submitted to David C. Plummer Symbolics, Inc." => not_applicable "RFC 826 Notes: an administrative instruction on where to submit requests for hardware name space values ('requests should be submitted to David C. Plummer'); addressed to people requesting values, not to the protocol implementation"

#rfc_requirement "RFC 826" "s50"
  "In the case of the 10Mbit Ethernet, address resolution is needed and some lower layer (probably the hardware driver) must consult the Address Resolution module (perhaps implemented in the Ethernet support module) to convert the <protocol type, target protocol address> pair to a 48.bit Ethernet address." => stated Link.Eth.SendsIpv4 Link.Arp.Resolves

#rfc_requirement "RFC 826" "s72"
  "For other hardware networks, the ar$pro field may no longer correspond to the Ethernet type field, but it should be associated with the protocol whose address resolution is being sought." => stated Link.Arp.IsRequest

#rfc_requirement "RFC 826" "s91"
  "In theory, the length fields (ar$hln and ar$pln) are redundant, since the length of a protocol address should be determined by the hardware type (found in ar$hrd) and the protocol type (found in ar$pro)." => not_applicable "RFC 826 'Why is it done this way??': design rationale explaining that the length fields are redundant ('In theory, the length fields ... are redundant'); states a fact about the format, no requirement"

#rfc_requirement "RFC 826" "s102"
  "The packet data should be viewed as a byte stream in which only 3 byte pairs are defined to be words (ar$hrd, ar$pro and ar$op) which are sent most significant byte first (Ethernet/PDP-10 byte style)." => stated Link.Arp.Encodes Link.Arp.EthFrameFor

#rfc_requirement "RFC 826" "s112"
  "The monitor could try sending its own REQUEST, but this could get two monitors into a REQUEST sending loop, and care must be taken." => not_applicable "RFC 826 'Network monitoring and debugging': addressed to a monitor ('The monitor could try sending its own REQUEST'), a network monitoring role this host stack does not have"

#rfc_requirement "RFC 826" "s114"
  "The length fields should also give enough information to enable it to \"parse\" a protocol addresses, although it has no knowledge of what the protocol addresses mean." => stated Link.Arp.Encodes

-- partial: Link.Arp.FlushOk states that at least one flush mechanism is provided; no rule states that a translation table entry stops persisting (is removed)
#rfc_requirement "RFC 826" "s140"
  "Also, as we know from experience, there is always the danger of incorrect routing information accidentally getting transmitted through hardware or software error; it should not be allowed to persist forever." => missing

#rfc_requirement "RFC 826" "s141"
  "Perhaps failure to initiate a connection should inform the Address Resolution module to delete the information on the basis that the host is not reachable, possibly because it is down or the old translation is no longer valid." => not_applicable "RFC 826 Related issue: a tentative suggestion ('Perhaps failure to initiate a connection should ...') in a discussion of table aging that the RFC says is 'outside the scope of this protocol'; places no requirement"

#rfc_requirement "RFC 826" "s142"
  "Or perhaps receiving of a packet from a host should reset a timeout in the address resolution entry used for transmitting packets to that host; if no packets are received from a host for a suitable length of time, the address resolution entry is forgotten." => not_applicable "RFC 826 Related issue: a tentative alternative ('Or perhaps receiving of a packet from a host should ...') in a discussion of table aging that the RFC says is 'outside the scope of this protocol'; places no requirement"

#rfc_requirement "RFC 826" "s153"
  "Just forgetting entries will likely cause useful information to be forgotten, which must be regained." => not_applicable "RFC 826 Related issue: states a consequence ('Just forgetting entries will likely cause useful information to be forgotten, which must be regained'); a statement of fact, no requirement"

#rfc_requirements "RFC 826"
