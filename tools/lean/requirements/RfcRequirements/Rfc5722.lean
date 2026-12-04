import RfcRequirements.Command
import Ip.Facts.ProtoSpec

/-! # RFC 5722

Overlapping IPv6 fragments: every sentence with an upper-case BCP 14 keyword.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc5722.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 5722" "rfc5722.txt" "upper"

#rfc_requirement "RFC 5722" "§1.1 s1"
  "The key words \"MUST\", \"MUST NOT\", \"REQUIRED\", \"SHALL\", \"SHALL NOT\", \"SHOULD\", \"SHOULD NOT\", \"RECOMMENDED\", \"MAY\", and \"OPTIONAL\" in this document are to be interpreted as described in [RFC2119]." => not_applicable "RFC 5722 §1.1: defines how the key words are read; places no requirement"

#rfc_requirement "RFC 5722" "§4 s1"
  "IPv6 nodes transmitting datagrams that need to be fragmented MUST NOT create overlapping fragments." => stated FictionetSpec.Ip.Ipv6Fragmentation

#rfc_requirement "RFC 5722" "§4 s2"
  "When reassembling an IPv6 datagram, if one or more its constituent fragments is determined to be an overlapping fragment, the entire datagram (and any constituent fragments, including those not yet received) MUST be silently discarded." => stated FictionetSpec.Ip.Ipv6Reassembly FictionetSpec.Ip.Ipv6ReassemblyReport

#rfc_requirements "RFC 5722"
