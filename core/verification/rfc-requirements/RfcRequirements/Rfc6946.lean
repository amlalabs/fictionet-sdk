import RfcRequirements.Command
import Ip.Facts.ProtoSpec
import Ip.Facts.HostRules
import Ip.Facts.Transport

/-! # RFC 6946

IPv6 atomic fragments: every sentence with an upper-case BCP 14 keyword.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc6946.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 6946" "rfc6946.txt" "upper"

#rfc_requirement "RFC 6946" "§2 s2"
  "The key words \"MUST\", \"MUST NOT\", \"REQUIRED\", \"SHALL\", \"SHALL NOT\", \"SHOULD\", \"SHOULD NOT\", \"RECOMMENDED\", \"MAY\", and \"OPTIONAL\" in this document are to be interpreted as described in RFC 2119 [RFC2119]." => not_applicable "RFC 6946 §2: defines how the key words are read; places no requirement"

#rfc_requirement "RFC 6946" "§4 s2"
  "A host that receives an IPv6 packet that includes a Fragment Header with the \"Fragment Offset\" equal to 0 and the \"M\" flag equal to 0 MUST process that packet in isolation from any other packets/fragments, even if such packets/fragments contain the same set {IPv6 Source Address, IPv6 Destination Address, Fragment Identification}." => stated FictionetSpec.Ip.Ipv6AtomicProcessing FictionetSpec.Ip.Host.Accepted6

#rfc_requirement "RFC 6946" "§4 s7"
  "Additionally, if any fragments with the same set {IPv6 Source Address, IPv6 Destination Address, Fragment Identification} are present in the fragment reassembly queue when the atomic fragment is received, such fragments MUST NOT be discarded upon receipt of the \"colliding\" IPv6 atomic fragment, since IPv6 atomic fragments MUST NOT interfere with \"normal\" fragmented traffic." => stated FictionetSpec.Ip.Ipv6AtomicProcessing

#rfc_requirements "RFC 6946"
