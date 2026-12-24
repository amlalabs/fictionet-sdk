import RfcRequirements.Command
import Ip.Facts.ProtoSpec
import Ip.Facts.HostPaths
import Udp.Facts.ProtoSpec

/-! # RFC 6864

The IPv4 ID field: every sentence with an upper-case BCP 14 keyword.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc6864.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 6864" "rfc6864.txt" "upper"

#rfc_requirement "RFC 6864" "§2 s1"
  "The key words \"MUST\", \"MUST NOT\", \"REQUIRED\", \"SHALL\", \"SHALL NOT\", \"SHOULD\", \"SHOULD NOT\", \"RECOMMENDED\", \"MAY\", and \"OPTIONAL\" in this document are to be interpreted as described in RFC 2119 [RFC2119]." => not_applicable "RFC 6864 §2: defines how the key words are read; places no requirement"

#rfc_requirement "RFC 6864" "§4.1 s3"
  ">> The IPv4 ID field MUST NOT be used for purposes other than fragmentation and reassembly." => stated FictionetSpec.Ip.Ipv4WholeProcessing FictionetSpec.Ip.Ipv4IdentificationUnique

#rfc_requirement "RFC 6864" "§4.1 s8"
  ">> All devices that examine IPv4 headers MUST ignore the IPv4 ID field of atomic datagrams." => stated FictionetSpec.Ip.Ipv4WholeProcessing FictionetSpec.Ip.Ipv4IdentificationUnique

-- The host departs from this sentence, as Linux does (rfc/ip/DEVIATIONS.md, "IPv4 Identification repeats once a counter wraps"): rfc/ip states it (`Ipv4IdentificationUniqueEach`), and the IP theorem names the departure (`Whole.wholeExceptIds4`).
#rfc_requirement "RFC 6864" "§4.2 s5"
  ">> The IPv4 ID of non-atomic datagrams MUST NOT be reused when sending a copy of an earlier non-atomic datagram." => stated FictionetSpec.Ip.Ipv4IdentificationUnique

-- The host departs from this sentence, as Linux does (rfc/ip/DEVIATIONS.md, "IPv4 Identification repeats once a counter wraps"): rfc/ip states it (`Ipv4IdentificationUniqueEach`), and the IP theorem names the departure (`Whole.wholeExceptIds4`).
#rfc_requirement "RFC 6864" "§4.3 s2"
  ">> Sources emitting non-atomic datagrams MUST NOT repeat IPv4 ID values within one MDL for a given source address/destination address/protocol tuple." => stated FictionetSpec.Ip.Ipv4IdentificationUnique

#rfc_requirement "RFC 6864" "§4.3 s5"
  ">> IPv4 datagrams whose DF=1 MUST NOT be fragmented." => stated FictionetSpec.Ip.Ipv4Fragmentation FictionetSpec.Ip.Host.Ipv4Send

#rfc_requirement "RFC 6864" "§4.3 s6"
  ">> IPv4 datagram transit devices MUST NOT clear the DF bit." => stated FictionetSpec.Ip.Ipv4Fragmentation FictionetSpec.Ip.Ipv4IncompleteRouteAllowed

-- The host departs from this sentence, as Linux does (rfc/ip/DEVIATIONS.md, "No rate limit for IPv4 Identification uniqueness"): a limit would serve `Ipv4IdentificationUniqueEach`, and the IP theorem names that rule as broken (`Whole.wholeExceptIds4`).
#rfc_requirement "RFC 6864" "§5.2 s5"
  ">> Sources of non-atomic IPv4 datagrams MUST rate-limit their output to comply with the ID uniqueness requirements." => stated FictionetSpec.Ip.Ipv4IdentificationUnique FictionetSpec.Ip.Host.Ipv4Send

#rfc_requirement "RFC 6864" "§5.2 s9"
  ">> Higher-layer protocols SHOULD verify the integrity of IPv4 datagrams, e.g., using a checksum or hash that can detect reassembly errors (the UDP and TCP checksums are weak in this regard, but better than nothing)." => stated Udp.ChecksumMatches Udp.AcceptAllowed

#rfc_requirement "RFC 6864" "§5.3.1 s9"
  ">> Address-sharing or rewriting devices MUST ensure that the IPv4 ID field of datagrams whose addresses or protocols are translated comply with these requirements as if the datagram were sourced by that device." => not_applicable "RFC 6864 §5.3.1: a requirement on 'Address-sharing or rewriting devices' (NATs); this host rewrites no addresses"

#rfc_requirements "RFC 6864"
