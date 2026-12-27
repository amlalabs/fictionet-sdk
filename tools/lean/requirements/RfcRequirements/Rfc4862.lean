import RfcRequirements.Command
import Ip.Facts.HostRules
import Ip.Facts.ProtoSpec
import Ip.Spec.LinkAddresses
import Link.Facts.HostRules
import Link.Facts.NdHost
import Link.Facts.Core

/-! # RFC 4862

IPv6 stateless address autoconfiguration: every sentence with a BCP 14 MUST, SHALL, SHOULD, REQUIRED or RECOMMENDED.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc4862.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 4862" "rfc4862.txt" "upper"

#rfc_requirement "RFC 4862" "§2.1 s1"
  "The keywords MUST, MUST NOT, REQUIRED, SHALL, SHALL NOT, SHOULD, SHOULD NOT, RECOMMENDED, MAY, and OPTIONAL, when they appear in this document, are to be interpreted as described in [RFC2119]." => not_applicable "RFC 4862 §2.1: defines the BCP 14 keywords ('are to be interpreted as described in [RFC2119]'); places no requirement"

-- partial: Link.Nd.Host.NeedsDad, Link.Nd.Host.DadTimes and Link.Nd.Host.AddressRequestAllowed take DupAddrDetectTransmits as a parameter; no rule states that system management can configure it for each multicast-capable interface
#rfc_requirement "RFC 4862" "§5.1 s1"
  "A node MUST allow the following autoconfiguration-related variable to be configured by system management for each multicast-capable interface:" => missing

-- note: FictionetSpec.Ip.Host.OwnOnlyAssigned is a rule no model or theorem uses: the whole-host IP model (core/verification/rfc-form RfcFormIpHost) has own6 fixed for the run and takes no address report; the runtime gives IP only addresses the link reports assigned (crates/stack/src/lib.rs configure6), but no claim states that
#rfc_requirement "RFC 4862" "§5.4 s1"
  "Duplicate Address Detection MUST be performed on all unicast addresses prior to assigning them to an interface, regardless of whether they are obtained through stateless autoconfiguration, DHCPv6, or manual configuration, with the following exceptions:" => stated Link.Nd.Host.NeedsDad Link.Nd.Host.AddressRequestAllowed Link.Nd.Host.TestEnds Link.Nd.Host.DadTimes FictionetSpec.Ip.Host.OwnOnlyAssigned

#rfc_requirement "RFC 4862" "§5.4 s3"
  "- Duplicate Address Detection MUST NOT be performed on anycast addresses (note that anycast addresses cannot syntactically be distinguished from unicast addresses)." => stated Link.Nd.Host.NeedsDad Link.Nd.Host.AddressRequestAllowed

#rfc_requirement "RFC 4862" "§5.4 s4"
  "- Each individual unicast address SHOULD be tested for uniqueness." => stated Link.Nd.Host.NeedsDad Link.Nd.Host.AddressRequestAllowed

#rfc_requirement "RFC 4862" "§5.4 s6"
  "Whereas this document does not invalidate such implementations, this kind of \"optimization\" is NOT RECOMMENDED, and new implementations MUST NOT do that optimization." => stated Link.Nd.Host.NeedsDad Link.Nd.Host.AddressRequestAllowed

#rfc_requirement "RFC 4862" "§5.4.1 s1"
  "A node MUST silently discard any Neighbor Solicitation or Advertisement message that does not pass the validity checks specified in [RFC4861]." => stated Link.Nd.Receives

#rfc_requirement "RFC 4862" "§5.4.2 s1"
  "Before sending a Neighbor Solicitation, an interface MUST join the all-nodes multicast address and the solicited-node multicast address of the tentative address." => stated Link.Nd.Host.Memberships Link.Nd.Host.DadTimes

-- partial: Link.Nd.Host.DadTimes bounds the join to within MAX_RTR_SOLICITATION_DELAY of the start when the delay applies; it does not state that the delay is random, nor that it applies when the NS is the first message after (re)initialization
#rfc_requirement "RFC 4862" "§5.4.2 s5"
  "If the Neighbor Solicitation is going to be the first message sent from an interface after interface (re)initialization, the node SHOULD delay joining the solicited-node multicast address by a random delay between 0 and MAX_RTR_SOLICITATION_DELAY as specified in [RFC4861]." => missing

-- partial: Link.Nd.Host.DadTimes bounds the join to within MAX_RTR_SOLICITATION_DELAY of the start when the delay applies; it does not state that the delay is random, nor that it applies to an address configured from a multicast Router Advertisement
#rfc_requirement "RFC 4862" "§5.4.2 s7"
  "Even if the Neighbor Solicitation is not going to be the first message sent, the node SHOULD delay joining the solicited-node multicast address by a random delay between 0 and MAX_RTR_SOLICITATION_DELAY if the address being checked is configured by a router advertisement message sent to a multicast address." => missing

-- partial: Link.Nd.Host.Memberships states membership of all-nodes and each tentative address's solicited-node group; no rule states that datagrams to those groups are received and processed during the delay before the join (Link.Nd.Host.DadTimes)
#rfc_requirement "RFC 4862" "§5.4.2 s15"
  "In order to improve the robustness of the Duplicate Address Detection algorithm, an interface MUST receive and process datagrams sent to the all-nodes multicast address or solicited-node multicast address of the tentative address during the delay period." => missing

#rfc_requirement "RFC 4862" "§5.4.3 s5"
  "In all cases, a node MUST NOT respond to a Neighbor Solicitation for a tentative address." => stated Link.Nd.Encodes Link.Nd.Sender.WellFormed

-- partial: Link.Nd.Host.TestEnds and Link.Nd.Host.Assigns state that a duplicate is never assigned (the MUST NOT); no rule states logging a system management error (the SHOULD)
#rfc_requirement "RFC 4862" "§5.4.5 s1"
  "A tentative address that is determined to be a duplicate as described above MUST NOT be assigned to an interface, and the node SHOULD log a system management error." => missing

-- partial: Link.Nd.Host.TestEnds permits disabling IP operation only for a hardware-based link-local address, and Link.Nd.IpDisabled states what a disabled interface does; no rule states that IP operation is disabled in that case (the SHOULD)
#rfc_requirement "RFC 4862" "§5.4.5 s2"
  "If the address is a link-local address formed from an interface identifier based on the hardware address, which is supposed to be uniquely assigned (e.g., EUI-64 for an Ethernet interface), IP operation on the interface SHOULD be disabled." => missing

#rfc_requirement "RFC 4862" "§5.5 s3"
  "Creation of global addresses as described in this section SHOULD be locally configurable." => missing

-- partial: Link.Nd.Host.autoconfigureDefault is the Bool constant true, but no rule uses it to enable the processing
#rfc_requirement "RFC 4862" "§5.5 s4"
  "However, the processing described below MUST be enabled by default." => missing

-- partial: Link.Nd.Host.slaac (a function computing data, not a rule) ignores the option when prefix length plus interface identifier length is not 128; no Prop or Bool rule states it
#rfc_requirement "RFC 4862" "§5.5.3 s8"
  "If the sum of the prefix length and interface identifier length does not equal 128 bits, the Prefix Information option MUST be ignored." => missing

-- partial: Link.Nd.Host.AddressState.valid states that a deprecated address may be a source; no rule states that it is kept for existing communications or avoided for new ones when a non-deprecated address of sufficient scope exists
#rfc_requirement "RFC 4862" "§5.5.4 s2"
  "A deprecated address SHOULD continue to be used as a source address in existing communications, but SHOULD NOT be used to initiate new communications if an alternate (non-deprecated) address of sufficient scope can easily be used instead." => missing

-- partial: Link.Nd.Host.AddressState.valid states that a deprecated address is valid as a destination, and FictionetSpec.Ip.Host.AssignedAfter keeps it assigned after a deprecated report; no rule requires IP (own6) and TCP/UDP to go on accepting and processing datagrams to it as normal
#rfc_requirement "RFC 4862" "§5.5.4 s5"
  "IP and higher layers (e.g., TCP, UDP) MUST continue to accept and process datagrams destined to a deprecated address as normal since a deprecated address is still a valid address for the interface." => missing

#rfc_requirement "RFC 4862" "§5.5.4 s7"
  "An implementation MAY prevent any new communication from using a deprecated address, but system management MUST have the ability to disable such a facility, and the facility MUST be disabled by default." => missing

-- note: FictionetSpec.Ip.Host.OwnOnlyAssigned is a rule no model or theorem uses: the whole-host IP model (core/verification/rfc-form RfcFormIpHost) has own6 fixed for the run and takes no address report; the runtime gives IP only addresses the link reports assigned (crates/stack/src/lib.rs configure6), but no claim states that
#rfc_requirement "RFC 4862" "§5.5.4 s12"
  "An invalid address MUST NOT be used as a source address in outgoing communications and MUST NOT be recognized as a destination on a receiving interface." => stated Link.Nd.Host.Ages FictionetSpec.Ip.Host.OwnOnlyAssigned FictionetSpec.Ip.Host.Addressed6 FictionetSpec.Ip.Ipv6NodeMaySend

#rfc_requirement "RFC 4862" "§5.6 s9"
  "In any case, if there is no security difference, the most recently obtained values SHOULD have precedence over information learned earlier." => missing

#rfc_requirements "RFC 4862"
