import RfcRequirements.Command
import Link.Facts.HostRules
import Link.Facts.NdHost
import Link.Facts.Core

/-! # RFC 4861

IPv6 Neighbor Discovery: every sentence with a BCP 14 MUST, SHALL, SHOULD, REQUIRED or RECOMMENDED.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc4861.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 4861" "rfc4861.txt" "upper"

#rfc_requirement "RFC 4861" "§2.3 s8"
  "All interfaces on routers MUST have a link-local address." => not_applicable "RFC 4861 §2.3: \"All interfaces on routers MUST have a link-local address\"; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§2.4 s1"
  "The keywords MUST, MUST NOT, REQUIRED, SHALL, SHALL NOT, SHOULD, SHOULD NOT, RECOMMENDED, MAY, and OPTIONAL, when they appear in this document, are to be interpreted as described in [KEYWORDS]." => not_applicable "RFC 4861 §2.4: the sentence only says how \"The keywords MUST, MUST NOT, ... MAY, and OPTIONAL\" are \"to be interpreted\"; it defines BCP 14 keywords and places no requirement on anyone"

#rfc_requirement "RFC 4861" "§4.1 s13"
  "It MUST be initialized to zero by the sender and MUST be ignored by the receiver." => stated Link.Nd.fixedReservedZero Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.1 s16"
  "MUST NOT be included if the Source Address is the unspecified address." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§4.1 s17"
  "Otherwise, it SHOULD be included on link layers that have addresses." => stated Link.Nd.Recommended

#rfc_requirement "RFC 4861" "§4.1 s19"
  "Receivers MUST silently ignore any options they do not recognize and continue processing the message." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.2 s4"
  "Source Address MUST be the link-local address assigned to the interface from which this message is sent." => not_applicable "RFC 4861 §4.2: \"Routers send out Router Advertisement messages periodically, or in response to Router Solicitations\"; the RA Source Address rule binds the RA sender, a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§4.2 s23"
  "It MUST be initialized to zero by the sender and MUST be ignored by the receiver." => stated Link.Nd.fixedReservedZero Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.2 s27"
  "A Lifetime of 0 indicates that the router is not a default router and SHOULD NOT appear on the default router list." => missing

#rfc_requirement "RFC 4861" "§4.2 s42"
  "MTU SHOULD be sent on links that have a variable MTU (as specified in the document that describes how to run IP over the particular link type)." => not_applicable "RFC 4861 §4.2: \"Routers send out Router Advertisement messages periodically, or in response to Router Solicitations\"; whether an RA carries an MTU option is the advertising router's choice, a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§4.2 s45"
  "A router SHOULD include all its on-link prefixes (except the link-local prefix) so that multihomed hosts have complete prefix information about on-link destinations for the links to which they attach." => not_applicable "RFC 4861 §4.2: \"A router SHOULD include all its on-link prefixes\" in its Router Advertisements; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§4.2 s48"
  "Receivers MUST silently ignore any options they do not recognize and continue processing the message." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.3 s14"
  "It MUST be initialized to zero by the sender and MUST be ignored by the receiver." => stated Link.Nd.fixedReservedZero Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.3 s16"
  "It MUST NOT be a multicast address." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§4.3 s19"
  "MUST NOT be included when the source IP address is the unspecified address." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§4.3 s20"
  "Otherwise, on link layers that have addresses this option MUST be included in multicast solicitations and SHOULD be included in unicast solicitations." => stated Link.Nd.Encodes Link.Nd.Recommended

#rfc_requirement "RFC 4861" "§4.3 s22"
  "Receivers MUST silently ignore any options they do not recognize and continue processing the message." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.4 s19"
  "It MUST NOT be set in multicast advertisements or in unsolicited unicast advertisements." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§4.4 s23"
  "It SHOULD NOT be set in solicited advertisements for anycast addresses and in solicited proxy advertisements." => stated Link.Nd.Recommended

-- partial: Link.Nd.Recommended states O set in other solicited advertisements (with the TLLA it also recommends); for unsolicited advertisements it allows O zero or one, so "SHOULD be set ... in unsolicited advertisements" is not stated
#rfc_requirement "RFC 4861" "§4.4 s24"
  "It SHOULD be set in other solicited advertisements and in unsolicited advertisements." => missing

#rfc_requirement "RFC 4861" "§4.4 s26"
  "It MUST be initialized to zero by the sender and MUST be ignored by the receiver." => stated Link.Nd.fixedReservedZero Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.4 s29"
  "The Target Address MUST NOT be a multicast address." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§4.4 s32"
  "This option MUST be included on link layers that have addresses when responding to multicast solicitations." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§4.4 s33"
  "When responding to a unicast Neighbor Solicitation this option SHOULD be included." => stated Link.Nd.Recommended

#rfc_requirement "RFC 4861" "§4.4 s34"
  "The option MUST be included for multicast solicitations in order to avoid infinite Neighbor Solicitation \"recursion\" when the peer node does not have a cache entry to return a Neighbor Advertisements message." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§4.4 s38"
  "Receivers MUST silently ignore any options they do not recognize and continue processing the message." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.5 s6"
  "Source Address MUST be the link-local address assigned to the interface from which this message is sent." => not_applicable "RFC 4861 §4.5: \"Routers send Redirect packets\"; §8.3: \"A host MUST NOT send Redirect messages\"; the Redirect Source Address rule binds the Redirect sender, a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§4.5 s15"
  "It MUST be initialized to zero by the sender and MUST be ignored by the receiver." => stated Link.Nd.fixedReservedZero Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.5 s17"
  "When the target is the actual endpoint of communication, i.e., the destination is a neighbor, the Target Address field MUST contain the same value as the ICMP Destination Address field." => not_applicable "RFC 4861 §4.5: \"Routers send Redirect packets\"; §8.3: \"A host MUST NOT send Redirect messages\"; the Target Address is chosen by the redirecting router, a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§4.5 s18"
  "Otherwise, the target is a better first-hop router and the Target Address MUST be the router's link-local address so that hosts can uniquely identify routers." => not_applicable "RFC 4861 §4.5: \"Routers send Redirect packets\"; §8.3: \"A host MUST NOT send Redirect messages\"; \"the Target Address MUST be the router's link-local address\" is chosen by the redirecting router, a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§4.5 s22"
  "It SHOULD be included (if known)." => not_applicable "RFC 4861 §4.5: \"Routers send Redirect packets\"; §8.3: \"A host MUST NOT send Redirect messages\"; including the Target link-layer address option is the Redirect sender's duty, a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§4.5 s24"
  "In such cases, the option MUST be included in Redirect messages." => not_applicable "RFC 4861 §4.5: \"Routers send Redirect packets\"; §8.3: \"A host MUST NOT send Redirect messages\"; \"the option MUST be included in Redirect messages\" binds the Redirect sender, a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§4.6 s12"
  "Nodes MUST silently discard an ND packet that contains an option with length zero." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.6.1 s12"
  "These options MUST be silently ignored for other Neighbor Discovery messages." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.6.2 s13"
  "In other words, if the L flag is not set a host MUST NOT conclude that an address derived from the prefix is off-link." => stated Link.Nd.OnLinkEffects Link.Nd.ReceivesWithOnLink

#rfc_requirement "RFC 4861" "§4.6.2 s14"
  "That is, it MUST NOT update a previous indication that the address is on-link." => stated Link.Nd.OnLinkEffects Link.Nd.ReceivesWithOnLink

#rfc_requirement "RFC 4861" "§4.6.2 s18"
  "It MUST be initialized to zero by the sender and MUST be ignored by the receiver." => stated Link.Nd.optionSenderOk Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.6.2 s27"
  "Note that the value of this field MUST NOT exceed the Valid Lifetime field to avoid preferring addresses that are no longer valid." => not_applicable "RFC 4861 §4.6.2: \"The Prefix Information option appears in Router Advertisement packets\", and §4.2: \"Routers send out Router Advertisement messages\"; the limit on the Preferred Lifetime field binds the option's sender, a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§4.6.2 s29"
  "It MUST be initialized to zero by the sender and MUST be ignored by the receiver." => stated Link.Nd.optionSenderOk Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.6.2 s32"
  "The bits in the prefix after the prefix length are reserved and MUST be initialized to zero by the sender and ignored by the receiver." => stated Link.Nd.optionSenderOk Link.Nd.Receives

-- partial: Link.Nd.NoLinkLocalPrefix (via Link.Nd.Recommended) states the router half, and Link.Nd.mustIgnore with Link.Nd.Receives makes a host ignore a link-local prefix option with L or A set; with both flags clear Link.Nd.mayIgnore only permits ignoring it, so the host SHOULD is not required
#rfc_requirement "RFC 4861" "§4.6.2 s33"
  "A router SHOULD NOT send a prefix option for the link-local prefix and a host SHOULD ignore such a prefix option." => missing

#rfc_requirement "RFC 4861" "§4.6.2 s35"
  "The Prefix Information option appears in Router Advertisement packets and MUST be silently ignored for other messages." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.6.3 s6"
  "They MUST be initialized to zero by the sender and MUST be ignored by the receiver." => stated Link.Nd.optionSenderOk Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.6.3 s9"
  "This option MUST be silently ignored for other Neighbor Discovery messages." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.6.4 s6"
  "It MUST be initialized to zero by the sender and MUST be ignored by the receiver." => stated Link.Nd.optionSenderOk Link.Nd.Receives

#rfc_requirement "RFC 4861" "§4.6.4 s10"
  "This option MUST be silently ignored for other Neighbor Discovery messages." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§5.1 s14"
  "Received Router Advertisements SHOULD NOT modify the invalidation timer for the link-local prefix." => stated Link.Nd.OnLinkEffects Link.Nd.ReceivesWithOnLink

#rfc_requirement "RFC 4861" "§11.2 s9"
  "In any case, if either [IPv6-AUTH] or [IPv6-ESP] is used, ND packets MUST be verified for the purpose of authentication." => stated Link.Nd.ExtensionChain.authentication Link.Nd.ExtensionChain.esp Link.Nd.ReceivesInEthernet

#rfc_requirement "RFC 4861" "§11.2 s10"
  "Packets that fail authentication checks MUST be silently discarded." => stated Link.Nd.ExtensionChain.authentication Link.Nd.ExtensionChain.esp Link.Nd.ReceivesInEthernet

-- note: equal in the whole-host model: Link.Nd.Host.nsLearn (the one ND message without host/router information that updates the cache) never changes IsRouter, applied by core/verification/rfc-form RfcFormLinkCalls.Accepts; this map cites rfc/ rules only
#rfc_requirement "RFC 4861" "§D s14"
  "But when there is no host vs. router information in the ND message, the receipt of the message MUST NOT cause a change to the IsRouter state." => missing

#rfc_requirement "RFC 4861" "§6.1.1 s1"
  "Hosts MUST silently discard any received Router Solicitation Messages." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§6.1.1 s2"
  "A router MUST silently discard any received Router Solicitation messages that do not satisfy all of the following validity checks:" => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§6.1.1 s9"
  "The contents of the Reserved field, and of any unrecognized options, MUST be ignored." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§6.1.1 s11"
  "The contents of any defined options that are not specified to be used with Router Solicitation messages MUST be ignored and the packet processed as normal." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§6.1.2 s1"
  "A node MUST silently discard any received Router Advertisement messages that do not satisfy all of the following validity checks:" => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§6.1.2 s9"
  "The contents of the Reserved field, and of any unrecognized options, MUST be ignored." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§6.1.2 s11"
  "The contents of any defined options that are not specified to be used with Router Advertisement messages MUST be ignored and the packet processed as normal." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§6.2.1 s1"
  "A router MUST allow for the following conceptual variables to be configured by system management." => not_applicable "RFC 4861 §6.2.1: 'A router MUST allow for the following conceptual variables to be configured by system management'; router configuration variables, a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.1 s10"
  "Default: FALSE Note that AdvSendAdvertisements MUST be FALSE by default so that a node will not accidentally start acting as a router unless it is explicitly configured by system management to send Router Advertisements." => not_applicable "RFC 4861 §6.2.1: AdvSendAdvertisements is one of the router configuration variables that 'A router MUST allow ... to be configured'; a router-only requirement, this is a host, which by §6.2.4 'MUST NOT send Router Advertisement messages at any time'"

#rfc_requirement "RFC 4861" "§6.2.1 s12"
  "MUST be no less than 4 seconds and no greater than 1800 seconds." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§6.2.1 s14"
  "MUST be no less than 3 seconds and no greater than .75 * MaxRtrAdvInterval." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§6.2.1 s25"
  "MUST be no greater than 3,600,000 milliseconds (1 hour)." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§6.2.1 s35"
  "MUST be either zero or between MaxRtrAdvInterval and 9000 seconds." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§6.2.1 s41"
  "The link-local prefix SHOULD NOT be included in the list of advertised prefixes." => not_applicable "RFC 4861 §6.2.1: AdvPrefixList, the router configuration variable of prefixes a router advertises; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.1 s56"
  "This value MUST NOT be larger than AdvValidLifetime." => stated Link.Nd.optionSenderOk

#rfc_requirement "RFC 4861" "§6.2.1 s63"
  "However, external router behavior MUST be the same as host behavior with respect to these variables." => not_applicable "RFC 4861 §6.2.1: 'external router behavior MUST be the same as host behavior'; it binds routers only, a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.2 s2"
  "A router MUST NOT send Router Advertisements out any interface that is not an advertising interface." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§6.2.2 s6"
  "A router MUST join the all-routers multicast address on an advertising interface." => not_applicable "RFC 4861 §6.2.2: 'A router MUST join the all-routers multicast address on an advertising interface'; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.3 s23"
  "However, when responding to a Router Solicitation or while sending the first few initial unsolicited advertisements, a router SHOULD include all options so that all information (e.g., prefixes) is propagated quickly during system initialization." => not_applicable "RFC 4861 §6.2.3: 'a router SHOULD include all options' in the Router Advertisements it sends; a router-only requirement, this is a host"

-- partial: Link.Nd.Encodes states a host sends no Router Advertisement while its advertisement state is disabled (the default) or advertisingRouter; it permits a host-role sender in the formerRouter or finalAdvertisements state to send Router Advertisements with Router Lifetime zero, so "at any time" is not stated
-- note: the whole-host model has no event that sends a Router Advertisement (core/verification/rfc-form RfcFormLinkCalls.Ev sends only NA, NS, DAD NS and RS frames of its own), so the host there never sends one
#rfc_requirement "RFC 4861" "§6.2.4 s1"
  "A host MUST NOT send Router Advertisement messages at any time." => missing

#rfc_requirement "RFC 4861" "§6.2.4 s5"
  "For the first few advertisements (up to MAX_INITIAL_RTR_ADVERTISEMENTS) sent from an interface when it becomes an advertising interface, if the randomly chosen interval is greater than MAX_INITIAL_RTR_ADVERT_INTERVAL, the timer SHOULD be set to MAX_INITIAL_RTR_ADVERT_INTERVAL instead." => not_applicable "RFC 4861 §6.2.4: the timer of the first advertisements 'sent from an interface when it becomes an advertising interface'; advertising interfaces are a router's, a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.5 s3"
  "In such cases, the router SHOULD transmit one or more (but not more than MAX_FINAL_RTR_ADVERTISEMENTS) final multicast Router Advertisements on the interface with a Router Lifetime field of zero." => not_applicable "RFC 4861 §6.2.5: 'the router SHOULD transmit one or more ... final multicast Router Advertisements' when an interface ceases to be an advertising interface; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.5 s4"
  "In the case of a router becoming a host, the system SHOULD also depart from the all-routers IP multicast group on all interfaces on which the router supports IP multicast (whether or not they had been advertising interfaces)." => not_applicable "RFC 4861 §6.2.5: 'In the case of a router becoming a host'; it applies to a system that was a router and leaves the all-routers group it joined as one (§6.2.2), a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.5 s5"
  "In addition, the host MUST ensure that subsequent Neighbor Advertisement messages sent from the interface have the Router flag set to zero." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§6.2.5 s7"
  "In such cases, subsequent Router Advertisements MUST set the Router Lifetime field to zero." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§6.2.6 s1"
  "A host MUST silently discard any received Router Solicitation messages." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§6.2.6 s5"
  "In all cases, Router Advertisements sent in response to a Router Solicitation MUST be delayed by a random time between 0 and MAX_RA_DELAY_TIME seconds." => stated Link.Nd.Host.SolicitedRaDelay

#rfc_requirement "RFC 4861" "§6.2.6 s7"
  "In addition, consecutive Router Advertisements sent to the all-nodes multicast address MUST be rate limited to no more than one advertisement every MIN_DELAY_BETWEEN_RAS seconds." => stated Link.Nd.Host.MulticastRaSpacing

#rfc_requirement "RFC 4861" "§6.2.6 s15"
  "In all cases, however, unsolicited multicast advertisements MUST NOT be sent more frequently than indicated by MinRtrAdvInterval." => stated Link.Nd.Host.UnsolicitedRaSpacing

#rfc_requirement "RFC 4861" "§6.2.6 s16"
  "Router Solicitations in which the Source Address is the unspecified address MUST NOT update the router's Neighbor Cache; solicitations with a proper source address update the Neighbor Cache as follows." => not_applicable "RFC 4861 §6.2.6: 'MUST NOT update the router's Neighbor Cache'; processing of Router Solicitations, which hosts discard (§6.2.6 'A host MUST silently discard any received Router Solicitation messages'); a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.6 s17"
  "If the router already has a Neighbor Cache entry for the solicitation's sender, the solicitation contains a Source Link-Layer Address option, and the received link-layer address differs from that already in the cache, then the link-layer address SHOULD be updated in the appropriate Neighbor Cache entry, and its reachability state MUST also be set to STALE." => not_applicable "RFC 4861 §6.2.6: 'If the router already has a Neighbor Cache entry for the solicitation's sender'; processing of Router Solicitations, which hosts discard; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.6 s20"
  "Whether or not a Source Link-Layer Address option is provided, if a Neighbor Cache entry for the solicitation's sender exists (or is created) the entry's IsRouter flag MUST be set to FALSE." => not_applicable "RFC 4861 §6.2.6: the IsRouter update for a Router Solicitation's sender, part of a router's processing of Router Solicitations, which hosts discard; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.7 s1"
  "Routers SHOULD inspect valid Router Advertisements sent by other routers and verify that the routers are advertising consistent information on a link." => not_applicable "RFC 4861 §6.2.7: 'Routers SHOULD inspect valid Router Advertisements sent by other routers'; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.7 s2"
  "Detected inconsistencies indicate that one or more routers might be misconfigured and SHOULD be logged to system or network management." => not_applicable "RFC 4861 §6.2.7: logging of inconsistencies found by 'Routers' inspecting other routers' advertisements; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.7 s4"
  "- Cur Hop Limit values (except for the unspecified value of zero other inconsistencies SHOULD be logged to system network management)." => not_applicable "RFC 4861 §6.2.7: the Cur Hop Limit check in the list of what routers inspect in other routers' advertisements; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.7 s11"
  "Due to link propagation delays and potentially poorly synchronized clocks between the routers such comparison SHOULD allow some time skew." => not_applicable "RFC 4861 §6.2.7: the lifetime comparison routers make when inspecting other routers' advertisements; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.7 s14"
  "The logging of errors SHOULD be restricted to conflicting information that causes hosts to switch from one value to another with each received advertisement." => not_applicable "RFC 4861 §6.2.7: logging by routers of inconsistent advertisements from other routers; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.8 s7"
  "If a router changes the link-local address for one of its interfaces, it SHOULD inform hosts of this change." => not_applicable "RFC 4861 §6.2.8: 'If a router changes the link-local address for one of its interfaces, it SHOULD inform hosts'; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§6.2.8 s8"
  "The router SHOULD multicast a few Router Advertisements from the old link-local address with the Router Lifetime field set to zero and also multicast a few Router Advertisements from the new link-local address." => not_applicable "RFC 4861 §6.2.8: 'The router SHOULD multicast a few Router Advertisements'; a router-only requirement, this is a host"

-- partial: Link.Nd.OnLinkEffects states a Prefix List entry changes only through a Prefix Information option for that prefix; that an advertisement leaves the other Default Router List entries and host variables in place is stated only by the data functions routerUpdate and raVariables, not by a rule
#rfc_requirement "RFC 4861" "§6.3.4 s3"
  "Hosts accept the union of all received information; the receipt of a Router Advertisement MUST NOT invalidate all information received in a previous advertisement or from another source." => missing

-- partial: FictionetSpec.Ip.Host.LinkParametersReceived states IP keeps its hop limit when the link hands up a zero CurHopLimit; that unspecified Cur Hop Limit, Reachable Time and Retrans Timer fields keep the link's current values is stated only by the data function raVariables, not by a rule
#rfc_requirement "RFC 4861" "§6.3.4 s7"
  "In particular, a host MUST NOT interpret the unspecified value as meaning change back to the default value that was in use before the first Router Advertisement was received." => missing

-- partial: Link.Nd.Host.RouterRetention states the MUST (a Default Router List of capacity at least two); the SHOULD retain more is not stated
#rfc_requirement "RFC 4861" "§6.3.4 s14"
  "However, a host MUST retain at least two router addresses and SHOULD retain more." => missing

-- partial: FictionetSpec.Ip.Host.LinkParametersReceived states IP adopts a non-zero CurHopLimit the link hands up; setting the host's CurHopLimit from the received Cur Hop Limit field is stated only by the data function raVariables, not by a rule
#rfc_requirement "RFC 4861" "§6.3.4 s17"
  "If the received Cur Hop Limit value is non-zero, the host SHOULD set its CurHopLimit variable to the received value." => missing

#rfc_requirement "RFC 4861" "§6.3.4 s18"
  "If the received Reachable Time value is non-zero, the host SHOULD set its BaseReachableTime variable to the received value." => missing

-- partial: Link.Nd.Host.ReachableTimeOk states the range of a ReachableTime value; recomputing it when BaseReachableTime changes is stated only by the data function raVariables, not by a rule
#rfc_requirement "RFC 4861" "§6.3.4 s19"
  "If the new value differs from the previous value, the host SHOULD re-compute a new random ReachableTime value." => missing

#rfc_requirement "RFC 4861" "§6.3.4 s23"
  "In such cases, an implementation SHOULD ensure that a new random value gets re-computed at least once every few hours." => missing

#rfc_requirement "RFC 4861" "§6.3.4 s24"
  "The RetransTimer variable SHOULD be copied from the Retrans Timer field, if the received value is non-zero." => missing

#rfc_requirement "RFC 4861" "§6.3.4 s26"
  "If the advertisement contains a Source Link-Layer Address option, the link-layer address SHOULD be recorded in the Neighbor Cache entry for the router (creating an entry if necessary) and the IsRouter flag in the Neighbor Cache entry MUST be set to TRUE." => missing

#rfc_requirement "RFC 4861" "§6.3.4 s27"
  "If no Source Link-Layer Address is included, but a corresponding Neighbor Cache entry exists, its IsRouter flag MUST be set to TRUE." => missing

#rfc_requirement "RFC 4861" "§6.3.4 s29"
  "If a Neighbor Cache entry is created for the router, its reachability state MUST be set to STALE as specified in Section 7.3.3." => missing

#rfc_requirement "RFC 4861" "§6.3.4 s30"
  "If a cache entry already exists and is updated with a different link-layer address, the reachability state MUST also be set to STALE." => missing

-- partial: Link.Nd.mustIgnore states an MTU option below 1280 or above the Ethernet maximum (or a configured MTU) is ignored, and FictionetSpec.Ip.Host.LinkParametersReceived states IP adopts a link MTU of at least 1280 handed up; copying the option's value into LinkMTU is stated only by the data function raVariables, not by a rule
#rfc_requirement "RFC 4861" "§6.3.4 s31"
  "If the MTU option is present, hosts SHOULD copy the option's value into LinkMTU so long as the value is greater than or equal to the minimum link MTU [IPv6] and does not exceed the maximum LinkMTU value specified in the link-type-specific document (e.g., [IPv6-ETHER])." => missing

#rfc_requirement "RFC 4861" "§6.3.4 s33"
  "Note, however, that a Prefix Information option with the on-link flag set to zero conveys no information concerning on-link determination and MUST NOT be interpreted to mean that addresses covered by the prefix are off-link." => stated Link.Nd.OnLinkEffects

#rfc_requirement "RFC 4861" "§6.3.5 s5"
  "When removing a router from the Default Router list, the node MUST update the Destination Cache in such a way that all entries using the router perform next-hop determination again rather than continue sending traffic to the (deleted) router." => missing

#rfc_requirement "RFC 4861" "§6.3.6 s6"
  "1) Routers that are reachable or probably reachable (i.e., in any state other than INCOMPLETE) SHOULD be preferred over routers whose reachability is unknown or suspect (i.e., in the INCOMPLETE state, or for which no Neighbor Cache entry exists)." => stated Link.Nd.Host.SelectsRouter

#rfc_requirement "RFC 4861" "§6.3.6 s8"
  "2) When no routers on the list are known to be reachable or probably reachable, routers SHOULD be selected in a round-robin fashion, so that subsequent requests for a default router do not return the same router until all other routers have been selected." => stated Link.Nd.Host.RoundRobin

#rfc_requirement "RFC 4861" "§6.3.7 s2"
  "To obtain Router Advertisements quickly, a host SHOULD transmit up to MAX_RTR_SOLICITATIONS Router Solicitation messages, each separated by at least RTR_SOLICITATION_INTERVAL seconds." => stated Link.Nd.Host.RsTimes

-- partial: Link.Nd.linkAddrOk (through Link.Nd.Encodes) states a Source Link-Layer Address option, when present, carries the interface's MAC; that a solicitation from a specified source includes the option is not stated
#rfc_requirement "RFC 4861" "§6.3.7 s11"
  "The Source Link-Layer Address option SHOULD be set to the host's link-layer address, if the IP source address is not the unspecified address." => missing

#rfc_requirement "RFC 4861" "§6.3.7 s12"
  "Before a host sends an initial solicitation, it SHOULD delay the transmission for a random amount of time between 0 and MAX_RTR_SOLICITATION_DELAY." => stated Link.Nd.Host.RsTimes Link.Nd.Host.RsOwed

#rfc_requirement "RFC 4861" "§6.3.7 s22"
  "Once the host sends a Router Solicitation, and receives a valid Router Advertisement with a non-zero Router Lifetime, the host MUST desist from sending additional solicitations on that interface, until the next time one of the above events occurs." => stated Link.Nd.Host.RsTimes

#rfc_requirement "RFC 4861" "§6.3.7 s23"
  "Moreover, a host SHOULD send at least one solicitation in the case where an advertisement is received prior to having sent a solicitation." => missing

#rfc_requirement "RFC 4861" "§7.1.1 s1"
  "A node MUST silently discard any received Neighbor Solicitation messages that do not satisfy all of the following validity checks:" => stated Link.Nd.Receives Link.Nd.Valid

#rfc_requirement "RFC 4861" "§7.1.1 s10"
  "The contents of the Reserved field, and of any unrecognized options, MUST be ignored." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§7.1.1 s12"
  "The contents of any defined options that are not specified to be used with Neighbor Solicitation messages MUST be ignored and the packet processed as normal." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§7.1.2 s1"
  "A node MUST silently discard any received Neighbor Advertisement messages that do not satisfy all of the following validity checks:" => stated Link.Nd.Receives Link.Nd.Valid

#rfc_requirement "RFC 4861" "§7.1.2 s9"
  "The contents of the Reserved field, and of any unrecognized options, MUST be ignored." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§7.1.2 s11"
  "The contents of any defined options that are not specified to be used with Neighbor Advertisement messages MUST be ignored and the packet processed as normal." => stated Link.Nd.Receives

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.nsLearn / redirectLearn / raLearn to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2 s5"
  "These messages MUST NOT create or update neighbor cache entries, except with respect to the IsRouter flag as specified in Sections 6.3.4 and 7.2.5." => missing

#rfc_requirement "RFC 4861" "§7.2.1 s1"
  "When a multicast-capable interface becomes enabled, the node MUST join the all-nodes multicast address on that interface, as well as the solicited-node multicast address corresponding to each of the IP addresses assigned to the interface." => stated Link.Nd.Host.Memberships

-- partial: Link.Nd.Host.Memberships states joining the solicited-node group of each new address; leaving the group of a removed address is not stated (Link.Nd.Host.Leaves only forbids leaving a group still in use)
#rfc_requirement "RFC 4861" "§7.2.1 s4"
  "In such cases the node MUST join and leave the solicited-node multicast address corresponding to the new and old addresses, respectively." => missing

#rfc_requirement "RFC 4861" "§7.2.1 s6"
  "Note that multiple unicast addresses may map into the same solicited-node multicast address; a node MUST NOT leave the solicited-node multicast group until all assigned addresses corresponding to that multicast address have been removed." => stated Link.Nd.Host.Leaves

#rfc_requirement "RFC 4861" "§7.2.2 s4"
  "If the source address of the packet prompting the solicitation is the same as one of the addresses assigned to the outgoing interface, that address SHOULD be placed in the IP Source Address of the outgoing solicitation." => stated Link.Nd.Host.solicitationSource

#rfc_requirement "RFC 4861" "§7.2.2 s7"
  "If the solicitation is being sent to a solicited-node multicast address, the sender MUST include its link-layer address (if it has one) as a Source Link-Layer Address option." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§7.2.2 s8"
  "Otherwise, the sender SHOULD include its link-layer address (if it has one) as a Source Link-Layer Address option." => stated Link.Nd.Recommended

-- partial: Link.Nd.Host.QueueCapacity states the queue holds at least one packet; retaining packets per neighbor while resolution is pending is only the function Link.Nd.Host.enqueue, not a rule
#rfc_requirement "RFC 4861" "§7.2.2 s13"
  "While waiting for address resolution to complete, the sender MUST, for each neighbor, retain a small queue of packets waiting for address resolution to complete." => missing

#rfc_requirement "RFC 4861" "§7.2.2 s14"
  "The queue MUST hold at least one packet, and MAY contain more." => stated Link.Nd.Host.QueueCapacity

-- note: Link.Nd.Host.QueueCapacity sets only a lower bound (1 <= capacity); no rule bounds the queue to a small value
#rfc_requirement "RFC 4861" "§7.2.2 s15"
  "However, the number of queued packets per neighbor SHOULD be limited to some small value." => missing

-- note: Link.Nd.Host.enqueue is a function no model uses: an IPv6 packet awaiting resolution waits in IP (core/verification/rfc-form RfcFormLinkCalls: 'the packets queued for it wait in IP'), so no per-neighbor queue or overflow rule is stated
#rfc_requirement "RFC 4861" "§7.2.2 s16"
  "When a queue overflows, the new arrival SHOULD replace the oldest entry." => missing

-- partial: Link.Nd.Host.NudAllows states a retransmitted NS on each retransmit timeout of an INCOMPLETE entry; that the timer runs approximately every RetransTimer milliseconds is not stated
#rfc_requirement "RFC 4861" "§7.2.2 s18"
  "While awaiting a response, the sender SHOULD retransmit Neighbor Solicitation messages approximately every RetransTimer milliseconds, even in the absence of additional traffic to the neighbor." => missing

#rfc_requirement "RFC 4861" "§7.2.2 s19"
  "Retransmissions MUST be rate-limited to at most one solicitation per neighbor every RetransTimer milliseconds." => stated Link.Nd.Host.NsSpacing

#rfc_requirement "RFC 4861" "§7.2.2 s21"
  "The sender MUST return ICMP destination unreachable indications with code 3 (Address Unreachable) for each packet queued awaiting address resolution." => stated Link.Nd.Host.NudAllows

#rfc_requirement "RFC 4861" "§7.2.3 s1"
  "A valid Neighbor Solicitation that does not meet any of the following requirements MUST be silently discarded:" => stated Link.Nd.Receives Link.Nd.Valid

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.nsLearn to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.3 s5"
  "If the Source Address is not the unspecified address and, on link layers that have addresses, the solicitation includes a Source Link-Layer Address option, then the recipient SHOULD create or update the Neighbor Cache entry for the IP Source Address of the solicitation." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.nsLearn to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.3 s6"
  "If an entry does not already exist, the node SHOULD create a new one and set its reachability state to STALE as specified in Section 7.3.3." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.nsLearn to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.3 s7"
  "If an entry already exists, and the cached link-layer address differs from the one in the received Source Link-Layer option, the cached address should be replaced by the received address, and the entry's reachability state MUST be set to STALE." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.nsLearn to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.3 s8"
  "If a Neighbor Cache entry is created, the IsRouter flag SHOULD be set to FALSE." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.nsLearn to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.3 s11"
  "If a Neighbor Cache entry already exists, its IsRouter flag MUST NOT be modified." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.nsLearn to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.3 s12"
  "If the Source Address is the unspecified address, the node MUST NOT create or update the Neighbor Cache entry." => missing

#rfc_requirement "RFC 4861" "§7.2.4 s4"
  "If the solicitation's IP Destination Address is a multicast address, the Target Link-Layer option MUST be included in the advertisement." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§7.2.4 s5"
  "Furthermore, if the node is a router, it MUST set the Router flag to one; otherwise, it MUST set the flag to zero." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§7.2.4 s6"
  "If the Target Address is either an anycast address or a unicast address for which the node is providing proxy service, or the Target Link-Layer Address option is not included, the Override flag SHOULD be set to zero." => stated Link.Nd.Recommended

#rfc_requirement "RFC 4861" "§7.2.4 s7"
  "Otherwise, the Override flag SHOULD be set to one." => stated Link.Nd.Recommended

#rfc_requirement "RFC 4861" "§7.2.4 s9"
  "If the source of the solicitation is the unspecified address, the node MUST set the Solicited flag to zero and multicast the advertisement to the all-nodes address." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§7.2.4 s10"
  "Otherwise, the node MUST set the Solicited flag to one and unicast the advertisement to the Source Address of the solicitation." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§7.2.4 s11"
  "If the Target Address is an anycast address, the sender SHOULD delay sending a response for a random time between 0 and MAX_ANYCAST_DELAY_TIME seconds." => stated Link.Nd.Host.AnycastNaDelayRecommended

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.naUpdate to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.5 s2"
  "If no entry exists, the advertisement SHOULD be silently discarded." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.naUpdate to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.5 s6"
  "If the link layer has addresses and no Target Link-Layer Address option is included, the receiving node SHOULD silently discard the received advertisement." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.naUpdate to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.5 s16"
  "Otherwise, the received advertisement should be ignored and MUST NOT update the cache." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.naUpdate to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.5 s18"
  "If the Override flag is set, or the supplied link-layer address is the same as that in the cache, or no Target Link-Layer Address option was supplied, the received advertisement MUST update the Neighbor Cache entry as follows:" => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.naUpdate to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.5 s19"
  "- The link-layer address in the Target Link-Layer Address option MUST be inserted in the cache (if one is supplied and differs from the already recorded address)." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.naUpdate to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.5 s20"
  "- If the Solicited flag is set, the state of the entry MUST be set to REACHABLE." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.naUpdate to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.5 s21"
  "If the Solicited flag is zero and the link- layer address was updated with a different address, the state MUST be set to STALE." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.naUpdate to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.5 s28"
  "- The IsRouter flag in the cache entry MUST be set based on the Router flag in the received advertisement." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.naUpdate (Action.removeRouter) / DestinationCache.dropRouter to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.2.5 s29"
  "In those cases where the IsRouter flag changes from TRUE to FALSE as a result of this update, the node MUST remove that router from the Default Router List and update the Destination Cache entries for all destinations using that neighbor as a router as specified in Section 7.3.3." => missing

#rfc_requirement "RFC 4861" "§7.2.6 s3"
  "These advertisements MUST be separated by at least RetransTimer seconds." => stated Link.Nd.Host.UnsolicitedNaTimes

#rfc_requirement "RFC 4861" "§7.2.6 s5"
  "The Solicited flag MUST be set to zero, in order to avoid confusing the Neighbor Unreachability Detection algorithm." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§7.2.6 s6"
  "If the node is a router, it MUST set the Router flag to one; otherwise, it MUST set it to zero." => stated Link.Nd.Encodes

-- note: Link.Nd.Host.UnsolicitedNaTimes spaces the advertisements for one target only; no rule spaces advertisements for different addresses
#rfc_requirement "RFC 4861" "§7.2.6 s12"
  "In such a case, the node SHOULD introduce a small delay between the sending of each advertisement to reduce the probability of the advertisements being lost due to congestion." => missing

#rfc_requirement "RFC 4861" "§7.2.7 s5"
  "First, Neighbor Advertisements sent in response to a Neighbor Solicitation SHOULD be delayed by a random time between 0 and MAX_ANYCAST_DELAY_TIME to reduce the probability of network congestion." => stated Link.Nd.Host.AnycastNaDelayRecommended

-- partial: Link.Nd.Recommended states Override 0 for an anycast target in an NA answering an NS; for unsolicited NAs for an anycast address it allows either value
#rfc_requirement "RFC 4861" "§7.2.7 s6"
  "Second, the Override flag in Neighbor Advertisements SHOULD be set to 0, so that when multiple advertisements are received, the first received advertisement is used rather than the most recently received advertisement." => missing

-- note: Link.Nd.Host.Memberships covers only assigned and tentative addresses, not addresses the node proxies for (proxy is modelled: Sender.proxied, Receiver.proxied)
#rfc_requirement "RFC 4861" "§7.2.8 s4"
  "A proxy MUST join the solicited-node multicast address(es) that correspond to the IP address(es) assigned to the node for which it is proxying." => missing

#rfc_requirement "RFC 4861" "§7.2.8 s5"
  "This SHOULD be done using a multicast listener discovery protocol such as [MLD] or [MLDv2]." => missing

#rfc_requirement "RFC 4861" "§7.2.8 s6"
  "All solicited proxy Neighbor Advertisement messages MUST have the Override flag set to zero." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§7.3.1 s8"
  "When available, this upper-layer information SHOULD be used." => stated Link.Nd.Host.NudAllows

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.naUpdate / raLearn to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.3.1 s12"
  "Receipt of other Neighbor Discovery messages, such as Router Advertisements and Neighbor Advertisement with the Solicited flag set to zero, MUST NOT be treated as a reachability confirmation." => missing

#rfc_requirement "RFC 4861" "§7.3.3 s5"
  "If address resolution fails, the entry SHOULD be deleted, so that subsequent traffic to that neighbor invokes the next-hop determination procedure again." => stated Link.Nd.Host.NudAllows

#rfc_requirement "RFC 4861" "§7.3.3 s17"
  "If no response is received after waiting RetransTimer milliseconds after sending the MAX_UNICAST_SOLICIT solicitations, retransmissions cease and the entry SHOULD be deleted." => stated Link.Nd.Host.NudAllows

#rfc_requirement "RFC 4861" "§7.3.3 s20"
  "A node MUST NOT send Neighbor Solicitations to the same neighbor more frequently than once every RetransTimer milliseconds." => stated Link.Nd.Host.NsSpacing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.nsLearn / raLearn / redirectLearn to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.3.3 s25"
  "In addition, should a cached link-layer address be modified due to receiving one of the above messages, the state SHOULD also be set to STALE to provide prompt verification that the path to the new link-layer address is working." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.naUpdate to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.3.3 s26"
  "To properly detect the case where a router switches from being a router to being a host (e.g., if its IP forwarding capability is turned off by system management), a node MUST compare the Router flag field in all received Neighbor Advertisement messages with the IsRouter flag recorded in the Neighbor Cache entry." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.naUpdate (Action.removeRouter) / DestinationCache.dropRouter to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§7.3.3 s27"
  "When a node detects that a neighbor has changed from being a router to being a host, the node MUST remove that router from the Default Router List and update the Destination Cache as described in Section 6.3.5." => missing

#rfc_requirement "RFC 4861" "§7.3.3 s32"
  "However, link-specific information MUST NOT be used to confirm the reachability of a neighbor; such information does not provide end-to-end confirmation between neighboring IP layers." => stated Link.Nd.Host.NudAllows

#rfc_requirement "RFC 4861" "§8 s4"
  "A router MUST be able to determine the link-local address for each of its neighboring routers in order to ensure that the target address in a Redirect message identifies the neighbor router by its link-local address." => not_applicable "RFC 4861 §8: 'A router MUST be able to determine the link-local address for each of its neighboring routers'; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§8.1 s1"
  "A host MUST silently discard any received Redirect message that does not satisfy all of the following validity checks:" => stated Link.Nd.Receives Link.Nd.Valid

#rfc_requirement "RFC 4861" "§8.1 s12"
  "The contents of the Reserved field, and of any unrecognized options, MUST be ignored." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§8.1 s14"
  "The contents of any defined options that are not specified to be used with Redirect messages MUST be ignored and the packet processed as normal." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§8.1 s16"
  "A host MUST NOT consider a redirect invalid just because the Target Address of the redirect is not covered under one of the link's prefixes." => stated Link.Nd.Valid

#rfc_requirement "RFC 4861" "§8.2 s1"
  "A router SHOULD send a redirect message, subject to rate limiting, whenever it forwards a packet that is not explicitly addressed to itself (i.e., a packet that is not source routed through the router) in which:" => not_applicable "RFC 4861 §8.2 Router Specification: 'A router SHOULD send a redirect message'; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§8.2 s5"
  "If the target is a router, that router's link-local address MUST be used." => not_applicable "RFC 4861 §8.2 Router Specification: Target Address of a Redirect a router sends; a router-only requirement, this is a host (§8.3: 'A host MUST NOT send Redirect messages')"

#rfc_requirement "RFC 4861" "§8.2 s6"
  "If the target is a host, the target address field MUST be set to the same value as the Destination Address field." => not_applicable "RFC 4861 §8.2 Router Specification: Target Address of a Redirect a router sends; a router-only requirement, this is a host (§8.3: 'A host MUST NOT send Redirect messages')"

#rfc_requirement "RFC 4861" "§8.2 s11"
  "A router MUST limit the rate at which Redirect messages are sent, in order to limit the bandwidth and processing costs incurred by the Redirect messages when the source does not correctly respond to the Redirects, or the source chooses to ignore unauthenticated Redirect messages." => not_applicable "RFC 4861 §8.2 Router Specification: 'A router MUST limit the rate at which Redirect messages are sent'; a router-only requirement, this is a host"

#rfc_requirement "RFC 4861" "§8.2 s13"
  "A router MUST NOT update its routing tables upon receipt of a Redirect." => not_applicable "RFC 4861 §8.2 Router Specification: 'A router MUST NOT update its routing tables upon receipt of a Redirect'; a router-only requirement, this is a host"

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.DestinationCache.redirect to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§8.3 s1"
  "A host receiving a valid redirect SHOULD update its Destination Cache accordingly so that subsequent traffic goes to the specified target." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.DestinationCache.redirect to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§8.3 s2"
  "If no Destination Cache entry exists for the destination, an implementation SHOULD create such an entry." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.redirectLearn to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§8.3 s5"
  "If a Neighbor Cache entry is created for the target, its reachability state MUST be set to STALE as specified in Section 7.3.3." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.redirectLearn to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§8.3 s6"
  "If a cache entry already existed and it is updated with a different link-layer address, its reachability state MUST also be set to STALE." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.DestinationCache.redirect to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§8.3 s8"
  "If the Target and Destination Addresses are the same, the host MUST treat the Target as on-link." => missing

-- note: equal in the whole-host model: core/verification/rfc-form RfcFormLinkCalls (Accepts, NdState.act) applies Link.Nd.Host.redirectLearn to the Neighbor Cache and Destination Cache (checked against the RFC text, IP/UDP/link sweep 2026-11-26); this map cites rfc/ rules only, and these are functions
#rfc_requirement "RFC 4861" "§8.3 s9"
  "If the Target Address is not the same as the Destination Address, the host MUST set IsRouter to TRUE for the target." => missing

#rfc_requirement "RFC 4861" "§8.3 s15"
  "A host MUST NOT send Redirect messages." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§9 s3"
  "In order to ensure that future extensions properly coexist with current implementations, all nodes MUST silently ignore any options they do not recognize in received ND packets and continue processing the packet." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§9 s4"
  "All options specified in this document MUST be recognized." => stated Link.Nd.Valid Link.Nd.Receives

#rfc_requirement "RFC 4861" "§9 s5"
  "A node MUST NOT ignore valid options just because the ND message contains unrecognized ones." => stated Link.Nd.Receives

#rfc_requirement "RFC 4861" "§9 s7"
  "In order to maintain these properties, future options SHOULD follow the simple rule:" => not_applicable "RFC 4861 §9: 'future options SHOULD follow the simple rule'; a requirement on the design of future option types, not on an implementation"

#rfc_requirement "RFC 4861" "§9 s8"
  "The option MUST NOT depend on the presence or absence of any other options." => not_applicable "RFC 4861 §9: the rule 'future options SHOULD follow'; a requirement on the design of future option types, not on an implementation"

-- partial: Link.Nd.OnLinkEffects / Link.Nd.ReceivesWithOnLink state that an absent Prefix Information option changes no on-link state; absence of other options (link-layer address, MTU) is handled only by functions (nsLearn, naUpdate, raLearn, raVariables)
#rfc_requirement "RFC 4861" "§9 s17"
  "Thus, a receiver MUST NOT associate any action with the absence of an option in a particular packet." => missing

-- partial: Link.Nd.Receives accepts options in any order and Link.Nd.OnLinkEffects processes Prefix Information options in any permutation; order-independent processing of the other options is not stated by a rule
#rfc_requirement "RFC 4861" "§9 s19"
  "Options in Neighbor Discovery packets can appear in any order; receivers MUST be prepared to process them independently of their order." => missing

#rfc_requirement "RFC 4861" "§9 s22"
  "The amount of data to include in the Redirected Header option MUST be limited so that the entire redirect packet does not exceed the minimum MTU required to support IPv6 as specified in [IPv6]." => not_applicable "RFC 4861 §9 limits the Redirected Header a Redirect sender includes; only routers send Redirects (§8.2) and §8.3: 'A host MUST NOT send Redirect messages'; this is a host"

#rfc_requirement "RFC 4861" "§9 s27"
  "When adding options to an ND packet, a node MUST NOT exceed the link MTU." => stated Link.Nd.Encodes

#rfc_requirement "RFC 4861" "§9 s29"
  "Receivers MUST silently ignore any options they do not recognize and continue processing the message." => stated Link.Nd.Receives

#rfc_requirements "RFC 4861"
