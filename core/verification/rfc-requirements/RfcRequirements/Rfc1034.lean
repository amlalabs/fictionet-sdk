import RfcRequirements.Command
import Dns.Witnesses.Fixtures
import Dns.Spec.Resolver
import Dns.Facts.ProtoSpec
import Dns.Facts.Run
import DomainNames.Facts.Part

/-! # RFC 1034

DNS concepts: every sentence with must, shall or should in the sections rfc/ cites (3.1, 3.5, 4.3, 5, 6.2.1); the RFC predates BCP 14.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc1034.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 1034" "rfc1034.txt" "lower" "3.1" "3.5" "4.3" "5" "6.2.1"

#rfc_requirement "RFC 1034" "§3.1 s9"
  "Internally, programs that manipulate domain names should represent them as sequences of labels, where each label is a length octet followed by an octet string." => missing

#rfc_requirement "RFC 1034" "§3.1 s13"
  "When you receive a domain name or label, you should preserve its case." => stated DomainNames.InputCase

#rfc_requirement "RFC 1034" "§3.1 s20"
  "- a character string that represents the starting labels of a domain name which is incomplete, and should be completed by local software using knowledge of the local domain (often called \"relative\")." => missing

#rfc_requirement "RFC 1034" "§3.5 s4"
  "For example, when naming a mail domain, the user should satisfy both the rules of this memo and those in RFC-822." => not_applicable "RFC 1034 §3.5: \"when naming a mail domain, the user should satisfy\"; a requirement on the user who assigns names, not on the protocol implementation"

#rfc_requirement "RFC 1034" "§3.5 s5"
  "When creating a new host name, the old rules for HOSTS.TXT should be followed." => not_applicable "RFC 1034 §3.5: \"When creating a new host name\", \"the prudent user will select a name\"; a requirement on whoever assigns host names, not on the protocol implementation"

#rfc_requirement "RFC 1034" "§3.5 s17"
  "The labels must follow the rules for ARPANET host names." => stated DomainNames.preferredLabel

#rfc_requirement "RFC 1034" "§3.5 s18"
  "They must start with a letter, end with a letter or digit, and have as interior characters only letters, digits, and hyphen." => stated DomainNames.preferredLabel

#rfc_requirement "RFC 1034" "§3.5 s20"
  "Labels must be 63 characters or less." => stated Dns.Label.Valid

-- partial: Dns.Run.ResponderFullOk (ZoneAnswerComplete, ZoneWildcardRules) states what a reply from served zones holds whatever RD is; no rule requires a name server to answer a non-recursive query
#rfc_requirement "RFC 1034" "§4.3.1 s6"
  "All name servers must implement non-recursive queries." => missing

#rfc_requirement "RFC 1034" "§4.3.1 s21"
  "Clients may request recursive service from any name server, though they should depend upon receiving it only from servers which have previously sent an RA, or servers which have agreed to provide service through private agreement or some other means outside of the DNS protocol." => missing

-- partial: Dns.RecursionResponseRules states that an available recursive service pursues a query with RD set; that a server never recurses for a query with RD clear is not stated
#rfc_requirement "RFC 1034" "§4.3.1 s23"
  "Note that the name server should never perform recursive service unless asked via RD, since this interferes with trouble shooting of name servers and their databases." => missing

#rfc_requirement "RFC 1034" "§4.3.3 s10"
  "The owner name of the wildcard RRs is of the form \"*.<anydomain>\", where <anydomain> is any domain name. <anydomain> should not contain other * labels, and should be in the authoritative data of the zone." => missing

-- partial: Dns.CacheSkipRecommended keeps the result of a query whose QNAME has a "*" label out of the cache only when the resolver could construct wildcards from it (RFC 1035 7.4); RFC 1034's unconditional form is not stated
#rfc_requirement "RFC 1034" "§4.3.3 s19"
  "The result of such a query should not be cached." => missing

#rfc_requirement "RFC 1034" "§4.3.4 s6"
  "The SOA must be that of the zone which was the source of the authoritative data in the answer section, or name error if applicable." => missing

#rfc_requirement "RFC 1034" "§4.3.4 s9"
  "In this case, the SOA mechanism should only be used for the data which matches QNAME, which is the only authoritative data in this section." => missing

#rfc_requirement "RFC 1034" "§4.3.4 s10"
  "Name servers and resolvers should never attempt to add SOAs to the additional section of a non-authoritative response, or attempt to infer results which are not directly stated in an authoritative response." => missing

#rfc_requirement "RFC 1034" "§4.3.5 s2"
  "When the inevitable changes are made, they must be distributed to all of the name servers." => not_applicable "RFC 1034 §4.3.5: \"Part of the job of a zone administrator is to maintain the zones at all of the name servers\"; a requirement on the zone administrator, not on the protocol implementation"

-- partial: Dns.serialLt states sequence space comparison of SERIAL; the limit that old copies die out before the serial covers half its range is not stated
#rfc_requirement "RFC 1034" "§4.3.5 s12"
  "Serial number advances and comparisons use sequence space arithmetic, so there is a theoretic limit on how fast a zone can be updated, basically that old copies must die out before the serial number covers half of its 32 bit range." => missing

#rfc_requirement "RFC 1034" "§4.3.5 s20"
  "If the secondary finds it impossible to perform a serial check for the EXPIRE interval, it must assume that its copy of the zone is obsolete an discard it." => not_applicable "RFC 1034 §4.3.5: \"If the secondary finds it impossible to perform a serial check\"; a requirement on a secondary server, a role rfc/dns does not model (DnsRoles.lean: authoritative responders, stub requestor, forwarder, middlebox)"

#rfc_requirement "RFC 1034" "§4.3.5 s21"
  "When the poll shows that the zone has changed, then the secondary server must request a zone transfer via an AXFR request for the zone." => not_applicable "RFC 1034 §4.3.5: \"then the secondary server must request a zone transfer\"; a requirement on a secondary server, a role rfc/dns does not model (DnsRoles.lean: authoritative responders, stub requestor, forwarder, middlebox)"

#rfc_requirement "RFC 1034" "§4.3.5 s23"
  "The first and last messages must contain the data for the top authoritative node of the zone." => missing

#rfc_requirement "RFC 1034" "§4.3.5 s26"
  "Because accuracy is essential, TCP or some other reliable protocol must be used for AXFR requests." => stated Dns.AxfrQueryTransportOk Dns.AxfrTransportOk

#rfc_requirement "RFC 1034" "§5.2.1 s28"
  "It is important to note that the functions for translating between host names and addresses may combine the \"name error\" and \"data not found\" error conditions into a single type of error return, but the general function should not." => stated Dns.Resolver.GeneralLookupResultRecommended

#rfc_requirement "RFC 1034" "§5.2.2 s3"
  "If possible, the alias condition should be signalled back from the resolver to the client." => missing

#rfc_requirement "RFC 1034" "§5.2.2 s5"
  "However, when performing the general function, the resolver should not pursue aliases when the CNAME RR matches the query type." => missing

-- partial: Dns.Resolver.GeneralLookupResultRecommended returns the data reached along a CNAME chain of any length, so multiple levels are not an error; that multiple levels of aliases be avoided is not stated
#rfc_requirement "RFC 1034" "§5.2.2 s9"
  "Multiple levels of aliases should be avoided due to their lack of efficiency, but should not be signalled as an error." => missing

-- partial: Dns.CnameLoopSignalledRecommended keeps a response whose answer holds a CNAME loop from a followed chain (QTYPE neither CNAME nor *) from being NOERROR; that the resolver catches loops and aliases to non-existent names and passes an error to its client is not stated
#rfc_requirement "RFC 1034" "§5.2.2 s10"
  "Alias loops and aliases which point to non-existent names should be caught and an error condition passed back to the client." => missing

#rfc_requirement "RFC 1034" "§5.2.3 s3"
  "It is essential that this sort of condition should not be signalled as a name or data not present error to applications." => stated Dns.Resolver.TemporaryFailureNotAbsence

#rfc_requirement "RFC 1034" "§5.3.1 s6"
  "The user should consult the local system administrator to find name servers willing to perform the service." => not_applicable "RFC 1034 §5.3.1: \"The user should consult the local system administrator\"; a requirement on the user, not on the protocol implementation"

#rfc_requirement "RFC 1034" "§5.3.2 s2"
  "This gives the resolver the advantage of more rapid access, but the resolver must be careful to never let cached information override zone data." => stated Dns.CacheBelowAuthorityRecommended

#rfc_requirement "RFC 1034" "§5.3.2 s12"
  "SBELT a \"safety belt\" structure of the same form as SLIST, which is initialized from a configuration file, and lists servers which should be used when the resolver doesn't have any local information to guide name server selection." => missing

#rfc_requirement "RFC 1034" "§5.3.3 s18"
  "If the resolver has direct access to a name server's zones, it should check to see if the desired data is present in authoritative form, and if so, use the authoritative data in preference to cached data." => stated Dns.CacheBelowAuthorityRecommended

#rfc_requirement "RFC 1034" "§5.3.3 s39"
  "The basic idea is that when the resolver has no idea what servers to ask, it should use information from a configuration file that lists several servers which are expected to be helpful." => missing

#rfc_requirement "RFC 1034" "§5.3.3 s51"
  "The resolver should be highly paranoid in its parsing of responses." => stated Dns.ReceiverDecodes

#rfc_requirement "RFC 1034" "§5.3.3 s52"
  "It should also check that the response matches the query it sent using the ID field in the response." => stated Dns.ResolverResponseMatches Dns.ResolverResponseValid

#rfc_requirement "RFC 1034" "§5.3.3 s55"
  "If the response shows a delegation, the resolver should check to see that the delegation is \"closer\" to the answer than the servers in SLIST are." => missing

#rfc_requirement "RFC 1034" "§5.3.3 s57"
  "If not, the reply is bogus and should be ignored." => missing

#rfc_requirement "RFC 1034" "§5.3.3 s58"
  "If the delegation is valid the NS delegation RRs and any address RRs for the servers should be cached." => missing

#rfc_requirements "RFC 1034"
