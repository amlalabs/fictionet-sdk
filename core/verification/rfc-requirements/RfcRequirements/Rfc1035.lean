import RfcRequirements.Command
import Dns.Witnesses.Fixtures
import Dns.Spec.Resolver
import Dns.Facts.ProtoSpec
import Dns.Facts.Run
import DomainNames.Facts.Part

/-! # RFC 1035

DNS implementation: every sentence with must, shall or should in the sections rfc/ cites (2.3, 3, 4.1, 4.2, 5, 7); the RFC predates BCP 14.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc1035.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 1035" "rfc1035.txt" "lower" "2.3" "3" "4.1" "4.2" "5" "7"

-- partial: Dns.Encodes states network order (2.3.2) and the size limits (2.3.4) for sent messages and Dns.Name.Equiv case-insensitive comparison (2.3.3); observing the 2.3.1 preferred syntax in behavior seen by other hosts is not stated
#rfc_requirement "RFC 1035" "§2.3 s2"
  "While the implementor is free to violate these conventions WITHIN HIS OWN SYSTEM, he must observe these conventions in ALL behavior observed from other hosts." => missing

#rfc_requirement "RFC 1035" "§2.3.1 s4"
  "For example, when naming a mail domain, the user should satisfy both the rules of this memo and those in RFC-822." => not_applicable "RFC 1035 §2.3.1: \"when naming a mail domain, the user should satisfy\"; a requirement on the user who assigns names, not on the protocol implementation"

#rfc_requirement "RFC 1035" "§2.3.1 s5"
  "When creating a new host name, the old rules for HOSTS.TXT should be followed." => not_applicable "RFC 1035 §2.3.1: \"When creating a new host name\", \"the prudent user will select a name\"; a requirement on whoever assigns host names, not on the protocol implementation"

#rfc_requirement "RFC 1035" "§2.3.1 s17"
  "The labels must follow the rules for ARPANET host names." => stated DomainNames.preferredLabel

#rfc_requirement "RFC 1035" "§2.3.1 s18"
  "They must start with a letter, end with a letter or digit, and have as interior characters only letters, digits, and hyphen." => stated DomainNames.preferredLabel

#rfc_requirement "RFC 1035" "§2.3.1 s20"
  "Labels must be 63 characters or less." => stated Dns.Label.Valid

-- partial: Dns.Label.Valid restricts only label length (any octet allowed) and Dns.RDataTransparent keeps stored RDATA unchanged; how stored domain names are represented (no 7-bit storage, no special terminator bytes) is not stated
#rfc_requirement "RFC 1035" "§2.3.3 s3"
  "However, future additions beyond current usage may need to use the full binary octet capabilities in names, so attempts to store domain names in 7-bit ASCII or use of special bytes to terminate labels, etc., should be avoided." => missing

#rfc_requirement "RFC 1035" "§2.3.3 s4"
  "When data enters the domain system, its original case should be preserved whenever possible." => stated DomainNames.InputCase

#rfc_requirement "RFC 1035" "§2.3.3 s8"
  "Loss of case sensitive data must be minimized." => stated DomainNames.InputCase

#rfc_requirement "RFC 1035" "§2.3.3 s11"
  "Systems administrators who enter data into the domain database should take care to represent the data they supply to the domain system in a case-consistent manner if their system is case-sensitive." => not_applicable "RFC 1035 §2.3.3: \"Systems administrators who enter data into the domain database should take care\"; a requirement on system administrators, not on the protocol implementation"

#rfc_requirement "RFC 1035" "§3.1 s4"
  "The high order two bits of every length octet must be zero, and the remaining six bits of the length field limit the label to 63 octets or less." => stated Dns.Label.Valid Dns.Encodes

#rfc_requirement "RFC 1035" "§3.1 s7"
  "Name servers and resolvers must compare labels in a case-insensitive manner (i.e., A=a), assuming ASCII with zero parity." => stated Dns.Name.Equiv

#rfc_requirement "RFC 1035" "§3.1 s8"
  "Non-alphabetic codes must match exactly." => stated Dns.Name.Equiv

#rfc_requirement "RFC 1035" "§3.2.1 s7"
  "TTL a 32 bit signed integer that specifies the time interval that the resource record may be cached before the source of the information should again be consulted." => stated Dns.CacheCurrent Dns.CacheServes

#rfc_requirement "RFC 1035" "§3.2.1 s8"
  "Zero values are interpreted to mean that the RR can only be used for the transaction in progress, and should not be cached." => stated Dns.CacheCurrent Dns.CacheUpdate

#rfc_requirement "RFC 1035" "§3.3.4 s3"
  "MADNAME A <domain-name> which specifies a host which has a mail agent for the domain which should be able to deliver mail for the domain." => not_applicable "RFC 1035 §3.3.4: field definition, \"MADNAME A <domain-name> which specifies a host which has a mail agent\"; the should is on that mail agent host, not on the DNS implementation"

#rfc_requirement "RFC 1035" "§3.3.7 s8"
  "If this domain name names the root, errors should be returned to the sender of the message." => not_applicable "RFC 1035 §3.3.7: EMAILBX \"specifies a mailbox which is to receive error messages related to the mailing list\"; returning errors to the sender is a requirement on the mail system, not on the DNS implementation"

#rfc_requirement "RFC 1035" "§3.3.11 s3"
  "NSDNAME A <domain-name> which specifies a host which should be authoritative for the specified class and domain." => not_applicable "RFC 1035 §3.3.11: field definition, \"NSDNAME A <domain-name> which specifies a host\"; it defines what the NS RDATA means and places no requirement on the implementation"

#rfc_requirement "RFC 1035" "§3.3.11 s5"
  "The NS RR states that the named host should be expected to have a zone starting at owner name of the specified class." => not_applicable "RFC 1035 §3.3.11: \"The NS RR states that the named host should be expected to have a zone\"; it defines the meaning of the NS RR and places no requirement on the implementation"

#rfc_requirement "RFC 1035" "§3.3.11 s6"
  "Note that the class may not indicate the protocol family which should be used to communicate with the host, although it is typically a strong hint." => not_applicable "RFC 1035 §3.3.11: \"Note that the class may not indicate the protocol family ... although it is typically a strong hint\"; a statement of fact, no requirement on anyone"

#rfc_requirement "RFC 1035" "§3.3.13 s7"
  "This value wraps and should be compared using sequence space arithmetic." => stated Dns.serialLt

#rfc_requirement "RFC 1035" "§3.3.13 s8"
  "REFRESH A 32 bit time interval before the zone should be refreshed." => not_applicable "RFC 1035 §3.3.13: \"Most of these fields are pertinent only for name server maintenance operations\", and RFC 1034 §4.3.5: \"The periodic polling of the secondary servers is controlled by parameters in the SOA RR\"; REFRESH binds a secondary server, a role rfc/dns does not model (DnsRoles.lean)"

#rfc_requirement "RFC 1035" "§3.3.13 s9"
  "RETRY A 32 bit time interval that should elapse before a failed refresh should be retried." => not_applicable "RFC 1035 §3.3.13: \"Most of these fields are pertinent only for name server maintenance operations\", and RFC 1034 §4.3.5: \"The periodic polling of the secondary servers is controlled by parameters in the SOA RR\"; RETRY binds a secondary server, a role rfc/dns does not model (DnsRoles.lean)"

#rfc_requirement "RFC 1035" "§3.3.13 s11"
  "MINIMUM The unsigned 32 bit minimum TTL field that should be exported with any RR from this zone." => missing

#rfc_requirement "RFC 1035" "§3.3.13 s18"
  "Note that this use of MINIMUM should occur when the RRs are copied into the response and not when the zone is loaded from a master file or via a zone transfer." => missing

#rfc_requirement "RFC 1035" "§3.4.2 s4"
  "The bit map must be a multiple of 8 bits long." => stated Dns.Encodes

#rfc_requirement "RFC 1035" "§3.4.2 s11"
  "If this bit is set, a SMTP server should be listening on TCP port 25; if zero, SMTP service is not supported on the specified address." => not_applicable "RFC 1035 §3.4.2: \"The WKS record is used to describe the well known services supported\"; that an SMTP server listens on port 25 is a requirement on the described host's mail service, not on the DNS implementation"

#rfc_requirement "RFC 1035" "§3.5 s52"
  "- Systems that use the domain database to initialize their routing tables must start with enough gateway information to guarantee that they can access the appropriate name server." => not_applicable "RFC 1035 §3.5: \"Systems that use the domain database to initialize their routing tables\"; a requirement on systems that build routing tables from IN-ADDR.ARPA gateway data, a role this host stack does not have (its routing state is not initialized from DNS)"

#rfc_requirement "RFC 1035" "§3.6 s2"
  "New definitions should be expected." => not_applicable "RFC 1035 §3.6: \"The previously defined types and classes are the ones in use as of the date of this memo. New definitions should be expected.\"; a statement about the future of the protocol, no requirement on anyone"

#rfc_requirement "RFC 1035" "§3.6 s6"
  "Designers should attempt to define types and their RDATA formats that are generally applicable to all classes, and which avoid duplication of information." => not_applicable "RFC 1035 §3.6: \"This section makes some recommendations to designers considering additions\"; a requirement on designers of new types, not on the protocol implementation"

#rfc_requirement "RFC 1035" "§3.6 s9"
  "TYPE and CLASS values must be a proper subset of QTYPEs and QCLASSes respectively." => not_applicable "RFC 1035 §3.6: \"This section makes some recommendations to designers considering additions\"; the allocation of TYPE/CLASS values binds designers of new types and classes, not the protocol implementation"

#rfc_requirement "RFC 1035" "§3.6 s16"
  "In defining a new type of data, multiple RR types should not be used to create an ordering between entries or express different formats for equivalent bindings, instead this information should be carried in the body of the RR and a single type used." => not_applicable "RFC 1035 §3.6: \"In defining a new type of data\", \"recommendations to designers considering additions\"; a requirement on designers of new types, not on the protocol implementation"

#rfc_requirement "RFC 1035" "§3.6 s21"
  "However, if any MX RRs are found in the cache, then all should be there." => stated Dns.CacheUpdate

-- partial: Dns.SenderRules keeps header bit 9 (the Z bit that remains, Dns.Header.zBit) zero; bits 10 and 11 of RFC 1035's three-bit Z may be set (AD and CD, RFC 2535 6.1), so all of Z zero is not stated
#rfc_requirement "RFC 1035" "§4.1.1 s22"
  "Must be zero in all queries and responses." => missing

#rfc_requirement "RFC 1035" "§4.1.3 s8"
  "TTL a 32 bit unsigned integer that specifies the time interval (in seconds) that the resource record may be cached before it should be discarded." => stated Dns.CacheCurrent Dns.CacheServes

#rfc_requirement "RFC 1035" "§4.1.3 s9"
  "Zero values are interpreted to mean that the RR can only be used for the transaction in progress, and should not be cached." => stated Dns.CacheCurrent Dns.CacheUpdate

#rfc_requirement "RFC 1035" "§4.1.4 s6"
  "This allows a pointer to be distinguished from a label, since the label must begin with two zero bits because labels are restricted to 63 octets or less." => stated Dns.Label.Valid Dns.Encodes

#rfc_requirement "RFC 1035" "§4.2 s3"
  "Zone refresh activities must use virtual circuits because of the need for reliable transfer." => stated Dns.AxfrQueryTransportOk Dns.AxfrTransportOk

#rfc_requirement "RFC 1035" "§4.2.1 s6"
  "Queries or their responses may be reordered by the network, or by processing in name servers, so resolvers should not depend on them being returned in order." => stated Dns.Run.Lookup.Answers Dns.MatchOnConnection Dns.TcpResponseStep

#rfc_requirement "RFC 1035" "§4.2.1 s8"
  "- The client should try other servers and server addresses before repeating a query to a specific address of a server." => stated Dns.Resolver.NextAddressRecommended

-- partial: Dns.Resolver.TimeoutOk derives the timeout from a predicted round trip time; that the interval is based on prior statistics is not stated
#rfc_requirement "RFC 1035" "§4.2.1 s9"
  "- The retransmission interval should be based on prior statistics if possible." => missing

#rfc_requirement "RFC 1035" "§4.2.1 s11"
  "Depending on how well connected the client is to its expected servers, the minimum retransmission interval should be 2-5 seconds." => stated Dns.Resolver.MinIntervalOk

#rfc_requirement "RFC 1035" "§4.2.2 s5"
  "- The server should not block other activities waiting for TCP data." => stated Dns.TcpServerSchedulingRecommended

#rfc_requirement "RFC 1035" "§4.2.2 s6"
  "- The server should support multiple connections." => stated Dns.TcpServerSchedulingRecommended

#rfc_requirement "RFC 1035" "§4.2.2 s7"
  "- The server should assume that the client will initiate connection closing, and should delay closing its end of the connection until all outstanding client requests have been satisfied." => stated Dns.TcpCloseRecommended

-- partial: Dns.TcpCloseRecommended lets the server close a dormant connection with no outstanding requests; the wait of about two minutes of idleness is not stated
#rfc_requirement "RFC 1035" "§4.2.2 s8"
  "- If the server needs to close a dormant connection to reclaim resources, it should wait until the connection has been idle for a period on the order of two minutes." => missing

#rfc_requirement "RFC 1035" "§4.2.2 s9"
  "In particular, the server should allow the SOA and AXFR request sequence (which begins a refresh operation) to be made on a single connection." => missing

#rfc_requirement "RFC 1035" "§5.1 s33"
  "Inside a \" delimited string any character can occur, except for a \" itself, which must be quoted using \\ (back slash)." => missing

-- partial: Dns.ConflictingZoneLoad refuses a zone detected erroneous through conflicting configuration (RFC 2181 5.4.1); suppressing a load on any master-file error is not stated
#rfc_requirement "RFC 1035" "§5.2 s1"
  "When a master file is used to load a zone, the operation should be suppressed if any errors are encountered in the master file." => missing

-- partial: Dns.ZoneStructure states the single apex SOA check of the list; the class, glue and outside-data checks and the syntax check are not stated
#rfc_requirement "RFC 1035" "§5.2 s4"
  "Several other validity checks that should be performed in addition to insuring that the file is syntactically correct:" => missing

#rfc_requirement "RFC 1035" "§5.2 s6"
  "All RRs in the file should have the same class." => missing

#rfc_requirement "RFC 1035" "§5.2 s8"
  "Exactly one SOA RR should be present at the top of the zone." => stated Dns.ZoneStructure

-- partial: Dns.NsMxTargetsHaveAddresses and Dns.TargetRules require an NS target to have an address in the zone data together with other zones' data; that required glue is present in the delegating zone is not stated
#rfc_requirement "RFC 1035" "§5.2 s10"
  "If delegations are present and glue information is required, it should be present." => missing

-- partial: Dns.ZoneCutDataIgnored makes the server use, at or below a cut, only NS records and glue (CutDataUsable); that the zone holds no non-glue data outside its authoritative nodes is not stated
#rfc_requirement "RFC 1035" "§5.2 s12"
  "Information present outside of the authoritative nodes in the zone should be glue information, rather than the result of an origin or similar error." => missing

#rfc_requirement "RFC 1035" "§7.1 s2"
  "Where possible, the QTYPE and QCLASS should correspond to a single type and a single class, because this makes the use of cached data much simpler." => missing

#rfc_requirement "RFC 1035" "§7.1 s5"
  "Since a resolver must be able to multiplex multiple requests if it is to perform its function efficiently, each pending request is usually represented in some block of state information." => missing

#rfc_requirement "RFC 1035" "§7.1 s10"
  "Note that when an RRs TTL indicates a relative time, the RR must be timely, since it is part of a zone." => not_applicable "RFC 1035 §7.1: \"the RR must be timely, since it is part of a zone\"; an inference that zone data is current, describing the state block, no requirement on anyone"

#rfc_requirement "RFC 1035" "§7.1 s14"
  "The amount of work which a resolver will do in response to a client request must be limited to guard against errors in the database, such as circular CNAME references, and operational problems, such as network partition which prevents the resolver from accessing the name servers it needs." => stated Dns.Resolver.RetryExhaustionOk

#rfc_requirement "RFC 1035" "§7.1 s15"
  "While local limits on the number of times a resolver will retransmit a particular query to a particular name server address are essential, the resolver should have a global per-request counter to limit work on a single request." => stated Dns.Resolver.RetryExhaustionOk Dns.Run.LookupOk

-- partial: Dns.Run.LookupOk counts every transmission against RequestLimits.work (Dns.Resolver.RetryExhaustionOk bounds the work used); that retransmission timeouts and other actions also decrement the counter is not stated
#rfc_requirement "RFC 1035" "§7.1 s16"
  "The counter should be set to some initial value and decremented whenever the resolver performs any action (retransmission timeout, retransmission, etc.)" => missing

#rfc_requirement "RFC 1035" "§7.1 s18"
  "Note that if the resolver structure allows one request to start others in parallel, such as when the need to access a name server for one request causes a parallel resolve for the name server's addresses, the spawned request should be started with a lower counter." => stated Dns.Resolver.SpawnedCounterRecommended

#rfc_requirement "RFC 1035" "§7.1 s21"
  "This structure keeps track of the state of a request if it must wait for answers from foreign name servers." => not_applicable "RFC 1035 §7.1: \"This structure keeps track of the state of a request if it must wait\"; describes the SLIST structure, the \"must\" is the condition of waiting, no requirement on anyone"

#rfc_requirement "RFC 1035" "§7.2 s6"
  "The key algorithm uses the state information of the request to select the next name server address to query, and also computes a timeout which will cause the next action should a response not arrive." => not_applicable "RFC 1035 §7.2: \"computes a timeout which will cause the next action should a response not arrive\"; \"should\" means \"if\" here, the sentence describes the algorithm and places no requirement"

#rfc_requirement "RFC 1035" "§7.2 s10"
  "To avoid startup problems, the resolver should have a set of default servers which it will ask should it have no current NS RRs which are appropriate." => missing

#rfc_requirement "RFC 1035" "§7.2 s14"
  "Note that this information should be kept on a per address basis, rather than on a per name server basis, because the response time and batting average of a particular server may vary considerably from address to address." => missing

#rfc_requirement "RFC 1035" "§7.2 s16"
  "Part of this step must deal with addresses which have no such history; in this case an expected round trip time of 5-10 seconds should be the worst case, with lower estimates for the same local network, etc." => stated Dns.Resolver.NoHistoryRttOk

#rfc_requirement "RFC 1035" "§7.2 s19"
  "Each time an address is chosen and the state should be altered to prevent its selection again until all other addresses have been tried." => stated Dns.Resolver.NextAddressRecommended

#rfc_requirement "RFC 1035" "§7.2 s20"
  "The timeout for each transmission should be 50-100% greater than the average predicted value to allow for variance in response." => stated Dns.Resolver.TimeoutOk

#rfc_requirement "RFC 1035" "§7.2 s24"
  "The resolver should detect this condition and restart the search at the next ancestor zone, or alternatively at the root." => stated Dns.Resolver.AncestorRestartRecommended

#rfc_requirement "RFC 1035" "§7.2 s25"
  "- If a resolver gets a server error or other bizarre response from a name server, it should remove it from SLIST, and may wish to schedule an immediate transmission to the next candidate server address." => stated Dns.Resolver.PruneRecommended

#rfc_requirement "RFC 1035" "§7.3 s2"
  "This procedure should include:" => stated Dns.ResolverResponseValid Dns.ReceiverDecodes

#rfc_requirement "RFC 1035" "§7.3 s15"
  "- If the resolver retransmits a particular request to a name server it should be able to use a response from any of the transmissions." => stated Dns.Resolver.AnyTransmissionUsableRecommended

#rfc_requirement "RFC 1035" "§7.3 s16"
  "However, if it is using the response to sample the round trip time to access the name server, it must be able to determine which transmission matches the response (and keep transmission times for each outgoing message), or only calculate round trip times based on initial transmissions." => stated Dns.Resolver.RttSampleOk

#rfc_requirement "RFC 1035" "§7.3 s17"
  "- A name server will occasionally not have a current copy of a zone which it should have according to some NS RRs." => not_applicable "RFC 1035 §7.3: \"A name server will occasionally not have a current copy of a zone\"; a statement of fact, no requirement on anyone (the action is the next sentence)"

#rfc_requirement "RFC 1035" "§7.3 s18"
  "The resolver should simply remove the name server from the current SLIST, and continue." => stated Dns.Resolver.PruneRecommended

-- partial: Dns.CacheUpdate, Dns.CacheBelowAuthorityRecommended and Dns.CacheSkipRecommended state the whole-set, authoritative-preference, inverse-query and wildcard items; the dubious-data item (RR data other than that requested) is not stated
#rfc_requirement "RFC 1035" "§7.4 s2"
  "However, there are several types of data which should not be cached:" => missing

#rfc_requirement "RFC 1035" "§7.4 s3"
  "- When several RRs of the same type are available for a particular owner name, the resolver should either cache them all or none at all." => stated Dns.CacheUpdate

#rfc_requirement "RFC 1035" "§7.4 s4"
  "When a response is truncated, and a resolver doesn't know whether it has a complete set, it should not cache a possibly partial set of RRs." => stated Dns.CacheUpdate

#rfc_requirement "RFC 1035" "§7.4 s5"
  "- Cached data should never be used in preference to authoritative data, so if caching would cause this to happen the data should not be cached." => stated Dns.CacheBelowAuthorityRecommended

#rfc_requirement "RFC 1035" "§7.4 s6"
  "- The results of an inverse query should not be cached." => stated Dns.CacheSkipRecommended

-- partial: Dns.Run.LookupOk updates the caches only from a reply that matches a sent query (unsolicited responses change nothing); Dns.CacheUpdate still admits a matching reply's RRs other than those requested
#rfc_requirement "RFC 1035" "§7.4 s10"
  "When a resolver receives unsolicited responses or RR data other than that requested, it should discard it without caching it." => missing

#rfc_requirement "RFC 1035" "§7.4 s11"
  "The basic implication is that all sanity checks on a packet should be performed before any of it is cached." => stated Dns.ResolverResponseValid Dns.Run.LookupOk

#rfc_requirement "RFC 1035" "§7.4 s12"
  "In a similar vein, when a resolver has a set of RRs for some name in a response, and wants to cache the RRs, it should check its cache for already existing RRs." => stated Dns.CacheUpdate

#rfc_requirement "RFC 1035" "§7.4 s13"
  "Depending on the circumstances, either the data in the response or the cache is preferred, but the two should never be combined." => stated Dns.CacheUpdate

#rfc_requirements "RFC 1035"
