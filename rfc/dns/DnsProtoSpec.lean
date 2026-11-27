/-
# DNS wire format: specification from the RFCs

## MUST and MUST NOT coverage

This table covers the scope below, including lowercase requirements in
RFC 1035 and the mandatory clarifications of RFC 2181 section 3. A row
names the rule or its operational boundary obligation. Recommendations retain
their existing status.

| RFC section | Requirement | Definition |
|---|---|---|
| 1035 2.3.2 | Transmit octets and multi-octet integers in network order | `beNat`, `beBytes`, `decodeHeader`, `decodeRData` |
| 1035 2.3.3 | Compare ASCII letters without case, preserve literal spelling, compare other octets exactly | `foldCase`, `Name.Equiv`, `Message.literalSpelling`, `Encodes` |
| 1035 2.3.4, 3.1 | Labels at most 63 octets, names at most 255, zero root, ordinary label tag zero | `Label.Valid`, `Name.Valid`, `readLabels`, `decodeName` |
| 1035 3.2.1, 4.1.3 | TTL bounds cache lifetime; zero TTL is transaction-only | `RR.ttl`, `CacheCurrent`, `CacheUpdate`, `CacheServes` |
| 1035 3.2.2-3.2.5; 6895 3.1 | Keep query-only TYPE and CLASS values (IXFR, AXFR, MAILB, MAILA, `*`) out of ordinary RRs | `RRType.isQueryOnly`, `SenderRules` |
| 1035 3.3, 3.4, 4.1.3 | Respect type/class RDATA layouts, character-string lengths, RDLENGTH and octet WKS bitmaps | `rdataFormat`, `decodeRData`, `decodeCharString`, `decodeRecord`, `wksServes`; provisioning boundary `RR.RDataValid`, `RR.WireValid`, `flatRData`, `RDataOnLoad` |
| 1035 4.1.1; 6895 2 | Send the Z bit (header bit 9) zero and defined response codes; RCODE is set in responses, so a query carries 0 | `Header.zBit`, `Rcode.baseLimit`, `SenderRules`, `QuerySenderRules` |
| 1034 6.2.1; 5452 4.2 | The question section of the response matches the question section of the query, with or without OPT | `ResponseQuestions`, `ResponseTo`, `FormErrReply`, `NonEdnsResponse` |
| 3225 3 | The DO bit of the query is copied in the response | `ResponseTo` |
| 1035 7.4; 2181 9 | Cache nothing from a truncated response; recommended: nothing from inverse queries or wildcard-label QNAMEs, nothing in preference to authoritative data | `CacheUpdate`, `CacheSkipRecommended`, `CacheBelowAuthorityRecommended` |
| 2308 5, 8 | A resolver that caches also caches negative answers, with the SOA from the authority section, against <name, class> or <name, type, class>; never used past the SOA TTL | `Denies`, `NegativeEntry`, `NegativeCacheAdmit`, `NegativeCacheUpdate` |
| 2308 6; 3225 3 | A cached negative answer is returned with its SOA, TTL decremented by the time stored, and its NXT for queries with DO set | `NegativeEntry.Covers`, `NegativeCacheServes`, `NegativeCacheServesRecommended` |
| 2308 7.1, 7.2 | A cached server failure or dead server indication lasts at most five minutes and is held against its query tuple and server address | `FailureEntry`, `ServerFailureCache`, `DeadServerIndication`, `DeadServerCache`, `FailureEntry.Applies` |
| 8020 2 | A cached name error covers every name at or below the denied name; its NSEC/NSEC3 records are returned to queries with DO set | `NegativeEntry.Covers`, `NegativeCacheServes`, `NxDomainCutRecommended` |
| 5452 9.1 | Match responses to the query's addresses, source port, ID, name, class and type; a mismatch is invalid | `ResolverResponseMatches`, `ResolverResponseValid` |
| 5452 9.2 | Unpredictable source ports from 53 and 1024 up, unpredictable IDs over 0-65535, different ports for outstanding queries; recommended: unpredictable source addresses | `QueryPortRange`, `UnpredictableQueryIdentity`, `OutstandingPortsDiffer`, `SourceAddressUnpredictableRecommended`, `PortExclusionsUnavailable` |
| 2535 6.1 | Bits 10 and 11, once Z, are AD and CD; Z's must-be-zero rule no longer covers them | `Header.ad`, `Header.cd`, `SenderRules` |
| 4035 4.6; 6840 5.7 | A query may carry AD (6840 5.7 replaces 4035 4.6's MUST to clear it) and CD | `SenderRules` |
| 4035 3.1.6, 3.2.3 | A security-aware name server sets AD only if it considers every Answer and Authority RRset authentic; a recursive server may also count CNAMEs synthesizable from an authentic DNAME | `AdResponseRule`, `CnameSynthesizable`, `ServerResponseRules` |
| 4035 3.1.6, 3.2.3 | Authentic means validated by section 5, or authoritative zone data obtained by secure means with that policy explicitly configured; a server that validates nothing and has no such policy considers nothing authentic | `AuthenticByPolicy`, `authentic_none_of_policy` |
| 4035 3.1.6, 3.2.2 | The name server side of a security-aware recursive name server copies CD from the query to the response | `CdCopied` |
| 4035 4.6 | A resolver disregards AD and CD in a response without a secure channel or explicit configuration | `AdCdDisregarded`, `Message.withoutAdCd` |
| 9619 4 | Standard messages carry at most one question; malformed multiple-question requests receive FORMERR before version negotiation | `SenderRules`, `StandardQuestionError`, `ResponseTo` |
| 1035 4.1.1 | Copy transaction ID, OPCODE and RD; report QR, AA, RA, TC and errors according to their meanings | `ResponseTo`, `RecursionResponseRules`, `FormErrReply`, `NotImpResponse`, `Truncation` |
| 1035 4.1.1-4.1.3 | Header and declared question/record counts delimit all four sections; truncate logical sections before encoding overflowing counts | `decodeHeader`, `decodeWith`, `CountsFit`, `FullEncoding`, `Truncation` |
| 1035 4.1.4 | Decode pointers only to prior name occurrences; count compressed wire length in RDLENGTH | `readLabels`, `decodeName`, `decodeRecord`, `Encodes` |
| 1035 4.2, 4.2.1 | AXFR and zone refresh use TCP | `AxfrQueryTransportOk`, `AxfrTransportOk` |
| 791 3.1; 8200 3 | An IP endpoint has a 32-bit or 128-bit address; source and destination of one datagram are of one version | `Endpoint.Valid`, `Endpoint.SameFamily` |
| 1035 4.2.1 | Server port 53; legacy UDP at most 512 octets; truncate longer replies | `serverPort`, `QueryAddressing`, `UdpRequestFits`, `UdpTruncation` |
| 768 Format; 6891 6.2.3 | A UDP request or response is at most what one datagram's 16-bit Length carries, whatever payload size is advertised | `udpMaxPayload`, `udpResponseLimit`, `UdpRequestFits` |
| 1035 4.2.2 | TCP server port 53, two-octet length excluding the prefix | `QueryAddressing`, `tcpFrame`, `TcpEncodes`, `deframe` |
| 2181 4.1 | UDP reply source equals query destination, with legal group-address exceptions | `UdpReplyAddressing` |
| 2181 4.2 | Reply destination port equals query source port, source port equals query destination port | `UdpReplyAddressing` |
| 2181 5 | Suppress duplicate RRs | `SameRR`, `ResponseRRSetRules`, `CacheUpdate` |
| 2181 5.1 | Answer with the entire selected RRSet; mark incomplete required sets truncated | `AnswerRRSetsComplete`, `Truncation` |
| 2181 5.2 | Send uniform RRSet TTLs; reject mixed non-authoritative TTLs or use the lowest authoritative TTL | `ResponseRRSetRules`, `ZoneTtlsUniform`, `RRSetTtl`, `ReacquireRejectedRRSet`, `LowestTtlFrom` |
| 2181 5.3.1 | Group signatures by covered type; return complete SIG sets for SIG/ANY answers | `RR.covered`, `SameRRSet`, `AnswerRRSetsComplete` |
| 2181 5.3.1 | Authority/additional SIGs cannot become cached SIG answers | `CacheUpdate` |
| 2181 5.3.2 | Do not combine parent and child NXT records into one zone RRSet | `ZoneNxtUnique` |
| 2181 5.4 | Never merge old and received RRs into an RRSet; replace whole sets or ignore them | `CacheUpdate` |
| 2181 5.4.1 | Rank data by trust; prefer authority over glue; do not answer with low-trust additional data | `Trust.rank`, `Message.ranked`, `CacheUpdate`, `CacheServes`, `SelectGlue` |
| 2181 5.4.1 | Diagnose and reject detected erroneous conflicting zone data | `ConflictingZoneLoad` |
| 2181 5.5 | An RRSet appears only once in a response | `ResponseRRSetRules` |
| 1034 4.1 | Every zone is available on at least two servers | `ZoneAvailableOnTwoServers` |
| 2181 6, 6.1; 1034 3.7.1 | AA only for served authoritative names, never for QCLASS `*`; ignore parent-side data below cuts except usable glue | `Zone.Contains`, `AaOnlyForServedZones`, `CutDataUsable`, `ZoneCutDataIgnored` |
| 4035 2.6, 2.2 | NSEC and DS, with their RRSIGs, are authoritative parent-side data at a cut | `CutDataUsable` |
| 1034 4.3.2 step 3c, 4.3.3 | Wildcards answer only for names that do not exist, from the closest existing node, with QNAME as owner and contents unchanged; otherwise an original name gets an authoritative name error | `Zone.NameExists`, `WildcardSource`, `ZoneWildcardRules` |
| 1034 3.6.2 | Recommended: CNAME loops met following a chain are signalled as an error (a responder answers SERVFAIL, `ZoneWildcardRules`) | `CnameChainFrom`, `CnameLoopIn`, `CnameLoopSignalledRecommended`, `ZoneWildcardRules` |
| 1034 5.2.1, 5.2.3 | Resolver results: name error, data not found and temporary failure kept apart; a temporary failure is never reported as absent data | `Dns.Resolver.Result`, `TemporaryFailureNotAbsence`, `GeneralLookupResultRecommended` (DnsResolver.lean) |
| 1035 7.1-7.3; 1123 6.1.3.3 | Server list kept and pruned, replies to any retransmission used, RTT samples from known transmissions, finite work and retries ending in a soft error | `NextAddressRecommended`, `PruneRecommended`, `DelegationReinitializesRecommended`, `AncestorRestartRecommended`, `AnyTransmissionUsableRecommended`, `RttSampleOk`, `RequestLimits`, `RetryExhaustionOk`, `SpawnedCounterRecommended` (DnsResolver.lean) |
| 1035 4.2.1, 7.2; 1123 6.1.3.3 | Retransmission timing: 2-5 s minimum, 5-10 s without history, timeouts 50-100% above the prediction, exponential backoff (any factor above one) with bounds | `MinIntervalOk`, `NoHistoryRttOk`, `TimeoutOk`, `BackoffOk`, `UpperBoundOk`, `DefaultIntervalOk` (DnsResolver.lean) |
| 2181 7.1-7.3 | SOA in authority for negative answers; one apex SOA; MNAME names the primary | `AuthorityRequired`, `ZoneStructure`, `SoaMnameRule` |
| 2181 8 | Send TTLs with sign bit zero; receive high-bit TTL as zero; never extend cache lifetime | `SenderRules`, `RR.ttl`, `RR.TtlReadingAllowed`, `CacheCurrent`, `CacheServes` |
| 2181 9 | TC exactly for omitted required data; omit optional sets whole; discard TC data and retry larger transport | `NeededInResponse`, `Truncation`, `UdpTruncation`, `TcpTruncation`, `TcReplyHandling` |
| 2181 10.1 | One canonical target per alias; no ordinary data alongside CNAME | `CnameExclusive` |
| 1034 4.3.2 step 3a; 4592 3.3.3; 2181 10.1; 4035 2.5 | A SIG, KEY, NXT, RRSIG or NSEC query at a name or wildcard owning that RRset beside a CNAME is answered from it; the CNAME is neither copied nor followed | `BesideCnameType`, `BesideCnameAnswers`, `ZoneAnswerComplete`, `ZoneWildcardRules` |
| 2181 10.2, 10.3 | PTR, NS and MX targets are not aliases; NS/MX targets have addresses | `TargetsNotAliases`, `NsMxTargetsHaveAddresses`, `targetRequirements`, `TargetRules`, `ExternalTargetsValid` |
| 2181 11 | Accept arbitrary label octets within length limits; refuse label content only by explicit configuration | `Label.Valid`, `Name.Valid`, `BinaryLabelLoadPolicy` |
| 9471 3.1, 3.2 | Referrals include all in-domain glue or set TC; omitted sibling glue alone may leave TC clear (the choice taken) | `InDomainGlue`, `NeededInResponse`, `RequiredPart`, `Truncation` |
| 2308 2, 3 | Negative answers, including after CNAMEs, require terminal-zone SOA in authority | `AnswerName`, `TerminalAnswer`, `terminalAnswer_recase`, `AuthorityRequired`, `NegativeTruncation` |
| 2308 3, 4 | Negative SOA TTL is min(SOA TTL, MINIMUM); no ordinary response TTL floor | `NegativeSoaTtl`, `ZoneResponseTtl` |
| 3596 2, 2.2, 2.3 | One network-order IPv6 address per AAAA; return all matching AAAAs | `RData.aaaa`, `decodeRData`, `AnswerRRSetsComplete` |
| 3596 2.5 | Reverse all 32 address nibbles under IP6.ARPA | `ip6ArpaName` |
| 3596 3 | NS/MX/SRV additional processing includes locally available IPv4 and IPv6 addresses | `additionalTarget`, `AdditionalAddresses` |
| 3597 3 | Preserve unknown RDATA and known non-compressed RDATA, including literal name case | `RDataTransparent`, `RData.extensionBytes`, `Message.literalSpelling`, `Encodes` |
| 3597 4 | Never emit compression in class-specific or non-well-known RDATA; decompress all well-known RDATA | `rdataFormat`, `decodeRData`, `decodeExtension`, `Encodes` |
| 3597 6 | Compare opaque unknown RDATA bitwise | `RData.canon`, `SameRR` |
| 1183 1, 2.2, 3.3; 2163 4 | Bound AFSDB/RT/PX fixed fields and RP/PX name fields by RDLENGTH | `decodeExtension`, `decodeRDataNames`, `expectEnd` |
| 2230 3.1; 6672 2.1 | KX/DNAME target is one uncompressed name; KX is class IN | `rdataFormat`, `decodeExtension`, `decodeRDataNames` |
| 2535 4.1, 5.2 | Parse SIG fixed fields and signer; NXT bitmap has required bit, bounded length and no trailing zero | `decodeExtension` |
| 2782 Target | SRV target is uncompressed; a non-root target is canonical and has addresses | `SenderRules`, `decodeExtension`, `SrvTargetsValid`, `targetRequirements`, `TargetRules` |
| 2874 3.1.1 | A6 has exactly the suffix octets implied by prefix length and a name only for nonzero prefix; pad bits zero when loading, ignored on reception | `decodeExtension`, `expectEnd`, `A6PadsOnLoad` |
| 4034 2.1, 3.1, 4.1, 5.1; 7344 3.1, 3.2 | Bound key/digest/signature fields and uncompressed names; NSEC windows increase, span 1-32 octets and end nonzero | `decodeExtension`, `decodeRDataNames`, `typeBitmaps` |
| 8659 4.1 | CAA tag has nonzero length and only ASCII letters/digits | `decodeExtension` |
| 9460 2.2 | SVCB/HTTPS target is uncompressed; parameter envelopes fit and keys strictly increase | `decodeExtension`, `decodeRDataNames`, `svcParams` |
| 8945 4.2 | TSIG algorithm name is uncompressed; MAC and other-data lengths delimit their fields | `decodeExtension`, `decodeRDataNames`, `expectEnd` |
| 6891 5 | Never generate or pass binary labels (first octet 0x41): decoding rejects every extended label (0x40-0x7F), so no decoded message carries one on; a byte-level forwarder passes no message, valid or not, whose structure places a binary label at a label position, in a name field or in the name a pointer leads to, wherever it points (RFC 1035 4.1.4); no valid message places one, so this holds together with the 6.2.6 middlebox rule; an encoded message must decode | `readLabels` (agents that decode), `ForwarderNoBinaryLabels`, `placesBinaryLabel`, `pointsToBinaryLabel` (byte-level forwarders), `placesBinaryLabel_eq_false_of_valid`, `Encodes` (generate) |
| 6891 6.1.1 | OPT only in additional, at most one, root owner; TSIG/SIG(0) last | `decodeRecord`, `plainRRs`, `optCount`, `decodeWith`, `SenderRules` |
| 6891 6.1.1 | Query OPT requires response OPT; duplicate query OPT requires FORMERR | `ResponseTo`, `MustReplyFormErr`, `FormErrReply` |
| 6891 6.1.1, 6.2.1 | Never cache, forward, load or store OPT as ordinary DNS data | `Storable`, `CacheEntry`, `OptNotForwarded`, `ZoneStructure` |
| 6891 6.1.2 | Treat options as opaque bits; ignore unknown codes; option order has no meaning | `EdnsOption`, `decodeOptions`, `Opt.understood`, `Opt.SameMeaning`, `OptProcessing` |
| 6891 6.1.3 | Unsupported EDNS version yields BADVERS; response uses supported request-compatible format | `QuerySenderRules`, `ResponseTo`, `Message.rcode` |
| 6891 6.1.4 | Send reserved flags zero; ignore received unknown flags | `SenderRules`, `OptProcessing` |
| 6891 6.2.3, 6.2.5 | Treat advertised UDP sizes below 512 as 512 | `Opt.payloadSize`, `udpResponseLimit` |
| 6891 6.2.3 | Never retain requestor payload advertisement beyond its transaction | `RequestorPayloadState` |
| 6891 6.2.6 | Middleboxes may not impose a 512-byte UDP ceiling or alter/delete OPT | `MiddleboxUdpLimit`, `PureForwarder` |
| 6891 6.2.6 | Changed messages from intelligent forwarders are separate transactions | `ForwarderTransactions`, `OptNotForwarded` |
| 6891 7 | No query OPT means no response OPT; support legacy interactions | `ResponseTo`, `udpResponseLimit` |
| 6891 7 | Non-EDNS responders return FORMERR without OPT | `NonEdnsResponse` |
| 6891 7 | OPT processing errors return FORMERR with OPT | `MustReplyFormErr`, `FormErrReply` |
| 6891 7 | Minimum EDNS response retains header, question and OPT even when truncated | `ResponseTo`, `FormErrReply`, `UdpTruncation`, `TcpTruncation` |
| 7766 5 | General-purpose authoritative, recursive, forwarding and stub endpoints support UDP and TCP | `TransportSupport`, `SupportsBothTransports` |
| 7766 5 | Respond on the query transport and the same TCP connection | `ResponseTransportOk` |
| 7766 6.2.1 | Never reuse an in-flight ID on a TCP connection | `MayIssueOnConnection` |
| 7766 6.2.1.1 | Accept pipelined TCP queries | `deframe`, `PipelinedQueriesHandled` |
| 7766 6.2.2 | Clients minimize concurrent connections to each server: at most one for regular queries, reusing an open one | `ConnectionReuseRecommended`, `ConcurrentConnectionsRecommended` |
| 7766 6.2.3 | Clients minimize the idle time of established sessions to each server: close an idle session unless an idle timeout was negotiated | `ClientSessionIdle`, `ClientIdleCloseRecommended` |
| 7766 6.2.4 | Never send pending replies after session close/interruption | `SessionUnavailable`, `ResponseTransportOk` |
| 7766 7 | Process out-of-order responses; match connection and ID, plus every question field if present | `ResponseMatches`, `MatchOnConnection`, `TcpResponseStep` |
| 7766 8 | Never close solely because a TCP read is incomplete | `deframe`, `TcpCloseAllowed` |

The scope exclusions below apply to this table: master-file syntax,
DNSSEC authentication/canonicalization, recursive iteration, and new RR
specification authoring are not wire obligations. Extension RDATA field constraints are
stated by `decodeExtension` under the defining RFC sections cited there.

Written from the RFC text alone, with no reference to any implementation.

Sources:
* RFC 1035 sections 2.3.2-2.3.4, 3 and 4 (message format, names, RR formats,
  compression, UDP and TCP transport).
* RFC 2181 (clarifications: reply addressing, RRSets, receiving RRSets and
  ranking data, TTLs, TC bit, SOA placement, CNAME rules, name syntax).
* RFC 3596 (AAAA, IP6.ARPA, and AAAA additional section processing).
* RFC 3597 sections 3, 4 and 6 (unknown RR types: transparency, which RDATA
  names may be compressed, comparison), including the legacy formats named
  in section 4 and their defining RFCs cited at `decodeExtension`.
* RFC 2308 sections 2 and 3 (negative answer SOA and required authority) and
  sections 5-8 (negative caches, server failure and dead server caches).
* RFC 8020 section 2 (NXDOMAIN cut).
* RFC 1034 section 6.2.1 and RFC 5452 sections 4.2 and 9 (question echo,
  response matching, unpredictable IDs, ports and addresses).
* RFC 1035 section 7.4 (data a resolver does not cache).
* RFC 3225 section 3 (the DO bit is copied).
* RFC 6891 (EDNS(0): the OPT pseudo-RR, middleboxes, transport).
* RFC 7766 (DNS over TCP: transport support, framing, pipelining, connection
  handling, matching).
* RFC 2535 section 6.1, RFC 4035 sections 3.1.6, 3.2.2, 3.2.3 and 4.6, RFC
  6840 sections 5.7-5.9 and RFC 6895 section 2 (the AD, CD and Z bits).

## RDATA and truncation requirements

| RFC section | Obligation | Definition |
|---|---|---|
| 1035 4.1.4 | Pointers target completed prior name fields, not binary payloads | `decodeName`, `decodeRDataNames` |
| 3597 3 | Preserve unknown bytes and known non-compressed data exactly | `RDataTransparent`, `Encodes` |
| 3597 4 | Never compress extension RDATA on emission | `decodeExtension`, `Encodes` |
| 3597 4 | Decompress the well-known types; recommended legacy reception for all eight named types | `decodeRData`, `ReceiverDecompressionRecommended` |
| Defining RFCs at `decodeExtension` | Parse actual name boundaries and fixed or length-delimited fields | `decodeExtension` |
| 2181 5.1, 9; 2308 2, 3 | Derive required authority, and set TC if required data is omitted for size | `AuthorityRequired`, `Truncation` |
| 2308 3, 4 | Required negative SOA uses the minimum TTL; ordinary TTL has no MINIMUM floor | `NegativeSoaTtl`, `ZoneResponseTtl` |

## How the spec is organised

1. `decode` is the message format. It is a total function from a byte
   string to either the decoded `Message` (every field) or the
   `DecodeError` selected by the explicit check order below. The RFCs do
   not prescribe precedence between simultaneous format errors.
   `Valid` means membership in this declared wire grammar, not permission
   to send the message: receivers also parse sender violations such as
   nonzero reserved bits and high-bit TTLs, whose treatment is specified
   separately. Sender compliance additionally requires `SenderRules`.
2. Compression (RFC 1035 4.1.4: "replaced with a pointer to a prior
   occurance of the same name") is stated through a table of the earlier
   name occurrences in the message: the offsets where an earlier, completed
   name field wrote a label, root or pointer in line. `decodeExtension`
   parses the external name layouts, including the RRSIG signer, NSEC next
   name, SRV target, NAPTR replacement, SVCB target and TSIG algorithm.
   Binary prefixes, signatures, bitmaps and other payloads never introduce
   occurrences. `decode` states the sender grammar; `decodeLenient` adds
   only the legacy decompression recommended by RFC 3597 section 4, with
   the same exact field provenance. Neither scans opaque octets for names.
   Types genuinely unknown to this endpoint remain transparent binary data
   as required by RFC 3597 sections 2 and 3, rather than pretending that
   arbitrary future type-specific schemas can be inferred from their bytes.
3. `Encodes m b` is what an encoder may send for `m`: any `b` that represents
   `m`, allowing case loss only in suffixes replaced by actual pointers,
   and that meets the rules binding senders only
   (`SenderRules`; `QuerySenderRules` adds the rules for queries the stack
   originates). Compression is an allowed choice, so `Encodes` is a
   relation, not a function.
4. Responder, requestor, cache, forwarder, transport and zone-data rules are
   stated as predicates over decoded messages, the data a server holds, and
   connection state. RFC 2181 3: "Anywhere that this memo suggests that
   some action should be carried out, or must be carried out ... that is to
   be considered as a fundamental aspect of this specification, regardless
   of the specific words used. If some behaviour or action is truly
   optional, that will be clearly specified by the text." So every "should"
   of RFC 2181 is stated as a requirement, and only what RFC 2181 marks
   optional ("may, optionally" in 5.4, "free to place an upper bound" in 8,
   "may be left in the response" in 9, "may, but are not required to" in
   6.2) is stated as a choice. For RFC 1035, RFC 3596, RFC 6891 and RFC
   7766, MUST and MUST NOT (and RFC 1035's "must") are requirements; their
   SHOULD (and RFC 1035's lowercase "should") is a recommendation: the spec
   states the allowed choices and, separately, the recommended one
   (`...Recommended`).
5. `requiredRcode` maps each rejection to the response code the protocol
   gives it (FORMERR for every format error).

## Scope

The DNS of a stub resolver, a recursive resolver or forwarder (including a middlebox that only passes queries to a
recursive resolver), and an authoritative server answering standard queries
over UDP and TCP. All of RFC 1035 section 3 RR formats (A, NS, MD, MF,
CNAME, SOA, MB, MG, MR, NULL, WKS, PTR, HINFO, MINFO, MX, TXT), AAAA, OPT,
the legacy RDATA formats of RFC 3597 section 4, KX, DNAME, A6, SIG/RRSIG,
NXT/NSEC, KEY/DNSKEY/CDNSKEY, DS/CDS, CAA, SVCB/HTTPS and TSIG. Other
TYPE/CLASS combinations are unknown types under RFC 3597 sections 2 and 3,
which explicitly require transparent binary handling. QTYPE and QCLASS values,
header fields, RCODEs including the EDNS extended RCODE and BADVERS, UDP and
TCP size limits and truncation, TCP framing, pipelining and connection
closing, server port 53, RRSet rules (with SIG and RRSIG grouped by type
covered, RFC 2181 5.3.1), the additional section processing of RFC 1035
section 3 and RFC 3596 section 3 (which addresses must be added, from the
server's local data), RFC 2181 5.4 and 5.4.1 (receiving RRSets into a
cache, ranking data), cache lifetimes from the TTL (RFC 1035 3.2.1, 4.1.3,
RFC 2181 8), zone cuts and the AA bit (RFC 2181 6), SOA MNAME (RFC 2181
7.3), TSIG and SIG(0) placement by TYPE code (RFC 6891 6.1.1), and the SRV
target field that RFC 3596 3 needs (RFC 2782).

## Left out, with reasons

* Master-file text syntax is a provisioning interface, rather than the
  wire interface. A non-caching stub and a primary differ from recursive
  resolvers and secondaries (RFC 1034 sections 4.3.1, 4.3.5 and 5.3.1); the
  cache, forwarding and zone-loading rules here bind whichever of them
  caches, forwards or loads zones. RFC 2308 section 4 supersedes RFC 1035's
  old SOA MINIMUM floor; section 3 defines the negative SOA TTL instead.
* NOTIFY (OPCODE 4, RFC 1996) and UPDATE (OPCODE 5, RFC 2136), with the
  RCODEs 6-10 that UPDATE defines: zone maintenance between servers,
  separate operations from a stub's lookups and a primary's standard
  QUERY service (RFC 1034 sections 4.3 and 5.3.1).
  RFC 1035 4.1.1, which this file states, marks those values reserved; so
  the stack never originates such queries (`QuerySenderRules`) and never
  sends those RCODEs (`SenderRules`). A query that carries such an OPCODE
  decodes, and the responder answers it with NOTIMP, copying the OPCODE
  (`NotImpResponse`).
* DNSSEC authentication (RFC 3225, 4033-4035, 6840): the validation that
  decides when AD may be set, the obligations RFC 3225 attaches to
  DNSSEC-aware servers for the EDNS DO bit (referenced by RFC 6891 6.1.4),
  and signature verification. RFC 3225 section 3's rule for every
  responder, "The DO bit of the query MUST be copied in the response", is
  stated (`ResponseTo`), and so is its limit on returning cached denial
  records (`NegativeCacheServes`). RFC 4033 section 2 distinguishes security-oblivious
  endpoints from validators; a non-validating stub or primary need not
  perform cryptographic validation. This does not exclude DNSSEC RDATA
  boundaries or name fields: those are parsed below. Header bits 10 and 11
  are AD and CD (RFC 2535 6.1), not Z; only bit 9 is Z (RFC 6895 2).
  Senders keep bit 9 zero and may set AD and CD; the RFC 4035 rules for
  them are stated with what is authentic as a parameter (`AdResponseRule`,
  `AuthenticByPolicy`, `CdCopied`, `AdCdDisregarded`). Receivers keep all
  three bits as sent. DO is decoded, kept and copied. What RFC 2181
  5.3 says about RRSet formation is stated: SIG and RRSIG RRs form one group
  per type covered for the TTL, repeat and merge rules (5.3.1 lets the
  authority section carry only the SIGs that cover the answer's type; RFC
  4034 3 gives each RRSIG the TTL of the RRset it covers), a SIG query or
  ANY query gets the entire SIG RRSet (`AnswerRRSetsComplete`), and SIGs
  from the authority or additional section are not cached as answers
  (`CacheUpdate`). RFC 2181 5.3.2 (NXT) gives receivers a free choice, and
  the CNAME rule still lets SIG, NXT and KEY sit beside a CNAME (RFC 2181
  10.1).
* CAA certificate issuance policy and SVCB service establishment belong to
  the consuming application, rather than DNS resolution (RFC 8659 sections
  1 and 3; RFC 9460 sections 3 and 4.3). Their RDATA field boundaries remain
  specified. RFC 9460 section 4.3 expressly permits resolvers to convey
  opaque SvcParam values even if invalid. TSIG authentication is a keyed
  companion protocol (RFC 8945 sections 1 and 5); its wire layout and
  uncompressed algorithm name are parsed regardless of authentication.
  RFC 3597 section 4 legacy decompression is implemented for all eight
  named types. RFC 3597 section 5 is master-file text syntax; section 7 is
  the canonical form used by the DNSSEC companion, not normal wire encoding.
* Payload formats of individual EDNS options: defined in other RFCs. Options
  decode as (code, data) pairs, and unknown codes are ignored as required.
* IQUERY and STATUS content (RFC 1035 6.4, 4.1.1): their messages use the
  common format and decode as such; their processing is outside section 4.
* Zone transfer content (AXFR, IXFR): bulk zone copying between servers,
  not part of answering standard queries. The transport rule RFC 1035 4.2
  and 4.2.1 attach to it is stated (`AxfrQueryTransportOk`,
  `AxfrTransportOk`). RFC 2181 5.5's
  exception to the no-repeat rule ("except where explicitly required by a
  specification. For example, an AXFR response requires the SOA record ...
  be both the first and last record") only concerns such responses, so for
  the responses stated here an RRSet is never repeated
  (`ResponseRRSetRules`). RFC 7766 6.2.2's zone transfer connection and
  TLS connection are left out with them.
* RFC 7766 section 9's TCP Fast Open discussion is explicitly
  non-normative. The RFC specifies no particular retry algorithm or exact
  idle timeout. The state, scheduling and timeout obligations it does
  specify are stated below; an unspecified duration is not a wire limit.
* RFC 7766 6.2.2's server limits on concurrent connections per client
  ("MAY impose limits", which "SHOULD be much looser than the client
  guidelines"): "much looser" gives no measure to state, and a limit is
  the server's free choice.
-/


namespace Dns

/- RFC text (verbatim):
RFC 1035 2.3.2:
  The order of transmission of the header and data described in this
  document is resolved to the octet level.  Whenever a diagram shows a
  group of octets, the order of transmission of those octets is the normal
  order in which they are read in English.  For example, in the following
  diagram, the octets are transmitted in the order they are numbered.

RFC 1035 2.3.2:
  Whenever an octet represents a numeric quantity, the left most bit in
  the diagram is the high order or most significant bit.  That is, the bit
  labeled 0 is the most significant bit.  For example, the following
  diagram represents the value 170 (decimal).

RFC 1035 2.3.2:
  Similarly, whenever a multi-octet field represents a numeric quantity
  the left most bit of the whole field is the most significant bit.  When
  a multi-octet quantity is transmitted the most significant octet is
  transmitted first.
-/
abbrev Bytes := List UInt8

/-! ## Octets and integers (RFC 1035 2.3.2)

Octets are sent in order; multi-octet numbers are big-endian, most
significant bit first. -/

/- RFC text (verbatim):
RFC 1035 2.3.2:
  The order of transmission of the header and data described in this
  document is resolved to the octet level.  Whenever a diagram shows a
  group of octets, the order of transmission of those octets is the normal
  order in which they are read in English.  For example, in the following
  diagram, the octets are transmitted in the order they are numbered.
-/
/-- The octet at offset `i` (offsets count from the first octet of the
message, RFC 1035 4.1.4). Callers check bounds before reading. -/
def octet (msg : Bytes) (i : Nat) : Nat := (msg.getD i 0).toNat

/- RFC text (verbatim):
RFC 1035 2.3.2:
  The order of transmission of the header and data described in this
  document is resolved to the octet level.  Whenever a diagram shows a
  group of octets, the order of transmission of those octets is the normal
  order in which they are read in English.  For example, in the following
  diagram, the octets are transmitted in the order they are numbered.
-/
/-- `n` octets starting at offset `i`. -/
def slice (msg : Bytes) (i n : Nat) : Bytes := (msg.drop i).take n

/- RFC text (verbatim):
RFC 1035 2.3.2:
  Whenever an octet represents a numeric quantity, the left most bit in
  the diagram is the high order or most significant bit.  That is, the bit
  labeled 0 is the most significant bit.  For example, the following
  diagram represents the value 170 (decimal).

RFC 1035 2.3.2:
  Similarly, whenever a multi-octet field represents a numeric quantity
  the left most bit of the whole field is the most significant bit.  When
  a multi-octet quantity is transmitted the most significant octet is
  transmitted first.
-/
/-- The big-endian number an octet string denotes (RFC 1035 2.3.2). -/
def beNat (bs : Bytes) : Nat := bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/- RFC text (verbatim):
RFC 1035 2.3.2:
  Whenever an octet represents a numeric quantity, the left most bit in
  the diagram is the high order or most significant bit.  That is, the bit
  labeled 0 is the most significant bit.  For example, the following
  diagram represents the value 170 (decimal).

RFC 1035 2.3.2:
  Similarly, whenever a multi-octet field represents a numeric quantity
  the left most bit of the whole field is the most significant bit.  When
  a multi-octet quantity is transmitted the most significant octet is
  transmitted first.
-/
def be16 (msg : Bytes) (i : Nat) : Nat := beNat (slice msg i 2)
/- RFC text (verbatim):
RFC 1035 2.3.2:
  Whenever an octet represents a numeric quantity, the left most bit in
  the diagram is the high order or most significant bit.  That is, the bit
  labeled 0 is the most significant bit.  For example, the following
  diagram represents the value 170 (decimal).

RFC 1035 2.3.2:
  Similarly, whenever a multi-octet field represents a numeric quantity
  the left most bit of the whole field is the most significant bit.  When
  a multi-octet quantity is transmitted the most significant octet is
  transmitted first.
-/
def be32 (msg : Bytes) (i : Nat) : Nat := beNat (slice msg i 4)

/- RFC text (verbatim):
RFC 1035 2.3.2:
  Whenever an octet represents a numeric quantity, the left most bit in
  the diagram is the high order or most significant bit.  That is, the bit
  labeled 0 is the most significant bit.  For example, the following
  diagram represents the value 170 (decimal).

RFC 1035 2.3.2:
  Similarly, whenever a multi-octet field represents a numeric quantity
  the left most bit of the whole field is the most significant bit.  When
  a multi-octet quantity is transmitted the most significant octet is
  transmitted first.
-/
/-- The `k`-octet big-endian encoding of `v` (RFC 1035 2.3.2). -/
def beBytes : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, v => beBytes k (v / 256) ++ [(v % 256).toUInt8]

/- RFC text (verbatim):
RFC 1035 2.3.2:
  Whenever an octet represents a numeric quantity, the left most bit in
  the diagram is the high order or most significant bit.  That is, the bit
  labeled 0 is the most significant bit.  For example, the following
  diagram represents the value 170 (decimal).
-/
/-- A `k`-bit field holding `x` (callers pass values already in range). -/
def bits (k x : Nat) : Fin (2 ^ k) := ⟨x % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

/-! ## Labels and names (RFC 1035 2.3.3, 2.3.4, 3.1; RFC 2181 section 11) -/

/- RFC text (verbatim):
RFC 2181 11:
  The DNS itself places only one restriction on the particular labels
  that can be used to identify resource records.  That one restriction
  relates to the length of the label and the full name.  The length of
  any one label is limited to between 1 and 63 octets.  A full domain
  name is limited to 255 octets (including the separators).  The zero
  length full name is defined as representing the root of the DNS tree,
  and is typically written and displayed as ".".  Those restrictions
  aside, any binary string whatever can be used as the label of any
  resource record.  Similarly, any binary string can serve as the value
  of any record that includes a domain name as some or all of its value
  (SOA, NS, MX, PTR, CNAME, and any others that may be added).
  Implementations of the DNS protocols must not place any restrictions
  on the labels that can be used.  In particular, DNS servers must not
  refuse to serve a zone because it contains labels that might not be
  acceptable to some DNS client programs.  A DNS server may be
  configurable to issue warnings when loading, or even to refuse to
  load, a primary zone containing labels that might be considered
  questionable, however this should not happen by default.

RFC 1035 3.1:
  Although labels can contain any 8 bit values in octets that make up a
  label, it is strongly recommended that labels follow the preferred
  syntax described elsewhere in this memo, which is compatible with
  existing host naming conventions.  Name servers and resolvers must
  compare labels in a case-insensitive manner (i.e., A=a), assuming ASCII
  with zero parity.  Non-alphabetic codes must match exactly.
-/
/-- A label: any octets at all (RFC 2181 section 11: implementations must not
restrict label content). -/
abbrev Label := Bytes

/- RFC text (verbatim):
RFC 1035 3.1:
  Domain names in messages are expressed in terms of a sequence of labels.
  Each label is represented as a one octet length field followed by that
  number of octets.  Since every domain name ends with the null label of
  the root, a domain name is terminated by a length byte of zero.  The
  high order two bits of every length octet must be zero, and the
  remaining six bits of the length field limit the label to 63 octets or
  less.
-/
/-- A domain name as its sequence of labels, root last and implicit. The root
name is the empty list. -/
abbrev Name := List Label

/- RFC text (verbatim):
RFC 1035 2.3.4:
  labels          63 octets or less

RFC 2181 11:
  The DNS itself places only one restriction on the particular labels
  that can be used to identify resource records.  That one restriction
  relates to the length of the label and the full name.  The length of
  any one label is limited to between 1 and 63 octets.  A full domain
  name is limited to 255 octets (including the separators).  The zero
  length full name is defined as representing the root of the DNS tree,
  and is typically written and displayed as ".".  Those restrictions
  aside, any binary string whatever can be used as the label of any
  resource record.  Similarly, any binary string can serve as the value
  of any record that includes a domain name as some or all of its value
  (SOA, NS, MX, PTR, CNAME, and any others that may be added).
  Implementations of the DNS protocols must not place any restrictions
  on the labels that can be used.  In particular, DNS servers must not
  refuse to serve a zone because it contains labels that might not be
  acceptable to some DNS client programs.  A DNS server may be
  configurable to issue warnings when loading, or even to refuse to
  load, a primary zone containing labels that might be considered
  questionable, however this should not happen by default.

RFC 1035 3.1:
  Domain names in messages are expressed in terms of a sequence of labels.
  Each label is represented as a one octet length field followed by that
  number of octets.  Since every domain name ends with the null label of
  the root, a domain name is terminated by a length byte of zero.  The
  high order two bits of every length octet must be zero, and the
  remaining six bits of the length field limit the label to 63 octets or
  less.
-/
/-- RFC 2181 section 11: a label is 1 to 63 octets. -/
def Label.Valid (l : Label) : Prop := 1 ≤ l.length ∧ l.length ≤ 63

/- RFC text (verbatim):
RFC 1035 3.1:
  Domain names in messages are expressed in terms of a sequence of labels.
  Each label is represented as a one octet length field followed by that
  number of octets.  Since every domain name ends with the null label of
  the root, a domain name is terminated by a length byte of zero.  The
  high order two bits of every length octet must be zero, and the
  remaining six bits of the length field limit the label to 63 octets or
  less.

RFC 1035 3.1:
  To simplify implementations, the total length of a domain name (i.e.,
  label octets and label length octets) is restricted to 255 octets or
  less.
-/
/-- Uncompressed length: label octets plus one length octet per label plus the
root's zero octet (RFC 1035 3.1). -/
def Name.wireLength (n : Name) : Nat := n.foldr (fun l acc => l.length + 1 + acc) 1

/- RFC text (verbatim):
RFC 1035 2.3.4:
  names           255 octets or less

RFC 1035 3.1:
  Domain names in messages are expressed in terms of a sequence of labels.
  Each label is represented as a one octet length field followed by that
  number of octets.  Since every domain name ends with the null label of
  the root, a domain name is terminated by a length byte of zero.  The
  high order two bits of every length octet must be zero, and the
  remaining six bits of the length field limit the label to 63 octets or
  less.

RFC 1035 3.1:
  To simplify implementations, the total length of a domain name (i.e.,
  label octets and label length octets) is restricted to 255 octets or
  less.

RFC 2181 11:
  The DNS itself places only one restriction on the particular labels
  that can be used to identify resource records.  That one restriction
  relates to the length of the label and the full name.  The length of
  any one label is limited to between 1 and 63 octets.  A full domain
  name is limited to 255 octets (including the separators).  The zero
  length full name is defined as representing the root of the DNS tree,
  and is typically written and displayed as ".".  Those restrictions
  aside, any binary string whatever can be used as the label of any
  resource record.  Similarly, any binary string can serve as the value
  of any record that includes a domain name as some or all of its value
  (SOA, NS, MX, PTR, CNAME, and any others that may be added).
  Implementations of the DNS protocols must not place any restrictions
  on the labels that can be used.  In particular, DNS servers must not
  refuse to serve a zone because it contains labels that might not be
  acceptable to some DNS client programs.  A DNS server may be
  configurable to issue warnings when loading, or even to refuse to
  load, a primary zone containing labels that might be considered
  questionable, however this should not happen by default.
-/
/-- RFC 1035 2.3.4, 3.1 and RFC 2181 section 11: labels 1..63 octets, the
whole name at most 255 octets. -/
def Name.Valid (n : Name) : Prop := (∀ l ∈ n, Label.Valid l) ∧ Name.wireLength n ≤ 255

/- RFC text (verbatim):
RFC 1035 3.1:
  Domain names in messages are expressed in terms of a sequence of labels.
  Each label is represented as a one octet length field followed by that
  number of octets.  Since every domain name ends with the null label of
  the root, a domain name is terminated by a length byte of zero.  The
  high order two bits of every length octet must be zero, and the
  remaining six bits of the length field limit the label to 63 octets or
  less.
-/
/-- The uncompressed encoding of a name (RFC 1035 3.1). -/
def Name.flat (n : Name) : Bytes :=
  (n.map (fun l => l.length.toUInt8 :: l)).flatten ++ [0]

/- RFC text (verbatim):
RFC 1035 2.3.3:
  For all parts of the DNS that are part of the official protocol, all
  comparisons between character strings (e.g., labels, domain names, etc.)
  are done in a case-insensitive manner.  At present, this rule is in
  force throughout the domain system without exception.  However, future
  additions beyond current usage may need to use the full binary octet
  capabilities in names, so attempts to store domain names in 7-bit ASCII
  or use of special bytes to terminate labels, etc., should be avoided.

RFC 1035 3.1:
  Although labels can contain any 8 bit values in octets that make up a
  label, it is strongly recommended that labels follow the preferred
  syntax described elsewhere in this memo, which is compatible with
  existing host naming conventions.  Name servers and resolvers must
  compare labels in a case-insensitive manner (i.e., A=a), assuming ASCII
  with zero parity.  Non-alphabetic codes must match exactly.
-/
/-- ASCII case folding (RFC 1035 2.3.3, 3.1): only A-Z map to a-z; every
other octet must match exactly. -/
def foldCase (b : UInt8) : UInt8 := if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b + 32 else b

/- RFC text (verbatim):
RFC 1035 2.3.3:
  For all parts of the DNS that are part of the official protocol, all
  comparisons between character strings (e.g., labels, domain names, etc.)
  are done in a case-insensitive manner.  At present, this rule is in
  force throughout the domain system without exception.  However, future
  additions beyond current usage may need to use the full binary octet
  capabilities in names, so attempts to store domain names in 7-bit ASCII
  or use of special bytes to terminate labels, etc., should be avoided.

RFC 1035 3.1:
  Although labels can contain any 8 bit values in octets that make up a
  label, it is strongly recommended that labels follow the preferred
  syntax described elsewhere in this memo, which is compatible with
  existing host naming conventions.  Name servers and resolvers must
  compare labels in a case-insensitive manner (i.e., A=a), assuming ASCII
  with zero parity.  Non-alphabetic codes must match exactly.
-/
def Label.canon (l : Label) : Label := l.map foldCase
/- RFC text (verbatim):
RFC 1035 2.3.3:
  For all parts of the DNS that are part of the official protocol, all
  comparisons between character strings (e.g., labels, domain names, etc.)
  are done in a case-insensitive manner.  At present, this rule is in
  force throughout the domain system without exception.  However, future
  additions beyond current usage may need to use the full binary octet
  capabilities in names, so attempts to store domain names in 7-bit ASCII
  or use of special bytes to terminate labels, etc., should be avoided.

RFC 1035 3.1:
  Although labels can contain any 8 bit values in octets that make up a
  label, it is strongly recommended that labels follow the preferred
  syntax described elsewhere in this memo, which is compatible with
  existing host naming conventions.  Name servers and resolvers must
  compare labels in a case-insensitive manner (i.e., A=a), assuming ASCII
  with zero parity.  Non-alphabetic codes must match exactly.
-/
def Name.canon (n : Name) : Name := n.map Label.canon

/- RFC text (verbatim):
RFC 1035 2.3.3:
  For all parts of the DNS that are part of the official protocol, all
  comparisons between character strings (e.g., labels, domain names, etc.)
  are done in a case-insensitive manner.  At present, this rule is in
  force throughout the domain system without exception.  However, future
  additions beyond current usage may need to use the full binary octet
  capabilities in names, so attempts to store domain names in 7-bit ASCII
  or use of special bytes to terminate labels, etc., should be avoided.

RFC 1035 3.1:
  Although labels can contain any 8 bit values in octets that make up a
  label, it is strongly recommended that labels follow the preferred
  syntax described elsewhere in this memo, which is compatible with
  existing host naming conventions.  Name servers and resolvers must
  compare labels in a case-insensitive manner (i.e., A=a), assuming ASCII
  with zero parity.  Non-alphabetic codes must match exactly.
-/
/-- Name comparison is case-insensitive (RFC 1035 2.3.3, 3.1). -/
def Name.Equiv (a b : Name) : Prop := Name.canon a = Name.canon b

/- RFC text (verbatim):
RFC 6672 2.2:
  A DNAME substitution is performed by replacing the suffix labels of
  the name being sought matching the owner name of the DNAME resource
  record with the string of labels in the RDATA field.  The matching
  labels end with the root label in all cases.  Only whole labels are
  replaced.  See the table of examples for common cases and corner
  cases.

RFC 6672 2.3:
  Unlike a CNAME RR, a DNAME RR redirects DNS names subordinate to its
  owner name; the owner name of a DNAME is not redirected itself.  The
  domain name that owns a DNAME record is allowed to have other
  resource record types at that domain name, except DNAMEs, CNAMEs, or
  other types that have restrictions on what they can coexist with.
-/
/-- RFC 6672 sections 2.2 and 2.3. The owner is a strict suffix of
the query, compared without ASCII case. Preserve the spelling of the
unmatched query labels and of the replacement target. -/
def Name.dnameReplacement (query owner target : Name) : Option Name :=
  let prefixLength := query.length - owner.length
  if owner.length < query.length ∧ Name.canon (query.drop prefixLength) = owner.canon then
    some (query.take prefixLength ++ target)
  else
    none

/- RFC text (verbatim):
RFC 6672 2.2:
  The domain name can get too long during substitution.  For example,
  suppose the target name of the DNAME RR is 250 octets in length
  (multiple labels), if an incoming QNAME that has a first label over 5
  octets in length, the result would be a name over 255 octets.  If
  this occurs, the server returns an RCODE of YXDOMAIN [RFC2136].  The
  DNAME record and its signature (if the zone is signed) are included
  in the answer as proof for the YXDOMAIN (value 6) RCODE.
-/
/-- RFC 6672 sections 2.2 and 3.2. Exceeding the total wire length of a
domain name after substitution produces YXDOMAIN (RCODE 6). -/
inductive DnameResult where
  | unmatched
  | redirected (target : Name)
  | yxdomain
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 6672 2.2:
  A DNAME substitution is performed by replacing the suffix labels of
  the name being sought matching the owner name of the DNAME resource
  record with the string of labels in the RDATA field.  The matching
  labels end with the root label in all cases.  Only whole labels are
  replaced.  See the table of examples for common cases and corner
  cases.

RFC 6672 2.2:
  The domain name can get too long during substitution.  For example,
  suppose the target name of the DNAME RR is 250 octets in length
  (multiple labels), if an incoming QNAME that has a first label over 5
  octets in length, the result would be a name over 255 octets.  If
  this occurs, the server returns an RCODE of YXDOMAIN [RFC2136].  The
  DNAME record and its signature (if the zone is signed) are included
  in the answer as proof for the YXDOMAIN (value 6) RCODE.
-/
def Name.dnameSubstitute (query owner target : Name) : DnameResult :=
  match query.dnameReplacement owner target with
  | none => .unmatched
  | some name => if name.wireLength ≤ 255 then .redirected name else .yxdomain

theorem Name.dnameSubstitute_owner (owner target : Name) :
    owner.dnameSubstitute owner target = .unmatched := by
  simp [dnameSubstitute, dnameReplacement]

theorem Name.dnameSubstitute_valid {query owner target name : Name}
    (hq : query.Valid) (ht : target.Valid)
    (hs : query.dnameSubstitute owner target = .redirected name) : name.Valid := by
  cases hr : query.dnameReplacement owner target with
  | none => simp [dnameSubstitute, hr] at hs
  | some result =>
    by_cases hlen : result.wireLength ≤ 255
    · simp only [dnameSubstitute, hr, hlen, ↓reduceIte, DnameResult.redirected.injEq] at hs
      subst name
      unfold dnameReplacement at hr
      dsimp only at hr
      split at hr
      · cases hr
        refine ⟨?_, hlen⟩
        intro label hl
        rcases List.mem_append.mp hl with h | h
        · exact hq.1 label (List.mem_of_mem_take h)
        · exact ht.1 label h
      · cases hr
    · simp [dnameSubstitute, hr, hlen] at hs

theorem Name.dnameSubstitute_overflow {query owner target : Name} :
    query.dnameSubstitute owner target = .yxdomain ↔
      ∃ name, query.dnameReplacement owner target = some name ∧ 255 < name.wireLength := by
  unfold dnameSubstitute
  cases h : query.dnameReplacement owner target with
  | none => simp
  | some name => by_cases hn : name.wireLength ≤ 255 <;> simp [hn] <;> omega

/-! ## Header (RFC 1035 4.1.1) -/

/- RFC text (verbatim):
RFC 1035 4.1.1:
  The header contains the following fields:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      ID                       |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |QR|   Opcode  |AA|TC|RD|RA|   Z    |   RCODE   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    QDCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ANCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    NSCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ARCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ID              A 16 bit identifier assigned by the program that
                  generates any kind of query.  This identifier is copied
                  the corresponding reply and can be used by the requester
                  to match up replies to outstanding queries.

  QR              A one bit field that specifies whether this message is a
                  query (0), or a response (1).

  OPCODE          A four bit field that specifies kind of query in this
                  message.  This value is set by the originator of a query
                  and copied into the response.  The values are:

                  0               a standard query (QUERY)

                  1               an inverse query (IQUERY)

                  2               a server status request (STATUS)

                  3-15            reserved for future use

  AA              Authoritative Answer - this bit is valid in responses,
                  and specifies that the responding name server is an
                  authority for the domain name in question section.

                  Note that the contents of the answer section may have
                  multiple owner names because of aliases.  The AA bit
                  corresponds to the name which matches the query name, or
                  the first owner name in the answer section.

  TC              TrunCation - specifies that this message was truncated
                  due to length greater than that permitted on the
                  transmission channel.

  RD              Recursion Desired - this bit may be set in a query and
                  is copied into the response.  If RD is set, it directs
                  the name server to pursue the query recursively.
                  Recursive query support is optional.

  RA              Recursion Available - this be is set or cleared in a
                  response, and denotes whether recursive query support is
                  available in the name server.

  Z               Reserved for future use.  Must be zero in all queries
                  and responses.

  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.

                  3               Name Error - Meaningful only for
                                  responses from an authoritative name
                                  server, this code signifies that the
                                  domain name referenced in the query does
                                  not exist.

                  4               Not Implemented - The name server does
                                  not support the requested kind of query.

                  5               Refused - The name server refuses to
                                  perform the specified operation for
                                  policy reasons.  For example, a name
                                  server may not wish to provide the
                                  information to the particular requester,
                                  or a name server may not wish to perform
                                  a particular operation (e.g., zone
                                  transfer) for particular data.

                  6-15            Reserved for future use.

  QDCOUNT         an unsigned 16 bit integer specifying the number of
                  entries in the question section.

  ANCOUNT         an unsigned 16 bit integer specifying the number of
                  resource records in the answer section.

  NSCOUNT         an unsigned 16 bit integer specifying the number of name
                  server resource records in the authority records
                  section.

  ARCOUNT         an unsigned 16 bit integer specifying the number of
                  resource records in the additional records section.
-/
structure Header where
  id : Fin (2 ^ 16)
  /-- false: query, true: response. -/
  qr : Bool
  opcode : Fin (2 ^ 4)
  aa : Bool
  tc : Bool
  rd : Bool
  ra : Bool
  /-- The three bits between RA and RCODE, header bits 9, 10 and 11 (RFC
  1035 4.1.1 numbers the flag word's bits 0-15 from QR), most significant
  first: `z.val = 4 * Z + 2 * AD + CD`. RFC 1035 4.1.1 reserved all three
  as Z. RFC 2535 6.1 allocated bits 10 and 11 "from the previously
  must-be-zero Z field" (RFC 2535 6.1) as AD and CD; RFC 4035 3.1.6, 3.2.2, 3.2.3 and 4.6
  and RFC 6840 5.7-5.9 define them now. RFC 6895 2 lists bit 9 alone as Z. -/
  z : Fin (2 ^ 3)
  /-- The low four bits of the response code. -/
  rcode : Fin (2 ^ 4)
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1035 4.1.1:
  Z               Reserved for future use.  Must be zero in all queries
                  and responses.

RFC 6895 2.1:
  There have been ancient DNS implementations for which the Z bit being
  on in a query meant that only a response from the primary server for
  a zone is acceptable.  It is believed that current DNS
  implementations ignore this bit.

RFC 6895 2.1:
  Assigning a meaning to the Z bit requires a Standards Action.
-/
/-- Header bit 9, the one bit still reserved as Z (RFC 1035 4.1.1, RFC 6895
2). -/
def Header.zBit (h : Header) : Bool := h.z.val / 4 % 2 == 1

/- RFC text (verbatim):
RFC 2535 6.1:
  These bits are allocated from the previously must-be-zero Z field as
  follows:

RFC 4035 3:
  DNSSEC allocates two new bits in the DNS message header: the CD
  (Checking Disabled) bit and the AD (Authentic Data) bit.  The CD bit
  is controlled by resolvers; a security-aware name server MUST copy
  the CD bit from a query into the corresponding response.  The AD bit
  is controlled by name servers; a security-aware name server MUST
  ignore the setting of the AD bit in queries.  See Sections 3.1.6,
  3.2.2, 3.2.3, 4, and 4.9 for details on the behavior of these bits.
-/
/-- Header bit 10, AD (authentic data; RFC 2535 6.1, RFC 4035 3.2.3). -/
def Header.ad (h : Header) : Bool := h.z.val / 2 % 2 == 1

/- RFC text (verbatim):
RFC 2535 6.1:
  These bits are allocated from the previously must-be-zero Z field as
  follows:

RFC 4035 3:
  DNSSEC allocates two new bits in the DNS message header: the CD
  (Checking Disabled) bit and the AD (Authentic Data) bit.  The CD bit
  is controlled by resolvers; a security-aware name server MUST copy
  the CD bit from a query into the corresponding response.  The AD bit
  is controlled by name servers; a security-aware name server MUST
  ignore the setting of the AD bit in queries.  See Sections 3.1.6,
  3.2.2, 3.2.3, 4, and 4.9 for details on the behavior of these bits.
-/
/-- Header bit 11, CD (checking disabled; RFC 2535 6.1, RFC 4035 3.2.2). -/
def Header.cd (h : Header) : Bool := h.z.val % 2 == 1

/-- The Z bit is clear exactly when the three-bit field is below 4. -/
theorem Header.zBit_eq_false_iff (h : Header) : h.zBit = false ↔ h.z.val < 4 := by
  have := h.z.isLt
  unfold Header.zBit
  constructor
  · intro hz
    have : h.z.val / 4 % 2 ≠ 1 := by simpa using hz
    omega
  · intro hz
    have : h.z.val / 4 = 0 := by omega
    simp [this]

namespace Opcode
/- RFC text (verbatim):
RFC 1035 4.1.1:
  OPCODE          A four bit field that specifies kind of query in this
                  message.  This value is set by the originator of a query
                  and copied into the response.  The values are:

                  0               a standard query (QUERY)

                  1               an inverse query (IQUERY)

                  2               a server status request (STATUS)

                  3-15            reserved for future use
-/
/-- RFC 1035 4.1.1. Values 3-15 are reserved. -/
def query : Nat := 0
/- RFC text (verbatim):
RFC 1035 4.1.1:
  OPCODE          A four bit field that specifies kind of query in this
                  message.  This value is set by the originator of a query
                  and copied into the response.  The values are:

                  0               a standard query (QUERY)

                  1               an inverse query (IQUERY)

                  2               a server status request (STATUS)

                  3-15            reserved for future use
-/
def iquery : Nat := 1
/- RFC text (verbatim):
RFC 1035 4.1.1:
  OPCODE          A four bit field that specifies kind of query in this
                  message.  This value is set by the originator of a query
                  and copied into the response.  The values are:

                  0               a standard query (QUERY)

                  1               an inverse query (IQUERY)

                  2               a server status request (STATUS)

                  3-15            reserved for future use
-/
def status : Nat := 2
end Opcode

namespace Rcode
/- RFC text (verbatim):
RFC 1035 4.1.1:
  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.

                  3               Name Error - Meaningful only for
                                  responses from an authoritative name
                                  server, this code signifies that the
                                  domain name referenced in the query does
                                  not exist.

                  4               Not Implemented - The name server does
                                  not support the requested kind of query.

                  5               Refused - The name server refuses to
                                  perform the specified operation for
                                  policy reasons.  For example, a name
                                  server may not wish to provide the
                                  information to the particular requester,
                                  or a name server may not wish to perform
                                  a particular operation (e.g., zone
                                  transfer) for particular data.

                  6-15            Reserved for future use.
-/
/-- RFC 1035 4.1.1 (0-5; 6-15 reserved) and RFC 6891 section 9 (BADVERS). -/
def noError : Nat := 0
/- RFC text (verbatim):
RFC 1035 4.1.1:
  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.

                  3               Name Error - Meaningful only for
                                  responses from an authoritative name
                                  server, this code signifies that the
                                  domain name referenced in the query does
                                  not exist.

                  4               Not Implemented - The name server does
                                  not support the requested kind of query.

                  5               Refused - The name server refuses to
                                  perform the specified operation for
                                  policy reasons.  For example, a name
                                  server may not wish to provide the
                                  information to the particular requester,
                                  or a name server may not wish to perform
                                  a particular operation (e.g., zone
                                  transfer) for particular data.

                  6-15            Reserved for future use.
-/
def formErr : Nat := 1
/- RFC text (verbatim):
RFC 1035 4.1.1:
  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.

                  3               Name Error - Meaningful only for
                                  responses from an authoritative name
                                  server, this code signifies that the
                                  domain name referenced in the query does
                                  not exist.

                  4               Not Implemented - The name server does
                                  not support the requested kind of query.

                  5               Refused - The name server refuses to
                                  perform the specified operation for
                                  policy reasons.  For example, a name
                                  server may not wish to provide the
                                  information to the particular requester,
                                  or a name server may not wish to perform
                                  a particular operation (e.g., zone
                                  transfer) for particular data.

                  6-15            Reserved for future use.
-/
def servFail : Nat := 2
/- RFC text (verbatim):
RFC 1035 4.1.1:
  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.

                  3               Name Error - Meaningful only for
                                  responses from an authoritative name
                                  server, this code signifies that the
                                  domain name referenced in the query does
                                  not exist.

                  4               Not Implemented - The name server does
                                  not support the requested kind of query.

                  5               Refused - The name server refuses to
                                  perform the specified operation for
                                  policy reasons.  For example, a name
                                  server may not wish to provide the
                                  information to the particular requester,
                                  or a name server may not wish to perform
                                  a particular operation (e.g., zone
                                  transfer) for particular data.

                  6-15            Reserved for future use.
-/
def nxDomain : Nat := 3
/- RFC text (verbatim):
RFC 1035 4.1.1:
  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.

                  3               Name Error - Meaningful only for
                                  responses from an authoritative name
                                  server, this code signifies that the
                                  domain name referenced in the query does
                                  not exist.

                  4               Not Implemented - The name server does
                                  not support the requested kind of query.

                  5               Refused - The name server refuses to
                                  perform the specified operation for
                                  policy reasons.  For example, a name
                                  server may not wish to provide the
                                  information to the particular requester,
                                  or a name server may not wish to perform
                                  a particular operation (e.g., zone
                                  transfer) for particular data.

                  6-15            Reserved for future use.
-/
def notImp : Nat := 4
/- RFC text (verbatim):
RFC 1035 4.1.1:
  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.

                  3               Name Error - Meaningful only for
                                  responses from an authoritative name
                                  server, this code signifies that the
                                  domain name referenced in the query does
                                  not exist.

                  4               Not Implemented - The name server does
                                  not support the requested kind of query.

                  5               Refused - The name server refuses to
                                  perform the specified operation for
                                  policy reasons.  For example, a name
                                  server may not wish to provide the
                                  information to the particular requester,
                                  or a name server may not wish to perform
                                  a particular operation (e.g., zone
                                  transfer) for particular data.

                  6-15            Reserved for future use.
-/
def refused : Nat := 5
/- RFC text (verbatim):
RFC 6672 2.2:
  The domain name can get too long during substitution.  For example,
  suppose the target name of the DNAME RR is 250 octets in length
  (multiple labels), if an incoming QNAME that has a first label over 5
  octets in length, the result would be a name over 255 octets.  If
  this occurs, the server returns an RCODE of YXDOMAIN [RFC2136].  The
  DNAME record and its signature (if the zone is signed) are included
  in the answer as proof for the YXDOMAIN (value 6) RCODE.
-/
/-- RFC 6672 sections 2.2 and 3.2: a DNAME substitution overflows. -/
def yxDomain : Nat := 6
/- RFC text (verbatim):
RFC 6891 6.1.3:
  VERSION
     Indicates the implementation level of the setter.  Full
     conformance with this specification is indicated by version '0'.
     Requestors are encouraged to set this to the lowest implemented
     level capable of expressing a transaction, to minimise the
     responder and network load of discovering the greatest common
     implementation level between requestor and responder.  A
     requestor's version numbering strategy MAY ideally be a run-time
     configuration option.
     If a responder does not implement the VERSION level of the
     request, then it MUST respond with RCODE=BADVERS.  All responses
     MUST be limited in format to the VERSION level of the request, but
     the VERSION of each response SHOULD be the highest implementation
     level of the responder.  In this way, a requestor will learn the
     implementation level of a responder as a side effect of every
     response, including error responses and including RCODE=BADVERS.
-/
def badVers : Nat := 16

/- RFC text (verbatim):
RFC 1035 4.1.1:
  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.

                  3               Name Error - Meaningful only for
                                  responses from an authoritative name
                                  server, this code signifies that the
                                  domain name referenced in the query does
                                  not exist.

                  4               Not Implemented - The name server does
                                  not support the requested kind of query.

                  5               Refused - The name server refuses to
                                  perform the specified operation for
                                  policy reasons.  For example, a name
                                  server may not wish to provide the
                                  information to the particular requester,
                                  or a name server may not wish to perform
                                  a particular operation (e.g., zone
                                  transfer) for particular data.

                  6-15            Reserved for future use.
-/
/-- RFC 1035 4.1.1: RCODE "is set as part of responses". A response carries
a defined code (0-5, or YXDOMAIN); a query sets none, so its field is 0. -/
def baseLimit (response : Bool) : Nat := if response then yxDomain else noError
end Rcode

/-! ## TYPE, QTYPE, CLASS, QCLASS (RFC 1035 3.2.2-3.2.5, RFC 3596 2.1, RFC 6891 6.1.1) -/

namespace RRType
/- RFC text (verbatim):
RFC 1035 3.2.2:
  A               1 a host address
-/
def a : Nat := 1
/- RFC text (verbatim):
RFC 1035 3.2.2:
  NS              2 an authoritative name server
-/
def ns : Nat := 2
/- RFC text (verbatim):
RFC 1035 3.2.2:
  MD              3 a mail destination (Obsolete - use MX)
-/
def md : Nat := 3
/- RFC text (verbatim):
RFC 1035 3.2.2:
  MF              4 a mail forwarder (Obsolete - use MX)
-/
def mf : Nat := 4
/- RFC text (verbatim):
RFC 1035 3.2.2:
  CNAME           5 the canonical name for an alias
-/
def cname : Nat := 5
/- RFC text (verbatim):
RFC 1035 3.2.2:
  SOA             6 marks the start of a zone of authority
-/
def soa : Nat := 6
/- RFC text (verbatim):
RFC 1035 3.2.2:
  MB              7 a mailbox domain name (EXPERIMENTAL)
-/
def mb : Nat := 7
/- RFC text (verbatim):
RFC 1035 3.2.2:
  MG              8 a mail group member (EXPERIMENTAL)
-/
def mg : Nat := 8
/- RFC text (verbatim):
RFC 1035 3.2.2:
  MR              9 a mail rename domain name (EXPERIMENTAL)
-/
def mr : Nat := 9
/- RFC text (verbatim):
RFC 1035 3.2.2:
  NULL            10 a null RR (EXPERIMENTAL)
-/
def null : Nat := 10
/- RFC text (verbatim):
RFC 1035 3.2.2:
  WKS             11 a well known service description
-/
def wks : Nat := 11
/- RFC text (verbatim):
RFC 1035 3.2.2:
  PTR             12 a domain name pointer
-/
def ptr : Nat := 12
/- RFC text (verbatim):
RFC 1035 3.2.2:
  HINFO           13 host information
-/
def hinfo : Nat := 13
/- RFC text (verbatim):
RFC 1035 3.2.2:
  MINFO           14 mailbox or mail list information
-/
def minfo : Nat := 14
/- RFC text (verbatim):
RFC 1035 3.2.2:
  MX              15 mail exchange
-/
def mx : Nat := 15
/- RFC text (verbatim):
RFC 1035 3.2.2:
  TXT             16 text strings
-/
def txt : Nat := 16
/- RFC text (verbatim):
RFC 3596 2.1:
  The AAAA resource record type is a record specific to the Internet
  class that stores a single IPv6 address.
-/
def aaaa : Nat := 28
/- RFC text (verbatim):
RFC 6891 6.1.2:
  +------------+--------------+------------------------------+
  | Field Name | Field Type   | Description                  |
  +------------+--------------+------------------------------+
  | NAME       | domain name  | MUST be 0 (root domain)      |
  | TYPE       | u_int16_t    | OPT (41)                     |
  | CLASS      | u_int16_t    | requestor's UDP payload size |
  | TTL        | u_int32_t    | extended RCODE and flags     |
  | RDLEN      | u_int16_t    | length of all RDATA          |
  | RDATA      | octet stream | {attribute,value} pairs      |
  +------------+--------------+------------------------------+
-/
def opt : Nat := 41
/- RFC text (verbatim):
RFC 1035 3.2.3:
  QTYPE fields appear in the question part of a query.  QTYPES are a
  superset of TYPEs, hence all TYPEs are valid QTYPEs.  In addition, the
  following QTYPEs are defined:

RFC 1035 3.2.3:
  AXFR            252 A request for a transfer of an entire zone
-/
/-- QTYPE-only values (RFC 1035 3.2.3): AXFR, MAILB, MAILA, `*`. -/
def axfr : Nat := 252
/- RFC text (verbatim):
RFC 1035 3.2.3:
  MAILB           253 A request for mailbox-related records (MB, MG or MR)
-/
def mailb : Nat := 253
/- RFC text (verbatim):
RFC 1035 3.2.3:
  MAILA           254 A request for mail agent RRs (Obsolete - see MX)
-/
def maila : Nat := 254
/- RFC text (verbatim):
RFC 1035 3.2.3:
  *               255 A request for all records
-/
def any : Nat := 255
/- RFC text (verbatim):
RFC 1035 3.2.2:
  TYPE fields are used in resource records.  Note that these types are a
  subset of QTYPEs.

RFC 1035 3.2.3:
  QTYPE fields appear in the question part of a query.  QTYPES are a
  superset of TYPEs, hence all TYPEs are valid QTYPEs.  In addition, the
  following QTYPEs are defined:
-/
/- RFC text (verbatim):
RFC 6895 3.1:
  Data TYPEs are the means of storing data.  QTYPES can only be used in
  queries.  Meta-TYPEs designate transient data associated with a
  particular DNS message and, in some cases, can also be used in
  queries.  Thus far, data TYPEs have been assigned from 1 upward, plus
  the block from 100 through 103, and from 32,768 upward, while Q and
  Meta-TYPEs have been assigned from 255 downward except for the OPT
  Meta-RR, which is assigned TYPE 41.  There have been DNS
  implementations that made caching decisions based on the top bit of
  the bottom byte of the RRTYPE.

RFC 6895 3.1:
  There are currently three Meta-TYPEs assigned: OPT [RFC6891], TSIG
  [RFC2845], and TKEY [RFC2930].  There are currently five QTYPEs
  assigned: * (ALL/ANY), MAILA, MAILB, AXFR, and IXFR.
-/
/-- Codes that are QTYPEs but not TYPEs, so never the TYPE of an RR: IXFR
(251), AXFR (252), MAILB (253), MAILA (254) and * (255). RFC 6895 3.1:
"QTYPES can only be used in queries", and the five assigned are "* (ALL/ANY),
MAILA, MAILB, AXFR, and IXFR". -/
def isQueryOnly (t : Nat) : Bool := 251 ≤ t && t ≤ 255
end RRType

namespace RRClass
/- RFC text (verbatim):
RFC 1035 3.2.4:
  IN              1 the Internet
-/
def inet : Nat := 1
/- RFC text (verbatim):
RFC 1035 3.2.4:
  CS              2 the CSNET class (Obsolete - used only for examples in
                  some obsolete RFCs)
-/
def cs : Nat := 2
/- RFC text (verbatim):
RFC 1035 3.2.4:
  CH              3 the CHAOS class
-/
def ch : Nat := 3
/- RFC text (verbatim):
RFC 1035 3.2.4:
  HS              4 Hesiod [Dyer 87]
-/
def hs : Nat := 4
/- RFC text (verbatim):
RFC 1035 3.2.5:
  QCLASS fields appear in the question section of a query.  QCLASS values
  are a superset of CLASS values; every CLASS is a valid QCLASS.  In
  addition to CLASS values, the following QCLASSes are defined:

RFC 1035 3.2.5:
  *               255 any class
-/
/-- QCLASS-only (RFC 1035 3.2.5): `*`, any class. -/
def any : Nat := 255
end RRClass

/-! ## RDATA (RFC 1035 3.3, 3.4; RFC 3596 2.2) -/

/- RFC text (verbatim):
RFC 1035 3.3:
  The following RR definitions are expected to occur, at least
  potentially, in all classes.  In particular, NS, SOA, CNAME, and PTR
  will be used in all classes, and have the same format in all classes.
  Because their RDATA format is known, all domain names in the RDATA
  section of these RRs may be compressed.

  <domain-name> is a domain name represented as a series of labels, and
  terminated by a label with zero length.  <character-string> is a single
  length octet followed by that number of characters.  <character-string>
  is treated as binary information, and can be up to 256 characters in
  length (including the length octet).

RFC 1035 3.2.1:
  RDATA           a variable length string of octets that describes the
                  resource.  The format of this information varies
                  according to the TYPE and CLASS of the resource record.

RFC 3597 2:
  An "RR of unknown type" is an RR whose RDATA format is not known to
  the DNS implementation at hand, and whose type is not an assigned
  QTYPE or Meta-TYPE as specified in [RFC 2929] (section 3.1) nor
  within the range reserved in that section for assignment only to
  QTYPEs and Meta-TYPEs.  Such an RR cannot be converted to a type-
  specific text format, compressed, or otherwise handled in a type-
  specific way.

  In the case of a type whose RDATA format is class specific, an RR is
  considered to be of unknown type when the RDATA format for that
  combination of type and class is not known.

RFC 3597 3:
  To enable new RR types to be deployed without server changes, name
  servers and resolvers MUST handle RRs of unknown type transparently.
  That is, they must treat the RDATA section of such RRs as
  unstructured binary data, storing and transmitting it without change
  [RFC1123].

  To ensure the correct operation of equality comparison (section 6)
  and of the DNSSEC canonical form (section 7) when an RR type is known
  to some but not all of the servers involved, servers MUST also
  exactly preserve the RDATA of RRs of known type, except for changes
  due to compression or decompression where allowed by section 4 of
  this memo.  In particular, the character case of domain names that
  are not subject to compression MUST be preserved.
-/
inductive RData where
  /-- 3.4.1, class IN: a 32-bit address. -/
  | a (address : Fin (2 ^ 32))
  /-- 3.3.11 -/
  | ns (nsdname : Name)
  /-- 3.3.4 (obsolete) -/
  | md (madname : Name)
  /-- 3.3.5 (obsolete) -/
  | mf (madname : Name)
  /-- 3.3.1 -/
  | cname (cname : Name)
  /-- 3.3.13 -/
  | soa (mname rname : Name) (serial refresh retry expire minimum : Fin (2 ^ 32))
  /-- 3.3.3 -/
  | mb (madname : Name)
  /-- 3.3.6 -/
  | mg (mgmname : Name)
  /-- 3.3.8 -/
  | mr (newname : Name)
  /-- 3.3.10: anything, up to 65535 octets. -/
  | null (data : Bytes)
  /-- 3.4.2, class IN: address, IP protocol, port bit map. -/
  | wks (address : Fin (2 ^ 32)) (protocol : Fin (2 ^ 8)) (bitmap : Bytes)
  /-- 3.3.12 -/
  | ptr (ptrdname : Name)
  /-- 3.3.2: two character-strings. -/
  | hinfo (cpu os : Bytes)
  /-- 3.3.7 -/
  | minfo (rmailbx emailbx : Name)
  /-- 3.3.9 -/
  | mx (preference : Fin (2 ^ 16)) (exchange : Name)
  /-- 3.3.14: one or more character-strings (each the octets after its
  length octet). -/
  | txt (strings : List Bytes)
  /-- RFC 3596 2.2, class IN: a 128-bit address, high-order octet first. -/
  | aaaa (address : Fin (2 ^ 128))
  /-- Parsed extension RDATA: fixed fields, actual domain-name fields,
  then remaining binary fields. Names are expanded on reception, never
  retained as message-relative pointers (RFC 3597 sections 3 and 4).
  Non-name octets and uncompressed name spelling remain exact. -/
  | fields (fixed : Bytes) (names : List Name) (suffix : Bytes)
  /-- Any TYPE/CLASS whose format this scope does not define (RFC 1035
  3.2.1: the format varies by TYPE and CLASS). Kept as raw octets. -/
  | unknown (data : Bytes)
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1035 3.3:
  The following RR definitions are expected to occur, at least
  potentially, in all classes.  In particular, NS, SOA, CNAME, and PTR
  will be used in all classes, and have the same format in all classes.
  Because their RDATA format is known, all domain names in the RDATA
  section of these RRs may be compressed.

RFC 1035 3.4.1:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ADDRESS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ADDRESS         A 32 bit Internet address.

  Hosts that have multiple Internet addresses will have multiple A
  records.

  A records cause no additional section processing.  The RDATA section of
  an A line in a master file is an Internet address expressed as four
  decimal numbers separated by dots without any imbedded spaces (e.g.,
  "10.2.0.52" or "192.0.5.6").

RFC 1035 3.4.2:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ADDRESS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |       PROTOCOL        |                       |
      +--+--+--+--+--+--+--+--+                       |
      |                                               |
      /                   <BIT MAP>                   /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ADDRESS         An 32 bit Internet address

  PROTOCOL        An 8 bit IP protocol number

  <BIT MAP>       A variable length bit map.  The bit map must be a
                  multiple of 8 bits long.

  The WKS record is used to describe the well known services supported by
  a particular protocol on a particular internet address.  The PROTOCOL
  field specifies an IP protocol number, and the bit map has one bit per
  port of the specified protocol.  The first bit corresponds to port 0,
  the second to port 1, etc.  If the bit map does not include a bit for a
  protocol of interest, that bit is assumed zero.  The appropriate values
  and mnemonics for ports and protocols are specified in [RFC-1010].

  For example, if PROTOCOL=TCP (6), the 26th bit corresponds to TCP port

RFC 3596 2.1:
  The AAAA resource record type is a record specific to the Internet
  class that stores a single IPv6 address.

RFC 3597 2:
  An "RR of unknown type" is an RR whose RDATA format is not known to
  the DNS implementation at hand, and whose type is not an assigned
  QTYPE or Meta-TYPE as specified in [RFC 2929] (section 3.1) nor
  within the range reserved in that section for assignment only to
  QTYPEs and Meta-TYPEs.  Such an RR cannot be converted to a type-
  specific text format, compressed, or otherwise handled in a type-
  specific way.

  In the case of a type whose RDATA format is class specific, an RR is
  considered to be of unknown type when the RDATA format for that
  combination of type and class is not known.
-/
/-- Which RDATA format applies to a TYPE in a CLASS. RFC 1035 3.3: the
standard RRs have the same format in all classes. 3.4 and RFC 3596 2.1: A,
WKS and AAAA are specific to class IN. -/
inductive RDataFormat where
  | a | ns | md | mf | cname | soa | mb | mg | mr | null | wks | ptr | hinfo
  | minfo | mx | txt | aaaa | rp | afsdb | rt | sig | px | nxt | naptr | srv
  | kx | dname | a6 | rrsig | nsec | key | ds | caa | svcb | tsig | unknown
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1035 3.3:
  The following RR definitions are expected to occur, at least
  potentially, in all classes.  In particular, NS, SOA, CNAME, and PTR
  will be used in all classes, and have the same format in all classes.
  Because their RDATA format is known, all domain names in the RDATA
  section of these RRs may be compressed.

RFC 1035 3.4.1:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ADDRESS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ADDRESS         A 32 bit Internet address.

  Hosts that have multiple Internet addresses will have multiple A
  records.

  A records cause no additional section processing.  The RDATA section of
  an A line in a master file is an Internet address expressed as four
  decimal numbers separated by dots without any imbedded spaces (e.g.,
  "10.2.0.52" or "192.0.5.6").

RFC 1035 3.4.2:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ADDRESS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |       PROTOCOL        |                       |
      +--+--+--+--+--+--+--+--+                       |
      |                                               |
      /                   <BIT MAP>                   /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ADDRESS         An 32 bit Internet address

  PROTOCOL        An 8 bit IP protocol number

  <BIT MAP>       A variable length bit map.  The bit map must be a
                  multiple of 8 bits long.

  The WKS record is used to describe the well known services supported by
  a particular protocol on a particular internet address.  The PROTOCOL
  field specifies an IP protocol number, and the bit map has one bit per
  port of the specified protocol.  The first bit corresponds to port 0,
  the second to port 1, etc.  If the bit map does not include a bit for a
  protocol of interest, that bit is assumed zero.  The appropriate values
  and mnemonics for ports and protocols are specified in [RFC-1010].

  For example, if PROTOCOL=TCP (6), the 26th bit corresponds to TCP port

RFC 3596 2.1:
  The AAAA resource record type is a record specific to the Internet
  class that stores a single IPv6 address.

RFC 3597 2:
  An "RR of unknown type" is an RR whose RDATA format is not known to
  the DNS implementation at hand, and whose type is not an assigned
  QTYPE or Meta-TYPE as specified in [RFC 2929] (section 3.1) nor
  within the range reserved in that section for assignment only to
  QTYPEs and Meta-TYPEs.  Such an RR cannot be converted to a type-
  specific text format, compressed, or otherwise handled in a type-
  specific way.

  In the case of a type whose RDATA format is class specific, an RR is
  considered to be of unknown type when the RDATA format for that
  combination of type and class is not known.
-/
def rdataFormat (type cls : Nat) : RDataFormat :=
  if type = RRType.a then (if cls = RRClass.inet then .a else .unknown)
  else if type = RRType.ns then .ns
  else if type = RRType.md then .md
  else if type = RRType.mf then .mf
  else if type = RRType.cname then .cname
  else if type = RRType.soa then .soa
  else if type = RRType.mb then .mb
  else if type = RRType.mg then .mg
  else if type = RRType.mr then .mr
  else if type = RRType.null then .null
  else if type = RRType.wks then (if cls = RRClass.inet then .wks else .unknown)
  else if type = RRType.ptr then .ptr
  else if type = RRType.hinfo then .hinfo
  else if type = RRType.minfo then .minfo
  else if type = RRType.mx then .mx
  else if type = RRType.txt then .txt
  else if type = 17 then .rp
  else if type = 18 then .afsdb
  else if type = 21 then .rt
  else if type = 24 then .sig
  else if type = 25 ∨ type = 48 ∨ type = 60 then .key
  else if type = 26 then (if cls = RRClass.inet then .px else .unknown)
  else if type = RRType.aaaa then (if cls = RRClass.inet then .aaaa else .unknown)
  else if type = 30 then .nxt
  else if type = 33 then (if cls = RRClass.inet then .srv else .unknown)
  else if type = 35 then .naptr
  else if type = 36 then (if cls = RRClass.inet then .kx else .unknown)
  else if type = 38 then (if cls = RRClass.inet then .a6 else .unknown)
  else if type = 39 then .dname
  else if type = 43 ∨ type = 59 then .ds
  else if type = 46 then .rrsig
  else if type = 47 then .nsec
  else if type = 64 ∨ type = 65 then (if cls = RRClass.inet then .svcb else .unknown)
  else if type = 250 then .tsig
  else if type = 257 then .caa
  else .unknown

/-! ## Records, questions, OPT, messages (RFC 1035 4.1.2, 4.1.3; RFC 6891 6.1) -/

/- RFC text (verbatim):
RFC 1035 4.1.2:
  The question section is used to carry the "question" in most queries,
  i.e., the parameters that define what is being asked.  The section
  contains QDCOUNT (usually 1) entries, each of the following format:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                     QNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QTYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QCLASS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  QNAME           a domain name represented as a sequence of labels, where
                  each label consists of a length octet followed by that
                  number of octets.  The domain name terminates with the
                  zero length octet for the null label of the root.  Note
                  that this field may be an odd number of octets; no
                  padding is used.

  QTYPE           a two octet code which specifies the type of the query.
                  The values for this field include all codes valid for a
                  TYPE field, together with some more general codes which
                  can match more than one type of RR.

  QCLASS          a two octet code that specifies the class of the query.
                  For example, the QCLASS field is IN for the Internet.
-/
structure Question where
  qname : Name
  qtype : Fin (2 ^ 16)
  qclass : Fin (2 ^ 16)
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1035 4.1.3:
  The answer, authority, and additional sections all share the same
  format: a variable number of resource records, where the number of
  records is specified in the corresponding count field in the header.
  Each resource record has the following format:
                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                                               /
      /                      NAME                     /
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     CLASS                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TTL                      |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                   RDLENGTH                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--|
      /                     RDATA                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  NAME            a domain name to which this resource record pertains.

  TYPE            two octets containing one of the RR type codes.  This
                  field specifies the meaning of the data in the RDATA
                  field.

  CLASS           two octets which specify the class of the data in the
                  RDATA field.

  TTL             a 32 bit unsigned integer that specifies the time
                  interval (in seconds) that the resource record may be
                  cached before it should be discarded.  Zero values are
                  interpreted to mean that the RR can only be used for the
                  transaction in progress, and should not be cached.

  RDLENGTH        an unsigned 16 bit integer that specifies the length in
                  octets of the RDATA field.

  RDATA           a variable length string of octets that describes the
                  resource.  The format of this information varies
                  according to the TYPE and CLASS of the resource record.
                  For example, the if the TYPE is A and the CLASS is IN,
                  the RDATA field is a 4 octet ARPA Internet address.
-/
structure RR where
  name : Name
  type : Fin (2 ^ 16)
  rclass : Fin (2 ^ 16)
  /-- The TTL field as sent. Its meaning is `RR.ttl`. -/
  ttlRaw : Fin (2 ^ 32)
  rdata : RData
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2181 8:
  The definition of values appropriate to the TTL field in STD 13 is
  not as clear as it could be, with respect to how many significant
  bits exist, and whether the value is signed or unsigned.  It is
  hereby specified that a TTL value is an unsigned number, with a
  minimum value of 0, and a maximum value of 2147483647.  That is, a
  maximum of 2^31 - 1.  When transmitted, this value shall be encoded
  in the less significant 31 bits of the 32 bit TTL field, with the
  most significant, or sign, bit set to zero.
-/
/-- RFC 2181 section 8: "a TTL value is an unsigned number, with a minimum
value of 0, and a maximum value of 2147483647". -/
def maxTtl : Nat := 2 ^ 31 - 1

/- RFC text (verbatim):
RFC 2181 8:
  Implementations should treat TTL values received with the most
  significant bit set as if the entire value received was zero.
-/
/-- RFC 2181 section 8, the value of a received TTL: "Implementations should
treat TTL values received with the most significant bit set as if the entire
value received was zero" (RFC 2181 8; a requirement, RFC 2181 3). Otherwise the value. -/
def RR.ttl (r : RR) : Nat := if r.ttlRaw.val < 2 ^ 31 then r.ttlRaw.val else 0

/- RFC text (verbatim):
RFC 2181 8:
  Implementations are always free to place an upper bound on any TTL
  received, and treat any larger values as if they were that upper
  bound.  The TTL specifies a maximum time to live, not a mandatory
  time to live.
-/
/-- RFC 2181 section 8: the readings a receiver may give the TTL of `r`.
"Implementations are always free to place an upper bound on any TTL
received, and treat any larger values as if they were that upper bound. The
TTL specifies a maximum time to live", so any reading up to `RR.ttl` and
none above it. -/
def RR.TtlReadingAllowed (r : RR) (t : Nat) : Prop := t ≤ r.ttl

/- RFC text (verbatim):
RFC 6891 6.1.2:
  An OPT RR has a fixed part and a variable set of options expressed as
  {attribute, value} pairs.  The fixed part holds some DNS metadata,
  and also a small collection of basic extension elements that we
  expect to be so popular that it would be a waste of wire space to
  encode them as {attribute, value} pairs.

  The fixed part of an OPT RR is structured as follows:

      +------------+--------------+------------------------------+
      | Field Name | Field Type   | Description                  |
      +------------+--------------+------------------------------+
      | NAME       | domain name  | MUST be 0 (root domain)      |
      | TYPE       | u_int16_t    | OPT (41)                     |
      | CLASS      | u_int16_t    | requestor's UDP payload size |
      | TTL        | u_int32_t    | extended RCODE and flags     |
      | RDLEN      | u_int16_t    | length of all RDATA          |
      | RDATA      | octet stream | {attribute,value} pairs      |
      +------------+--------------+------------------------------+

                              OPT RR Format
  The variable part of an OPT RR may contain zero or more options in
  the RDATA.  Each option MUST be treated as a bit field.  Each option
  is encoded as:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |                          OPTION-CODE                          |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: |                         OPTION-LENGTH                         |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   4: |                                                               |
      /                          OPTION-DATA                          /
      /                                                               /
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  OPTION-CODE
     Assigned by the Expert Review process as defined by the DNSEXT
     working group and the IESG.

  OPTION-LENGTH
     Size (in octets) of OPTION-DATA.

  OPTION-DATA
     Varies per OPTION-CODE.  MUST be treated as a bit field.

  The order of appearance of option tuples is not defined.  If one
  option modifies the behaviour of another or multiple options are
  related to one another in some way, they have the same effect
  regardless of ordering in the RDATA wire encoding.

  Any OPTION-CODE values not understood by a responder or requestor
  MUST be ignored.  Specifications of such options might wish to
  include some kind of signaled acknowledgement.  For example, an
  option specification might say that if a responder sees and supports
  option XYZ, it MUST include option XYZ in its response.
-/
/-- RFC 6891 6.1.2: one {attribute, value} pair. -/
structure EdnsOption where
  code : Fin (2 ^ 16)
  data : Bytes
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 6891 6.1.2:
  An OPT RR has a fixed part and a variable set of options expressed as
  {attribute, value} pairs.  The fixed part holds some DNS metadata,
  and also a small collection of basic extension elements that we
  expect to be so popular that it would be a waste of wire space to
  encode them as {attribute, value} pairs.

  The fixed part of an OPT RR is structured as follows:

      +------------+--------------+------------------------------+
      | Field Name | Field Type   | Description                  |
      +------------+--------------+------------------------------+
      | NAME       | domain name  | MUST be 0 (root domain)      |
      | TYPE       | u_int16_t    | OPT (41)                     |
      | CLASS      | u_int16_t    | requestor's UDP payload size |
      | TTL        | u_int32_t    | extended RCODE and flags     |
      | RDLEN      | u_int16_t    | length of all RDATA          |
      | RDATA      | octet stream | {attribute,value} pairs      |
      +------------+--------------+------------------------------+

                              OPT RR Format
  The variable part of an OPT RR may contain zero or more options in
  the RDATA.  Each option MUST be treated as a bit field.  Each option
  is encoded as:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |                          OPTION-CODE                          |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: |                         OPTION-LENGTH                         |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   4: |                                                               |
      /                          OPTION-DATA                          /
      /                                                               /
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  OPTION-CODE
     Assigned by the Expert Review process as defined by the DNSEXT
     working group and the IESG.

  OPTION-LENGTH
     Size (in octets) of OPTION-DATA.

  OPTION-DATA
     Varies per OPTION-CODE.  MUST be treated as a bit field.

  The order of appearance of option tuples is not defined.  If one
  option modifies the behaviour of another or multiple options are
  related to one another in some way, they have the same effect
  regardless of ordering in the RDATA wire encoding.

  Any OPTION-CODE values not understood by a responder or requestor
  MUST be ignored.  Specifications of such options might wish to
  include some kind of signaled acknowledgement.  For example, an
  option specification might say that if a responder sees and supports
  option XYZ, it MUST include option XYZ in its response.

RFC 6891 6.1.3:
  The extended RCODE and flags, which OPT stores in the RR Time to Live
  (TTL) field, are structured as follows:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |         EXTENDED-RCODE        |            VERSION            |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: | DO|                           Z                               |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  EXTENDED-RCODE
     Forms the upper 8 bits of extended 12-bit RCODE (together with the
     4 bits defined in [RFC1035].  Note that EXTENDED-RCODE value 0
     indicates that an unextended RCODE is in use (values 0 through
     15).

  VERSION
     Indicates the implementation level of the setter.  Full
     conformance with this specification is indicated by version '0'.
     Requestors are encouraged to set this to the lowest implemented
     level capable of expressing a transaction, to minimise the
     responder and network load of discovering the greatest common
     implementation level between requestor and responder.  A
     requestor's version numbering strategy MAY ideally be a run-time
     configuration option.
     If a responder does not implement the VERSION level of the
     request, then it MUST respond with RCODE=BADVERS.  All responses
     MUST be limited in format to the VERSION level of the request, but
     the VERSION of each response SHOULD be the highest implementation
     level of the responder.  In this way, a requestor will learn the
     implementation level of a responder as a side effect of every
     response, including error responses and including RCODE=BADVERS.

RFC 6891 6.1.4:
  DO
     DNSSEC OK bit as defined by [RFC3225].

  Z
     Set to zero by senders and ignored by receivers, unless modified
     in a subsequent specification.
-/
/-- RFC 6891 6.1.2-6.1.4: the OPT pseudo-RR. Its NAME is root, its CLASS is
the requestor's UDP payload size and its TTL holds the extended RCODE,
VERSION, DO and Z. -/
structure Opt where
  udpPayloadSize : Fin (2 ^ 16)
  extendedRcode : Fin (2 ^ 8)
  version : Fin (2 ^ 8)
  dnssecOk : Bool
  z : Fin (2 ^ 15)
  options : List EdnsOption
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.
-/
/-- An entry of the additional section: an RR or the OPT pseudo-RR. -/
inductive AdditionalRecord where
  | rr (r : RR)
  | opt (o : Opt)
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1035 4.1:
  All communications inside of the domain protocol are carried in a single
  format called a message.  The top level format of message is divided
  into 5 sections (some of which are empty in certain cases) shown below:

      +---------------------+
      |        Header       |
      +---------------------+
      |       Question      | the question for the name server
      +---------------------+
      |        Answer       | RRs answering the question
      +---------------------+
      |      Authority      | RRs pointing toward an authority
      +---------------------+
      |      Additional     | RRs holding additional information
      +---------------------+

  The header section is always present.  The header includes fields that
  specify which of the remaining sections are present, and also specify
  whether the message is a query or a response, a standard query or some
  other opcode, etc.

  The names of the sections after the header are derived from their use in
  standard queries.  The question section contains fields that describe a
  question to a name server.  These fields are a query type (QTYPE), a
  query class (QCLASS), and a query domain name (QNAME).  The last three
  sections have the same format: a possibly empty list of concatenated
  resource records (RRs).  The answer section contains RRs that answer the
  question; the authority section contains RRs that point toward an
  authoritative name server; the additional records section contains RRs
  which relate to the query, but are not strictly answers for the
  question.
-/
/-- RFC 1035 4.1: header and four sections. The counts are the section
lengths. -/
structure Message where
  header : Header
  question : List Question
  answer : List RR
  authority : List RR
  additional : List AdditionalRecord
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.
-/
def Message.opt? (m : Message) : Option Opt :=
  m.additional.findSome? fun
    | .opt o => some o
    | .rr _ => none

/- RFC text (verbatim):
RFC 1035 4.1:
  All communications inside of the domain protocol are carried in a single
  format called a message.  The top level format of message is divided
  into 5 sections (some of which are empty in certain cases) shown below:

      +---------------------+
      |        Header       |
      +---------------------+
      |       Question      | the question for the name server
      +---------------------+
      |        Answer       | RRs answering the question
      +---------------------+
      |      Authority      | RRs pointing toward an authority
      +---------------------+
      |      Additional     | RRs holding additional information
      +---------------------+

  The header section is always present.  The header includes fields that
  specify which of the remaining sections are present, and also specify
  whether the message is a query or a response, a standard query or some
  other opcode, etc.

  The names of the sections after the header are derived from their use in
  standard queries.  The question section contains fields that describe a
  question to a name server.  These fields are a query type (QTYPE), a
  query class (QCLASS), and a query domain name (QNAME).  The last three
  sections have the same format: a possibly empty list of concatenated
  resource records (RRs).  The answer section contains RRs that answer the
  question; the authority section contains RRs that point toward an
  authoritative name server; the additional records section contains RRs
  which relate to the query, but are not strictly answers for the
  question.

RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.
-/
def Message.additionalRRs (m : Message) : List RR :=
  m.additional.filterMap fun
    | .rr r => some r
    | .opt _ => none

/- RFC text (verbatim):
RFC 1035 4.1:
  All communications inside of the domain protocol are carried in a single
  format called a message.  The top level format of message is divided
  into 5 sections (some of which are empty in certain cases) shown below:

      +---------------------+
      |        Header       |
      +---------------------+
      |       Question      | the question for the name server
      +---------------------+
      |        Answer       | RRs answering the question
      +---------------------+
      |      Authority      | RRs pointing toward an authority
      +---------------------+
      |      Additional     | RRs holding additional information
      +---------------------+

  The header section is always present.  The header includes fields that
  specify which of the remaining sections are present, and also specify
  whether the message is a query or a response, a standard query or some
  other opcode, etc.

  The names of the sections after the header are derived from their use in
  standard queries.  The question section contains fields that describe a
  question to a name server.  These fields are a query type (QTYPE), a
  query class (QCLASS), and a query domain name (QNAME).  The last three
  sections have the same format: a possibly empty list of concatenated
  resource records (RRs).  The answer section contains RRs that answer the
  question; the authority section contains RRs that point toward an
  authoritative name server; the additional records section contains RRs
  which relate to the query, but are not strictly answers for the
  question.
-/
/-- Every RR of the message (OPT excluded). -/
def Message.records (m : Message) : List RR := m.answer ++ m.authority ++ m.additionalRRs

/- RFC text (verbatim):
RFC 6891 6.1.3:
  The extended RCODE and flags, which OPT stores in the RR Time to Live
  (TTL) field, are structured as follows:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |         EXTENDED-RCODE        |            VERSION            |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: | DO|                           Z                               |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  EXTENDED-RCODE
     Forms the upper 8 bits of extended 12-bit RCODE (together with the
     4 bits defined in [RFC1035].  Note that EXTENDED-RCODE value 0
     indicates that an unextended RCODE is in use (values 0 through
     15).

  VERSION
     Indicates the implementation level of the setter.  Full
     conformance with this specification is indicated by version '0'.
     Requestors are encouraged to set this to the lowest implemented
     level capable of expressing a transaction, to minimise the
     responder and network load of discovering the greatest common
     implementation level between requestor and responder.  A
     requestor's version numbering strategy MAY ideally be a run-time
     configuration option.
     If a responder does not implement the VERSION level of the
     request, then it MUST respond with RCODE=BADVERS.  All responses
     MUST be limited in format to the VERSION level of the request, but
     the VERSION of each response SHOULD be the highest implementation
     level of the responder.  In this way, a requestor will learn the
     implementation level of a responder as a side effect of every
     response, including error responses and including RCODE=BADVERS.
-/
/-- RFC 6891 6.1.3: the full 12-bit RCODE. Without OPT, the 4-bit header
RCODE. -/
def Message.rcode (m : Message) : Nat :=
  match m.opt? with
  | some o => o.extendedRcode.val * 16 + m.header.rcode.val
  | none => m.header.rcode.val

/-! ## Decoding -/

/- RFC text (verbatim):
RFC 1035 4.1:
  All communications inside of the domain protocol are carried in a single
  format called a message.  The top level format of message is divided
  into 5 sections (some of which are empty in certain cases) shown below:

      +---------------------+
      |        Header       |
      +---------------------+
      |       Question      | the question for the name server
      +---------------------+
      |        Answer       | RRs answering the question
      +---------------------+
      |      Authority      | RRs pointing toward an authority
      +---------------------+
      |      Additional     | RRs holding additional information
      +---------------------+

  The header section is always present.  The header includes fields that
  specify which of the remaining sections are present, and also specify
  whether the message is a query or a response, a standard query or some
  other opcode, etc.

  The names of the sections after the header are derived from their use in
  standard queries.  The question section contains fields that describe a
  question to a name server.  These fields are a query type (QTYPE), a
  query class (QCLASS), and a query domain name (QNAME).  The last three
  sections have the same format: a possibly empty list of concatenated
  resource records (RRs).  The answer section contains RRs that answer the
  question; the authority section contains RRs that point toward an
  authoritative name server; the additional records section contains RRs
  which relate to the query, but are not strictly answers for the
  question.

RFC 1035 4.1.1:
  The header contains the following fields:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      ID                       |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |QR|   Opcode  |AA|TC|RD|RA|   Z    |   RCODE   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    QDCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ANCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    NSCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ARCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ID              A 16 bit identifier assigned by the program that
                  generates any kind of query.  This identifier is copied
                  the corresponding reply and can be used by the requester
                  to match up replies to outstanding queries.

  QR              A one bit field that specifies whether this message is a
                  query (0), or a response (1).

  OPCODE          A four bit field that specifies kind of query in this
                  message.  This value is set by the originator of a query
                  and copied into the response.  The values are:

                  0               a standard query (QUERY)

                  1               an inverse query (IQUERY)

                  2               a server status request (STATUS)

                  3-15            reserved for future use

  AA              Authoritative Answer - this bit is valid in responses,
                  and specifies that the responding name server is an
                  authority for the domain name in question section.

                  Note that the contents of the answer section may have
                  multiple owner names because of aliases.  The AA bit
                  corresponds to the name which matches the query name, or
                  the first owner name in the answer section.

  TC              TrunCation - specifies that this message was truncated
                  due to length greater than that permitted on the
                  transmission channel.

  RD              Recursion Desired - this bit may be set in a query and
                  is copied into the response.  If RD is set, it directs
                  the name server to pursue the query recursively.
                  Recursive query support is optional.

  RA              Recursion Available - this be is set or cleared in a
                  response, and denotes whether recursive query support is
                  available in the name server.

  Z               Reserved for future use.  Must be zero in all queries
                  and responses.

  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

RFC 1035 3.1:
  Domain names in messages are expressed in terms of a sequence of labels.
  Each label is represented as a one octet length field followed by that
  number of octets.  Since every domain name ends with the null label of
  the root, a domain name is terminated by a length byte of zero.  The
  high order two bits of every length octet must be zero, and the
  remaining six bits of the length field limit the label to 63 octets or
  less.

RFC 1035 3.1:
  To simplify implementations, the total length of a domain name (i.e.,
  label octets and label length octets) is restricted to 255 octets or
  less.

RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.

RFC 1035 4.1.2:
  The question section is used to carry the "question" in most queries,
  i.e., the parameters that define what is being asked.  The section
  contains QDCOUNT (usually 1) entries, each of the following format:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                     QNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QTYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QCLASS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  QNAME           a domain name represented as a sequence of labels, where
                  each label consists of a length octet followed by that
                  number of octets.  The domain name terminates with the
                  zero length octet for the null label of the root.  Note
                  that this field may be an odd number of octets; no
                  padding is used.

  QTYPE           a two octet code which specifies the type of the query.
                  The values for this field include all codes valid for a
                  TYPE field, together with some more general codes which
                  can match more than one type of RR.

  QCLASS          a two octet code that specifies the class of the query.
                  For example, the QCLASS field is IN for the Internet.

RFC 1035 4.1.3:
  The answer, authority, and additional sections all share the same
  format: a variable number of resource records, where the number of
  records is specified in the corresponding count field in the header.
  Each resource record has the following format:
                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                                               /
      /                      NAME                     /
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     CLASS                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TTL                      |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                   RDLENGTH                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--|
      /                     RDATA                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  NAME            a domain name to which this resource record pertains.

  TYPE            two octets containing one of the RR type codes.  This
                  field specifies the meaning of the data in the RDATA
                  field.

  CLASS           two octets which specify the class of the data in the
                  RDATA field.

  TTL             a 32 bit unsigned integer that specifies the time
                  interval (in seconds) that the resource record may be
                  cached before it should be discarded.  Zero values are
                  interpreted to mean that the RR can only be used for the
                  transaction in progress, and should not be cached.

  RDLENGTH        an unsigned 16 bit integer that specifies the length in
                  octets of the RDATA field.

  RDATA           a variable length string of octets that describes the
                  resource.  The format of this information varies
                  according to the TYPE and CLASS of the resource record.
                  For example, the if the TYPE is A and the CLASS is IN,
                  the RDATA field is a 4 octet ARPA Internet address.

RFC 6891 5:
  The first octet in the on-the-wire representation of a DNS label
  specifies the label type; the basic DNS specification [RFC1035]
  dedicates the 2 most significant bits of that octet for this purpose.

  [RFC2671] defined DNS label type 0b01 for use as an indication for
  extended label types.  A specific extended label type was selected by
  the 6 least significant bits of the first octet.  Thus, extended
  label types were indicated by the values 64-127 (0b01xxxxxx) in the
  first octet of the label.

  Extended label types are extremely difficult to deploy due to lack of
  support in clients and intermediate gateways, as described in
  [RFC3363], which moved [RFC2673] to Experimental status; and
  [RFC3364], which describes the pros and cons.  As such, proposals
  that contemplate extended labels SHOULD weigh this deployment cost
  against the possibility of implementing functionality in other ways.

  Finally, implementations MUST NOT generate or pass Binary Labels in
  their communications, as they are now deprecated.

RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.

RFC 6891 6.1.2:
  An OPT RR has a fixed part and a variable set of options expressed as
  {attribute, value} pairs.  The fixed part holds some DNS metadata,
  and also a small collection of basic extension elements that we
  expect to be so popular that it would be a waste of wire space to
  encode them as {attribute, value} pairs.

  The fixed part of an OPT RR is structured as follows:

      +------------+--------------+------------------------------+
      | Field Name | Field Type   | Description                  |
      +------------+--------------+------------------------------+
      | NAME       | domain name  | MUST be 0 (root domain)      |
      | TYPE       | u_int16_t    | OPT (41)                     |
      | CLASS      | u_int16_t    | requestor's UDP payload size |
      | TTL        | u_int32_t    | extended RCODE and flags     |
      | RDLEN      | u_int16_t    | length of all RDATA          |
      | RDATA      | octet stream | {attribute,value} pairs      |
      +------------+--------------+------------------------------+

                              OPT RR Format
  The variable part of an OPT RR may contain zero or more options in
  the RDATA.  Each option MUST be treated as a bit field.  Each option
  is encoded as:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |                          OPTION-CODE                          |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: |                         OPTION-LENGTH                         |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   4: |                                                               |
      /                          OPTION-DATA                          /
      /                                                               /
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  OPTION-CODE
     Assigned by the Expert Review process as defined by the DNSEXT
     working group and the IESG.

  OPTION-LENGTH
     Size (in octets) of OPTION-DATA.

  OPTION-DATA
     Varies per OPTION-CODE.  MUST be treated as a bit field.

  The order of appearance of option tuples is not defined.  If one
  option modifies the behaviour of another or multiple options are
  related to one another in some way, they have the same effect
  regardless of ordering in the RDATA wire encoding.

  Any OPTION-CODE values not understood by a responder or requestor
  MUST be ignored.  Specifications of such options might wish to
  include some kind of signaled acknowledgement.  For example, an
  option specification might say that if a responder sees and supports
  option XYZ, it MUST include option XYZ in its response.
-/
/-- Why a byte string is not a valid DNS message. -/
inductive DecodeError where
  /-- Fewer than the 12 header octets (RFC 1035 4.1.1). -/
  | headerTooShort
  /-- A label or pointer runs past the end of the message, or past the end of
  the RDATA the name sits in (RFC 1035 3.1, 4.1.4). -/
  | nameOutOfBounds
  /-- A length octet whose top two bits are 01, 0x40-0x7F: an extended
  label, such as a binary label (RFC 6891 section 5: binary labels are
  deprecated and no extended label type is defined for use). -/
  | extendedLabelType
  /-- A length octet whose top two bits are 10, 0x80-0xBF (RFC 1035 4.1.4:
  reserved for future use). -/
  | reservedLabelType
  /-- A pointer whose offset is not the start of a prior occurrence of a name
  (RFC 1035 4.1.4). -/
  | pointerNotPrior
  /-- The name exceeds 255 octets uncompressed (RFC 1035 2.3.4, 3.1). -/
  | nameTooLong
  /-- The question ends before QTYPE and QCLASS (RFC 1035 4.1.2). -/
  | questionTruncated
  /-- An RR ends before TYPE, CLASS, TTL and RDLENGTH (RFC 1035 4.1.3). -/
  | recordTruncated
  /-- RDLENGTH runs past the end of the message (RFC 1035 4.1.3). -/
  | rdataPastEnd
  /-- The RDATA of a known format does not fill RDLENGTH exactly
  (RFC 1035 3.3, 3.4, RFC 3596 2.2, RFC 1035 4.1.4 last rule on lengths). -/
  | rdataLengthMismatch
  /-- A character-string runs past the RDATA (RFC 1035 3.3). -/
  | characterStringPastEnd
  /-- TXT RDATA with no character-string (RFC 1035 3.3.14: one or more). -/
  | txtWithoutStrings
  /-- OPT NAME is not the single zero octet (RFC 6891 6.1.2: MUST be 0). -/
  | optNameNotRoot
  /-- An EDNS option runs past the OPT RDATA (RFC 6891 6.1.2, section 7). -/
  | optionPastEnd
  /-- OPT in the answer or authority section (RFC 6891 6.1.1: it belongs to
  the additional data section). -/
  | optOutsideAdditional
  /-- More than one OPT RR (RFC 6891 6.1.1). -/
  | multipleOpt
  /-- Octets after the last section entry (RFC 1035 4.1: a message is the
  header and the counted entries). -/
  | trailingOctets
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 6891 7:
  The presence of an OPT pseudo-RR in a request should be taken as an
  indication that the requestor fully implements the given version of
  EDNS and can correctly understand any response that conforms to that
  feature's specification.

  Lack of presence of an OPT record in a request MUST be taken as an
  indication that the requestor does not implement any part of this
  specification and that the responder MUST NOT include an OPT record
  in its response.

  Extended agents MUST be prepared for handling interactions with
  unextended clients in the face of new protocol elements and fall back
  gracefully to unextended DNS when needed.

  Responders that choose not to implement the protocol extensions
  defined in this document MUST respond with a return code (RCODE) of
  FORMERR to messages containing an OPT record in the additional
  section and MUST NOT include an OPT record in the response.

  If there is a problem with processing the OPT record itself, such as
  an option value that is badly formatted or that includes out-of-range
  values, a FORMERR MUST be returned.  If this occurs, the response
  MUST include an OPT record.  This is intended to allow the requestor
  to distinguish between servers that do not implement EDNS and format
  errors within EDNS.

  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.
-/
/-- Errors in processing the OPT record itself (RFC 6891 section 7). -/
def DecodeError.isOptProblem : DecodeError → Bool
  | .optNameNotRoot | .optionPastEnd | .optOutsideAdditional | .multipleOpt => true
  | _ => false

/- RFC text (verbatim):
RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.
-/
/-- Earlier name occurrences: each entry maps an offset to the name (suffix)
that starts there. Entries come only from completed name fields (every label,
root octet or pointer they wrote in line), never from binary payloads. -/
abbrev Table := List (Nat × Name)

/- RFC text (verbatim):
RFC 1035 3.1:
  Domain names in messages are expressed in terms of a sequence of labels.
  Each label is represented as a one octet length field followed by that
  number of octets.  Since every domain name ends with the null label of
  the root, a domain name is terminated by a length byte of zero.  The
  high order two bits of every length octet must be zero, and the
  remaining six bits of the length field limit the label to 63 octets or
  less.

RFC 1035 3.1:
  To simplify implementations, the total length of a domain name (i.e.,
  label octets and label length octets) is restricted to 255 octets or
  less.

RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.
-/
/-- Walk the in-line part of a name field starting at `pos`, inside
`[pos, limit)`. Returns the in-line labels with their offsets, the offset of
the terminator (zero octet or pointer), the name the terminator stands for
(root, or the earlier name the pointer targets) and the offset after the
field. RFC 1035 3.1, 4.1.4. -/
def readLabels (msg : Bytes) (tbl : Table) (limit pos : Nat) :
    Except DecodeError (List (Nat × Label) × Nat × Name × Nat) :=
  if _h : pos < limit then
    let b := octet msg pos
    if b = 0 then .ok ([], pos, [], pos + 1)
    else if b < 64 then
      if pos + 1 + b ≤ limit then
        match readLabels msg tbl limit (pos + 1 + b) with
        | .ok (ls, tpos, tail, e) => .ok ((pos, slice msg (pos + 1) b) :: ls, tpos, tail, e)
        | .error err => .error err
      else .error .nameOutOfBounds
    else if 192 ≤ b then
      if pos + 2 ≤ limit then
        match List.lookup ((b - 192) * 256 + octet msg (pos + 1)) tbl with
        | some tail => .ok ([], pos, tail, pos + 2)
        | none => .error .pointerNotPrior
      else .error .nameOutOfBounds
    else if b < 128 then .error .extendedLabelType
    else .error .reservedLabelType
  else .error .nameOutOfBounds
termination_by limit - pos
decreasing_by omega

/- RFC text (verbatim):
RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.
-/
/-- The table entries a completed name field adds: one per in-line label,
each mapping to the suffix of the name from that label on. -/
def suffixEntries : List (Nat × Label) → Name → Table
  | [], _ => []
  | (p, l) :: rest, tail => (p, l :: (rest.map Prod.snd ++ tail)) :: suffixEntries rest tail

/- RFC text (verbatim):
RFC 1035 3.1:
  Domain names in messages are expressed in terms of a sequence of labels.
  Each label is represented as a one octet length field followed by that
  number of octets.  Since every domain name ends with the null label of
  the root, a domain name is terminated by a length byte of zero.  The
  high order two bits of every length octet must be zero, and the
  remaining six bits of the length field limit the label to 63 octets or
  less.

RFC 1035 3.1:
  To simplify implementations, the total length of a domain name (i.e.,
  label octets and label length octets) is restricted to 255 octets or
  less.

RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.
-/
/-- Decode a domain name field at `pos` whose in-line octets must lie in
`[pos, limit)`. Returns the name, the offset after the field, and the table
extended with this field's occurrences. RFC 1035 3.1, 4.1.4. -/
def decodeName (msg : Bytes) (tbl : Table) (limit pos : Nat) :
    Except DecodeError (Name × Nat × Table) := do
  let (ls, tpos, tail, e) ← readLabels msg tbl limit pos
  let name := ls.map Prod.snd ++ tail
  if Name.wireLength name > 255 then throw .nameTooLong
  pure (name, e, suffixEntries ls tail ++ (tpos, tail) :: tbl)

/- RFC text (verbatim):
RFC 1035 4.1.2:
  The question section is used to carry the "question" in most queries,
  i.e., the parameters that define what is being asked.  The section
  contains QDCOUNT (usually 1) entries, each of the following format:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                     QNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QTYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QCLASS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  QNAME           a domain name represented as a sequence of labels, where
                  each label consists of a length octet followed by that
                  number of octets.  The domain name terminates with the
                  zero length octet for the null label of the root.  Note
                  that this field may be an odd number of octets; no
                  padding is used.

  QTYPE           a two octet code which specifies the type of the query.
                  The values for this field include all codes valid for a
                  TYPE field, together with some more general codes which
                  can match more than one type of RR.

  QCLASS          a two octet code that specifies the class of the query.
                  For example, the QCLASS field is IN for the Internet.
-/
/-- RFC 1035 4.1.2. -/
def decodeQuestion (msg : Bytes) (tbl : Table) (pos : Nat) :
    Except DecodeError (Question × Nat × Table) := do
  let (n, e, tbl) ← decodeName msg tbl msg.length pos
  if e + 4 > msg.length then throw .questionTruncated
  pure ({ qname := n, qtype := bits 16 (be16 msg e), qclass := bits 16 (be16 msg (e + 2)) },
        e + 4, tbl)

/- RFC text (verbatim):
RFC 1035 4.1.2:
  The question section is used to carry the "question" in most queries,
  i.e., the parameters that define what is being asked.  The section
  contains QDCOUNT (usually 1) entries, each of the following format:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                     QNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QTYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QCLASS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  QNAME           a domain name represented as a sequence of labels, where
                  each label consists of a length octet followed by that
                  number of octets.  The domain name terminates with the
                  zero length octet for the null label of the root.  Note
                  that this field may be an odd number of octets; no
                  padding is used.

  QTYPE           a two octet code which specifies the type of the query.
                  The values for this field include all codes valid for a
                  TYPE field, together with some more general codes which
                  can match more than one type of RR.

  QCLASS          a two octet code that specifies the class of the query.
                  For example, the QCLASS field is IN for the Internet.

RFC 1035 4.1.1:
  QDCOUNT         an unsigned 16 bit integer specifying the number of
                  entries in the question section.
-/
def decodeQuestions (msg : Bytes) : Nat → Table → Nat →
    Except DecodeError (List Question × Nat × Table)
  | 0, tbl, pos => pure ([], pos, tbl)
  | k + 1, tbl, pos => do
    let (q, pos, tbl) ← decodeQuestion msg tbl pos
    let (qs, pos, tbl) ← decodeQuestions msg k tbl pos
    pure (q :: qs, pos, tbl)

/- RFC text (verbatim):
RFC 1035 3.3:
  <domain-name> is a domain name represented as a series of labels, and
  terminated by a label with zero length.  <character-string> is a single
  length octet followed by that number of characters.  <character-string>
  is treated as binary information, and can be up to 256 characters in
  length (including the length octet).
-/
/-- One `<character-string>` at `p` inside `[p, limit)`: a length octet and
that many octets (RFC 1035 3.3). -/
def decodeCharString (msg : Bytes) (limit p : Nat) : Except DecodeError (Bytes × Nat) :=
  if p < limit ∧ p + 1 + octet msg p ≤ limit then
    .ok (slice msg (p + 1) (octet msg p), p + 1 + octet msg p)
  else .error .characterStringPastEnd

/- RFC text (verbatim):
RFC 1035 3.3.14:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                   TXT-DATA                    /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  TXT-DATA        One or more <character-string>s.

  TXT RRs are used to hold descriptive text.  The semantics of the text
  depends on the domain where it is found.
-/
/-- Character-strings filling `[p, limit)` exactly (RFC 1035 3.3.14). -/
def decodeCharStrings (msg : Bytes) (limit p : Nat) : Except DecodeError (List Bytes) :=
  if _h : p < limit then
    if p + 1 + octet msg p ≤ limit then
      match decodeCharStrings msg limit (p + 1 + octet msg p) with
      | .ok rest => .ok (slice msg (p + 1) (octet msg p) :: rest)
      | .error err => .error err
    else .error .characterStringPastEnd
  else .ok []
termination_by limit - p
decreasing_by omega

/- RFC text (verbatim):
RFC 1035 3.2.1:
  RDLENGTH        an unsigned 16 bit integer that specifies the length in
                  octets of the RDATA field.
-/
/-- Fail unless the RDATA was consumed exactly. -/
def expectEnd (p e : Nat) : Except DecodeError Unit :=
  if p = e then pure () else throw .rdataLengthMismatch

/- RFC text (verbatim):
RFC 3597 4:
  RRs containing compression pointers in the RDATA part cannot be
  treated transparently, as the compression pointers are only
  meaningful within the context of a DNS message.  Transparently
  copying the RDATA into a new DNS message would cause the compression
  pointers to point at the corresponding location in the new message,
  which now contains unrelated data.  This would cause the compressed
  name to be corrupted.

  To avoid such corruption, servers MUST NOT compress domain names
  embedded in the RDATA of types that are class-specific or not well-
  known.  This requirement was stated in [RFC1123] without defining the
  term "well-known"; it is hereby specified that only the RR types
  defined in [RFC1035] are to be considered "well-known".

  The specifications of a few existing RR types have explicitly allowed
  compression contrary to this specification: [RFC2163] specified that
  compression applies to the PX RR, and [RFC2535] allowed compression
  in SIG RRs and NXT RRs records.  Since this specification disallows
  compression in these cases, it is an update to [RFC2163] (section 4)
  and [RFC2535] (sections 4.1.7 and 5.2).

  Receiving servers MUST decompress domain names in RRs of well-known
  type, and SHOULD also decompress RRs of type RP, AFSDB, RT, SIG, PX,
  NXT, NAPTR, and SRV (although the current specification of the SRV RR
  in [RFC2782] prohibits compression, [RFC2052] mandated it, and some
  servers following that earlier specification are still in use).

  Future specifications for new RR types that contain domain names
  within their RDATA MUST NOT allow the use of name compression for
  those names, and SHOULD explicitly state that the embedded domain
  names MUST NOT be compressed.

  As noted in [RFC1123], the owner name of an RR is always eligible for
  compression.
-/
/-- RFC 3597 section 4: only these extension formats have recommended
legacy decompression. This never authorizes compression by senders. -/
def RDataFormat.legacy : RDataFormat → Bool
  | .rp | .afsdb | .rt | .sig | .px | .nxt | .naptr | .srv => true
  | _ => false

/- RFC text (verbatim):
RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.

RFC 3597 4:
  RRs containing compression pointers in the RDATA part cannot be
  treated transparently, as the compression pointers are only
  meaningful within the context of a DNS message.  Transparently
  copying the RDATA into a new DNS message would cause the compression
  pointers to point at the corresponding location in the new message,
  which now contains unrelated data.  This would cause the compressed
  name to be corrupted.

  To avoid such corruption, servers MUST NOT compress domain names
  embedded in the RDATA of types that are class-specific or not well-
  known.  This requirement was stated in [RFC1123] without defining the
  term "well-known"; it is hereby specified that only the RR types
  defined in [RFC1035] are to be considered "well-known".

  The specifications of a few existing RR types have explicitly allowed
  compression contrary to this specification: [RFC2163] specified that
  compression applies to the PX RR, and [RFC2535] allowed compression
  in SIG RRs and NXT RRs records.  Since this specification disallows
  compression in these cases, it is an update to [RFC2163] (section 4)
  and [RFC2535] (sections 4.1.7 and 5.2).

  Receiving servers MUST decompress domain names in RRs of well-known
  type, and SHOULD also decompress RRs of type RP, AFSDB, RT, SIG, PX,
  NXT, NAPTR, and SRV (although the current specification of the SRV RR
  in [RFC2782] prohibits compression, [RFC2052] mandated it, and some
  servers following that earlier specification are still in use).

  Future specifications for new RR types that contain domain names
  within their RDATA MUST NOT allow the use of name compression for
  those names, and SHOULD explicitly state that the embedded domain
  names MUST NOT be compressed.

  As noted in [RFC1123], the owner name of an RR is always eligible for
  compression.
-/
/-- Decode exactly the declared number of adjacent name fields, retaining
only their real wire offsets. An uncompressed field uses an empty lookup
table, but its literal occurrences become available to subsequent fields
elsewhere in the message (RFC 1035 section 4.1.4). -/
def decodeRDataNames (msg : Bytes) (compressed : Bool) (e : Nat) :
    Nat → Nat → Table → Except DecodeError (List Name × Nat × Table)
  | 0, p, tbl => pure ([], p, tbl)
  | k + 1, p, tbl => do
    let (n, p, entries) ← decodeName msg (if compressed then tbl else []) e p
    let tbl := if compressed then entries else entries ++ tbl
    let (ns, p, tbl) ← decodeRDataNames msg compressed e k p tbl
    pure (n :: ns, p, tbl)

/- RFC text (verbatim):
RFC 4034 4.1.2:
  The Type Bit Maps field identifies the RRset types that exist at the
  NSEC RR's owner name.

  The RR type space is split into 256 window blocks, each representing
  the low-order 8 bits of the 16-bit RR type space.  Each block that
  has at least one active RR type is encoded using a single octet
  window number (from 0 to 255), a single octet bitmap length (from 1
  to 32) indicating the number of octets used for the window block's
  bitmap, and up to 32 octets (256 bits) of bitmap.

  Blocks are present in the NSEC RR RDATA in increasing numerical
  order.

     Type Bit Maps Field = ( Window Block # | Bitmap Length | Bitmap )+

     where "|" denotes concatenation.

  Each bitmap encodes the low-order 8 bits of RR types within the
  window block, in network bit order.  The first bit is bit 0.  For
  window block 0, bit 1 corresponds to RR type 1 (A), bit 2 corresponds
  to RR type 2 (NS), and so forth.  For window block 1, bit 1
  corresponds to RR type 257, and bit 2 to RR type 258.  If a bit is
  set, it indicates that an RRset of that type is present for the NSEC
  RR's owner name.  If a bit is clear, it indicates that no RRset of
  that type is present for the NSEC RR's owner name.

  Bits representing pseudo-types MUST be clear, as they do not appear
  in zone data.  If encountered, they MUST be ignored upon being read.

  Blocks with no types present MUST NOT be included.  Trailing zero
  octets in the bitmap MUST be omitted.  The length of each block's
  bitmap is determined by the type code with the largest numerical
  value, within that block, among the set of RR types present at the
  NSEC RR's owner name.  Trailing zero octets not specified MUST be
  interpreted as zero octets.

  The bitmap for the NSEC RR at a delegation point requires special
  attention.  Bits corresponding to the delegation NS RRset and the RR
  types for which the parent zone has authoritative data MUST be set;
  bits corresponding to any non-NS RRset for which the parent is not
  authoritative MUST be clear.

  A zone MUST NOT include an NSEC RR for any domain name that only
  holds glue records.
-/
/-- RFC 4034 section 4.1.2: ordered, nonempty bitmap windows of at most
32 octets, with no trailing zero octet in any window. -/
def typeBitmaps (msg : Bytes) (e p : Nat) (previous : Option Nat := none) : Bool :=
  if _h : p < e then
    let n := octet msg (p + 1)
    if p + 2 ≤ e ∧ 1 ≤ n ∧ n ≤ 32 ∧ p + 2 + n ≤ e then
      (previous.all (fun w => w < octet msg p)) &&
      octet msg (p + 1 + n) != 0 && typeBitmaps msg e (p + 2 + n) (some (octet msg p))
    else false
  else p == e
termination_by e - p
decreasing_by omega

/- RFC text (verbatim):
RFC 9460 2.2:
  The RDATA for the SVCB RR consists of:

  *  a 2-octet field for SvcPriority as an integer in network byte
     order.

  *  the uncompressed, fully qualified TargetName, represented as a
     sequence of length-prefixed labels per Section 3.1 of [RFC1035].

  *  the SvcParams, consuming the remainder of the record (so smaller
     than 65535 octets and constrained by the RDATA and DNS message
     sizes).

  When the list of SvcParams is non-empty, it contains a series of
  SvcParamKey=SvcParamValue pairs, represented as:

  *  a 2-octet field containing the SvcParamKey as an integer in
     network byte order.  (See Section 14.3.2 for the defined values.)

  *  a 2-octet field containing the length of the SvcParamValue as an
     integer between 0 and 65535 in network byte order.

  *  an octet string of this length whose contents are the
     SvcParamValue in a format determined by the SvcParamKey.

  SvcParamKeys SHALL appear in increasing numeric order.

  Clients MUST consider an RR malformed if:

  *  the end of the RDATA occurs within a SvcParam.

  *  SvcParamKeys are not in strictly increasing numeric order.

  *  the SvcParamValue for a SvcParamKey does not have the expected
     format.

  Note that the second condition implies that there are no duplicate
  SvcParamKeys.

  If any RRs are malformed, the client MUST reject the entire RRset and
  fall back to non-SVCB connection establishment.
-/
/-- RFC 9460 section 2.2: parameter envelopes and strictly increasing keys.
Section 4.3 explicitly permits DNS resolvers to convey opaque parameter
values even if invalid; service-client value interpretation is separate. -/
def svcParams (msg : Bytes) (e p : Nat) (previous : Option Nat := none) : Bool :=
  if _h : p < e then
    let n := be16 msg (p + 2)
    if p + 4 ≤ e ∧ p + 4 + n ≤ e then
      (previous.all (fun k => k < be16 msg p)) &&
        svcParams msg e (p + 4 + n) (some (be16 msg p))
    else false
  else p == e
termination_by e - p
decreasing_by omega

-- RFC text (verbatim):
-- RFC 3597 4:
--   RRs containing compression pointers in the RDATA part cannot be
--   treated transparently, as the compression pointers are only
--   meaningful within the context of a DNS message.  Transparently
--   copying the RDATA into a new DNS message would cause the compression
--   pointers to point at the corresponding location in the new message,
--   which now contains unrelated data.  This would cause the compressed
--   name to be corrupted.
--
--   To avoid such corruption, servers MUST NOT compress domain names
--   embedded in the RDATA of types that are class-specific or not well-
--   known.  This requirement was stated in [RFC1123] without defining the
--   term "well-known"; it is hereby specified that only the RR types
--   defined in [RFC1035] are to be considered "well-known".
--
--   The specifications of a few existing RR types have explicitly allowed
--   compression contrary to this specification: [RFC2163] specified that
--   compression applies to the PX RR, and [RFC2535] allowed compression
--   in SIG RRs and NXT RRs records.  Since this specification disallows
--   compression in these cases, it is an update to [RFC2163] (section 4)
--   and [RFC2535] (sections 4.1.7 and 5.2).
--
--   Receiving servers MUST decompress domain names in RRs of well-known
--   type, and SHOULD also decompress RRs of type RP, AFSDB, RT, SIG, PX,
--   NXT, NAPTR, and SRV (although the current specification of the SRV RR
--   in [RFC2782] prohibits compression, [RFC2052] mandated it, and some
--   servers following that earlier specification are still in use).
--
--   Future specifications for new RR types that contain domain names
--   within their RDATA MUST NOT allow the use of name compression for
--   those names, and SHOULD explicitly state that the embedded domain
--   names MUST NOT be compressed.
--
--   As noted in [RFC1123], the owner name of an RR is always eligible for
--   compression.
--
-- RFC 1183 1:
--   This section defines an extension of the DNS to locate servers both
--   for AFS (AFS is a registered trademark of Transarc Corporation) and
--   for the Open Software Foundation's (OSF) Distributed Computing
--   Environment (DCE) authenticated naming system using HP/Apollo's NCA,
--   both to be components of the OSF DCE.  The discussion assumes that
--   the reader is familiar with AFS [5] and NCA [6].
--
--   The AFS (originally the Andrew File System) system uses the DNS to
--   map from a domain name to the name of an AFS cell database server.
--   The DCE Naming service uses the DNS for a similar function: mapping
--   from the domain name of a cell to authenticated name servers for that
--   cell.  The method uses a new RR type with mnemonic AFSDB and type
--   code of 18 (decimal).
--
--   AFSDB has the following format:
--
--   <owner> <ttl> <class> AFSDB <subtype> <hostname>
--
--   Both RDATA fields are required in all AFSDB RRs.  The <subtype> field
--   is a 16 bit integer.  The <hostname> field is a domain name of a host
--   that has a server for the cell named by the owner name of the RR.
--
--   The format of the AFSDB RR is class insensitive.  AFSDB records cause
--   type A additional section processing for <hostname>.  This, in fact,
--   is the rationale for using a new type code, rather than trying to
--   build the same functionality with TXT RRs.
--
--   Note that the format of AFSDB in a master file is identical to MX.
--   For purposes of the DNS itself, the subtype is merely an integer.
--   The present subtype semantics are discussed below, but changes are
--   possible and will be announced in subsequent RFCs.
--
--   In the case of subtype 1, the host has an AFS version 3.0 Volume
--   Location Server for the named AFS cell.  In the case of subtype 2,
--   the host has an authenticated name server holding the cell-root
--   directory node for the named DCE/NCA cell.
--
--   The use of subtypes is motivated by two considerations.  First, the
--   space of DNS RR types is limited.  Second, the services provided are
--   sufficiently distinct that it would continue to be confusing for a
--   client to attempt to connect to a cell's servers using the protocol
--   for one service, if the cell offered only the other service.
--
--   As an example of the use of this RR, suppose that the Toaster
--   Corporation has deployed AFS 3.0 but not (yet) the OSF's DCE.  Their
--   cell, named toaster.com, has three "AFS 3.0 cell database server"
--   machines: bigbird.toaster.com, ernie.toaster.com, and
--   henson.toaster.com.  These three machines would be listed in three
--   AFSDB RRs.  These might appear in a master file as:
--
--   toaster.com.   AFSDB   1 bigbird.toaster.com.
--   toaster.com.   AFSDB   1 ernie.toaster.com.
--   toaster.com.   AFSDB   1 henson.toaster.com.
--
--   As another example use of this RR, suppose that Femto College (domain
--   name femto.edu) has deployed DCE, and that their DCE cell root
--   directory is served by processes running on green.femto.edu and
--   turquoise.femto.edu.  Furthermore, their DCE file servers also run
--   AFS 3.0-compatible volume location servers, on the hosts
--   turquoise.femto.edu and orange.femto.edu.  These machines would be
--   listed in four AFSDB RRs, which might appear in a master file as:
--
--   femto.edu.   AFSDB   2 green.femto.edu.
--   femto.edu.   AFSDB   2 turquoise.femto.edu.
--   femto.edu.   AFSDB   1 turquoise.femto.edu.
--   femto.edu.   AFSDB   1 orange.femto.edu.
--
-- RFC 1183 2.2:
--   The method uses a new RR type with mnemonic RP and type code of 17
--   (decimal).
--
--   RP has the following format:
--
--   <owner> <ttl> <class> RP <mbox-dname> <txt-dname>
--
--   Both RDATA fields are required in all RP RRs.
--
--   The first field, <mbox-dname>, is a domain name that specifies the
--   mailbox for the responsible person.  Its format in master files uses
--   the DNS convention for mailbox encoding, identical to that used for
--   the RNAME mailbox field in the SOA RR.  The root domain name (just
--   ".") may be specified for <mbox-dname> to indicate that no mailbox is
--   available.
--
--   The second field, <txt-dname>, is a domain name for which TXT RR's
--   exist.  A subsequent query can be performed to retrieve the
--   associated TXT resource records at <txt-dname>.  This provides a
--   level of indirection so that the entity can be referred to from
--   multiple places in the DNS.  The root domain name (just ".") may be
--   specified for <txt-dname> to indicate that the TXT_DNAME is absent,
--   and no associated TXT RR exists.
--
--   The format of the RP RR is class insensitive.  RP records cause no
--   additional section processing.  (TXT additional section processing
--   for <txt-dname> is allowed as an option, but only if it is disabled
--   for the root, i.e., ".").
--
--   The Responsible Person RR can be associated with any node in the
--   Domain Name System hierarchy, not just at the leaves of the tree.
--
--   The TXT RR associated with the TXT_DNAME contain free format text
--   suitable for humans.  Refer to [4] for more details on the TXT RR.
--
--   Multiple RP records at a single name may be present in the database.
--   They should have identical TTLs.
--
--   EXAMPLES
--
--   Some examples of how the RP record might be used.
--
--   sayshell.umd.edu. A     128.8.1.14
--                     MX    10 sayshell.umd.edu.
--                     HINFO NeXT UNIX
--                     WKS   128.8.1.14 tcp ftp telnet smtp
--                     RP    louie.trantor.umd.edu.  LAM1.people.umd.edu.
--
--   LAM1.people.umd.edu. TXT (
--         "Louis A. Mamakos, (301) 454-2946, don't call me at home!" )
--
--   In this example, the responsible person's mailbox for the host
--   SAYSHELL.UMD.EDU is louie@trantor.umd.edu.  The TXT RR at
--   LAM1.people.umd.edu provides additional information and advice.
--
--   TERP.UMD.EDU.    A     128.8.10.90
--                    MX    10 128.8.10.90
--                    HINFO MICROVAX-II UNIX
--                    WKS   128.8.10.90 udp domain
--                    WKS   128.8.10.90 tcp ftp telnet smtp domain
--                    RP    louie.trantor.umd.edu. LAM1.people.umd.edu.
--                    RP    root.terp.umd.edu. ops.CS.UMD.EDU.
--
--   TRANTOR.UMD.EDU. A     128.8.10.14
--                    MX    10 trantor.umd.edu.
--                    HINFO MICROVAX-II UNIX
--                    WKS   128.8.10.14 udp domain
--                    WKS   128.8.10.14 tcp ftp telnet smtp domain
--                    RP    louie.trantor.umd.edu. LAM1.people.umd.edu.
--                    RP    petry.netwolf.umd.edu. petry.people.UMD.EDU.
--                    RP    root.trantor.umd.edu. ops.CS.UMD.EDU.
--                    RP    gregh.sunset.umd.edu.  .
--
--   LAM1.people.umd.edu.  TXT   "Louis A. Mamakos (301) 454-2946"
--   petry.people.umd.edu. TXT   "Michael G. Petry (301) 454-2946"
--   ops.CS.UMD.EDU.       TXT   "CS Operations Staff (301) 454-2943"
--
--   This set of resource records has two hosts, TRANTOR.UMD.EDU and
--   TERP.UMD.EDU, as well as a number of TXT RRs.  Note that TERP.UMD.EDU
--   and TRANTOR.UMD.EDU both reference the same pair of TXT resource
--   records, although the mail box names (root.terp.umd.edu and
--   root.trantor.umd.edu) differ.
--
--   Here, we obviously care much more if the machine flakes out, as we've
--   specified four persons which might want to be notified of problems or
--   other events involving TRANTOR.UMD.EDU.  In this example, the last RP
--   RR for TRANTOR.UMD.EDU specifies a mailbox (gregh.sunset.umd.edu),
--   but no associated TXT RR.
--
-- RFC 1183 3.3:
--      The Route Through RR is defined with mnemonic RT and type code 21
--      (decimal).
--
--      The RT resource record provides a route-through binding for hosts
--      that do not have their own direct wide area network addresses.  It is
--      used in much the same way as the MX RR.
--
--      RT has the following format:
--
--      <owner> <ttl> <class> RT <preference> <intermediate-host>
--
--      Both RDATA fields are required in all RT RRs.
--
--      The first field, <preference>, is a 16 bit integer, representing the
--      preference of the route.  Smaller numbers indicate more preferred
--      routes.
--
--      <intermediate-host> is the domain name of a host which will serve as
--      an intermediate in reaching the host specified by <owner>.  The DNS
--      RRs associated with <intermediate-host> are expected to include at
--      least one A, X25, or ISDN record.
--
--      The format of the RT RR is class insensitive.  RT records cause type
--      X25, ISDN, and A additional section processing for <intermediate-
--      host>.
--
--      For example,
--
--      sh.prime.com.      IN   RT   2    Relay.Prime.COM.
--                         IN   RT   10   NET.Prime.COM.
--      *.prime.com.       IN   RT   90   Relay.Prime.COM.
--
--      When a host is looking up DNS records to attempt to route a datagram,
--      it first looks for RT records for the destination host, which point
--      to hosts with address records (A, X25, ISDN) compatible with the wide
--      area networks available to the host.  If it is itself in the set of
--      RT records, it discards any RTs with preferences higher or equal to
--      its own.  If there are no (remaining) RTs, it can then use address
--      records of the destination itself.
--
--      Wild-card RTs are used exactly as are wild-card MXs.  RT's do not
--      "chain"; that is, it is not valid to use the RT RRs found for a host
--      referred to by an RT.
--
--      The concrete encoding is identical to the MX RR.
--
-- RFC 2535 4.1:
--   The RDATA portion of a SIG RR is as shown below.  The integrity of
--   the RDATA information is protected by the signature field.
--
--                           1 1 1 1 1 1 1 1 1 1 2 2 2 2 2 2 2 2 2 2 3 3
--       0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |        type covered           |  algorithm    |     labels    |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |                         original TTL                          |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |                      signature expiration                     |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |                      signature inception                      |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--      |            key  tag           |                               |
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+         signer's name         +
--      |                                                               /
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-/
--      /                                                               /
--      /                            signature                          /
--      /                                                               /
--      +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
-- RFC 2535 5.2:
--   The RDATA for an NXT RR consists simply of a domain name followed by
--   a bit map, as shown below.
--
--                        1 1 1 1 1 1 1 1 1 1 2 2 2 2 2 2 2 2 2 2 3 3
--    0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   |                  next domain name                             /
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   |                    type bit map                               /
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
--   The NXT RR type bit map format currently defined is one bit per RR
--   type present for the owner name.  A one bit indicates that at least
--   one RR of that type is present for the owner name.  A zero indicates
--   that no such RR is present.  All bits not specified because they are
--   beyond the end of the bit map are assumed to be zero.  Note that bit
--   30, for NXT, will always be on so the minimum bit map length is
--   actually four octets. Trailing zero octets are prohibited in this
--   format.  The first bit represents RR type zero (an illegal type which
--   can not be present) and so will be zero in this format.  This format
--   is not used if there exists an RR with a type number greater than
--   127.  If the zero bit of the type bit map is a one, it indicates that
--   a different format is being used which will always be the case if a
--   type number greater than 127 is present.
--
--   The domain name may be compressed with standard DNS name compression
--   when being transmitted over the network.  The size of the bit map can
--   be inferred from the RDLENGTH and the length of the next domain name.
--
-- RFC 2163 4:
--   The specification of the Internet DNS (RFC1035) provides a number of
--   specific resource records (RRs) to contain specific pieces of
--   information. In particular they contain the Mail eXchanger (MX) RR
--   and the host Address (A) records which are used by the Internet SMTP
--   mailers. As we will store the RFC822 to X.400 mapping information in
--   the already existing DNS name tree, we need to define a new DNS RR in
--   order to avoid any possible clash or misuse of already existing data
--   structures. The same new RR will also be used to store the mappings
--   from X.400 to RFC822. More over the mapping information, i.e., the
--   MCGAMs, has a specific format and syntax which require an appropriate
--   data structure and processing. A further advantage of defining a new
--   RR is the ability to include flexibility for some eventual future
--   development.
--
--   The definition of the new 'PX' DNS resource record is:
--
--      class:        IN   (Internet)
--
--      name:         PX   (pointer to X.400/RFC822 mapping information)
--
--      value:        26
--
--   The PX RDATA format is:
--
--          +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--          |                  PREFERENCE                   |
--          +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--          /                    MAP822                     /
--          /                                               /
--          +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--          /                    MAPX400                    /
--          /                                               /
--          +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--
--   where:
--
--   PREFERENCE   A 16 bit integer which specifies the preference given to
--                this RR among others at the same owner.  Lower values
--                are preferred;
--
--   MAP822       A <domain-name> element containing <rfc822-domain>, the
--                RFC822 part of the MCGAM;
--
--   MAPX400      A <domain-name> element containing the value of
--                <x400-in-domain-syntax> derived from the X.400 part of
--                the MCGAM (see sect. 4.2);
--
--   PX records cause no additional section processing. The PX RR format
--   is the usual one:
--
--             <name> [<class>] [<TTL>] <type> <RDATA>
--
--   When we store in DNS a 'table1' or a 'gate1' entry, then <name> will
--   be an X.400 mail domain name in DNS syntax (see sect. 4.2). When we
--   store a 'table2' or a 'gate2' table entry, <name> will be an RFC822
--   mail domain name, including both fully qualified DNS domains and mail
--   only domains (MX-only domains). All normal DNS conventions, like
--   default values, wildcards, abbreviations and message compression,
--   apply also for all the components of the PX RR. In particular <name>,
--   MAP822 and MAPX400, as <domain-name> elements, must have the final
--   "." (root) when they are fully qualified.
--
-- RFC 3403 4.1:
--   The packet format of the NAPTR RR is given below.  The DNS type code
--   for NAPTR is 35.
--
--      The packet format for the NAPTR record is as follows
--                                       1  1  1  1  1  1
--         0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
--       +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--       |                     ORDER                     |
--       +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--       |                   PREFERENCE                  |
--       +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--       /                     FLAGS                     /
--       +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--       /                   SERVICES                    /
--       +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--       /                    REGEXP                     /
--       +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--       /                  REPLACEMENT                  /
--       /                                               /
--       +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--
--   <character-string> and <domain-name> as used here are defined in RFC
--   1035 [7].
--
--   ORDER
--      A 16-bit unsigned integer specifying the order in which the NAPTR
--      records MUST be processed in order to accurately represent the
--      ordered list of Rules.  The ordering is from lowest to highest.
--      If two records have the same order value then they are considered
--      to be the same rule and should be selected based on the
--      combination of the Preference values and Services offered.
--
--   PREFERENCE
--      Although it is called "preference" in deference to DNS
--      terminology, this field is equivalent to the Priority value in the
--      DDDS Algorithm.  It is a 16-bit unsigned integer that specifies
--      the order in which NAPTR records with equal Order values SHOULD be
--      processed, low numbers being processed before high numbers.  This
--      is similar to the preference field in an MX record, and is used so
--      domain administrators can direct clients towards more capable
--      hosts or lighter weight protocols.  A client MAY look at records
--      with higher preference values if it has a good reason to do so
--      such as not supporting some protocol or service very well.
--
--      The important difference between Order and Preference is that once
--      a match is found the client MUST NOT consider records with a
--      different Order but they MAY process records with the same Order
--      but different Preferences.  The only exception to this is noted in
--      the second important Note in the DDDS algorithm specification
--      concerning allowing clients to use more complex Service
--      determination between steps 3 and 4 in the algorithm.  Preference
--      is used to give communicate a higher quality of service to rules
--      that are considered the same from an authority standpoint but not
--      from a simple load balancing standpoint.
--
--      It is important to note that DNS contains several load balancing
--      mechanisms and if load balancing among otherwise equal services
--      should be needed then methods such as SRV records or multiple A
--      records should be utilized to accomplish load balancing.
--
--   FLAGS
--      A <character-string> containing flags to control aspects of the
--      rewriting and interpretation of the fields in the record.  Flags
--      are single characters from the set A-Z and 0-9.  The case of the
--      alphabetic characters is not significant.  The field can be empty.
--
--      It is up to the Application specifying how it is using this
--      Database to define the Flags in this field.  It must define which
--      ones are terminal and which ones are not.
--
--   SERVICES
--      A <character-string> that specifies the Service Parameters
--      applicable to this this delegation path.  It is up to the
--      Application Specification to specify the values found in this
--      field.
--
--   REGEXP
--      A <character-string> containing a substitution expression that is
--      applied to the original string held by the client in order to
--      construct the next domain name to lookup.  See the DDDS Algorithm
--      specification for the syntax of this field.
--
--      As stated in the DDDS algorithm, The regular expressions MUST NOT
--      be used in a cumulative fashion, that is, they should only be
--      applied to the original string held by the client, never to the
--      domain name produced by a previous NAPTR rewrite.  The latter is
--      tempting in some applications but experience has shown such use to
--      be extremely fault sensitive, very error prone, and extremely
--      difficult to debug.
--
--   REPLACEMENT
--      A <domain-name> which is the next domain-name to query for
--      depending on the potential values found in the flags field.  This
--      field is used when the regular expression is a simple replacement
--      operation.  Any value in this field MUST be a fully qualified
--      domain-name.  Name compression is not to be used for this field.
--
--      This field and the REGEXP field together make up the Substitution
--      Expression in the DDDS Algorithm.  It is simply a historical
--      optimization specifically for DNS compression that this field
--      exists.  The fields are also mutually exclusive.  If a record is
--      returned that has values for both fields then it is considered to
--      be in error and SHOULD be either ignored or an error returned.
--
-- RFC 2782 "The format of the SRV RR":
--   Here is the format of the SRV RR, whose DNS type code is 33:
--
--        _Service._Proto.Name TTL Class SRV Priority Weight Port Target
--
--        (There is an example near the end of this document.)
--
--   Service
--        The symbolic name of the desired service, as defined in Assigned
--        Numbers [STD 2] or locally.  An underscore (_) is prepended to
--        the service identifier to avoid collisions with DNS labels that
--        occur in nature.
--
--        Some widely used services, notably POP, don't have a single
--        universal name.  If Assigned Numbers names the service
--        indicated, that name is the only name which is legal for SRV
--        lookups.  The Service is case insensitive.
--
--   Proto
--        The symbolic name of the desired protocol, with an underscore
--        (_) prepended to prevent collisions with DNS labels that occur
--        in nature.  _TCP and _UDP are at present the most useful values
--        for this field, though any name defined by Assigned Numbers or
--        locally may be used (as for Service).  The Proto is case
--        insensitive.
--
--   Name
--        The domain this RR refers to.  The SRV RR is unique in that the
--        name one searches for is not this name; the example near the end
--        shows this clearly.
--
--   TTL
--        Standard DNS meaning [RFC 1035].
--
--   Class
--        Standard DNS meaning [RFC 1035].   SRV records occur in the IN
--        Class.
--
--   Priority
--        The priority of this target host.  A client MUST attempt to
--        contact the target host with the lowest-numbered priority it can
--        reach; target hosts with the same priority SHOULD be tried in an
--        order defined by the weight field.  The range is 0-65535.  This
--        is a 16 bit unsigned integer in network byte order.
--
--   Weight
--        A server selection mechanism.  The weight field specifies a
--        relative weight for entries with the same priority. Larger
--        weights SHOULD be given a proportionately higher probability of
--        being selected. The range of this number is 0-65535.  This is a
--        16 bit unsigned integer in network byte order.  Domain
--        administrators SHOULD use Weight 0 when there isn't any server
--        selection to do, to make the RR easier to read for humans (less
--        noisy).  In the presence of records containing weights greater
--        than 0, records with weight 0 should have a very small chance of
--        being selected.
--
--        In the absence of a protocol whose specification calls for the
--        use of other weighting information, a client arranges the SRV
--        RRs of the same Priority in the order in which target hosts,
--        specified by the SRV RRs, will be contacted. The following
--        algorithm SHOULD be used to order the SRV RRs of the same
--        priority:
--
--        To select a target to be contacted next, arrange all SRV RRs
--        (that have not been ordered yet) in any order, except that all
--        those with weight 0 are placed at the beginning of the list.
--
--        Compute the sum of the weights of those RRs, and with each RR
--        associate the running sum in the selected order. Then choose a
--        uniform random number between 0 and the sum computed
--        (inclusive), and select the RR whose running sum value is the
--        first in the selected order which is greater than or equal to
--        the random number selected. The target host specified in the
--        selected SRV RR is the next one to be contacted by the client.
--        Remove this SRV RR from the set of the unordered SRV RRs and
--        apply the described algorithm to the unordered SRV RRs to select
--        the next target host.  Continue the ordering process until there
--        are no unordered SRV RRs.  This process is repeated for each
--        Priority.
--
--   Port
--        The port on this target host of this service.  The range is 0-
--        65535.  This is a 16 bit unsigned integer in network byte order.
--        This is often as specified in Assigned Numbers but need not be.
--
--   Target
--        The domain name of the target host.  There MUST be one or more
--        address records for this name, the name MUST NOT be an alias (in
--        the sense of RFC 1034 or RFC 2181).  Implementors are urged, but
--        not required, to return the address record(s) in the Additional
--        Data section.  Unless and until permitted by future standards
--        action, name compression is not to be used for this field.
--
--        A Target of "." means that the service is decidedly not
--        available at this domain.
--
-- RFC 2230 3.1:
--   The KX DNS record has the following RDATA format:
--
--    +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--    |                  PREFERENCE                   |
--    +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--    /                   EXCHANGER                   /
--    /                                               /
--    +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
--
--   where:
--
--   PREFERENCE      A 16 bit non-negative integer which specifies the
--                   preference given to this RR among other KX records
--                   at the same owner.  Lower values are preferred.
--
--   EXCHANGER       A <domain-name> which specifies a host willing to
--                   act as a mail exchange for the owner name.
--
--   KX records MUST cause type A additional section processing for the
--   host specified by EXCHANGER.  In the event that the host processing
--   the DNS transaction supports IPv6, KX records MUST also cause type
--   AAAA additional section processing.
--
--   The KX RDATA field MUST NOT be compressed.
--
-- RFC 6672 2.1:
--   The DNAME RR has mnemonic DNAME and type code 39 (decimal).  It is
--   CLASS-insensitive.
--
--   Its RDATA is comprised of a single field, <target>, which contains a
--   fully qualified domain name that MUST be sent in uncompressed form
--   [RFC1035] [RFC3597].  The <target> field MUST be present.  The
--   presentation format of <target> is that of a domain name [RFC1035].
--   The presentation format of the RR is as follows:
--
--           <owner> <ttl> <class> DNAME <target>
--
--   The effect of the DNAME RR is the substitution of the record's
--   <target> for its owner name, as a suffix of a domain name.  This
--   substitution is to be applied for all names below the owner name of
--   the DNAME RR.  This substitution has to be applied for every DNAME RR
--   found in the resolution process, which allows fairly lengthy valid
--   chains of DNAME RRs.
--
--   Details of the substitution process, methods to avoid conflicting
--   resource records, and rules for specific corner cases are given in
--   the following subsections.
--
-- RFC 2874 3.1.1:
--   The RDATA portion of the A6 record contains two or three fields.
--
--           +-----------+------------------+-------------------+
--           |Prefix len.|  Address suffix  |    Prefix name    |
--           | (1 octet) |  (0..16 octets)  |  (0..255 octets)  |
--           +-----------+------------------+-------------------+
--
--   o  A prefix length, encoded as an eight-bit unsigned integer with
--      value between 0 and 128 inclusive.
--
--   o  An IPv6 address suffix, encoded in network order (high-order octet
--      first).  There MUST be exactly enough octets in this field to
--      contain a number of bits equal to 128 minus prefix length, with 0
--      to 7 leading pad bits to make this field an integral number of
--      octets.  Pad bits, if present, MUST be set to zero when loading a
--      zone file and ignored (other than for SIG [DNSSEC] verification)
--      on reception.
--
--   o  The name of the prefix, encoded as a domain name.  By the rules of
--      [DNSIS], this name MUST NOT be compressed.
--
--   The domain name component SHALL NOT be present if the prefix length
--   is zero.  The address suffix component SHALL NOT be present if the
--   prefix length is 128.
--
--   It is SUGGESTED that an A6 record intended for use as a prefix for
--   other A6 records have all the insignificant trailing bits in its
--   address suffix field set to zero.
--
-- RFC 4034 2.1:
--   The RDATA for a DNSKEY RR consists of a 2 octet Flags Field, a 1
--   octet Protocol Field, a 1 octet Algorithm Field, and the Public Key
--   Field.
--
--                        1 1 1 1 1 1 1 1 1 1 2 2 2 2 2 2 2 2 2 2 3 3
--    0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   |              Flags            |    Protocol   |   Algorithm   |
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   /                                                               /
--   /                            Public Key                         /
--   /                                                               /
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
-- RFC 4034 3.1:
--   The RDATA for an RRSIG RR consists of a 2 octet Type Covered field, a
--   1 octet Algorithm field, a 1 octet Labels field, a 4 octet Original
--   TTL field, a 4 octet Signature Expiration field, a 4 octet Signature
--   Inception field, a 2 octet Key tag, the Signer's Name field, and the
--   Signature field.
--
--                        1 1 1 1 1 1 1 1 1 1 2 2 2 2 2 2 2 2 2 2 3 3
--    0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   |        Type Covered           |  Algorithm    |     Labels    |
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   |                         Original TTL                          |
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   |                      Signature Expiration                     |
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   |                      Signature Inception                      |
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   |            Key Tag            |                               /
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+         Signer's Name         /
--   /                                                               /
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   /                                                               /
--   /                            Signature                          /
--   /                                                               /
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
-- RFC 4034 4.1:
--   The RDATA of the NSEC RR is as shown below:
--
--                        1 1 1 1 1 1 1 1 1 1 2 2 2 2 2 2 2 2 2 2 3 3
--    0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   /                      Next Domain Name                         /
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   /                       Type Bit Maps                           /
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
-- RFC 4034 5.1:
--   The RDATA for a DS RR consists of a 2 octet Key Tag field, a 1 octet
--   Algorithm field, a 1 octet Digest Type field, and a Digest field.
--
--                        1 1 1 1 1 1 1 1 1 1 2 2 2 2 2 2 2 2 2 2 3 3
--    0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   |           Key Tag             |  Algorithm    |  Digest Type  |
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--   /                                                               /
--   /                            Digest                             /
--   /                                                               /
--   +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
-- RFC 7344 3.1:
--   The wire and presentation format of the Child DS (CDS) resource
--   record is identical to the DS record [RFC4034].  IANA has allocated
--   RR code 59 for the CDS resource record via Expert Review
--   [DNS-TRANSPORT].  The CDS RR uses the same registries as DS for its
--   fields.
--
--   No special processing is performed by authoritative servers or by
--   resolvers, when serving or resolving.  For all practical purposes,
--   CDS is a regular RR type.
--
-- RFC 7344 3.2:
--   The wire and presentation format of the CDNSKEY ("Child DNSKEY")
--   resource record is identical to the DNSKEY record.  IANA has
--   allocated RR code 60 for the CDNSKEY resource record via Expert
--   Review.  The CDNSKEY RR uses the same registries as DNSKEY for its
--   fields.
--
--   No special processing is performed by authoritative servers or by
--   resolvers, when serving or resolving.  For all practical purposes,
--   CDNSKEY is a regular RR type.
--
-- RFC 8659 4.1:
--   A CAA RR contains a single Property consisting of a tag-value pair.
--   An FQDN MAY have multiple CAA RRs associated with it, and a given
--   Property Tag MAY be specified more than once across those RRs.
--
--   The RDATA section for a CAA RR contains one Property.  A Property
--   consists of the following:
--
--   +0-1-2-3-4-5-6-7-|0-1-2-3-4-5-6-7-|
--   | Flags          | Tag Length = n |
--   +----------------|----------------+...+---------------+
--   | Tag char 0     | Tag char 1     |...| Tag char n-1  |
--   +----------------|----------------+...+---------------+
--   +----------------|----------------+.....+----------------+
--   | Value byte 0   | Value byte 1   |.....| Value byte m-1 |
--   +----------------|----------------+.....+----------------+
--
--   Where n is the length specified in the Tag Length field and m is the
--   number of remaining octets in the Value field.  They are related by
--   (m = d - n - 2) where d is the length of the RDATA section.
--
--   The fields are defined as follows:
--
--   Flags:  One octet containing the following field:
--
--      Bit 0, Issuer Critical Flag:  If the value is set to "1", the
--         Property is critical.  A CA MUST NOT issue certificates for any
--         FQDN if the Relevant RRset for that FQDN contains a CAA
--         critical Property for an unknown or unsupported Property Tag.
--
--   Note that according to the conventions set out in [RFC1035], bit 0 is
--   the Most Significant Bit and bit 7 is the Least Significant Bit.
--   Thus, according to those conventions, the Flags value 1 means that
--   bit 7 is set, while a value of 128 means that bit 0 is set.
--
--   All other bit positions are reserved for future use.
--
--   To ensure compatibility with future extensions to CAA, DNS records
--   compliant with this version of the CAA specification MUST clear (set
--   to "0") all reserved flag bits.  Applications that interpret CAA
--   records MUST ignore the value of all reserved flag bits.
--
--   Tag Length:  A single octet containing an unsigned integer specifying
--      the tag length in octets.  The tag length MUST be at least 1.
--
--   Tag:  The Property identifier -- a sequence of ASCII characters.
--
--   Tags MAY contain ASCII characters "a" through "z", "A" through "Z",
--   and the numbers 0 through 9.  Tags MUST NOT contain any other
--   characters.  Matching of tags is case insensitive.
--
--   Tags submitted for registration by IANA MUST NOT contain any
--   characters other than the (lowercase) ASCII characters "a" through
--   "z" and the numbers 0 through 9.
--
--   Value:  A sequence of octets representing the Property Value.
--      Property Values are encoded as binary values and MAY employ
--      sub-formats.
--
--   The length of the Value field is specified implicitly as the
--   remaining length of the enclosing RDATA section.
--
-- RFC 9460 2.2:
--   The RDATA for the SVCB RR consists of:
--
--   *  a 2-octet field for SvcPriority as an integer in network byte
--      order.
--
--   *  the uncompressed, fully qualified TargetName, represented as a
--      sequence of length-prefixed labels per Section 3.1 of [RFC1035].
--
--   *  the SvcParams, consuming the remainder of the record (so smaller
--      than 65535 octets and constrained by the RDATA and DNS message
--      sizes).
--
--   When the list of SvcParams is non-empty, it contains a series of
--   SvcParamKey=SvcParamValue pairs, represented as:
--
--   *  a 2-octet field containing the SvcParamKey as an integer in
--      network byte order.  (See Section 14.3.2 for the defined values.)
--
--   *  a 2-octet field containing the length of the SvcParamValue as an
--      integer between 0 and 65535 in network byte order.
--
--   *  an octet string of this length whose contents are the
--      SvcParamValue in a format determined by the SvcParamKey.
--
--   SvcParamKeys SHALL appear in increasing numeric order.
--
--   Clients MUST consider an RR malformed if:
--
--   *  the end of the RDATA occurs within a SvcParam.
--
--   *  SvcParamKeys are not in strictly increasing numeric order.
--
--   *  the SvcParamValue for a SvcParamKey does not have the expected
--      format.
--
--   Note that the second condition implies that there are no duplicate
--   SvcParamKeys.
--
--   If any RRs are malformed, the client MUST reject the entire RRset and
--   fall back to non-SVCB connection establishment.
--
-- RFC 8945 4.2:
--   The fields of the TSIG RR are described below.  All multi-octet
--   integers in the record are sent in network byte order (see
--   Section 2.3.2 of [RFC1035]).
--
--   NAME:  The name of the key used, in domain name syntax.  The name
--      should reflect the names of the hosts and uniquely identify the
--      key among a set of keys these two hosts may share at any given
--      time.  For example, if hosts A.site.example and B.example.net
--      share a key, possibilities for the key name include
--      <id>.A.site.example, <id>.B.example.net, and
--      <id>.A.site.example.B.example.net.  It should be possible for more
--      than one key to be in simultaneous use among a set of interacting
--      hosts.  This allows for periodic key rotation as per best
--      operational practices, as well as algorithm agility as indicated
--      by [RFC7696].
--
--      The name may be used as a local index to the key involved, but it
--      is recommended that it be globally unique.  Where a key is just
--      shared between two hosts, its name actually need only be
--      meaningful to them, but it is recommended that the key name be
--      mnemonic and incorporate the names of participating agents or
--      resources as suggested above.
--
--   TYPE:  This MUST be TSIG (250: Transaction SIGnature).
--
--   CLASS:  This MUST be ANY.
--
--   TTL:  This MUST be 0.
--
--   RDLENGTH:  (variable)
--
--   RDATA:  The RDATA for a TSIG RR consists of a number of fields,
--      described below:
--
--                            1 1 1 1 1 1 1 1 1 1 2 2 2 2 2 2 2 2 2 2 3 3
--        0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1 2 3 4 5 6 7 8 9 0 1
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       /                         Algorithm Name                        /
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                                                               |
--       |          Time Signed          +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |                               |            Fudge              |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |          MAC Size             |                               /
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+             MAC               /
--       /                                                               /
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |          Original ID          |            Error              |
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--       |          Other Len            |                               /
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+           Other Data          /
--       /                                                               /
--       +-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+-+
--
--   The contents of the RDATA fields are:
--
--   Algorithm Name:
--      an octet sequence identifying the TSIG algorithm in the domain
--      name syntax.  (Allowed names are listed in Table 3.)  The name is
--      stored in the DNS name wire format as described in [RFC1034].  As
--      per [RFC3597], this name MUST NOT be compressed.
--
--   Time Signed:
--      an unsigned 48-bit integer containing the time the message was
--      signed as seconds since 00:00 on 1970-01-01 UTC, ignoring leap
--      seconds.
--
--   Fudge:
--      an unsigned 16-bit integer specifying the allowed time difference
--      in seconds permitted in the Time Signed field.
--
--   MAC Size:
--      an unsigned 16-bit integer giving the length of the MAC field in
--      octets.  Truncation is indicated by a MAC Size less than the size
--      of the keyed hash produced by the algorithm specified by the
--      Algorithm Name.
--
--   MAC:
--      a sequence of octets whose contents are defined by the TSIG
--      algorithm used, possibly truncated as specified by the MAC Size.
--      The length of this field is given by the MAC Size.  Calculation of
--      the MAC is detailed in Section 4.3.
--
--   Original ID:
--      an unsigned 16-bit integer holding the message ID of the original
--      request message.  For a TSIG RR on a request, it is set equal to
--      the DNS message ID.  In a TSIG attached to a response -- or in
--      cases such as the forwarding of a dynamic update request -- the
--      field contains the ID of the original DNS request.
--
--   Error:
--      in responses, an unsigned 16-bit integer containing the extended
--      RCODE covering TSIG processing.  In requests, this MUST be zero.
--
--   Other Len:
--      an unsigned 16-bit integer specifying the length of the Other Data
--      field in octets.
--
--   Other Data:
--      additional data relevant to the TSIG record.  In responses, this
--      will be empty (i.e., Other Len will be zero) unless the content of
--      the Error field is BADTIME, in which case it will be a 48-bit
--      unsigned integer containing the server's current time as the
--      number of seconds since 00:00 on 1970-01-01 UTC, ignoring leap
--      seconds (see Section 5.2.3).  This document assigns no meaning to
--      its contents in requests.
/-- RFC 1183 sections 1, 2.2 and 3.3; RFC 2535 sections 4.1 and 5.2;
RFC 2163 section 4; RFC 3403 section 4.1; RFC 2782 Target;
RFC 2230 section 3.1; RFC 6672 section 2.1; RFC 2874 section 3.1.1;
RFC 4034 sections 2.1, 3.1, 4.1 and 5.1; RFC 7344 sections 3.1 and 3.2;
RFC 8659 section 4.1;
RFC 9460 section 2.2; RFC 8945 section 4.2.
Fixed fields precede the indicated actual name fields: this gives, for an
extension format whose RDATA occupies `[s, e)`, the number of fixed octets
before the names and the number of adjacent name fields. Binary tails are
never searched for names. RDLENGTH is checked against consumed wire bytes,
not the expanded semantic representation. -/
def extensionLayout (msg : Bytes) (fmt : RDataFormat) (s e : Nat) :
    Except DecodeError (Nat × Nat) :=
  match fmt with
  | .rp => pure (0, 2)
  | .afsdb | .rt | .kx => pure (2, 1)
  | .px => pure (2, 2)
  | .sig | .rrsig => pure (18, 1)
  | .nxt | .nsec | .dname | .tsig => pure (0, 1)
  | .srv => pure (6, 1)
  | .svcb => pure (2, 1)
  | .key | .ds => pure (4, 0)
  | .caa => do
    if s + 2 > e ∨ octet msg (s + 1) = 0 then throw .rdataLengthMismatch
    pure (2 + octet msg (s + 1), 0)
  | .a6 => do
    -- RFC 2874 section 3.1.1: pad bits are ignored on reception.
    -- Their creation value is `A6PadsOnLoad`, checked when a zone loads.
    if s = e ∨ octet msg s > 128 then throw .rdataLengthMismatch
    pure (1 + (128 - octet msg s + 7) / 8, if octet msg s = 0 then 0 else 1)
  | .naptr => do
    if s + 4 > e then throw .rdataLengthMismatch
    let (_, p) ← decodeCharString msg e (s + 4)
    let (_, p) ← decodeCharString msg e p
    let (_, p) ← decodeCharString msg e p
    pure (p - s, 1)
  | _ => throw .rdataLengthMismatch

/- RFC text (verbatim):
RFC 3597 4:
  RRs containing compression pointers in the RDATA part cannot be
  treated transparently, as the compression pointers are only
  meaningful within the context of a DNS message.  Transparently
  copying the RDATA into a new DNS message would cause the compression
  pointers to point at the corresponding location in the new message,
  which now contains unrelated data.  This would cause the compressed
  name to be corrupted.

  To avoid such corruption, servers MUST NOT compress domain names
  embedded in the RDATA of types that are class-specific or not well-
  known.  This requirement was stated in [RFC1123] without defining the
  term "well-known"; it is hereby specified that only the RR types
  defined in [RFC1035] are to be considered "well-known".

  The specifications of a few existing RR types have explicitly allowed
  compression contrary to this specification: [RFC2163] specified that
  compression applies to the PX RR, and [RFC2535] allowed compression
  in SIG RRs and NXT RRs records.  Since this specification disallows
  compression in these cases, it is an update to [RFC2163] (section 4)
  and [RFC2535] (sections 4.1.7 and 5.2).

  Receiving servers MUST decompress domain names in RRs of well-known
  type, and SHOULD also decompress RRs of type RP, AFSDB, RT, SIG, PX,
  NXT, NAPTR, and SRV (although the current specification of the SRV RR
  in [RFC2782] prohibits compression, [RFC2052] mandated it, and some
  servers following that earlier specification are still in use).

  Future specifications for new RR types that contain domain names
  within their RDATA MUST NOT allow the use of name compression for
  those names, and SHOULD explicitly state that the embedded domain
  names MUST NOT be compressed.

  As noted in [RFC1123], the owner name of an RR is always eligible for
  compression.
-/
/-- Extension RDATA occupying `[s, e)`: the fixed octets and name fields
`extensionLayout` gives, then the checks on the format's tail. -/
def decodeExtension (msg : Bytes) (legacy : Bool) (tbl : Table)
    (fmt : RDataFormat) (s e : Nat) : Except DecodeError (RData × Table) := do
  let (prefixLen, count) ← extensionLayout msg fmt s e
  if s + prefixLen > e then throw .rdataLengthMismatch
  let (names, p, tbl) ← decodeRDataNames msg (legacy && fmt.legacy) e count (s + prefixLen) tbl
  match fmt with
  | .sig | .rrsig | .key | .ds => pure ()
  | .nxt =>
    if p = e then throw .rdataLengthMismatch
    -- RFC 2535 section 5.2 reserves the high first bit for other formats.
    if octet msg p < 128 then
      if e - p < 4 ∨ e - p > 16 ∨ octet msg (e - 1) = 0 ∨
          octet msg (p + 3) / 2 % 2 ≠ 1 then throw .rdataLengthMismatch
  | .nsec =>
    if p = e ∨ !typeBitmaps msg e p then throw .rdataLengthMismatch
  | .svcb =>
    if !svcParams msg e p then throw .rdataLengthMismatch
  | .tsig =>
    if p + 10 > e then throw .rdataLengthMismatch
    let afterMac := p + 10 + be16 msg (p + 8)
    if afterMac + 6 > e then throw .rdataLengthMismatch
    expectEnd (afterMac + 6 + be16 msg (afterMac + 4)) e
  | .caa =>
    if !(slice msg (s + 2) (prefixLen - 2)).all (fun b =>
      (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
      (97 ≤ b.toNat && b.toNat ≤ 122)) then throw .rdataLengthMismatch
  | _ => expectEnd p e
  pure (.fields (slice msg s prefixLen) names (slice msg p (e - p)), tbl)

/- RFC text (verbatim):
RFC 1035 3.3:
  The following RR definitions are expected to occur, at least
  potentially, in all classes.  In particular, NS, SOA, CNAME, and PTR
  will be used in all classes, and have the same format in all classes.
  Because their RDATA format is known, all domain names in the RDATA
  section of these RRs may be compressed.

  <domain-name> is a domain name represented as a series of labels, and
  terminated by a label with zero length.  <character-string> is a single
  length octet followed by that number of characters.  <character-string>
  is treated as binary information, and can be up to 256 characters in
  length (including the length octet).

RFC 1035 3.3.1:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                     CNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  CNAME           A <domain-name> which specifies the canonical or primary
                  name for the owner.  The owner name is an alias.

  CNAME RRs cause no additional section processing, but name servers may
  choose to restart the query at the canonical name in certain cases.  See
  the description of name server logic in [RFC-1034] for details.

RFC 1035 3.3.2:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                      CPU                      /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                       OS                      /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  CPU             A <character-string> which specifies the CPU type.

  OS              A <character-string> which specifies the operating
                  system type.

  Standard values for CPU and OS can be found in [RFC-1010].

  HINFO records are used to acquire general information about a host.  The
  main use is for protocols such as FTP that can use special procedures
  when talking between machines or operating systems of the same type.

RFC 1035 3.3.3:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                   MADNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  MADNAME         A <domain-name> which specifies a host which has the
                  specified mailbox.

  MB records cause additional section processing which looks up an A type
  RRs corresponding to MADNAME.

RFC 1035 3.3.4:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                   MADNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  MADNAME         A <domain-name> which specifies a host which has a mail
                  agent for the domain which should be able to deliver
                  mail for the domain.

  MD records cause additional section processing which looks up an A type
  record corresponding to MADNAME.

  MD is obsolete.  See the definition of MX and [RFC-974] for details of
  the new scheme.  The recommended policy for dealing with MD RRs found in
  a master file is to reject them, or to convert them to MX RRs with a
  preference of 0.

RFC 1035 3.3.5:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                   MADNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  MADNAME         A <domain-name> which specifies a host which has a mail
                  agent for the domain which will accept mail for
                  forwarding to the domain.

  MF records cause additional section processing which looks up an A type
  record corresponding to MADNAME.

  MF is obsolete.  See the definition of MX and [RFC-974] for details ofw
  the new scheme.  The recommended policy for dealing with MD RRs found in
  a master file is to reject them, or to convert them to MX RRs with a
  preference of 10.

RFC 1035 3.3.6:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                   MGMNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  MGMNAME         A <domain-name> which specifies a mailbox which is a
                  member of the mail group specified by the domain name.

  MG records cause no additional section processing.

RFC 1035 3.3.7:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                    RMAILBX                    /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                    EMAILBX                    /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  RMAILBX         A <domain-name> which specifies a mailbox which is
                  responsible for the mailing list or mailbox.  If this
                  domain name names the root, the owner of the MINFO RR is
                  responsible for itself.  Note that many existing mailing
                  lists use a mailbox X-request for the RMAILBX field of
                  mailing list X, e.g., Msgroup-request for Msgroup.  This
                  field provides a more general mechanism.


  EMAILBX         A <domain-name> which specifies a mailbox which is to
                  receive error messages related to the mailing list or
                  mailbox specified by the owner of the MINFO RR (similar
                  to the ERRORS-TO: field which has been proposed).  If
                  this domain name names the root, errors should be
                  returned to the sender of the message.

  MINFO records cause no additional section processing.  Although these
  records can be associated with a simple mailbox, they are usually used
  with a mailing list.

RFC 1035 3.3.8:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                   NEWNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  NEWNAME         A <domain-name> which specifies a mailbox which is the
                  proper rename of the specified mailbox.

  MR records cause no additional section processing.  The main use for MR
  is as a forwarding entry for a user who has moved to a different
  mailbox.

RFC 1035 3.3.9:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                  PREFERENCE                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                   EXCHANGE                    /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  PREFERENCE      A 16 bit integer which specifies the preference given to
                  this RR among others at the same owner.  Lower values
                  are preferred.

  EXCHANGE        A <domain-name> which specifies a host willing to act as
                  a mail exchange for the owner name.

  MX records cause type A additional section processing for the host
  specified by EXCHANGE.  The use of MX RRs is explained in detail in
  [RFC-974].

RFC 1035 3.3.10:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                  <anything>                   /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  Anything at all may be in the RDATA field so long as it is 65535 octets
  or less.

  NULL records cause no additional section processing.  NULL RRs are not
  allowed in master files.  NULLs are used as placeholders in some
  experimental extensions of the DNS.

RFC 1035 3.3.11:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                   NSDNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  NSDNAME         A <domain-name> which specifies a host which should be
                  authoritative for the specified class and domain.

  NS records cause both the usual additional section processing to locate
  a type A record, and, when used in a referral, a special search of the
  zone in which they reside for glue information.

  The NS RR states that the named host should be expected to have a zone
  starting at owner name of the specified class.  Note that the class may
  not indicate the protocol family which should be used to communicate
  with the host, although it is typically a strong hint.  For example,
  hosts which are name servers for either Internet (IN) or Hesiod (HS)
  class information are normally queried using IN class protocols.

RFC 1035 3.3.12:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                   PTRDNAME                    /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  PTRDNAME        A <domain-name> which points to some location in the
                  domain name space.

  PTR records cause no additional section processing.  These RRs are used
  in special domains to point to some other location in the domain space.
  These records are simple data, and don't imply any special processing
  similar to that performed by CNAME, which identifies aliases.  See the
  description of the IN-ADDR.ARPA domain for an example.

RFC 1035 3.3.13:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                     MNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                     RNAME                     /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    SERIAL                     |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    REFRESH                    |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     RETRY                     |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    EXPIRE                     |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    MINIMUM                    |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  MNAME           The <domain-name> of the name server that was the
                  original or primary source of data for this zone.

  RNAME           A <domain-name> which specifies the mailbox of the
                  person responsible for this zone.

  SERIAL          The unsigned 32 bit version number of the original copy
                  of the zone.  Zone transfers preserve this value.  This
                  value wraps and should be compared using sequence space
                  arithmetic.

  REFRESH         A 32 bit time interval before the zone should be
                  refreshed.

  RETRY           A 32 bit time interval that should elapse before a
                  failed refresh should be retried.

  EXPIRE          A 32 bit time value that specifies the upper limit on
                  the time interval that can elapse before the zone is no
                  longer authoritative.

  MINIMUM         The unsigned 32 bit minimum TTL field that should be
                  exported with any RR from this zone.

  SOA records cause no additional section processing.

  All times are in units of seconds.

  Most of these fields are pertinent only for name server maintenance
  operations.  However, MINIMUM is used in all query operations that
  retrieve RRs from a zone.  Whenever a RR is sent in a response to a
  query, the TTL field is set to the maximum of the TTL field from the RR
  and the MINIMUM field in the appropriate SOA.  Thus MINIMUM is a lower
  bound on the TTL field for all RRs in a zone.  Note that this use of
  MINIMUM should occur when the RRs are copied into the response and not
  when the zone is loaded from a master file or via a zone transfer.  The
  reason for this provison is to allow future dynamic update facilities to
  change the SOA RR with known semantics.

RFC 1035 3.3.14:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                   TXT-DATA                    /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  TXT-DATA        One or more <character-string>s.

  TXT RRs are used to hold descriptive text.  The semantics of the text
  depends on the domain where it is found.

RFC 1035 3.4.1:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ADDRESS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ADDRESS         A 32 bit Internet address.

  Hosts that have multiple Internet addresses will have multiple A
  records.

  A records cause no additional section processing.  The RDATA section of
  an A line in a master file is an Internet address expressed as four
  decimal numbers separated by dots without any imbedded spaces (e.g.,
  "10.2.0.52" or "192.0.5.6").

RFC 1035 3.4.2:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ADDRESS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |       PROTOCOL        |                       |
      +--+--+--+--+--+--+--+--+                       |
      |                                               |
      /                   <BIT MAP>                   /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ADDRESS         An 32 bit Internet address

  PROTOCOL        An 8 bit IP protocol number

  <BIT MAP>       A variable length bit map.  The bit map must be a
                  multiple of 8 bits long.

  The WKS record is used to describe the well known services supported by
  a particular protocol on a particular internet address.  The PROTOCOL
  field specifies an IP protocol number, and the bit map has one bit per
  port of the specified protocol.  The first bit corresponds to port 0,
  the second to port 1, etc.  If the bit map does not include a bit for a
  protocol of interest, that bit is assumed zero.  The appropriate values
  and mnemonics for ports and protocols are specified in [RFC-1010].

  For example, if PROTOCOL=TCP (6), the 26th bit corresponds to TCP port

RFC 3596 2.2:
  A 128 bit IPv6 address is encoded in the data portion of an AAAA
  resource record in network byte order (high-order byte first).

RFC 1035 3.3:
  The following RR definitions are expected to occur, at least
  potentially, in all classes.  In particular, NS, SOA, CNAME, and PTR
  will be used in all classes, and have the same format in all classes.
  Because their RDATA format is known, all domain names in the RDATA
  section of these RRs may be compressed.

RFC 3597 3:
  To enable new RR types to be deployed without server changes, name
  servers and resolvers MUST handle RRs of unknown type transparently.
  That is, they must treat the RDATA section of such RRs as
  unstructured binary data, storing and transmitting it without change
  [RFC1123].

  To ensure the correct operation of equality comparison (section 6)
  and of the DNSSEC canonical form (section 7) when an RR type is known
  to some but not all of the servers involved, servers MUST also
  exactly preserve the RDATA of RRs of known type, except for changes
  due to compression or decompression where allowed by section 4 of
  this memo.  In particular, the character case of domain names that
  are not subject to compression MUST be preserved.

RFC 3597 4:
  RRs containing compression pointers in the RDATA part cannot be
  treated transparently, as the compression pointers are only
  meaningful within the context of a DNS message.  Transparently
  copying the RDATA into a new DNS message would cause the compression
  pointers to point at the corresponding location in the new message,
  which now contains unrelated data.  This would cause the compressed
  name to be corrupted.

  To avoid such corruption, servers MUST NOT compress domain names
  embedded in the RDATA of types that are class-specific or not well-
  known.  This requirement was stated in [RFC1123] without defining the
  term "well-known"; it is hereby specified that only the RR types
  defined in [RFC1035] are to be considered "well-known".

  The specifications of a few existing RR types have explicitly allowed
  compression contrary to this specification: [RFC2163] specified that
  compression applies to the PX RR, and [RFC2535] allowed compression
  in SIG RRs and NXT RRs records.  Since this specification disallows
  compression in these cases, it is an update to [RFC2163] (section 4)
  and [RFC2535] (sections 4.1.7 and 5.2).

  Receiving servers MUST decompress domain names in RRs of well-known
  type, and SHOULD also decompress RRs of type RP, AFSDB, RT, SIG, PX,
  NXT, NAPTR, and SRV (although the current specification of the SRV RR
  in [RFC2782] prohibits compression, [RFC2052] mandated it, and some
  servers following that earlier specification are still in use).

  Future specifications for new RR types that contain domain names
  within their RDATA MUST NOT allow the use of name compression for
  those names, and SHOULD explicitly state that the embedded domain
  names MUST NOT be compressed.

  As noted in [RFC1123], the owner name of an RR is always eligible for
  compression.
-/
/-- Decode RDATA of the given format occupying `[s, e)`. Names in the
standard RRs may be compressed (RFC 1035 3.3, RFC 3597 4: the RFC 1035 types
are the "well-known" ones) and their in-line octets count toward RDLENGTH
(RFC 1035 4.1.4). `opq` enables RFC 3597 section 4's recommended legacy
decompression in parsed extension formats. Unknown formats remain opaque
(RFC 3597 sections 2 and 3) in both profiles. -/
def decodeRData (msg : Bytes) (opq : Bool) (tbl : Table) (fmt : RDataFormat) (s e : Nat) :
    Except DecodeError (RData × Table) := do
  let oneName (mk : Name → RData) : Except DecodeError (RData × Table) := do
    let (n, p, tbl) ← decodeName msg tbl e s
    expectEnd p e
    pure (mk n, tbl)
  match fmt with
  | .a =>
    expectEnd (s + 4) e
    pure (.a (bits 32 (be32 msg s)), tbl)
  | .ns => oneName .ns
  | .md => oneName .md
  | .mf => oneName .mf
  | .cname => oneName .cname
  | .mb => oneName .mb
  | .mg => oneName .mg
  | .mr => oneName .mr
  | .ptr => oneName .ptr
  | .soa =>
    let (mname, p, tbl) ← decodeName msg tbl e s
    let (rname, p, tbl) ← decodeName msg tbl e p
    expectEnd (p + 20) e
    pure (.soa mname rname (bits 32 (be32 msg p)) (bits 32 (be32 msg (p + 4)))
      (bits 32 (be32 msg (p + 8))) (bits 32 (be32 msg (p + 12))) (bits 32 (be32 msg (p + 16))),
      tbl)
  | .minfo =>
    let (r, p, tbl) ← decodeName msg tbl e s
    let (em, p, tbl) ← decodeName msg tbl e p
    expectEnd p e
    pure (.minfo r em, tbl)
  | .mx =>
    if s + 2 > e then throw .rdataLengthMismatch
    let (x, p, tbl) ← decodeName msg tbl e (s + 2)
    expectEnd p e
    pure (.mx (bits 16 (be16 msg s)) x, tbl)
  | .hinfo =>
    let (cpu, p) ← decodeCharString msg e s
    let (os, p) ← decodeCharString msg e p
    expectEnd p e
    pure (.hinfo cpu os, tbl)
  | .txt =>
    if s = e then throw .txtWithoutStrings
    let strs ← decodeCharStrings msg e s
    pure (.txt strs, tbl)
  | .wks =>
    if s + 5 > e then throw .rdataLengthMismatch
    pure (.wks (bits 32 (be32 msg s)) (bits 8 (octet msg (s + 4))) (slice msg (s + 5) (e - (s + 5))),
      tbl)
  | .aaaa =>
    expectEnd (s + 16) e
    pure (.aaaa (bits 128 (beNat (slice msg s 16))), tbl)
  | .null => pure (.null (slice msg s (e - s)), tbl)
  | .unknown => pure (.unknown (slice msg s (e - s)), tbl)
  | fmt => decodeExtension msg opq tbl fmt s e

/- RFC text (verbatim):
RFC 6891 6.1.2:
  An OPT RR has a fixed part and a variable set of options expressed as
  {attribute, value} pairs.  The fixed part holds some DNS metadata,
  and also a small collection of basic extension elements that we
  expect to be so popular that it would be a waste of wire space to
  encode them as {attribute, value} pairs.

  The fixed part of an OPT RR is structured as follows:

      +------------+--------------+------------------------------+
      | Field Name | Field Type   | Description                  |
      +------------+--------------+------------------------------+
      | NAME       | domain name  | MUST be 0 (root domain)      |
      | TYPE       | u_int16_t    | OPT (41)                     |
      | CLASS      | u_int16_t    | requestor's UDP payload size |
      | TTL        | u_int32_t    | extended RCODE and flags     |
      | RDLEN      | u_int16_t    | length of all RDATA          |
      | RDATA      | octet stream | {attribute,value} pairs      |
      +------------+--------------+------------------------------+

                              OPT RR Format
  The variable part of an OPT RR may contain zero or more options in
  the RDATA.  Each option MUST be treated as a bit field.  Each option
  is encoded as:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |                          OPTION-CODE                          |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: |                         OPTION-LENGTH                         |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   4: |                                                               |
      /                          OPTION-DATA                          /
      /                                                               /
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  OPTION-CODE
     Assigned by the Expert Review process as defined by the DNSEXT
     working group and the IESG.

  OPTION-LENGTH
     Size (in octets) of OPTION-DATA.

  OPTION-DATA
     Varies per OPTION-CODE.  MUST be treated as a bit field.

  The order of appearance of option tuples is not defined.  If one
  option modifies the behaviour of another or multiple options are
  related to one another in some way, they have the same effect
  regardless of ordering in the RDATA wire encoding.

  Any OPTION-CODE values not understood by a responder or requestor
  MUST be ignored.  Specifications of such options might wish to
  include some kind of signaled acknowledgement.  For example, an
  option specification might say that if a responder sees and supports
  option XYZ, it MUST include option XYZ in its response.
-/
/-- EDNS options filling `[p, limit)` exactly (RFC 6891 6.1.2). -/
def decodeOptions (msg : Bytes) (limit p : Nat) : Except DecodeError (List EdnsOption) :=
  if _h : p < limit then
    if p + 4 + be16 msg (p + 2) ≤ limit then
      match decodeOptions msg limit (p + 4 + be16 msg (p + 2)) with
      | .ok rest =>
        .ok ({ code := bits 16 (be16 msg p), data := slice msg (p + 4) (be16 msg (p + 2)) } :: rest)
      | .error err => .error err
    else .error .optionPastEnd
  else .ok []
termination_by limit - p
decreasing_by omega

/- RFC text (verbatim):
RFC 1035 4.1.3:
  The answer, authority, and additional sections all share the same
  format: a variable number of resource records, where the number of
  records is specified in the corresponding count field in the header.
  Each resource record has the following format:
                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                                               /
      /                      NAME                     /
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     CLASS                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TTL                      |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                   RDLENGTH                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--|
      /                     RDATA                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  NAME            a domain name to which this resource record pertains.

  TYPE            two octets containing one of the RR type codes.  This
                  field specifies the meaning of the data in the RDATA
                  field.

  CLASS           two octets which specify the class of the data in the
                  RDATA field.

  TTL             a 32 bit unsigned integer that specifies the time
                  interval (in seconds) that the resource record may be
                  cached before it should be discarded.  Zero values are
                  interpreted to mean that the RR can only be used for the
                  transaction in progress, and should not be cached.

  RDLENGTH        an unsigned 16 bit integer that specifies the length in
                  octets of the RDATA field.

  RDATA           a variable length string of octets that describes the
                  resource.  The format of this information varies
                  according to the TYPE and CLASS of the resource record.
                  For example, the if the TYPE is A and the CLASS is IN,
                  the RDATA field is a 4 octet ARPA Internet address.

RFC 6891 6.1.2:
  An OPT RR has a fixed part and a variable set of options expressed as
  {attribute, value} pairs.  The fixed part holds some DNS metadata,
  and also a small collection of basic extension elements that we
  expect to be so popular that it would be a waste of wire space to
  encode them as {attribute, value} pairs.

  The fixed part of an OPT RR is structured as follows:

      +------------+--------------+------------------------------+
      | Field Name | Field Type   | Description                  |
      +------------+--------------+------------------------------+
      | NAME       | domain name  | MUST be 0 (root domain)      |
      | TYPE       | u_int16_t    | OPT (41)                     |
      | CLASS      | u_int16_t    | requestor's UDP payload size |
      | TTL        | u_int32_t    | extended RCODE and flags     |
      | RDLEN      | u_int16_t    | length of all RDATA          |
      | RDATA      | octet stream | {attribute,value} pairs      |
      +------------+--------------+------------------------------+

                              OPT RR Format
  The variable part of an OPT RR may contain zero or more options in
  the RDATA.  Each option MUST be treated as a bit field.  Each option
  is encoded as:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |                          OPTION-CODE                          |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: |                         OPTION-LENGTH                         |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   4: |                                                               |
      /                          OPTION-DATA                          /
      /                                                               /
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  OPTION-CODE
     Assigned by the Expert Review process as defined by the DNSEXT
     working group and the IESG.

  OPTION-LENGTH
     Size (in octets) of OPTION-DATA.

  OPTION-DATA
     Varies per OPTION-CODE.  MUST be treated as a bit field.

  The order of appearance of option tuples is not defined.  If one
  option modifies the behaviour of another or multiple options are
  related to one another in some way, they have the same effect
  regardless of ordering in the RDATA wire encoding.

  Any OPTION-CODE values not understood by a responder or requestor
  MUST be ignored.  Specifications of such options might wish to
  include some kind of signaled acknowledgement.  For example, an
  option specification might say that if a responder sees and supports
  option XYZ, it MUST include option XYZ in its response.

RFC 6891 6.1.3:
  The extended RCODE and flags, which OPT stores in the RR Time to Live
  (TTL) field, are structured as follows:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |         EXTENDED-RCODE        |            VERSION            |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: | DO|                           Z                               |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  EXTENDED-RCODE
     Forms the upper 8 bits of extended 12-bit RCODE (together with the
     4 bits defined in [RFC1035].  Note that EXTENDED-RCODE value 0
     indicates that an unextended RCODE is in use (values 0 through
     15).

  VERSION
     Indicates the implementation level of the setter.  Full
     conformance with this specification is indicated by version '0'.
     Requestors are encouraged to set this to the lowest implemented
     level capable of expressing a transaction, to minimise the
     responder and network load of discovering the greatest common
     implementation level between requestor and responder.  A
     requestor's version numbering strategy MAY ideally be a run-time
     configuration option.
     If a responder does not implement the VERSION level of the
     request, then it MUST respond with RCODE=BADVERS.  All responses
     MUST be limited in format to the VERSION level of the request, but
     the VERSION of each response SHOULD be the highest implementation
     level of the responder.  In this way, a requestor will learn the
     implementation level of a responder as a side effect of every
     response, including error responses and including RCODE=BADVERS.
-/
/-- One resource record or OPT pseudo-RR at `pos` (RFC 1035 4.1.3,
RFC 6891 6.1.2-6.1.4). -/
def decodeRecord (msg : Bytes) (opq : Bool) (tbl : Table) (pos : Nat) :
    Except DecodeError (AdditionalRecord × Nat × Table) := do
  let (n, e, tbl) ← decodeName msg tbl msg.length pos
  if e + 10 > msg.length then throw .recordTruncated
  let type := be16 msg e
  let cls := be16 msg (e + 2)
  let ttl := be32 msg (e + 4)
  let s := e + 10
  let rend := s + be16 msg (e + 8)
  if rend > msg.length then throw .rdataPastEnd
  if type = RRType.opt then
    if octet msg pos ≠ 0 then throw .optNameNotRoot
    let options ← decodeOptions msg rend s
    pure (.opt { udpPayloadSize := bits 16 cls
                 extendedRcode := bits 8 (ttl / 2 ^ 24)
                 version := bits 8 (ttl / 2 ^ 16)
                 dnssecOk := ttl / 2 ^ 15 % 2 == 1
                 z := bits 15 ttl
                 options := options }, rend, tbl)
  else
    -- RFC 1035 3.2.3 and 3.2.5 define QTYPE and QCLASS codes for questions
    -- but give receivers no rule to reject them in an RR, and records
    -- defined elsewhere carry CLASS 255 (TSIG, SIG(0), named by
    -- RFC 6891 6.1.1). They decode; `SenderRules` restricts what is sent.
    let (rd, tbl) ← decodeRData msg opq tbl (rdataFormat type cls) s rend
    pure (.rr { name := n, type := bits 16 type, rclass := bits 16 cls,
                ttlRaw := bits 32 ttl, rdata := rd }, rend, tbl)

/- RFC text (verbatim):
RFC 1035 4.1.3:
  The answer, authority, and additional sections all share the same
  format: a variable number of resource records, where the number of
  records is specified in the corresponding count field in the header.
  Each resource record has the following format:
                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                                               /
      /                      NAME                     /
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     CLASS                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TTL                      |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                   RDLENGTH                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--|
      /                     RDATA                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  NAME            a domain name to which this resource record pertains.

  TYPE            two octets containing one of the RR type codes.  This
                  field specifies the meaning of the data in the RDATA
                  field.

  CLASS           two octets which specify the class of the data in the
                  RDATA field.

  TTL             a 32 bit unsigned integer that specifies the time
                  interval (in seconds) that the resource record may be
                  cached before it should be discarded.  Zero values are
                  interpreted to mean that the RR can only be used for the
                  transaction in progress, and should not be cached.

  RDLENGTH        an unsigned 16 bit integer that specifies the length in
                  octets of the RDATA field.

  RDATA           a variable length string of octets that describes the
                  resource.  The format of this information varies
                  according to the TYPE and CLASS of the resource record.
                  For example, the if the TYPE is A and the CLASS is IN,
                  the RDATA field is a 4 octet ARPA Internet address.

RFC 1035 4.1.1:
  ANCOUNT         an unsigned 16 bit integer specifying the number of
                  resource records in the answer section.
-/
def decodeRecords (msg : Bytes) (opq : Bool) : Nat → Table → Nat →
    Except DecodeError (List AdditionalRecord × Nat × Table)
  | 0, tbl, pos => pure ([], pos, tbl)
  | k + 1, tbl, pos => do
    let (r, pos, tbl) ← decodeRecord msg opq tbl pos
    let (rs, pos, tbl) ← decodeRecords msg opq k tbl pos
    pure (r :: rs, pos, tbl)

/- RFC text (verbatim):
RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.
-/
/-- Answer and authority entries must be ordinary RRs. -/
def plainRRs : List AdditionalRecord → Except DecodeError (List RR)
  | [] => pure []
  | .rr r :: rest => do pure (r :: (← plainRRs rest))
  | .opt _ :: _ => throw .optOutsideAdditional

/- RFC text (verbatim):
RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.
-/
def optCount (rs : List AdditionalRecord) : Nat :=
  (rs.filter fun | .opt _ => true | .rr _ => false).length

/- RFC text (verbatim):
RFC 1035 4.1.1:
  The header contains the following fields:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      ID                       |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |QR|   Opcode  |AA|TC|RD|RA|   Z    |   RCODE   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    QDCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ANCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    NSCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ARCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ID              A 16 bit identifier assigned by the program that
                  generates any kind of query.  This identifier is copied
                  the corresponding reply and can be used by the requester
                  to match up replies to outstanding queries.

  QR              A one bit field that specifies whether this message is a
                  query (0), or a response (1).

  OPCODE          A four bit field that specifies kind of query in this
                  message.  This value is set by the originator of a query
                  and copied into the response.  The values are:

                  0               a standard query (QUERY)

                  1               an inverse query (IQUERY)

                  2               a server status request (STATUS)

                  3-15            reserved for future use

  AA              Authoritative Answer - this bit is valid in responses,
                  and specifies that the responding name server is an
                  authority for the domain name in question section.

                  Note that the contents of the answer section may have
                  multiple owner names because of aliases.  The AA bit
                  corresponds to the name which matches the query name, or
                  the first owner name in the answer section.

  TC              TrunCation - specifies that this message was truncated
                  due to length greater than that permitted on the
                  transmission channel.

  RD              Recursion Desired - this bit may be set in a query and
                  is copied into the response.  If RD is set, it directs
                  the name server to pursue the query recursively.
                  Recursive query support is optional.

  RA              Recursion Available - this be is set or cleared in a
                  response, and denotes whether recursive query support is
                  available in the name server.

  Z               Reserved for future use.  Must be zero in all queries
                  and responses.

  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.

                  3               Name Error - Meaningful only for
                                  responses from an authoritative name
                                  server, this code signifies that the
                                  domain name referenced in the query does
                                  not exist.

                  4               Not Implemented - The name server does
                                  not support the requested kind of query.

                  5               Refused - The name server refuses to
                                  perform the specified operation for
                                  policy reasons.  For example, a name
                                  server may not wish to provide the
                                  information to the particular requester,
                                  or a name server may not wish to perform
                                  a particular operation (e.g., zone
                                  transfer) for particular data.

                  6-15            Reserved for future use.

  QDCOUNT         an unsigned 16 bit integer specifying the number of
                  entries in the question section.

  ANCOUNT         an unsigned 16 bit integer specifying the number of
                  resource records in the answer section.

  NSCOUNT         an unsigned 16 bit integer specifying the number of name
                  server resource records in the authority records
                  section.

  ARCOUNT         an unsigned 16 bit integer specifying the number of
                  resource records in the additional records section.
-/
/-- The header fields from octets 2 and 3 (RFC 1035 4.1.1). -/
def decodeHeader (msg : Bytes) : Header :=
  let b2 := octet msg 2
  let b3 := octet msg 3
  { id := bits 16 (be16 msg 0)
    qr := b2 / 128 % 2 == 1
    opcode := bits 4 (b2 / 8)
    aa := b2 / 4 % 2 == 1
    tc := b2 / 2 % 2 == 1
    rd := b2 % 2 == 1
    ra := b3 / 128 % 2 == 1
    z := bits 3 (b3 / 16)
    rcode := bits 4 b3 }

/- RFC text (verbatim):
RFC 1035 4.1:
  All communications inside of the domain protocol are carried in a single
  format called a message.  The top level format of message is divided
  into 5 sections (some of which are empty in certain cases) shown below:

      +---------------------+
      |        Header       |
      +---------------------+
      |       Question      | the question for the name server
      +---------------------+
      |        Answer       | RRs answering the question
      +---------------------+
      |      Authority      | RRs pointing toward an authority
      +---------------------+
      |      Additional     | RRs holding additional information
      +---------------------+

  The header section is always present.  The header includes fields that
  specify which of the remaining sections are present, and also specify
  whether the message is a query or a response, a standard query or some
  other opcode, etc.

  The names of the sections after the header are derived from their use in
  standard queries.  The question section contains fields that describe a
  question to a name server.  These fields are a query type (QTYPE), a
  query class (QCLASS), and a query domain name (QNAME).  The last three
  sections have the same format: a possibly empty list of concatenated
  resource records (RRs).  The answer section contains RRs that answer the
  question; the authority section contains RRs that point toward an
  authoritative name server; the additional records section contains RRs
  which relate to the query, but are not strictly answers for the
  question.

RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.
-/
/-- The DNS message format: header, QDCOUNT questions, ANCOUNT answer RRs,
NSCOUNT authority RRs, ARCOUNT additional entries, nothing after
(RFC 1035 4.1; RFC 6891 6.1.1). `opq` chooses the table of prior
occurrences are exact in both modes. `opq` enables legacy reception
(true, `decodeLenient`), while false (`decode`) prohibits compressed
extension RDATA for outgoing messages (RFC 3597 section 4). -/
def decodeWith (opq : Bool) (msg : Bytes) : Except DecodeError Message := do
  if msg.length < 12 then throw .headerTooShort
  let (qs, p, tbl) ← decodeQuestions msg (be16 msg 4) [] 12
  let (an, p, tbl) ← decodeRecords msg opq (be16 msg 6) tbl p
  let an ← plainRRs an
  let (ns, p, tbl) ← decodeRecords msg opq (be16 msg 8) tbl p
  let ns ← plainRRs ns
  let (ar, p, _) ← decodeRecords msg opq (be16 msg 10) tbl p
  if optCount ar > 1 then throw .multipleOpt
  if p ≠ msg.length then throw .trailingOctets
  pure { header := decodeHeader msg, question := qs, answer := an, authority := ns,
         additional := ar }

/- RFC text (verbatim):
RFC 1035 4.1:
  All communications inside of the domain protocol are carried in a single
  format called a message.  The top level format of message is divided
  into 5 sections (some of which are empty in certain cases) shown below:

      +---------------------+
      |        Header       |
      +---------------------+
      |       Question      | the question for the name server
      +---------------------+
      |        Answer       | RRs answering the question
      +---------------------+
      |      Authority      | RRs pointing toward an authority
      +---------------------+
      |      Additional     | RRs holding additional information
      +---------------------+

  The header section is always present.  The header includes fields that
  specify which of the remaining sections are present, and also specify
  whether the message is a query or a response, a standard query or some
  other opcode, etc.

  The names of the sections after the header are derived from their use in
  standard queries.  The question section contains fields that describe a
  question to a name server.  These fields are a query type (QTYPE), a
  query class (QCLASS), and a query domain name (QNAME).  The last three
  sections have the same format: a possibly empty list of concatenated
  resource records (RRs).  The answer section contains RRs that answer the
  question; the authority section contains RRs that point toward an
  authoritative name server; the additional records section contains RRs
  which relate to the query, but are not strictly answers for the
  question.

RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.

RFC 3597 4:
  RRs containing compression pointers in the RDATA part cannot be
  treated transparently, as the compression pointers are only
  meaningful within the context of a DNS message.  Transparently
  copying the RDATA into a new DNS message would cause the compression
  pointers to point at the corresponding location in the new message,
  which now contains unrelated data.  This would cause the compressed
  name to be corrupted.

  To avoid such corruption, servers MUST NOT compress domain names
  embedded in the RDATA of types that are class-specific or not well-
  known.  This requirement was stated in [RFC1123] without defining the
  term "well-known"; it is hereby specified that only the RR types
  defined in [RFC1035] are to be considered "well-known".

  The specifications of a few existing RR types have explicitly allowed
  compression contrary to this specification: [RFC2163] specified that
  compression applies to the PX RR, and [RFC2535] allowed compression
  in SIG RRs and NXT RRs records.  Since this specification disallows
  compression in these cases, it is an update to [RFC2163] (section 4)
  and [RFC2535] (sections 4.1.7 and 5.2).

  Receiving servers MUST decompress domain names in RRs of well-known
  type, and SHOULD also decompress RRs of type RP, AFSDB, RT, SIG, PX,
  NXT, NAPTR, and SRV (although the current specification of the SRV RR
  in [RFC2782] prohibits compression, [RFC2052] mandated it, and some
  servers following that earlier specification are still in use).

  Future specifications for new RR types that contain domain names
  within their RDATA MUST NOT allow the use of name compression for
  those names, and SHOULD explicitly state that the embedded domain
  names MUST NOT be compressed.

  As noted in [RFC1123], the owner name of an RR is always eligible for
  compression.
-/
/-- The DNS message format: pointers target only name occurrences written by
name fields of the formats this scope defines (RFC 1035 4.1.4, RFC 3597 3
and 4). -/
def decode (msg : Bytes) : Except DecodeError Message := decodeWith false msg

/- RFC text (verbatim):
RFC 3597 4:
  RRs containing compression pointers in the RDATA part cannot be
  treated transparently, as the compression pointers are only
  meaningful within the context of a DNS message.  Transparently
  copying the RDATA into a new DNS message would cause the compression
  pointers to point at the corresponding location in the new message,
  which now contains unrelated data.  This would cause the compressed
  name to be corrupted.

  To avoid such corruption, servers MUST NOT compress domain names
  embedded in the RDATA of types that are class-specific or not well-
  known.  This requirement was stated in [RFC1123] without defining the
  term "well-known"; it is hereby specified that only the RR types
  defined in [RFC1035] are to be considered "well-known".

  The specifications of a few existing RR types have explicitly allowed
  compression contrary to this specification: [RFC2163] specified that
  compression applies to the PX RR, and [RFC2535] allowed compression
  in SIG RRs and NXT RRs records.  Since this specification disallows
  compression in these cases, it is an update to [RFC2163] (section 4)
  and [RFC2535] (sections 4.1.7 and 5.2).

  Receiving servers MUST decompress domain names in RRs of well-known
  type, and SHOULD also decompress RRs of type RP, AFSDB, RT, SIG, PX,
  NXT, NAPTR, and SRV (although the current specification of the SRV RR
  in [RFC2782] prohibits compression, [RFC2052] mandated it, and some
  servers following that earlier specification are still in use).

  Future specifications for new RR types that contain domain names
  within their RDATA MUST NOT allow the use of name compression for
  those names, and SHOULD explicitly state that the embedded domain
  names MUST NOT be compressed.

  As noted in [RFC1123], the owner name of an RR is always eligible for
  compression.
-/
/-- RFC 3597 section 4 recommended receiver: accepts legacy compressed
RP, AFSDB, RT, SIG, PX, NXT, NAPTR and SRV, expanding their names.
Pointer targets still come only from actual parsed name fields. -/
def decodeLenient (msg : Bytes) : Except DecodeError Message := decodeWith true msg

/- RFC text (verbatim):
RFC 1035 4.1:
  All communications inside of the domain protocol are carried in a single
  format called a message.  The top level format of message is divided
  into 5 sections (some of which are empty in certain cases) shown below:

      +---------------------+
      |        Header       |
      +---------------------+
      |       Question      | the question for the name server
      +---------------------+
      |        Answer       | RRs answering the question
      +---------------------+
      |      Authority      | RRs pointing toward an authority
      +---------------------+
      |      Additional     | RRs holding additional information
      +---------------------+

  The header section is always present.  The header includes fields that
  specify which of the remaining sections are present, and also specify
  whether the message is a query or a response, a standard query or some
  other opcode, etc.

  The names of the sections after the header are derived from their use in
  standard queries.  The question section contains fields that describe a
  question to a name server.  These fields are a query type (QTYPE), a
  query class (QCLASS), and a query domain name (QNAME).  The last three
  sections have the same format: a possibly empty list of concatenated
  resource records (RRs).  The answer section contains RRs that answer the
  question; the authority section contains RRs that point toward an
  authoritative name server; the additional records section contains RRs
  which relate to the query, but are not strictly answers for the
  question.
-/
/-- Membership in the declared wire grammar (RFC 1035 4.1). This is
decodability, not sender compliance or validation of opaque external RDATA
schemas; see the scope discussion above. -/
def Valid (msg : Bytes) : Prop := ∃ m, decode msg = .ok m

/- RFC text (verbatim):
RFC 3597 4:
  RRs containing compression pointers in the RDATA part cannot be
  treated transparently, as the compression pointers are only
  meaningful within the context of a DNS message.  Transparently
  copying the RDATA into a new DNS message would cause the compression
  pointers to point at the corresponding location in the new message,
  which now contains unrelated data.  This would cause the compressed
  name to be corrupted.

  To avoid such corruption, servers MUST NOT compress domain names
  embedded in the RDATA of types that are class-specific or not well-
  known.  This requirement was stated in [RFC1123] without defining the
  term "well-known"; it is hereby specified that only the RR types
  defined in [RFC1035] are to be considered "well-known".

  The specifications of a few existing RR types have explicitly allowed
  compression contrary to this specification: [RFC2163] specified that
  compression applies to the PX RR, and [RFC2535] allowed compression
  in SIG RRs and NXT RRs records.  Since this specification disallows
  compression in these cases, it is an update to [RFC2163] (section 4)
  and [RFC2535] (sections 4.1.7 and 5.2).

  Receiving servers MUST decompress domain names in RRs of well-known
  type, and SHOULD also decompress RRs of type RP, AFSDB, RT, SIG, PX,
  NXT, NAPTR, and SRV (although the current specification of the SRV RR
  in [RFC2782] prohibits compression, [RFC2052] mandated it, and some
  servers following that earlier specification are still in use).

  Future specifications for new RR types that contain domain names
  within their RDATA MUST NOT allow the use of name compression for
  those names, and SHOULD explicitly state that the embedded domain
  names MUST NOT be compressed.

  As noted in [RFC1123], the owner name of an RR is always eligible for
  compression.
-/
/-- The receiver profile. `opq = true` is the RFC 3597 section 4 recommended
choice; false declines that SHOULD but still decompresses all RFC 1035
well-known types. Neither profile invents names inside unknown data. -/
def ReceiverDecodes (opq : Bool) (msg : Bytes) (res : Except DecodeError Message) : Prop :=
  res = decodeWith opq msg

/- RFC text (verbatim):
RFC 3597 4:
  RRs containing compression pointers in the RDATA part cannot be
  treated transparently, as the compression pointers are only
  meaningful within the context of a DNS message.  Transparently
  copying the RDATA into a new DNS message would cause the compression
  pointers to point at the corresponding location in the new message,
  which now contains unrelated data.  This would cause the compressed
  name to be corrupted.

  To avoid such corruption, servers MUST NOT compress domain names
  embedded in the RDATA of types that are class-specific or not well-
  known.  This requirement was stated in [RFC1123] without defining the
  term "well-known"; it is hereby specified that only the RR types
  defined in [RFC1035] are to be considered "well-known".

  The specifications of a few existing RR types have explicitly allowed
  compression contrary to this specification: [RFC2163] specified that
  compression applies to the PX RR, and [RFC2535] allowed compression
  in SIG RRs and NXT RRs records.  Since this specification disallows
  compression in these cases, it is an update to [RFC2163] (section 4)
  and [RFC2535] (sections 4.1.7 and 5.2).

  Receiving servers MUST decompress domain names in RRs of well-known
  type, and SHOULD also decompress RRs of type RP, AFSDB, RT, SIG, PX,
  NXT, NAPTR, and SRV (although the current specification of the SRV RR
  in [RFC2782] prohibits compression, [RFC2052] mandated it, and some
  servers following that earlier specification are still in use).

  Future specifications for new RR types that contain domain names
  within their RDATA MUST NOT allow the use of name compression for
  those names, and SHOULD explicitly state that the embedded domain
  names MUST NOT be compressed.

  As noted in [RFC1123], the owner name of an RR is always eligible for
  compression.
-/
/-- The recommended legacy receiver profile (RFC 3597 section 4). -/
def ReceiverDecompressionRecommended (opq : Bool) : Prop := opq = true

/-! ## Meaning of fields -/

/- RFC text (verbatim):
RFC 6891 6.2.3:
  The requestor's UDP payload size (encoded in the RR CLASS field) is
  the number of octets of the largest UDP payload that can be
  reassembled and delivered in the requestor's network stack.  Note
  that path MTU, with or without fragmentation, could be smaller than
  this.

  Values lower than 512 MUST be treated as equal to 512.

  The requestor SHOULD place a value in this field that it can actually
  receive.  For example, if a requestor sits behind a firewall that
  will block fragmented IP packets, a requestor SHOULD NOT choose a
  value that will cause fragmentation.  Doing so will prevent large
  responses from being received and can cause fallback to occur.  This
  knowledge may be auto-detected by the implementation or provided by a
  human administrator.

  Note that a 512-octet UDP payload requires a 576-octet IP reassembly
  buffer.  Choosing between 1280 and 1410 bytes for IP (v4 or v6) over
  Ethernet would be reasonable.

  Where fragmentation is not a concern, use of bigger values SHOULD be
  considered by implementers.  Implementations SHOULD use their largest
  configured or implemented values as a starting point in an EDNS
  transaction in the absence of previous knowledge about the
  destination server.

  Choosing a very large value will guarantee fragmentation at the IP
  layer, and may prevent answers from being received due to loss of a
  single fragment or to misconfigured firewalls.

  The requestor's maximum payload size can change over time.  It MUST
  NOT be cached for use beyond the transaction in which it is
  advertised.

RFC 6891 6.2.5:
  Due to transaction overhead, it is not recommended to advertise an
  architectural limit as a maximum UDP payload size.  Even on system
  stacks capable of reassembling 64 KB datagrams, memory usage at low
  levels in the system will be a concern.  A good compromise may be the
  use of an EDNS maximum payload size of 4096 octets as a starting
  point.

  A requestor MAY choose to implement a fallback to smaller advertised
  sizes to work around firewall or other network limitations.  A
  requestor SHOULD choose to use a fallback mechanism that begins with
  a large size, such as 4096.  If that fails, a fallback around the
  range of 1280-1410 bytes SHOULD be tried, as it has a reasonable
  chance to fit within a single Ethernet frame.  Failing that, a
  requestor MAY choose a 512-byte packet, which with large answers may
  cause a TCP retry.

  Values of less than 512 bytes MUST be treated as equal to 512 bytes.
-/
/-- RFC 6891 6.2.3, 6.2.5: payload sizes below 512 are treated as 512. -/
def Opt.payloadSize (o : Opt) : Nat := max 512 o.udpPayloadSize.val

/- RFC text (verbatim):
RFC 6891 6.1.2:
  An OPT RR has a fixed part and a variable set of options expressed as
  {attribute, value} pairs.  The fixed part holds some DNS metadata,
  and also a small collection of basic extension elements that we
  expect to be so popular that it would be a waste of wire space to
  encode them as {attribute, value} pairs.

  The fixed part of an OPT RR is structured as follows:

      +------------+--------------+------------------------------+
      | Field Name | Field Type   | Description                  |
      +------------+--------------+------------------------------+
      | NAME       | domain name  | MUST be 0 (root domain)      |
      | TYPE       | u_int16_t    | OPT (41)                     |
      | CLASS      | u_int16_t    | requestor's UDP payload size |
      | TTL        | u_int32_t    | extended RCODE and flags     |
      | RDLEN      | u_int16_t    | length of all RDATA          |
      | RDATA      | octet stream | {attribute,value} pairs      |
      +------------+--------------+------------------------------+

                              OPT RR Format
  The variable part of an OPT RR may contain zero or more options in
  the RDATA.  Each option MUST be treated as a bit field.  Each option
  is encoded as:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |                          OPTION-CODE                          |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: |                         OPTION-LENGTH                         |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   4: |                                                               |
      /                          OPTION-DATA                          /
      /                                                               /
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  OPTION-CODE
     Assigned by the Expert Review process as defined by the DNSEXT
     working group and the IESG.

  OPTION-LENGTH
     Size (in octets) of OPTION-DATA.

  OPTION-DATA
     Varies per OPTION-CODE.  MUST be treated as a bit field.

  The order of appearance of option tuples is not defined.  If one
  option modifies the behaviour of another or multiple options are
  related to one another in some way, they have the same effect
  regardless of ordering in the RDATA wire encoding.

  Any OPTION-CODE values not understood by a responder or requestor
  MUST be ignored.  Specifications of such options might wish to
  include some kind of signaled acknowledgement.  For example, an
  option specification might say that if a responder sees and supports
  option XYZ, it MUST include option XYZ in its response.
-/
/-- RFC 6891 6.1.2: option codes not understood MUST be ignored. Given the
codes an agent understands, the options that may affect it. Order carries no
meaning: processing must give the same result for any permutation. -/
def Opt.understood (o : Opt) (known : Nat → Bool) : List EdnsOption :=
  o.options.filter fun op => known op.code.val

/- RFC text (verbatim):
RFC 6891 6.1.2:
  The order of appearance of option tuples is not defined.  If one
  option modifies the behaviour of another or multiple options are
  related to one another in some way, they have the same effect
  regardless of ordering in the RDATA wire encoding.
-/
/-- RFC 6891 6.1.2: "The order of appearance of option tuples is not
defined": two OPT records that differ only in option order mean the same. -/
def Opt.SameMeaning (o o' : Opt) : Prop :=
  o.payloadSize = o'.payloadSize ∧ o.extendedRcode = o'.extendedRcode ∧
  o.version = o'.version ∧ o.dnssecOk = o'.dnssecOk ∧ o.options.Perm o'.options

/- RFC text (verbatim):
RFC 1035 3.4.2:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ADDRESS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |       PROTOCOL        |                       |
      +--+--+--+--+--+--+--+--+                       |
      |                                               |
      /                   <BIT MAP>                   /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ADDRESS         An 32 bit Internet address

  PROTOCOL        An 8 bit IP protocol number

  <BIT MAP>       A variable length bit map.  The bit map must be a
                  multiple of 8 bits long.

  The WKS record is used to describe the well known services supported by
  a particular protocol on a particular internet address.  The PROTOCOL
  field specifies an IP protocol number, and the bit map has one bit per
  port of the specified protocol.  The first bit corresponds to port 0,
  the second to port 1, etc.  If the bit map does not include a bit for a
  protocol of interest, that bit is assumed zero.  The appropriate values
  and mnemonics for ports and protocols are specified in [RFC-1010].

  For example, if PROTOCOL=TCP (6), the 26th bit corresponds to TCP port
-/
/-- RFC 1035 3.4.2: bit `port` of the map (bit 0 is the high bit of the first
octet); bits beyond the map are zero. -/
def wksServes (bitmap : Bytes) (port : Nat) : Bool :=
  (octet bitmap (port / 8) / 2 ^ (7 - port % 8)) % 2 == 1 && decide (port / 8 < bitmap.length)

/- RFC text (verbatim):
RFC 1035 3.3.13:
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                     MNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      /                     RNAME                     /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    SERIAL                     |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    REFRESH                    |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     RETRY                     |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    EXPIRE                     |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    MINIMUM                    |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  MNAME           The <domain-name> of the name server that was the
                  original or primary source of data for this zone.

  RNAME           A <domain-name> which specifies the mailbox of the
                  person responsible for this zone.

  SERIAL          The unsigned 32 bit version number of the original copy
                  of the zone.  Zone transfers preserve this value.  This
                  value wraps and should be compared using sequence space
                  arithmetic.

  REFRESH         A 32 bit time interval before the zone should be
                  refreshed.

  RETRY           A 32 bit time interval that should elapse before a
                  failed refresh should be retried.

  EXPIRE          A 32 bit time value that specifies the upper limit on
                  the time interval that can elapse before the zone is no
                  longer authoritative.

  MINIMUM         The unsigned 32 bit minimum TTL field that should be
                  exported with any RR from this zone.

  SOA records cause no additional section processing.

  All times are in units of seconds.

  Most of these fields are pertinent only for name server maintenance
  operations.  However, MINIMUM is used in all query operations that
  retrieve RRs from a zone.  Whenever a RR is sent in a response to a
  query, the TTL field is set to the maximum of the TTL field from the RR
  and the MINIMUM field in the appropriate SOA.  Thus MINIMUM is a lower
  bound on the TTL field for all RRs in a zone.  Note that this use of
  MINIMUM should occur when the RRs are copied into the response and not
  when the zone is loaded from a master file or via a zone transfer.  The
  reason for this provison is to allow future dynamic update facilities to
  change the SOA RR with known semantics.
-/
/-- RFC 1035 3.3.13 (sequence space arithmetic for SERIAL): `s1` is before
`s2`. -/
def serialLt (s1 s2 : Fin (2 ^ 32)) : Prop :=
  (s1.val < s2.val ∧ s2.val - s1.val < 2 ^ 31) ∨ (s1.val > s2.val ∧ s1.val - s2.val > 2 ^ 31)

/- RFC text (verbatim):
RFC 1035 3.5:
  The Internet uses a special domain to support gateway location and
  Internet address to host mapping.  Other classes may employ a similar
  strategy in other domains.  The intent of this domain is to provide a
  guaranteed method to perform host address to host name mapping, and to
  facilitate queries to locate all gateways on a particular network in the
  Internet.

  Note that both of these services are similar to functions that could be
  performed by inverse queries; the difference is that this part of the
  domain name space is structured according to address, and hence can
  guarantee that the appropriate data can be located without an exhaustive
  search of the domain space.

  The domain begins at IN-ADDR.ARPA and has a substructure which follows
  the Internet addressing structure.

  Domain names in the IN-ADDR.ARPA domain are defined to have up to four
  labels in addition to the IN-ADDR.ARPA suffix.  Each label represents
  one octet of an Internet address, and is expressed as a character string
  for a decimal value in the range 0-255 (with leading zeros omitted
  except in the case of a zero octet which is represented by a single
  zero).

  Host addresses are represented by domain names that have all four labels
  specified.  Thus data for Internet address 10.2.0.52 is located at
  domain name 52.0.2.10.IN-ADDR.ARPA.  The reversal, though awkward to
  read, allows zones to be delegated which are exactly one network of
  address space.  For example, 10.IN-ADDR.ARPA can be a zone containing
  data for the ARPANET, while 26.IN-ADDR.ARPA can be a separate zone for
  MILNET.  Address nodes are used to hold pointers to primary host names
  in the normal domain space.

  Network numbers correspond to some non-terminal nodes at various depths
  in the IN-ADDR.ARPA domain, since Internet network numbers are either 1,
  2, or 3 octets.  Network nodes are used to hold pointers to the primary
  host names of gateways attached to that network.  Since a gateway is, by
  definition, on more than one network, it will typically have two or more
  network nodes which point at it.  Gateways will also have host level
  pointers at their fully qualified addresses.

  Both the gateway pointers at network nodes and the normal host pointers
  at full address nodes use the PTR RR to point back to the primary domain
  names of the corresponding hosts.

  For example, the IN-ADDR.ARPA domain will contain information about the
  ISI gateway between net 10 and 26, an MIT gateway from net 10 to MIT's
  net 18, and hosts A.ISI.EDU and MULTICS.MIT.EDU.  Assuming that ISI
  gateway has addresses 10.2.0.22 and 26.0.0.103, and a name MILNET-
  GW.ISI.EDU, and the MIT gateway has addresses 10.0.0.77 and 18.10.0.4
  and a name GW.LCS.MIT.EDU, the domain database would contain:

      10.IN-ADDR.ARPA.           PTR MILNET-GW.ISI.EDU.
      10.IN-ADDR.ARPA.           PTR GW.LCS.MIT.EDU.
      18.IN-ADDR.ARPA.           PTR GW.LCS.MIT.EDU.
      26.IN-ADDR.ARPA.           PTR MILNET-GW.ISI.EDU.
      22.0.2.10.IN-ADDR.ARPA.    PTR MILNET-GW.ISI.EDU.
      103.0.0.26.IN-ADDR.ARPA.   PTR MILNET-GW.ISI.EDU.
      77.0.0.10.IN-ADDR.ARPA.    PTR GW.LCS.MIT.EDU.
      4.0.10.18.IN-ADDR.ARPA.    PTR GW.LCS.MIT.EDU.
      103.0.3.26.IN-ADDR.ARPA.   PTR A.ISI.EDU.
      6.0.0.10.IN-ADDR.ARPA.     PTR MULTICS.MIT.EDU.

  Thus a program which wanted to locate gateways on net 10 would originate
  a query of the form QTYPE=PTR, QCLASS=IN, QNAME=10.IN-ADDR.ARPA.  It
  would receive two RRs in response:

      10.IN-ADDR.ARPA.           PTR MILNET-GW.ISI.EDU.
      10.IN-ADDR.ARPA.           PTR GW.LCS.MIT.EDU.

  The program could then originate QTYPE=A, QCLASS=IN queries for MILNET-
  GW.ISI.EDU. and GW.LCS.MIT.EDU. to discover the Internet addresses of
  these gateways.

  A resolver which wanted to find the host name corresponding to Internet
  host address 10.0.0.6 would pursue a query of the form QTYPE=PTR,
  QCLASS=IN, QNAME=6.0.0.10.IN-ADDR.ARPA, and would receive:

      6.0.0.10.IN-ADDR.ARPA.     PTR MULTICS.MIT.EDU.

  Several cautions apply to the use of these services:
     - Since the IN-ADDR.ARPA special domain and the normal domain
       for a particular host or gateway will be in different zones,
       the possibility exists that that the data may be inconsistent.

     - Gateways will often have two names in separate domains, only
       one of which can be primary.

     - Systems that use the domain database to initialize their
       routing tables must start with enough gateway information to
       guarantee that they can access the appropriate name server.

     - The gateway data only reflects the existence of a gateway in a
       manner equivalent to the current HOSTS.TXT file.  It doesn't
       replace the dynamic availability information from GGP or EGP.
-/
/-- Decimal digits as octets, leading zeros omitted, zero as "0". -/
def decimalLabel (n : Nat) : Label := (Nat.toDigits 10 n).map fun c => c.toNat.toUInt8

/- RFC text (verbatim):
RFC 1035 3.5:
  The Internet uses a special domain to support gateway location and
  Internet address to host mapping.  Other classes may employ a similar
  strategy in other domains.  The intent of this domain is to provide a
  guaranteed method to perform host address to host name mapping, and to
  facilitate queries to locate all gateways on a particular network in the
  Internet.

  Note that both of these services are similar to functions that could be
  performed by inverse queries; the difference is that this part of the
  domain name space is structured according to address, and hence can
  guarantee that the appropriate data can be located without an exhaustive
  search of the domain space.

  The domain begins at IN-ADDR.ARPA and has a substructure which follows
  the Internet addressing structure.

  Domain names in the IN-ADDR.ARPA domain are defined to have up to four
  labels in addition to the IN-ADDR.ARPA suffix.  Each label represents
  one octet of an Internet address, and is expressed as a character string
  for a decimal value in the range 0-255 (with leading zeros omitted
  except in the case of a zero octet which is represented by a single
  zero).

  Host addresses are represented by domain names that have all four labels
  specified.  Thus data for Internet address 10.2.0.52 is located at
  domain name 52.0.2.10.IN-ADDR.ARPA.  The reversal, though awkward to
  read, allows zones to be delegated which are exactly one network of
  address space.  For example, 10.IN-ADDR.ARPA can be a zone containing
  data for the ARPANET, while 26.IN-ADDR.ARPA can be a separate zone for
  MILNET.  Address nodes are used to hold pointers to primary host names
  in the normal domain space.

  Network numbers correspond to some non-terminal nodes at various depths
  in the IN-ADDR.ARPA domain, since Internet network numbers are either 1,
  2, or 3 octets.  Network nodes are used to hold pointers to the primary
  host names of gateways attached to that network.  Since a gateway is, by
  definition, on more than one network, it will typically have two or more
  network nodes which point at it.  Gateways will also have host level
  pointers at their fully qualified addresses.

  Both the gateway pointers at network nodes and the normal host pointers
  at full address nodes use the PTR RR to point back to the primary domain
  names of the corresponding hosts.

  For example, the IN-ADDR.ARPA domain will contain information about the
  ISI gateway between net 10 and 26, an MIT gateway from net 10 to MIT's
  net 18, and hosts A.ISI.EDU and MULTICS.MIT.EDU.  Assuming that ISI
  gateway has addresses 10.2.0.22 and 26.0.0.103, and a name MILNET-
  GW.ISI.EDU, and the MIT gateway has addresses 10.0.0.77 and 18.10.0.4
  and a name GW.LCS.MIT.EDU, the domain database would contain:

      10.IN-ADDR.ARPA.           PTR MILNET-GW.ISI.EDU.
      10.IN-ADDR.ARPA.           PTR GW.LCS.MIT.EDU.
      18.IN-ADDR.ARPA.           PTR GW.LCS.MIT.EDU.
      26.IN-ADDR.ARPA.           PTR MILNET-GW.ISI.EDU.
      22.0.2.10.IN-ADDR.ARPA.    PTR MILNET-GW.ISI.EDU.
      103.0.0.26.IN-ADDR.ARPA.   PTR MILNET-GW.ISI.EDU.
      77.0.0.10.IN-ADDR.ARPA.    PTR GW.LCS.MIT.EDU.
      4.0.10.18.IN-ADDR.ARPA.    PTR GW.LCS.MIT.EDU.
      103.0.3.26.IN-ADDR.ARPA.   PTR A.ISI.EDU.
      6.0.0.10.IN-ADDR.ARPA.     PTR MULTICS.MIT.EDU.

  Thus a program which wanted to locate gateways on net 10 would originate
  a query of the form QTYPE=PTR, QCLASS=IN, QNAME=10.IN-ADDR.ARPA.  It
  would receive two RRs in response:

      10.IN-ADDR.ARPA.           PTR MILNET-GW.ISI.EDU.
      10.IN-ADDR.ARPA.           PTR GW.LCS.MIT.EDU.

  The program could then originate QTYPE=A, QCLASS=IN queries for MILNET-
  GW.ISI.EDU. and GW.LCS.MIT.EDU. to discover the Internet addresses of
  these gateways.

  A resolver which wanted to find the host name corresponding to Internet
  host address 10.0.0.6 would pursue a query of the form QTYPE=PTR,
  QCLASS=IN, QNAME=6.0.0.10.IN-ADDR.ARPA, and would receive:

      6.0.0.10.IN-ADDR.ARPA.     PTR MULTICS.MIT.EDU.

  Several cautions apply to the use of these services:
     - Since the IN-ADDR.ARPA special domain and the normal domain
       for a particular host or gateway will be in different zones,
       the possibility exists that that the data may be inconsistent.

     - Gateways will often have two names in separate domains, only
       one of which can be primary.

     - Systems that use the domain database to initialize their
       routing tables must start with enough gateway information to
       guarantee that they can access the appropriate name server.

     - The gateway data only reflects the existence of a gateway in a
       manner equivalent to the current HOSTS.TXT file.  It doesn't
       replace the dynamic availability information from GGP or EGP.
-/
def asciiLabel (s : String) : Label := s.toList.map fun c => c.toNat.toUInt8

/- RFC text (verbatim):
RFC 1035 3.5:
  The Internet uses a special domain to support gateway location and
  Internet address to host mapping.  Other classes may employ a similar
  strategy in other domains.  The intent of this domain is to provide a
  guaranteed method to perform host address to host name mapping, and to
  facilitate queries to locate all gateways on a particular network in the
  Internet.

  Note that both of these services are similar to functions that could be
  performed by inverse queries; the difference is that this part of the
  domain name space is structured according to address, and hence can
  guarantee that the appropriate data can be located without an exhaustive
  search of the domain space.

  The domain begins at IN-ADDR.ARPA and has a substructure which follows
  the Internet addressing structure.

  Domain names in the IN-ADDR.ARPA domain are defined to have up to four
  labels in addition to the IN-ADDR.ARPA suffix.  Each label represents
  one octet of an Internet address, and is expressed as a character string
  for a decimal value in the range 0-255 (with leading zeros omitted
  except in the case of a zero octet which is represented by a single
  zero).

  Host addresses are represented by domain names that have all four labels
  specified.  Thus data for Internet address 10.2.0.52 is located at
  domain name 52.0.2.10.IN-ADDR.ARPA.  The reversal, though awkward to
  read, allows zones to be delegated which are exactly one network of
  address space.  For example, 10.IN-ADDR.ARPA can be a zone containing
  data for the ARPANET, while 26.IN-ADDR.ARPA can be a separate zone for
  MILNET.  Address nodes are used to hold pointers to primary host names
  in the normal domain space.

  Network numbers correspond to some non-terminal nodes at various depths
  in the IN-ADDR.ARPA domain, since Internet network numbers are either 1,
  2, or 3 octets.  Network nodes are used to hold pointers to the primary
  host names of gateways attached to that network.  Since a gateway is, by
  definition, on more than one network, it will typically have two or more
  network nodes which point at it.  Gateways will also have host level
  pointers at their fully qualified addresses.

  Both the gateway pointers at network nodes and the normal host pointers
  at full address nodes use the PTR RR to point back to the primary domain
  names of the corresponding hosts.

  For example, the IN-ADDR.ARPA domain will contain information about the
  ISI gateway between net 10 and 26, an MIT gateway from net 10 to MIT's
  net 18, and hosts A.ISI.EDU and MULTICS.MIT.EDU.  Assuming that ISI
  gateway has addresses 10.2.0.22 and 26.0.0.103, and a name MILNET-
  GW.ISI.EDU, and the MIT gateway has addresses 10.0.0.77 and 18.10.0.4
  and a name GW.LCS.MIT.EDU, the domain database would contain:

      10.IN-ADDR.ARPA.           PTR MILNET-GW.ISI.EDU.
      10.IN-ADDR.ARPA.           PTR GW.LCS.MIT.EDU.
      18.IN-ADDR.ARPA.           PTR GW.LCS.MIT.EDU.
      26.IN-ADDR.ARPA.           PTR MILNET-GW.ISI.EDU.
      22.0.2.10.IN-ADDR.ARPA.    PTR MILNET-GW.ISI.EDU.
      103.0.0.26.IN-ADDR.ARPA.   PTR MILNET-GW.ISI.EDU.
      77.0.0.10.IN-ADDR.ARPA.    PTR GW.LCS.MIT.EDU.
      4.0.10.18.IN-ADDR.ARPA.    PTR GW.LCS.MIT.EDU.
      103.0.3.26.IN-ADDR.ARPA.   PTR A.ISI.EDU.
      6.0.0.10.IN-ADDR.ARPA.     PTR MULTICS.MIT.EDU.

  Thus a program which wanted to locate gateways on net 10 would originate
  a query of the form QTYPE=PTR, QCLASS=IN, QNAME=10.IN-ADDR.ARPA.  It
  would receive two RRs in response:

      10.IN-ADDR.ARPA.           PTR MILNET-GW.ISI.EDU.
      10.IN-ADDR.ARPA.           PTR GW.LCS.MIT.EDU.

  The program could then originate QTYPE=A, QCLASS=IN queries for MILNET-
  GW.ISI.EDU. and GW.LCS.MIT.EDU. to discover the Internet addresses of
  these gateways.

  A resolver which wanted to find the host name corresponding to Internet
  host address 10.0.0.6 would pursue a query of the form QTYPE=PTR,
  QCLASS=IN, QNAME=6.0.0.10.IN-ADDR.ARPA, and would receive:

      6.0.0.10.IN-ADDR.ARPA.     PTR MULTICS.MIT.EDU.

  Several cautions apply to the use of these services:
     - Since the IN-ADDR.ARPA special domain and the normal domain
       for a particular host or gateway will be in different zones,
       the possibility exists that that the data may be inconsistent.

     - Gateways will often have two names in separate domains, only
       one of which can be primary.

     - Systems that use the domain database to initialize their
       routing tables must start with enough gateway information to
       guarantee that they can access the appropriate name server.

     - The gateway data only reflects the existence of a gateway in a
       manner equivalent to the current HOSTS.TXT file.  It doesn't
       replace the dynamic availability information from GGP or EGP.
-/
/-- RFC 1035 3.5: the IN-ADDR.ARPA name of a host address: its four octets in
reverse order, in decimal, then IN-ADDR.ARPA. Compared case-insensitively. -/
def inAddrArpaName (addr : Fin (2 ^ 32)) : Name :=
  [decimalLabel (addr.val % 256), decimalLabel (addr.val / 2 ^ 8 % 256),
   decimalLabel (addr.val / 2 ^ 16 % 256), decimalLabel (addr.val / 2 ^ 24 % 256),
   asciiLabel "in-addr", asciiLabel "arpa"]

/- RFC text (verbatim):
RFC 3596 2.5:
  A special domain is defined to look up a record given an IPv6
  address.  The intent of this domain is to provide a way of mapping an
  IPv6 address to a host name, although it may be used for other
  purposes as well.  The domain is rooted at IP6.ARPA.

  An IPv6 address is represented as a name in the IP6.ARPA domain by a
  sequence of nibbles separated by dots with the suffix ".IP6.ARPA".
  The sequence of nibbles is encoded in reverse order, i.e., the
  low-order nibble is encoded first, followed by the next low-order
  nibble and so on.  Each nibble is represented by a hexadecimal digit.
  For example, the reverse lookup domain name corresponding to the
  address

      4321:0:1:2:3:4:567:89ab

  would be

  b.a.9.8.7.6.5.0.4.0.0.0.3.0.0.0.2.0.0.0.1.0.0.0.0.0.0.0.1.2.3.4.IP6.
                                                                 ARPA.
-/
def hexDigit (n : Nat) : UInt8 := (Nat.digitChar n).toNat.toUInt8

/- RFC text (verbatim):
RFC 3596 2.5:
  A special domain is defined to look up a record given an IPv6
  address.  The intent of this domain is to provide a way of mapping an
  IPv6 address to a host name, although it may be used for other
  purposes as well.  The domain is rooted at IP6.ARPA.

  An IPv6 address is represented as a name in the IP6.ARPA domain by a
  sequence of nibbles separated by dots with the suffix ".IP6.ARPA".
  The sequence of nibbles is encoded in reverse order, i.e., the
  low-order nibble is encoded first, followed by the next low-order
  nibble and so on.  Each nibble is represented by a hexadecimal digit.
  For example, the reverse lookup domain name corresponding to the
  address

      4321:0:1:2:3:4:567:89ab

  would be

  b.a.9.8.7.6.5.0.4.0.0.0.3.0.0.0.2.0.0.0.1.0.0.0.0.0.0.0.1.2.3.4.IP6.
                                                                 ARPA.
-/
/-- RFC 3596 2.5: the IP6.ARPA name: 32 nibbles, low-order first, each a
hexadecimal digit, then IP6.ARPA. Compared case-insensitively. -/
def ip6ArpaName (addr : Fin (2 ^ 128)) : Name :=
  (List.range 32).map (fun i => [hexDigit (addr.val / 16 ^ i % 16)]) ++
    [asciiLabel "ip6", asciiLabel "arpa"]

/-! ## Encoding -/

/- RFC text (verbatim):
RFC 3597 3:
  To enable new RR types to be deployed without server changes, name
  servers and resolvers MUST handle RRs of unknown type transparently.
  That is, they must treat the RDATA section of such RRs as
  unstructured binary data, storing and transmitting it without change
  [RFC1123].

  To ensure the correct operation of equality comparison (section 6)
  and of the DNSSEC canonical form (section 7) when an RR type is known
  to some but not all of the servers involved, servers MUST also
  exactly preserve the RDATA of RRs of known type, except for changes
  due to compression or decompression where allowed by section 4 of
  this memo.  In particular, the character case of domain names that
  are not subject to compression MUST be preserved.

RFC 3597 4:
  RRs containing compression pointers in the RDATA part cannot be
  treated transparently, as the compression pointers are only
  meaningful within the context of a DNS message.  Transparently
  copying the RDATA into a new DNS message would cause the compression
  pointers to point at the corresponding location in the new message,
  which now contains unrelated data.  This would cause the compressed
  name to be corrupted.

  To avoid such corruption, servers MUST NOT compress domain names
  embedded in the RDATA of types that are class-specific or not well-
  known.  This requirement was stated in [RFC1123] without defining the
  term "well-known"; it is hereby specified that only the RR types
  defined in [RFC1035] are to be considered "well-known".

  The specifications of a few existing RR types have explicitly allowed
  compression contrary to this specification: [RFC2163] specified that
  compression applies to the PX RR, and [RFC2535] allowed compression
  in SIG RRs and NXT RRs records.  Since this specification disallows
  compression in these cases, it is an update to [RFC2163] (section 4)
  and [RFC2535] (sections 4.1.7 and 5.2).

  Receiving servers MUST decompress domain names in RRs of well-known
  type, and SHOULD also decompress RRs of type RP, AFSDB, RT, SIG, PX,
  NXT, NAPTR, and SRV (although the current specification of the SRV RR
  in [RFC2782] prohibits compression, [RFC2052] mandated it, and some
  servers following that earlier specification are still in use).

  Future specifications for new RR types that contain domain names
  within their RDATA MUST NOT allow the use of name compression for
  those names, and SHOULD explicitly state that the embedded domain
  names MUST NOT be compressed.

  As noted in [RFC1123], the owner name of an RR is always eligible for
  compression.
-/
/-- Exact expanded octets for parsed extension data or unknown binary data.
Only the former has verified name-field boundaries (RFC 3597 sections 3-4). -/
def RData.extensionBytes : RData → Option Bytes
  | .fields fixed names suffix => some (fixed ++ (names.map Name.flat).flatten ++ suffix)
  | .unknown data => some data
  | _ => none

/- RFC text (verbatim):
RFC 6891 6.1.1:
  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.

RFC 2931 3.1:
  A DNS request may be optionally signed by including one SIG(0)s at
  the end of the query additional information section.  Such a SIG is
  identified by having a "type covered" field of zero. It signs the
  preceding DNS request message including DNS header but not including
  the UDP/IP header and before the request RR counts have been adjusted
  for the inclusions of the request SIG(0).

RFC 8945 4.1:
  To provide secret key authentication, we use an RR type whose
  mnemonic is TSIG and whose type code is 250.  TSIG is a meta-RR and
  MUST NOT be cached.  TSIG RRs are used for authentication between DNS
  entities that have established a shared secret key.  TSIG RRs are
  dynamically computed to cover a particular DNS transaction and are
  not DNS RRs in the usual sense.
-/
/-- TSIG (TYPE 250, RFC 8945) or SIG(0) (TYPE 24 SIG whose type covered,
the first two RDATA octets, is 0; RFC 2931). Identified by TYPE code and
those two octets only, for the placement rule of RFC 6891 6.1.1. -/
def isTsigOrSig0 : AdditionalRecord → Bool
  | .rr r =>
    r.type.val == 250 ||
      (r.type.val == 24 && (r.rdata.extensionBytes.any fun d => d.take 2 == [0, 0]))
  | .opt _ => false

/- RFC text (verbatim):
RFC 4034 4.1.2:
  Bits representing pseudo-types MUST be clear, as they do not appear
  in zone data.
-/
/-- RFC 4034 4.1.2 and RFC 6895 3.1: every window in an NSEC Type Bit Maps tail
leaves pseudo-types clear (in window 0: OPT = 41 at octet 5 bit 6, and
TKEY = 249, TSIG = 250, QTYPEs 251..255 at octet 31 low 7 bits). -/
def typeBitmapsNoPseudo (tail : Bytes) (p : Nat := 0) : Bool :=
  if _h : p < tail.length then
    let w := octet tail p
    let n := octet tail (p + 1)
    if p + 2 ≤ tail.length ∧ 1 ≤ n ∧ n ≤ 32 ∧ p + 2 + n ≤ tail.length then
      let okW :=
        if w == 0 then
          (n ≤ 5 || (octet tail (p + 2 + 5) / 64) % 2 == 0) &&
          (n ≤ 31 || octet tail (p + 2 + 31) % 128 == 0)
        else true
      okW && typeBitmapsNoPseudo tail (p + 2 + n)
    else false
  else p == tail.length
termination_by tail.length - p
decreasing_by omega

/- RFC text (verbatim):
RFC 1035 4.1.1:
  Z               Reserved for future use.  Must be zero in all queries
                  and responses.

RFC 8945 4.2:
  TYPE:  This MUST be TSIG (250: Transaction SIGnature).

  CLASS:  This MUST be ANY.

  TTL:  This MUST be 0.

  Error:  in responses, an unsigned 16-bit integer containing the
     extended RCODE covering TSIG processing.  In requests, this MUST
     be zero.

RFC 8945 5.2.1:
  If a non-forwarding server does not recognize the key or algorithm
  used by the client (or recognizes the algorithm but does not
  implement it), the server MUST generate an error response with RCODE
  9 (NOTAUTH) and TSIG ERROR 17 (BADKEY).

RFC 8659 4.1:
  To ensure compatibility with future extensions to CAA, DNS records
  compliant with this version of the CAA specification MUST clear (set
  to "0") all reserved flag bits.
-/
/-- Sender-only rules: what every sent message, query or response, must also
satisfy. -/
def SenderRules (m : Message) : Prop :=
  -- RFC 1035 4.1.1: Z "Must be zero in all queries and responses". Only
  -- header bit 9 is still Z (RFC 6895 2; `Header.zBit_eq_false_iff`). Bits
  -- 10 and 11 are AD and CD (RFC 2535 6.1), which a sender may set: a query
  -- may carry AD (RFC 6840 5.7, replacing RFC 4035 4.6's "MUST clear") and
  -- CD (RFC 4035 4.6 "MAY"); what governs them in responses is
  -- `AdResponseRule`, `AuthenticByPolicy` and `CdCopied`.
  m.header.z.val < 4 ∧
  -- RFC 1035 section 4.1.1 (RCODE "is set as part of responses": a query
  -- carries 0, in the header and in the OPT extension), RFC 6672 section 3.2
  -- (YXDOMAIN on a response), RFC 8945 section 5.2 (NOTAUTH = 9 on TSIG
  -- error responses), and RFC 6891 sections 6.1.3 and 9 (BADVERS is a
  -- responder's code and needs an OPT record).
  (m.rcode ≤ Rcode.baseLimit m.header.qr ∨
    (m.header.qr = true ∧ m.rcode = 9) ∨
    (m.header.qr = true ∧ m.rcode = Rcode.badVers ∧ m.opt?.isSome)) ∧
  -- RFC 2181 section 8: TTLs are sent in the low 31 bits, sign bit zero.
  (∀ r ∈ m.records, r.ttlRaw.val < 2 ^ 31) ∧
  -- RFC 1035 3.2.3: AXFR, MAILB, MAILA and `*` are QTYPEs, which "appear in
  -- the question part of a query", not TYPEs of RRs.
  (∀ r ∈ m.records, RRType.isQueryOnly r.type.val = false) ∧
  -- RFC 2782 Target and RFC 3597 section 2/4: SRV is IN-class specific and
  -- has exactly one target. Sender decoding independently prohibits compressed emission.
  (∀ r ∈ m.records, r.type.val = 33 → r.rclass.val = RRClass.inet →
    ∃ fixed n, r.rdata = .fields fixed [n] [] ∧ fixed.length = 6 ∧ n.Valid) ∧
  -- RFC 1035 3.2.4, 3.2.5: 255 is a QCLASS, not a CLASS. The only RRs sent
  -- with it are the TSIG and SIG(0) meta-RRs that RFC 6891 6.1.1 names.
  (∀ r ∈ m.additional, (∀ x, r = .rr x → x.rclass.val = RRClass.any → isTsigOrSig0 r = true)) ∧
  (∀ r ∈ m.answer ++ m.authority, r.rclass.val ≠ RRClass.any) ∧
  -- RFC 8945 4.1, 4.2: TSIG appears only in the additional section, with
  -- CLASS = ANY and TTL = 0.
  (∀ r ∈ m.answer ++ m.authority, r.type.val ≠ 250) ∧
  (∀ r ∈ m.additionalRRs, r.type.val = 250 → r.rclass.val = RRClass.any ∧ r.ttlRaw.val = 0) ∧
  -- RFC 6891 6.1.4: Z set to zero by senders. Section 9: option code 65535 is
  -- reserved.
  (∀ o, m.opt? = some o → o.z.val = 0 ∧ ∀ op ∈ o.options, op.code.val ≠ 65535) ∧
  -- RFC 6891 6.1.1 requires "the TSIG or SIG(0) RRs to be the last in the
  -- additional section whenever they are present".
  (∀ pre x post, m.additional = pre ++ x :: post → isTsigOrSig0 x = true → post = []) ∧
  -- RFC 9619 section 4 applies to responses as well as queries.
  (m.header.opcode.val = 0 → m.question.length ≤ 1)

/- RFC text (verbatim):
RFC 1035 4.1.1:
  3-15            reserved for future use

RFC 1035 4.1.1:
  OPCODE          A four bit field that specifies kind of query in this
                  message.  This value is set by the originator of a query
                  and copied into the response.  The values are:

RFC 8945 4.2:
  Error:  in responses, an unsigned 16-bit integer containing the
     extended RCODE covering TSIG processing.  In requests, this MUST
     be zero.
-/
/-- RFC 1035 4.1.1, a query the stack originates: QR is 0 and OPCODE is one
the RFC defines (3-15 are "reserved for future use"; OPCODE is "set by the
originator of a query"). A response copies the query's OPCODE instead
(`ResponseTo`, `FormErrReply`), whatever its value. -/
def QuerySenderRules (m : Message) : Prop :=
  SenderRules m ∧ m.header.qr = false ∧ m.header.opcode.val ≤ Opcode.status ∧
  -- RFC 6891 6.1.3: VERSION "Indicates the implementation level of the
  -- setter.  Full conformance with this specification is indicated by
  -- version '0'." (RFC 6891 6.1.3); RFC 6891 7: OPT in a request indicates "that the requestor
  -- fully implements the given version of EDNS". The requestor here
  -- implements this specification, so it sets version 0.
  (∀ o, m.opt? = some o → o.version.val = 0) ∧
  -- RFC 8945 4.2: TSIG Error field MUST be 0 in requests.
  (∀ r ∈ m.additionalRRs, r.type.val = 250 → ∀ f ns t, r.rdata = .fields f ns t →
    be16 t (10 + be16 t 8 + 2) = 0)

/-! ### AD and CD (RFC 2535 6.1, RFC 4035, RFC 6840)

RFC 2535 6.1 took AD and CD from the Z field. `SenderRules` leaves both free:
RFC 6840 5.7 defines AD in a query as a signal indicating that the
requester understands and is interested in the value of the AD bit in the
response (RFC 4035 4.6's "MUST clear the AD bit when composing query
messages" is replaced), and RFC 4035 4.6 says a security-aware resolver "MAY
set a query's CD bit". The MUSTs below bind security-aware name servers and
resolvers (RFC 4033 2). Signature validation itself (RFC 4035 5) is outside
this file, so what a server considers authentic is a parameter. The
SHOULDs of RFC 4035 3.1.6 (clear CD in an authoritative response) and 3.2.3,
and of RFC 6840 5.8 (set AD only when the request had DO or AD) and 5.9 (set
CD on every upstream query), are recommendations and are not stated. -/

/- RFC text (verbatim):
RFC 6672 3.1:
  A CNAME RR with Time to Live (TTL) equal to the corresponding DNAME
  RR is synthesized and included in the answer section when the DNAME
  is employed as a substitution instruction.  The owner name of the
  CNAME is the QNAME of the query.  The DNSSEC specification ([RFC4033]
  [RFC4034] [RFC4035]) says that the synthesized CNAME does not have to
  be signed.  The signed DNAME has an RRSIG, and a validating resolver
  can check the CNAME against the DNAME record and validate the
  signature over the DNAME RR.

RFC 4035 3.2.3:
  The name server side of a security-aware recursive name server MUST
  NOT set the AD bit in a response unless the name server considers all
  RRsets in the Answer and Authority sections of the response to be
  authentic.  The name server side SHOULD set the AD bit if and only if
  the resolver side considers all RRsets in the Answer section and any
  relevant negative response RRs in the Authority section to be
  authentic.  The resolver side MUST follow the procedure described in
  Section 5 to determine whether the RRs in question are authentic.
  However, for backward compatibility, a recursive name server MAY set
  the AD bit when a response includes unsigned CNAME RRs if those CNAME
  RRs demonstrably could have been synthesized from an authentic DNAME
  RR that is also included in the response according to the synthesis
  rules described in [RFC2672].
-/
/-- RFC 6672 2.2 (RFC 4035 3.2.3 cites its predecessor, RFC 2672): CNAME `c`
could have been synthesized from DNAME `d`. Its owner is below the DNAME
owner and its target is the substitution of the DNAME target. -/
def CnameSynthesizable (d c : RR) : Prop :=
  d.type.val = 39 ∧ c.type.val = 5 ∧ c.rclass = d.rclass ∧
  ∃ target n, d.rdata = .fields [] [target] [] ∧ c.rdata = .cname n ∧
    ∃ n', c.name.dnameSubstitute d.name target = .redirected n' ∧ Name.Equiv n n'

/- RFC text (verbatim):
RFC 4035 3.1.6:
  A security-aware name server MUST NOT set the AD bit in a response
  unless the name server considers all RRsets in the Answer and
  Authority sections of the response to be authentic.  A security-aware
  name server's local policy MAY consider data from an authoritative
  zone to be authentic without further validation.  However, the name
  server MUST NOT do so unless the name server obtained the
  authoritative zone via secure means (such as a secure zone transfer
  mechanism) and MUST NOT do so unless this behavior has been
  configured explicitly.

RFC 4035 3.2.3:
  The name server side of a security-aware recursive name server MUST
  NOT set the AD bit in a response unless the name server considers all
  RRsets in the Answer and Authority sections of the response to be
  authentic.  The name server side SHOULD set the AD bit if and only if
  the resolver side considers all RRsets in the Answer section and any
  relevant negative response RRs in the Authority section to be
  authentic.  The resolver side MUST follow the procedure described in
  Section 5 to determine whether the RRs in question are authentic.
  However, for backward compatibility, a recursive name server MAY set
  the AD bit when a response includes unsigned CNAME RRs if those CNAME
  RRs demonstrably could have been synthesized from an authentic DNAME
  RR that is also included in the response according to the synthesis
  rules described in [RFC2672].
-/
/-- RFC 4035 3.1.6 and 3.2.3: "A security-aware name server MUST NOT set the
AD bit in a response unless the name server considers all RRsets in the
Answer and Authority sections of the response to be authentic." `authentic`
is what the server considers authentic (`AuthenticByPolicy`). 3.2.3's
backward-compatibility exception: a recursive name server "MAY set the AD bit
when a response includes unsigned CNAME RRs if those CNAME RRs demonstrably
could have been synthesized from an authentic DNAME RR that is also included
in the response". -/
def AdResponseRule (authentic : RR → Prop) (r : Message) : Prop :=
  r.header.qr = true → r.header.ad = true →
    ∀ x ∈ r.answer ++ r.authority, authentic x ∨
      ∃ d ∈ r.answer ++ r.authority, authentic d ∧ CnameSynthesizable d x

/- RFC text (verbatim):
RFC 4035 3.2.3:
  The name server side of a security-aware recursive name server MUST
  NOT set the AD bit in a response unless the name server considers all
  RRsets in the Answer and Authority sections of the response to be
  authentic.  The name server side SHOULD set the AD bit if and only if
  the resolver side considers all RRsets in the Answer section and any
  relevant negative response RRs in the Authority section to be
  authentic.  The resolver side MUST follow the procedure described in
  Section 5 to determine whether the RRs in question are authentic.
  However, for backward compatibility, a recursive name server MAY set
  the AD bit when a response includes unsigned CNAME RRs if those CNAME
  RRs demonstrably could have been synthesized from an authentic DNAME
  RR that is also included in the response according to the synthesis
  rules described in [RFC2672].

RFC 4035 3.1.6:
  A security-aware name server MUST NOT set the AD bit in a response
  unless the name server considers all RRsets in the Answer and
  Authority sections of the response to be authentic.  A security-aware
  name server's local policy MAY consider data from an authoritative
  zone to be authentic without further validation.  However, the name
  server MUST NOT do so unless the name server obtained the
  authoritative zone via secure means (such as a secure zone transfer
  mechanism) and MUST NOT do so unless this behavior has been
  configured explicitly.
-/
/-- RFC 4035 3.1.6 and 3.2.3: what a security-aware name server may
consider authentic. The resolver side "MUST follow the procedure described
in Section 5" (`validated`). Data from an authoritative zone (`zoneData`)
may be authentic by local policy without validation, but the server "MUST
NOT do so unless the name server obtained the authoritative zone via secure
means ... and MUST NOT do so unless this behavior has been configured
explicitly". -/
def AuthenticByPolicy (validated zoneData : RR → Prop) (securelyObtained configured : Prop)
    (authentic : RR → Prop) : Prop :=
  ∀ x, authentic x → validated x ∨ (zoneData x ∧ securelyObtained ∧ configured)

/- RFC text (verbatim):
RFC 4035 3.2.2:
  The name server side MUST copy the setting of the CD bit from a query
  to the corresponding response.
-/
/-- RFC 4035 3.2.2: "The name server side MUST copy the setting of the CD bit
from a query to the corresponding response." This binds a security-aware
recursive name server, and by 3.1.6 any security-aware name server that
supports recursion, when its response involves data obtained by recursion. -/
def CdCopied (q r : Message) : Prop := r.header.cd = q.header.cd

/- RFC text (verbatim):
RFC 4035 4.6:
  A security-aware resolver MAY set a query's CD bit in order to
  indicate that the resolver takes responsibility for performing
  whatever authentication its local policy requires on the RRsets in
  the response.  See Section 3.2 for the effect this bit has on the
  behavior of security-aware recursive name servers.

  A security-aware resolver MUST clear the AD bit when composing query
  messages to protect against buggy name servers that blindly copy
  header bits that they do not understand from the query message to the
  response message.

  A resolver MUST disregard the meaning of the CD and AD bits in a
  response unless the response was obtained by using a secure channel
  or the resolver was specifically configured to regard the message
  header bits without using a secure channel.
-/
/-- `m` with AD and CD cleared; the Z bit and every other field kept. -/
def Message.withoutAdCd (m : Message) : Message :=
  { m with header := { m.header with
      z := ⟨m.header.z.val / 4 * 4, by have := m.header.z.isLt; omega⟩ } }

/- RFC text (verbatim):
RFC 4035 4.6:
  A resolver MUST disregard the meaning of the CD and AD bits in a
  response unless the response was obtained by using a secure channel
  or the resolver was specifically configured to regard the message
  header bits without using a secure channel.
-/
/-- RFC 4035 4.6: "A resolver MUST disregard the meaning of the CD and AD
bits in a response unless the response was obtained by using a secure
channel or the resolver was specifically configured to regard the message
header bits without using a secure channel." `use` is what the resolver
does with a response; `trusted` holds for a secure channel or that
configuration. Without it, AD and CD change nothing. -/
def AdCdDisregarded {α : Type} (trusted : Bool) (use : Message → α) : Prop :=
  trusted = false → ∀ m, use m = use m.withoutAdCd

/-- A response with AD clear meets `AdResponseRule` whatever the server
considers authentic: a server that validates nothing sends AD clear. -/
theorem adResponseRule_of_ad_false (authentic : RR → Prop) {r : Message}
    (h : r.header.ad = false) : AdResponseRule authentic r := by
  intro _ had
  rw [h] at had
  cases had

/-- A name server that validates nothing (RFC 4035 5 is not run) and has no
explicitly configured local policy for zone data considers nothing
authentic: `AuthenticByPolicy` then leaves no RR authentic, whatever its zone
data is and however it was obtained. -/
theorem authentic_none_of_policy {zoneData authentic : RR → Prop} {securelyObtained : Prop}
    (h : AuthenticByPolicy (fun _ => False) zoneData securelyObtained False authentic) :
    ∀ x, ¬ authentic x := by
  intro x hx
  rcases h x hx with hv | ⟨_, _, hc⟩
  · exact hv
  · exact hc

/-- The AD rule for a server that considers nothing authentic: a response
with AD set has empty Answer and Authority sections. -/
theorem adResponseRule_none_iff (r : Message) :
    AdResponseRule (fun _ => False) r ↔
      (r.header.qr = true → r.header.ad = true → r.answer ++ r.authority = []) := by
  unfold AdResponseRule
  constructor
  · intro h hqr had
    cases hl : r.answer ++ r.authority with
    | nil => rfl
    | cons x xs =>
      rcases h hqr had x (by rw [hl]; exact List.mem_cons_self) with hx | ⟨_, _, hd, _⟩
      · exact hx.elim
      · exact hd.elim
  · intro h hqr had x hx
    rw [h hqr had] at hx
    cases hx

instance (r : Message) : Decidable (AdResponseRule (fun _ => False) r) :=
  decidable_of_iff _ (adResponseRule_none_iff r).symm

/- RFC text (verbatim):
RFC 1035 2.3.3:
  For all parts of the DNS that are part of the official protocol, all
  comparisons between character strings (e.g., labels, domain names, etc.)
  are done in a case-insensitive manner.  At present, this rule is in
  force throughout the domain system without exception.  However, future
  additions beyond current usage may need to use the full binary octet
  capabilities in names, so attempts to store domain names in 7-bit ASCII
  or use of special bytes to terminate labels, etc., should be avoided.

RFC 1035 2.3.3:
  When data enters the domain system, its original case should be
  preserved whenever possible.  In certain circumstances this cannot be
  done.  For example, if two RRs are stored in a database, one at x.y and
  one at X.Y, they are actually stored at the same place in the database,
  and hence only one casing would be preserved.  The basic rule is that
  case can be discarded only when data is used to define structure in a
  database, and two names are identical when compared in a case
  insensitive manner.

RFC 1035 2.3.3:
  Loss of case sensitive data must be minimized.  Thus while data for x.y
  and X.Y may both be stored under a single location x.y or X.Y, data for
  a.x and B.X would never be stored under A.x, A.X, b.x, or b.X.  In
  general, this preserves the case of the first label of a domain name,
  but forces standardization of interior node labels.

RFC 3597 6:
  Certain DNS protocols, notably Dynamic Update [RFC2136], require RRs
  to be compared for equality.  Two RRs of the same unknown type are
  considered equal when their RDATA is bitwise equal.  To ensure that
  the outcome of the comparison is identical whether the RR is known to
  the server or not, specifications for new RR types MUST NOT specify
  type-specific comparison rules.

  This implies that embedded domain names, being included in the
  overall bitwise comparison, are compared in a case-sensitive manner.

  As a result, when a new RR type contains one or more embedded domain
  names, it is possible to have multiple RRs owned by the same name
  that differ only in the character case of the embedded domain
  name(s).  This is similar to the existing possibility of multiple TXT
  records differing only in character case, and not expected to cause
  any problems in practice.
-/
/-- RDATA with every domain name case-folded, for comparisons
(RFC 1035 2.3.3). -/
def RData.canon : RData → RData
  | .ns n => .ns (Name.canon n)
  | .md n => .md (Name.canon n)
  | .mf n => .mf (Name.canon n)
  | .cname n => .cname (Name.canon n)
  | .soa mn rn s r t e mi => .soa (Name.canon mn) (Name.canon rn) s r t e mi
  | .mb n => .mb (Name.canon n)
  | .mg n => .mg (Name.canon n)
  | .mr n => .mr (Name.canon n)
  | .ptr n => .ptr (Name.canon n)
  | .minfo r e => .minfo (Name.canon r) (Name.canon e)
  | .mx p x => .mx p (Name.canon x)
  | d => d

/- RFC text (verbatim):
RFC 1035 2.3.3:
  For all parts of the DNS that are part of the official protocol, all
  comparisons between character strings (e.g., labels, domain names, etc.)
  are done in a case-insensitive manner.  At present, this rule is in
  force throughout the domain system without exception.  However, future
  additions beyond current usage may need to use the full binary octet
  capabilities in names, so attempts to store domain names in 7-bit ASCII
  or use of special bytes to terminate labels, etc., should be avoided.

RFC 1035 2.3.3:
  When data enters the domain system, its original case should be
  preserved whenever possible.  In certain circumstances this cannot be
  done.  For example, if two RRs are stored in a database, one at x.y and
  one at X.Y, they are actually stored at the same place in the database,
  and hence only one casing would be preserved.  The basic rule is that
  case can be discarded only when data is used to define structure in a
  database, and two names are identical when compared in a case
  insensitive manner.

RFC 1035 2.3.3:
  Loss of case sensitive data must be minimized.  Thus while data for x.y
  and X.Y may both be stored under a single location x.y or X.Y, data for
  a.x and B.X would never be stored under A.x, A.X, b.x, or b.X.  In
  general, this preserves the case of the first label of a domain name,
  but forces standardization of interior node labels.

RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.

RFC 3597 3:
  To enable new RR types to be deployed without server changes, name
  servers and resolvers MUST handle RRs of unknown type transparently.
  That is, they must treat the RDATA section of such RRs as
  unstructured binary data, storing and transmitting it without change
  [RFC1123].

  To ensure the correct operation of equality comparison (section 6)
  and of the DNSSEC canonical form (section 7) when an RR type is known
  to some but not all of the servers involved, servers MUST also
  exactly preserve the RDATA of RRs of known type, except for changes
  due to compression or decompression where allowed by section 4 of
  this memo.  In particular, the character case of domain names that
  are not subject to compression MUST be preserved.
-/
/-- RFC 1035 2.3.3 and 4.1.4, RFC 3597 sections 3 and 7: semantic name
comparison after compression can lose case distinctions. All other fields
remain exact, including opaque RDATA and uncompressed SRV targets. -/
def Message.canon (m : Message) : Message :=
  let rr (r : RR) := { r with name := r.name.canon, rdata := r.rdata.canon }
  { m with question := m.question.map (fun q => { q with qname := q.qname.canon })
           answer := m.answer.map rr
           authority := m.authority.map rr
           additional := m.additional.map (fun a => match a with
             | .rr r => .rr (rr r)
             | .opt o => .opt o) }

/- RFC text (verbatim):
RFC 4343 4.1:
  [STD13] views the DNS namespace as a node tree.  ASCII output is as
  if a name were marshaled by taking the label on the node whose name
  is to be output, converting it to a typographically encoded ASCII
  string, walking up the tree outputting each label encountered, and
  preceding all labels but the first with a period (".").  Wire output
  follows the same sequence, but each label is wire encoded, and no
  periods are inserted.  No "case conversion" or "case folding" is done
  during such output operations, thus "preserving" case.  However, to
  optimize output, indirect labels may be used to point to names
  elsewhere in the DNS answer.  In determining whether the name to be
  pointed to (for example, the QNAME) is the "same" as the remainder of
  the name being optimized, the case insensitive comparison specified
  above is done.  Thus, such optimization may easily destroy the output
  preservation of case.  This type of optimization is commonly called
  "name compression".

RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.

RFC 3597 3:
  To enable new RR types to be deployed without server changes, name
  servers and resolvers MUST handle RRs of unknown type transparently.
  That is, they must treat the RDATA section of such RRs as
  unstructured binary data, storing and transmitting it without change
  [RFC1123].

  To ensure the correct operation of equality comparison (section 6)
  and of the DNSSEC canonical form (section 7) when an RR type is known
  to some but not all of the servers involved, servers MUST also
  exactly preserve the RDATA of RRs of known type, except for changes
  due to compression or decompression where allowed by section 4 of
  this memo.  In particular, the character case of domain names that
  are not subject to compression MUST be preserved.
-/
/-- RFC 1035 2.3.3 and 4.1.4, RFC 3597 section 3: every literal label must
preserve its spelling. Only a suffix replaced by a pointer can inherit
another occurrence's case. Whole-message decoding separately verifies the
pointer target and canonical equality verifies the represented suffix. -/
def Name.literalSpelling (msg : Bytes) (pos : Nat) : Name → Bool
  | [] => octet msg pos == 0 || 192 ≤ octet msg pos
  | l :: rest =>
    if 192 ≤ octet msg pos then true
    else octet msg pos == l.length && slice msg (pos + 1) l.length == l &&
      Name.literalSpelling msg (pos + 1 + l.length) rest

/- RFC text (verbatim):
RFC 1035 3.3:
  The following RR definitions are expected to occur, at least
  potentially, in all classes.  In particular, NS, SOA, CNAME, and PTR
  will be used in all classes, and have the same format in all classes.
  Because their RDATA format is known, all domain names in the RDATA
  section of these RRs may be compressed.

RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.
-/
/-- RFC 1035 3.3: the locations of compressible RDATA names. For two-name
formats the first decoded field supplies the actual second-field offset;
this never guesses offsets from uncompressed lengths. -/
def RData.literalSpelling (msg : Bytes) (tbl : Table) (s e : Nat) : RData → Bool
  | .ns n | .md n | .mf n | .cname n | .mb n | .mg n | .mr n | .ptr n =>
    n.literalSpelling msg s
  | .mx _ n => n.literalSpelling msg (s + 2)
  | .soa firstName secondName _ _ _ _ _ | .minfo firstName secondName =>
    firstName.literalSpelling msg s && match decodeName msg tbl e s with
      | .ok (_, p, _) => secondName.literalSpelling msg p
      | .error _ => false
  | _ => true

/- RFC text (verbatim):
RFC 4343 4.1:
  [STD13] views the DNS namespace as a node tree.  ASCII output is as
  if a name were marshaled by taking the label on the node whose name
  is to be output, converting it to a typographically encoded ASCII
  string, walking up the tree outputting each label encountered, and
  preceding all labels but the first with a period (".").  Wire output
  follows the same sequence, but each label is wire encoded, and no
  periods are inserted.  No "case conversion" or "case folding" is done
  during such output operations, thus "preserving" case.  However, to
  optimize output, indirect labels may be used to point to names
  elsewhere in the DNS answer.  In determining whether the name to be
  pointed to (for example, the QNAME) is the "same" as the remainder of
  the name being optimized, the case insensitive comparison specified
  above is done.  Thus, such optimization may easily destroy the output
  preservation of case.  This type of optimization is commonly called
  "name compression".

RFC 1035 4.1.2:
  The question section is used to carry the "question" in most queries,
  i.e., the parameters that define what is being asked.  The section
  contains QDCOUNT (usually 1) entries, each of the following format:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                     QNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QTYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QCLASS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  QNAME           a domain name represented as a sequence of labels, where
                  each label consists of a length octet followed by that
                  number of octets.  The domain name terminates with the
                  zero length octet for the null label of the root.  Note
                  that this field may be an odd number of octets; no
                  padding is used.

  QTYPE           a two octet code which specifies the type of the query.
                  The values for this field include all codes valid for a
                  TYPE field, together with some more general codes which
                  can match more than one type of RR.

  QCLASS          a two octet code that specifies the class of the query.
                  For example, the QCLASS field is IN for the Internet.

RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.
-/
/-- RFC 1035 4.1.2 and 4.1.4: check question spelling while retaining the
actual decoded positions and prior occurrences. -/
def questionSpellings (msg : Bytes) : List Question → Table → Nat → Option (Nat × Table)
  | [], tbl, pos => some (pos, tbl)
  | q :: qs, tbl, pos =>
    if q.qname.literalSpelling msg pos then
      match decodeQuestion msg tbl pos with
      | .ok (_, p, tbl') => questionSpellings msg qs tbl' p
      | .error _ => none
    else none

/- RFC text (verbatim):
RFC 4343 4.1:
  [STD13] views the DNS namespace as a node tree.  ASCII output is as
  if a name were marshaled by taking the label on the node whose name
  is to be output, converting it to a typographically encoded ASCII
  string, walking up the tree outputting each label encountered, and
  preceding all labels but the first with a period (".").  Wire output
  follows the same sequence, but each label is wire encoded, and no
  periods are inserted.  No "case conversion" or "case folding" is done
  during such output operations, thus "preserving" case.  However, to
  optimize output, indirect labels may be used to point to names
  elsewhere in the DNS answer.  In determining whether the name to be
  pointed to (for example, the QNAME) is the "same" as the remainder of
  the name being optimized, the case insensitive comparison specified
  above is done.  Thus, such optimization may easily destroy the output
  preservation of case.  This type of optimization is commonly called
  "name compression".

RFC 1035 4.1.3:
  The answer, authority, and additional sections all share the same
  format: a variable number of resource records, where the number of
  records is specified in the corresponding count field in the header.
  Each resource record has the following format:
                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                                               /
      /                      NAME                     /
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     CLASS                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TTL                      |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                   RDLENGTH                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--|
      /                     RDATA                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  NAME            a domain name to which this resource record pertains.

  TYPE            two octets containing one of the RR type codes.  This
                  field specifies the meaning of the data in the RDATA
                  field.

  CLASS           two octets which specify the class of the data in the
                  RDATA field.

  TTL             a 32 bit unsigned integer that specifies the time
                  interval (in seconds) that the resource record may be
                  cached before it should be discarded.  Zero values are
                  interpreted to mean that the RR can only be used for the
                  transaction in progress, and should not be cached.

  RDLENGTH        an unsigned 16 bit integer that specifies the length in
                  octets of the RDATA field.

  RDATA           a variable length string of octets that describes the
                  resource.  The format of this information varies
                  according to the TYPE and CLASS of the resource record.
                  For example, the if the TYPE is A and the CLASS is IN,
                  the RDATA field is a 4 octet ARPA Internet address.

RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.
-/
/-- RFC 1035 4.1.3 and 4.1.4: spelling checks for owners and RDATA use the
same actual boundaries and compression table as the decoder. -/
def recordSpellings (msg : Bytes) : List AdditionalRecord → Table → Nat → Bool
  | [], _, _ => true
  | expected :: rs, tbl, pos =>
    match decodeRecord msg false tbl pos, decodeName msg tbl msg.length pos with
    | .ok (_, p, tbl'), .ok (_, e, ownerTbl) =>
      let spelling := match expected with
        | .opt _ => true
        | .rr r => r.name.literalSpelling msg pos &&
            r.rdata.literalSpelling msg ownerTbl (e + 10) p
      spelling && recordSpellings msg rs tbl' p
    | _, _ => false

/- RFC text (verbatim):
RFC 4343 4.1:
  [STD13] views the DNS namespace as a node tree.  ASCII output is as
  if a name were marshaled by taking the label on the node whose name
  is to be output, converting it to a typographically encoded ASCII
  string, walking up the tree outputting each label encountered, and
  preceding all labels but the first with a period (".").  Wire output
  follows the same sequence, but each label is wire encoded, and no
  periods are inserted.  No "case conversion" or "case folding" is done
  during such output operations, thus "preserving" case.  However, to
  optimize output, indirect labels may be used to point to names
  elsewhere in the DNS answer.  In determining whether the name to be
  pointed to (for example, the QNAME) is the "same" as the remainder of
  the name being optimized, the case insensitive comparison specified
  above is done.  Thus, such optimization may easily destroy the output
  preservation of case.  This type of optimization is commonly called
  "name compression".

RFC 3597 3:
  To enable new RR types to be deployed without server changes, name
  servers and resolvers MUST handle RRs of unknown type transparently.
  That is, they must treat the RDATA section of such RRs as
  unstructured binary data, storing and transmitting it without change
  [RFC1123].

  To ensure the correct operation of equality comparison (section 6)
  and of the DNSSEC canonical form (section 7) when an RR type is known
  to some but not all of the servers involved, servers MUST also
  exactly preserve the RDATA of RRs of known type, except for changes
  due to compression or decompression where allowed by section 4 of
  this memo.  In particular, the character case of domain names that
  are not subject to compression MUST be preserved.
-/
/-- RFC 1035 4.1 and RFC 3597 section 3: all literal name octets of the
message preserve the value supplied to the encoder. -/
def Message.literalSpelling (m : Message) (msg : Bytes) : Bool :=
  match questionSpellings msg m.question [] 12 with
  | none => false
  | some (p, tbl) =>
    recordSpellings msg (m.answer.map .rr ++ m.authority.map .rr ++ m.additional) tbl p

/- RFC text (verbatim):
RFC 1035 4.1.4:
  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

RFC 3597 3:
  To enable new RR types to be deployed without server changes, name
  servers and resolvers MUST handle RRs of unknown type transparently.
  That is, they must treat the RDATA section of such RRs as
  unstructured binary data, storing and transmitting it without change
  [RFC1123].
-/
/-- What an encoder may send for `m`: any octet string with the same fields
and names, under the sender rules. Names compare case-insensitively only
where actual pointers replace suffixes; literal labels remain exact.
Whether and where to compress is the
encoder's choice (RFC 1035 4.1.4: "Programs are free to avoid using
pointers").
* Pointers may only target "a prior occurance of the same name" written by a
  name field of a defined format (RFC 1035 4.1.4): `decode` gives
  unknown-type RDATA no name occurrences, since for the stack it is
  "unstructured binary data" (RFC 3597 3), so a pointer into the inside of a
  key, a hash or any other opaque octets is not allowed.
* RFC 3597 4: "servers MUST NOT compress domain names embedded in the RDATA
  of types that are class-specific or not well-known", where only the RFC
  1035 types are well-known. Only the RFC 1035 class-independent name
  fields can hold pointers written by the encoder. `decodeExtension`
  reads every extension name without a compression table in sender mode;
  its literal occurrences may still be targets of later pointers. Parsed
  extension fields compare exactly, so uncompressed case cannot be lost.
  Unknown-type RDATA is written as the octets `m` carries.
  Which octets those must be is `RDataTransparent` (RFC 3597 3).
* OPT NAME is the zero octet, no binary labels are generated (RFC 6891
  section 5), and RDLENGTH counts compressed lengths, all because `decode`
  must accept the result. -/
def Encodes (m : Message) (b : Bytes) : Prop :=
  (∃ actual, decode b = .ok actual ∧ actual.canon = m.canon) ∧
  m.literalSpelling b = true ∧ SenderRules m

/- RFC text (verbatim):
RFC 1035 3.2.1:
  RDATA           a variable length string of octets that describes the
                  resource.  The format of this information varies
                  according to the TYPE and CLASS of the resource record.
-/
/-- Provisioning checks TYPE/CLASS/RDATA agreement and embedded layouts
with the sender's actual RDATA decoder (RFC 1035 sections 3.3, 3.4 and
4.1.3; RFC 3596 section 2). -/
def RR.RDataValid (r : RR) : Prop :=
  ∃ b tbl s e, (match decodeRData b false tbl (rdataFormat r.type.val r.rclass.val) s e with
    | .ok (d, _) => d == r.rdata
    | .error _ => false) = true

/- RFC text (verbatim):
RFC 1035 3.2.1:
  RDATA           a variable length string of octets that describes the
                  resource.  The format of this information varies
                  according to the TYPE and CLASS of the resource record.

RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.
-/
/-- The record has a checked RDATA layout and an actual sender encoding,
including owner and embedded names. The surrounding message is an encoding
context, not a bound on zone size. Compression may use prior names in that
context (RFC 1035 section 4.1.4). -/
def RR.WireValid (r : RR) : Prop :=
  r.RDataValid ∧ ∃ m b, Encodes m b ∧ r ∈ m.records

/-- A four-octet IPv4 value cannot be provisioned as an IN/AAAA record
(RFC 3596 sections 2.1 and 2.2). This holds for every encoding context. -/
theorem RR.aaaa_not_a (name : Name) (ttl : Fin (2 ^ 32)) (addr : Fin (2 ^ 32)) :
    ¬ RR.WireValid ⟨name, 28, 1, ttl, .a addr⟩ := by
  rintro ⟨⟨b, tbl, s, e, h⟩, _⟩
  change (match decodeRData b false tbl .aaaa s e with
    | .ok (d, _) => d == .a addr
    | .error _ => false) = true at h
  cases he : expectEnd (s + 16) e <;>
    simp [decodeRData, he, bind, Except.bind, pure, Except.pure] at h

/-! ## RRSets (RFC 2181 section 5) -/

/- RFC text (verbatim):
RFC 2181 5.3:
  Two of the record types added by DNS Security (DNSSEC) [RFC2065]
  require special attention when considering the formation of Resource
  Record Sets.  Those are the SIG and NXT records.  It should be noted
  that DNS Security is still very new, and there is, as yet, little
  experience with it.  Readers should be prepared for the information
  related to DNSSEC contained in this document to become outdated as
  the DNS Security specification matures.

RFC 2181 5.3.1:
  Thus, it is specifically permitted for the authority section to
  contain only those SIG RRs with the "type covered" field equal to the
  type field of an answer being returned.  However, where SIG records
  are being returned in the answer section, in response to a query for
  SIG records, or a query for all records associated with a name
  (type=ANY) the entire SIG RRSet must be included, as for any other RR
  type.

RFC 4034 3:
  The TTL value of an RRSIG RR MUST match the TTL value of the RRset it
  covers.  This is an exception to the [RFC2181] rules for TTL values
  of individual RRs within a RRset: individual RRSIG RRs with the same
  owner name will have different TTL values if the RRsets they cover
  have different TTL values.
-/
/-- SIG (24, RFC 2535 4.1) and RRSIG (46, RFC 4034 3.1) carry the TYPE they
cover in their first two RDATA octets. RFC 2181 5.3: these records "require
special attention when considering the formation of Resource Record Sets" (RFC 2181 5.3);
RFC 2181 5.3.1: “it is specifically permitted for the authority section to contain
only those SIG RRs with the "type covered" field equal to the type field of
an answer being returned” (RFC 2181 5.3.1), and each such SIG accompanies, and takes its TTL
from, the RRSet it covers (RFC 4034 3 states the same for RRSIG as "an
exception to the [RFC2181] rules for TTL values"). So for the TTL, repeat
and merge rules these RRs group by type covered as well. For every other
TYPE this is `none`. -/
def RR.covered (r : RR) : Option Bytes :=
  if r.type.val = 24 ∨ r.type.val = 46 then
    match r.rdata with
    | .fields fixed _ _ => some (fixed.take 2)
    | .unknown d => some (d.take 2)
    | _ => none
  else none

/- RFC text (verbatim):
RFC 2181 5:
  Each DNS Resource Record (RR) has a label, class, type, and data.  It
  is meaningless for two records to ever have label, class, type and
  data all equal - servers should suppress such duplicates if
  encountered.  It is however possible for most record types to exist
  with the same label, class and type, but with different data.  Such a
  group of records is hereby defined to be a Resource Record Set
  (RRSet).

RFC 2181 5.3.1:
  A SIG record provides signature (validation) data for another RRSet
  in the DNS.  Where a zone has been signed, every RRSet in the zone
  will have had a SIG record associated with it.  The data type of the
  RRSet is included in the data of the SIG RR, to indicate with which
  particular RRSet this SIG record is associated.  Were the rules above
  applied, whenever a SIG record was included with a response to
  validate that response, the SIG records for all other RRSets
  associated with the appropriate node would also need to be included.
  In some cases, this could be a very large number of records, not
  helped by their being rather large RRs.

  Thus, it is specifically permitted for the authority section to
  contain only those SIG RRs with the "type covered" field equal to the
  type field of an answer being returned.  However, where SIG records
  are being returned in the answer section, in response to a query for
  SIG records, or a query for all records associated with a name
  (type=ANY) the entire SIG RRSet must be included, as for any other RR
  type.

  Servers that receive responses containing SIG records in the
  authority section, or (probably incorrectly) as additional data, must
  understand that the entire RRSet has almost certainly not been
  included.  Thus, they must not cache that SIG record in a way that
  would permit it to be returned should a query for SIG records be
  received at that server.  RFC2065 actually requires that SIG queries
  be directed only to authoritative servers to avoid the problems that
  could be caused here, and while servers exist that do not understand
  the special properties of SIG records, this will remain necessary.
  However, careful design of SIG record processing in new
  implementations should permit this restriction to be relaxed in the
  future, so resolvers do not need to treat SIG record queries
  specially.

  It has been occasionally stated that a received request for a SIG
  record should be forwarded to an authoritative server, rather than
  being answered from data in the cache.  This is not necessary - a
  server that has the knowledge of SIG as a special case for processing
  this way would be better to correctly cache SIG records, taking into
  account their characteristics.  Then the server can determine when it
  is safe to reply from the cache, and when the answer is not available
  and the query must be forwarded.

RFC 2181 5.3.2:
  Next Resource Records (NXT) are even more peculiar.  There will only
  ever be one NXT record in a zone for a particular label, so
  superficially, the RRSet problem is trivial.  However, at a zone cut,
  both the parent zone, and the child zone (superzone and subzone in
  RFC2065 terminology) will have NXT records for the same name.  Those
  two NXT records do not form an RRSet, even where both zones are
  housed at the same server.  NXT RRSets always contain just a single
  RR.  Where both NXT records are visible, two RRSets exist.  However,
  servers are not required to treat this as a special case when
  receiving NXT records in a response.  They may elect to notice the
  existence of two different NXT RRSets, and treat that as they would
  two different RRSets of any other type.  That is, cache one, and
  ignore the other.  Security aware servers will need to correctly
  process the NXT record in the received response though.
-/
/-- Same label, class and type (RFC 2181 section 5), and for SIG and RRSIG the
same type covered (`RR.covered`). -/
def SameRRSet (a b : RR) : Prop :=
  Name.Equiv a.name b.name ∧ a.rclass = b.rclass ∧ a.type = b.type ∧ a.covered = b.covered ∧
  -- RFC 2181 5.3.2 and 6.2: differing NXT records at a cut are separate
  -- singleton sets. ZoneNxtUnique separately forbids conflicting NXT data
  -- within one zone; this distinction must not hide a malformed zone.
  (a.type.val = 30 → a.rdata = b.rdata)

/- RFC text (verbatim):
RFC 2181 5.3.1:
  A SIG record provides signature (validation) data for another RRSet
  in the DNS.  Where a zone has been signed, every RRSet in the zone
  will have had a SIG record associated with it.  The data type of the
  RRSet is included in the data of the SIG RR, to indicate with which
  particular RRSet this SIG record is associated.  Were the rules above
  applied, whenever a SIG record was included with a response to
  validate that response, the SIG records for all other RRSets
  associated with the appropriate node would also need to be included.
  In some cases, this could be a very large number of records, not
  helped by their being rather large RRs.

  Thus, it is specifically permitted for the authority section to
  contain only those SIG RRs with the "type covered" field equal to the
  type field of an answer being returned.  However, where SIG records
  are being returned in the answer section, in response to a query for
  SIG records, or a query for all records associated with a name
  (type=ANY) the entire SIG RRSet must be included, as for any other RR
  type.

  Servers that receive responses containing SIG records in the
  authority section, or (probably incorrectly) as additional data, must
  understand that the entire RRSet has almost certainly not been
  included.  Thus, they must not cache that SIG record in a way that
  would permit it to be returned should a query for SIG records be
  received at that server.  RFC2065 actually requires that SIG queries
  be directed only to authoritative servers to avoid the problems that
  could be caused here, and while servers exist that do not understand
  the special properties of SIG records, this will remain necessary.
  However, careful design of SIG record processing in new
  implementations should permit this restriction to be relaxed in the
  future, so resolvers do not need to treat SIG record queries
  specially.

  It has been occasionally stated that a received request for a SIG
  record should be forwarded to an authoritative server, rather than
  being answered from data in the cache.  This is not necessary - a
  server that has the knowledge of SIG as a special case for processing
  this way would be better to correctly cache SIG records, taking into
  account their characteristics.  Then the server can determine when it
  is safe to reply from the cache, and when the answer is not available
  and the query must be forwarded.
-/
/-- Same label, class and type, with no grouping by type covered: the "SIG
RRSet" of RFC 2181 5.3.1 that a SIG or ANY query returns whole. -/
def SameOwnerType (a b : RR) : Prop :=
  Name.Equiv a.name b.name ∧ a.rclass = b.rclass ∧ a.type = b.type

/- RFC text (verbatim):
RFC 3597 3:
  To enable new RR types to be deployed without server changes, name
  servers and resolvers MUST handle RRs of unknown type transparently.
  That is, they must treat the RDATA section of such RRs as
  unstructured binary data, storing and transmitting it without change
  [RFC1123].
-/
/-- Same label, class, type and data (RFC 2181 section 5). Names in RDATA of
the RFC 1035 formats compare case-insensitively; unknown-type RDATA compares
octet for octet (RFC 3597 6: "Two RRs of the same unknown type are
considered equal when their RDATA is bitwise equal"). -/
def SameRR (a b : RR) : Prop := SameRRSet a b ∧ a.rdata.canon = b.rdata.canon

/- RFC text (verbatim):
RFC 2181 5.2:
  Should a client receive a response containing RRs from an RRSet with
  differing TTLs, it should treat this as an error.  If the RRSet
  concerned is from a non-authoritative source for this data, the
  client should simply ignore the RRSet, and if the values were
  required, seek to acquire them from an authoritative source.  Clients
  that are configured to send all queries to one, or more, particular
  servers should treat those servers as authoritative for this purpose.
  Should an authoritative source send such a malformed RRSet, the
  client should treat the RRs for all purposes as if all TTLs in the
  RRSet had been set to the value of the lowest TTL in the RRSet.  In
  no case may a server send an RRSet with TTLs not all equal.

RFC 2181 5:
  Each DNS Resource Record (RR) has a label, class, type, and data.  It
  is meaningless for two records to ever have label, class, type and
  data all equal - servers should suppress such duplicates if
  encountered.  It is however possible for most record types to exist
  with the same label, class and type, but with different data.  Such a
  group of records is hereby defined to be a Resource Record Set
  (RRSet).

RFC 2181 5.5:
  A Resource Record Set should only be included once in any DNS reply.
  It may occur in any of the Answer, Authority, or Additional
  Information sections, as required.  However it should not be repeated
  in the same, or any other, section, except where explicitly required
  by a specification.  For example, an AXFR response requires the SOA
  record (always an RRSet containing a single RR) be both the first and
  last record of the reply.  Where duplicates are required this way,
  the TTL transmitted in each case must be the same.

RFC 2181 7.1:
  RFC1034, in section 3.7, indicates that the authority section of an
  authoritative answer may contain the SOA record for the zone from
  which the answer was obtained.  When discussing negative caching,
  RFC1034 section 4.3.4 refers to this technique but mentions the
  additional section of the response.  The former is correct, as is
  implied by the example shown in section 6.2.5 of RFC1034.  SOA
  records, if added, are to be placed in the authority section.
-/
/-- The rules of RFC 2181 on a sent response (all requirements, RFC 2181 3):
* RFC 2181 5.2: "In no case may a server send an RRSet with TTLs not all equal":
  every two RRs of one RRSet in the message carry the same TTL. SIG and
  RRSIG group by type covered (`SameRRSet`, RFC 2181 5.3), so SIGs covering
  different RRSets may carry those RRSets' different TTLs.
* RFC 2181 5: two records with label, class, type and data all equal: "servers should
  suppress such duplicates if encountered" (RFC 2181 5): no two RRs of the message are
  the same RR.
* RFC 2181 5.5: "A Resource Record Set should only be included once in any DNS
  reply ... it should not be repeated in the same, or any other, section,
  except where explicitly required by a specification". The exception's
  only case is zone transfer, left out (see the header), so all RRs of one
  RRSet sit in one section. A SIG in the answer and a SIG covering another
  type in the authority section are different groups (RFC 2181 5.3.1), so
  that is not a repeat.
* RFC 2181 7.1: "SOA records, if added, are to be placed in the authority section",
  so none in the additional section. -/
def ResponseRRSetRules (m : Message) : Prop :=
  (∀ a ∈ m.records, ∀ b ∈ m.records, SameRRSet a b → a.ttlRaw = b.ttlRaw) ∧
  m.records.Pairwise (fun a b => ¬ SameRR a b) ∧
  (∀ a ∈ m.answer, ∀ b ∈ m.authority ++ m.additionalRRs, ¬ SameRRSet a b) ∧
  (∀ a ∈ m.authority, ∀ b ∈ m.additionalRRs, ¬ SameRRSet a b) ∧
  (∀ r ∈ m.additionalRRs, r.type.val ≠ RRType.soa)

/- RFC text (verbatim):
RFC 2181 5.2:
  Should a client receive a response containing RRs from an RRSet with
  differing TTLs, it should treat this as an error.  If the RRSet
  concerned is from a non-authoritative source for this data, the
  client should simply ignore the RRSet, and if the values were
  required, seek to acquire them from an authoritative source.  Clients
  that are configured to send all queries to one, or more, particular
  servers should treat those servers as authoritative for this purpose.
  Should an authoritative source send such a malformed RRSet, the
  client should treat the RRs for all purposes as if all TTLs in the
  RRSet had been set to the value of the lowest TTL in the RRSet.  In
  no case may a server send an RRSet with TTLs not all equal.
-/
/-- RFC 2181 5.2: an RR a server sends from the RRs `src` carries the lowest
TTL of its RRSet in `src`: the client "should treat the RRs for all purposes
as if all TTLs in the RRSet had been set to the value of the lowest TTL in
the RRSet. In no case may a server send an RRSet with TTLs not all equal."
When the TTLs of the RRSet in `src` agree, that is their TTL. -/
def LowestTtlFrom (src : List RR) (x : RR) : Prop :=
  ∃ r ∈ src, SameRRSet r x ∧ x.ttlRaw = r.ttlRaw ∧
    ∀ y ∈ src, SameRRSet y x → r.ttlRaw.val ≤ y.ttlRaw.val

/- RFC text (verbatim):
RFC 2181 5:
  Each DNS Resource Record (RR) has a label, class, type, and data.  It
  is meaningless for two records to ever have label, class, type and
  data all equal - servers should suppress such duplicates if
  encountered.  It is however possible for most record types to exist
  with the same label, class and type, but with different data.  Such a
  group of records is hereby defined to be a Resource Record Set
  (RRSet).
-/
/-- The RRs of a list in the RRSet of `a` (RFC 2181 section 5, `SameRRSet`). -/
def rrsetIn (rs : List RR) (a : RR) : List RR :=
  rs.filter fun b =>
    decide (Name.canon a.name = Name.canon b.name) && a.rclass == b.rclass && a.type == b.type &&
      a.covered == b.covered && (a.type.val != 30 || a.rdata == b.rdata)

/- RFC text (verbatim):
RFC 2181 5:
  Each DNS Resource Record (RR) has a label, class, type, and data.  It
  is meaningless for two records to ever have label, class, type and
  data all equal - servers should suppress such duplicates if
  encountered.  It is however possible for most record types to exist
  with the same label, class and type, but with different data.  Such a
  group of records is hereby defined to be a Resource Record Set
  (RRSet).
-/
/-- The RRs of the message in the RRSet of `a`. -/
def Message.rrsetOf (m : Message) (a : RR) : List RR := rrsetIn m.records a

/- RFC text (verbatim):
RFC 2181 5.2:
  Resource Records also have a time to live (TTL).  It is possible for
  the RRs in an RRSet to have different TTLs.  No uses for this have
  been found that cannot be better accomplished in other ways.  This
  can, however, cause partial replies (not marked "truncated") from a
  caching server, where the TTLs for some but not all the RRs in the
  RRSet have expired.

  Consequently the use of differing TTLs in an RRSet is hereby
  deprecated, the TTLs of all RRs in an RRSet must be the same.

  Should a client receive a response containing RRs from an RRSet with
  differing TTLs, it should treat this as an error.  If the RRSet
  concerned is from a non-authoritative source for this data, the
  client should simply ignore the RRSet, and if the values were
  required, seek to acquire them from an authoritative source.  Clients
  that are configured to send all queries to one, or more, particular
  servers should treat those servers as authoritative for this purpose.
  Should an authoritative source send such a malformed RRSet, the
  client should treat the RRs for all purposes as if all TTLs in the
  RRSet had been set to the value of the lowest TTL in the RRSet.  In
  no case may a server send an RRSet with TTLs not all equal.

RFC 2181 8:
  The definition of values appropriate to the TTL field in STD 13 is
  not as clear as it could be, with respect to how many significant
  bits exist, and whether the value is signed or unsigned.  It is
  hereby specified that a TTL value is an unsigned number, with a
  minimum value of 0, and a maximum value of 2147483647.  That is, a
  maximum of 2^31 - 1.  When transmitted, this value shall be encoded
  in the less significant 31 bits of the 32 bit TTL field, with the
  most significant, or sign, bit set to zero.

  Implementations should treat TTL values received with the most
  significant bit set as if the entire value received was zero.

  Implementations are always free to place an upper bound on any TTL
  received, and treat any larger values as if they were that upper
  bound.  The TTL specifies a maximum time to live, not a mandatory
  time to live.
-/
/-- The lowest TTL of the RRSet of `a` (RFC 2181 5.2) under a reading of
each TTL (for received TTLs `RR.ttl`, RFC 2181 section 8). -/
def Message.lowestTtl (read : RR → Nat) (m : Message) (a : RR) : Nat :=
  ((m.rrsetOf a).map read).foldl min (read a)

/- RFC text (verbatim):
RFC 2181 5.2:
  Resource Records also have a time to live (TTL).  It is possible for
  the RRs in an RRSet to have different TTLs.  No uses for this have
  been found that cannot be better accomplished in other ways.  This
  can, however, cause partial replies (not marked "truncated") from a
  caching server, where the TTLs for some but not all the RRs in the
  RRSet have expired.

  Consequently the use of differing TTLs in an RRSet is hereby
  deprecated, the TTLs of all RRs in an RRSet must be the same.

  Should a client receive a response containing RRs from an RRSet with
  differing TTLs, it should treat this as an error.  If the RRSet
  concerned is from a non-authoritative source for this data, the
  client should simply ignore the RRSet, and if the values were
  required, seek to acquire them from an authoritative source.  Clients
  that are configured to send all queries to one, or more, particular
  servers should treat those servers as authoritative for this purpose.
  Should an authoritative source send such a malformed RRSet, the
  client should treat the RRs for all purposes as if all TTLs in the
  RRSet had been set to the value of the lowest TTL in the RRSet.  In
  no case may a server send an RRSet with TTLs not all equal.
-/
/-- Whether the RRSet of `a` holds TTLs that differ under a reading. With
the raw field (`fun r => r.ttlRaw.val`) this is whether the TTLs as received
differ. -/
def Message.ttlsDiffer (read : RR → Nat) (m : Message) (a : RR) : Bool :=
  !((m.rrsetOf a).map read).all (· == m.lowestTtl read a)

/- RFC text (verbatim):
RFC 1035 4.1.1:
  Note that the contents of the answer section may have
  multiple owner names because of aliases.  The AA bit
  corresponds to the name which matches the query name, or
  the first owner name in the answer section.
-/
/-- RFC 1035 4.1.1: the AA bit "corresponds to the name which matches the
query name, or the first owner name in the answer section". So AA marks as
authoritative only answer RRs owned by one of those names; RRs in the
authority and additional sections are not covered by it. -/
def AaCovers (m : Message) (a : RR) : Prop :=
  m.header.aa = true ∧ a ∈ m.answer ∧
  if m.question = [] then
    ∃ f, m.answer.head? = some f ∧ Name.Equiv a.name f.name
  else
    ∃ q ∈ m.question, Name.Equiv a.name q.qname

/- RFC text (verbatim):
RFC 2181 5.2:
  Should a client receive a response containing RRs from an RRSet with
  differing TTLs, it should treat this as an error.  If the RRSet
  concerned is from a non-authoritative source for this data, the
  client should simply ignore the RRSet, and if the values were
  required, seek to acquire them from an authoritative source.  Clients
  that are configured to send all queries to one, or more, particular
  servers should treat those servers as authoritative for this purpose.
  Should an authoritative source send such a malformed RRSet, the
  client should treat the RRs for all purposes as if all TTLs in the
  RRSet had been set to the value of the lowest TTL in the RRSet.  In
  no case may a server send an RRSet with TTLs not all equal.
-/
/-- RFC 2181 5.2: whether the data of `a` comes from an authoritative
source. "Clients that are configured to send all queries to one, or more,
particular servers should treat those servers as authoritative for this
purpose" (RFC 2181 5.2): `configured` says the reply came from such a server (a
requirement, RFC 2181 3). -/
def AuthoritativeSource (configured : Bool) (m : Message) (a : RR) : Prop :=
  configured = true ∨ AaCovers m a

/- RFC text (verbatim):
RFC 2181 5.2:
  Should a client receive a response containing RRs from an RRSet with
  differing TTLs, it should treat this as an error.  If the RRSet
  concerned is from a non-authoritative source for this data, the
  client should simply ignore the RRSet, and if the values were
  required, seek to acquire them from an authoritative source.  Clients
  that are configured to send all queries to one, or more, particular
  servers should treat those servers as authoritative for this purpose.
  Should an authoritative source send such a malformed RRSet, the
  client should treat the RRs for all purposes as if all TTLs in the
  RRSet had been set to the value of the lowest TTL in the RRSet.  In
  no case may a server send an RRSet with TTLs not all equal.

RFC 2181 8:
  Implementations are always free to place an upper bound on any TTL
  received, and treat any larger values as if they were that upper
  bound.  The TTL specifies a maximum time to live, not a mandatory
  time to live.
-/
/-- RFC 2181 5.2 and 8 (requirements, RFC 2181 3): the treatment of the RRSet
of `a` in a received response, as the TTL the client uses for it, or `none`
when it ignores the RRSet. Each TTL is read as section 8 requires (`RR.ttl`:
top bit set reads as zero).
* Equal TTLs: that TTL.
* Differing TTLs (an error), from an authoritative source: "the client
  should treat the RRs for all purposes as if all TTLs in the RRSet had been
  set to the value of the lowest TTL in the RRSet".
* Differing TTLs from a non-authoritative source: "the client should simply
  ignore the RRSet".
Section 8: "Implementations are always free to place an upper bound on any
TTL received, and treat any larger values as if they were that upper bound",
so where the RRSet is used its TTL may be any value up to the one above,
and never more ("The TTL specifies a maximum time to live"). -/
def RRSetTtl (configured : Bool) (m : Message) (a : RR) (t : Option Nat) : Prop :=
  (m.ttlsDiffer RR.ttl a = false → ∃ c, t = some c ∧ c ≤ m.lowestTtl RR.ttl a) ∧
  (m.ttlsDiffer RR.ttl a = true → AuthoritativeSource configured m a →
    ∃ c, t = some c ∧ c ≤ m.lowestTtl RR.ttl a) ∧
  (m.ttlsDiffer RR.ttl a = true → ¬ AuthoritativeSource configured m a → t = none)

/- RFC text (verbatim):
RFC 2181 5.2:
  Resource Records also have a time to live (TTL).  It is possible for
  the RRs in an RRSet to have different TTLs.  No uses for this have
  been found that cannot be better accomplished in other ways.  This
  can, however, cause partial replies (not marked "truncated") from a
  caching server, where the TTLs for some but not all the RRs in the
  RRSet have expired.

  Consequently the use of differing TTLs in an RRSet is hereby
  deprecated, the TTLs of all RRs in an RRSet must be the same.

  Should a client receive a response containing RRs from an RRSet with
  differing TTLs, it should treat this as an error.  If the RRSet
  concerned is from a non-authoritative source for this data, the
  client should simply ignore the RRSet, and if the values were
  required, seek to acquire them from an authoritative source.  Clients
  that are configured to send all queries to one, or more, particular
  servers should treat those servers as authoritative for this purpose.
  Should an authoritative source send such a malformed RRSet, the
  client should treat the RRs for all purposes as if all TTLs in the
  RRSet had been set to the value of the lowest TTL in the RRSet.  In
  no case may a server send an RRSet with TTLs not all equal.
-/
/-- RFC 2181 5.2: rejected nonauthoritative unequal-TTL data that is needed
must be sought from an authoritative source. `sought` lists the owner,
class and type of the authoritative queries actually initiated. -/
def ReacquireRejectedRRSet (configured : Bool) (m : Message) (needed : List RR)
    (sought : List Question) : Prop :=
  ∀ a ∈ needed, a ∈ m.records → m.ttlsDiffer RR.ttl a = true →
    ¬ AuthoritativeSource configured m a →
    ∃ q ∈ sought, Name.Equiv q.qname a.name ∧ q.qtype = a.type ∧ q.qclass = a.rclass

/-! ## Zone data rules (RFC 2181 section 10)

Stated over a set of RRs a server holds; responses carry data from such sets.
-/

/- RFC text (verbatim):
RFC 2181 10.1:
  The DNS CNAME ("canonical name") record exists to provide the
  canonical name associated with an alias name.  There may be only one
  such canonical name for any one alias.  That name should generally be
  a name that exists elsewhere in the DNS, though there are some rare
  applications for aliases with the accompanying canonical name
  undefined in the DNS.  An alias name (label of a CNAME record) may,
  if DNSSEC is in use, have SIG, NXT, and KEY RRs, but may have no
  other data.  That is, for any label in the DNS (any domain name)
  exactly one of the following is true:

    + one CNAME record exists, optionally accompanied by SIG, NXT, and
      KEY RRs,
    + one or more records exist, none being CNAME records,
    + the name exists, but has no associated RRs of any type,
    + the name does not exist at all.
-/
def isAlias (rs : List RR) (n : Name) (cls : Fin (2 ^ 16)) : Prop :=
  ∃ c ∈ rs, c.type.val = RRType.cname ∧ Name.Equiv c.name n ∧ c.rclass = cls

/- RFC text (verbatim):
RFC 2181 10.1:
  The DNS CNAME ("canonical name") record exists to provide the
  canonical name associated with an alias name.  There may be only one
  such canonical name for any one alias.  That name should generally be
  a name that exists elsewhere in the DNS, though there are some rare
  applications for aliases with the accompanying canonical name
  undefined in the DNS.  An alias name (label of a CNAME record) may,
  if DNSSEC is in use, have SIG, NXT, and KEY RRs, but may have no
  other data.  That is, for any label in the DNS (any domain name)
  exactly one of the following is true:

    + one CNAME record exists, optionally accompanied by SIG, NXT, and
      KEY RRs,
    + one or more records exist, none being CNAME records,
    + the name exists, but has no associated RRs of any type,
    + the name does not exist at all.

RFC 4035 2.5:
  If a CNAME RRset is present at a name in a signed zone, appropriate
  RRSIG and NSEC RRsets are REQUIRED at that name.  A KEY RRset at that
  name for secure dynamic update purposes is also allowed ([RFC3007]).
  Other types MUST NOT be present at that name.

  This is a modification to the original CNAME definition given in
  [RFC1034].  The original definition of the CNAME RR did not allow any
  other types to coexist with a CNAME record, but a signed zone
  requires NSEC and RRSIG RRs for every authoritative name.  To resolve
  this conflict, this specification modifies the definition of the
  CNAME resource record to allow it to coexist with NSEC and RRSIG RRs.
-/
/-- RFC 2181 10.1: a name with a CNAME has exactly one CNAME and no other
ordinary data. SIG, NXT and KEY are the legacy exceptions; RFC 4035
section 2.5 adds RRSIG and NSEC, independently of signature verification. -/
def CnameExclusive (rs : List RR) : Prop :=
  ∀ a ∈ rs, a.type.val = RRType.cname → ∀ b ∈ rs, Name.Equiv b.name a.name → b.rclass = a.rclass →
    b.type.val = 24 ∨ b.type.val = 25 ∨ b.type.val = 30 ∨ b.type.val = 46 ∨ b.type.val = 47 ∨
    (b.type.val = RRType.cname ∧ b.rdata.canon = a.rdata.canon)

/- RFC text (verbatim):
RFC 2181 10.2:
  Confusion about canonical names has lead to a belief that a PTR
  record should have exactly one RR in its RRSet.  This is incorrect,
  the relevant section of RFC1034 (section 3.6.2) indicates that the
  value of a PTR record should be a canonical name.  That is, it should
  not be an alias.  There is no implication in that section that only
  one PTR record is permitted for a name.  No such restriction should
  be inferred.

  Note that while the value of a PTR record must not be an alias, there
  is no requirement that the process of resolving a PTR record not
  encounter any aliases.  The label that is being looked up for a PTR
  value might have a CNAME record.  That is, it might be an alias.  The
  value of that CNAME RR, if not another alias, which it should not be,
  will give the location where the PTR record is found.  That record
  gives the result of the PTR type lookup.  This final result, the
  value of the PTR RR, is the label which must not be an alias.

RFC 2181 10.3:
  The domain name used as the value of a NS resource record, or part of
  the value of a MX resource record must not be an alias.  Not only is
  the specification clear on this point, but using an alias in either
  of these positions neither works as well as might be hoped, nor well
  fulfills the ambition that may have led to this approach.  This
  domain name must have as its value one or more address records.
  Currently those will be A records, however in the future other record
  types giving addressing information may be acceptable.  It can also
  have other RRs, but never a CNAME RR.

  Searching for either NS or MX records causes "additional section
  processing" in which address records associated with the value of the
  record sought are appended to the answer.  This helps avoid needless
  extra queries that are easily anticipated when the first was made.

  Additional section processing does not include CNAME records, let
  alone the address records that may be associated with the canonical
  name derived from the alias.  Thus, if an alias is used as the value
  of an NS or MX record, no address will be returned with the NS or MX
  value.  This can cause extra queries, and extra network burden, on
  every query.  It is trivial for the DNS administrator to avoid this
  by resolving the alias and placing the canonical name directly in the
  affected record just once when it is updated or installed.  In some
  particular hard cases the lack of the additional section address
  records in the results of a NS lookup can cause the request to fail.
-/
/-- RFC 2181 10.2, 10.3: the value of a PTR, NS or MX must not be an alias. -/
def TargetsNotAliases (rs : List RR) : Prop :=
  ∀ a ∈ rs,
    (∀ n, a.rdata = .ns n → ¬ isAlias rs n a.rclass) ∧
    (∀ n, a.rdata = .ptr n → ¬ isAlias rs n a.rclass) ∧
    (∀ p n, a.rdata = .mx p n → ¬ isAlias rs n a.rclass)

/- RFC text (verbatim):
RFC 2181 10.3:
  The domain name used as the value of a NS resource record, or part of
  the value of a MX resource record must not be an alias.  Not only is
  the specification clear on this point, but using an alias in either
  of these positions neither works as well as might be hoped, nor well
  fulfills the ambition that may have led to this approach.  This
  domain name must have as its value one or more address records.
  Currently those will be A records, however in the future other record
  types giving addressing information may be acceptable.  It can also
  have other RRs, but never a CNAME RR.
-/
/-- An address record for `n` in class `cls`: A (RFC 1035 3.4.1) or AAAA
(RFC 3596 2.1). RFC 2181 10.3: "Currently those will be A records, however in
the future other record types giving addressing information may be
acceptable" (RFC 2181 10.3); RFC 3596 is that record type for IPv6. -/
def hasAddress (rs : List RR) (n : Name) (cls : Fin (2 ^ 16)) : Prop :=
  ∃ r ∈ rs, (r.type.val = RRType.a ∨ r.type.val = RRType.aaaa) ∧ Name.Equiv r.name n ∧
    r.rclass = cls

/- RFC text (verbatim):
RFC 2181 10.3:
  The domain name used as the value of a NS resource record, or part of
  the value of a MX resource record must not be an alias.  Not only is
  the specification clear on this point, but using an alias in either
  of these positions neither works as well as might be hoped, nor well
  fulfills the ambition that may have led to this approach.  This
  domain name must have as its value one or more address records.
  Currently those will be A records, however in the future other record
  types giving addressing information may be acceptable.  It can also
  have other RRs, but never a CNAME RR.
-/
/-- RFC 2181 10.3: the domain name used as the value of an NS record, or as
the exchange of an MX record, "must have as its value one or more address
records". `rs` is the DNS data the rule is checked over: the zone holding
the NS or MX record together with the data of the zones holding the targets. -/
def NsMxTargetsHaveAddresses (rs : List RR) : Prop :=
  ∀ a ∈ rs,
    (∀ n, a.rdata = .ns n → hasAddress rs n a.rclass) ∧
    (∀ p n, a.rdata = .mx p n → hasAddress rs n a.rclass)

/- RFC text (verbatim):
RFC 2782 "The format of the SRV RR":
  Target
       The domain name of the target host.  There MUST be one or more
       address records for this name, the name MUST NOT be an alias (in
       the sense of RFC 1034 or RFC 2181).  Implementors are urged, but
       not required, to return the address record(s) in the Additional
       Data section.  Unless and until permitted by future standards
       action, name compression is not to be used for this field.

       A Target of "." means that the service is decidedly not
       available at this domain.
-/
/-- RFC 2782 Target: a non-root SRV target is a canonical host with at
least one address. Root instead means that service is unavailable. These
are facts about provisioned DNS data, not extra bytes in the SRV packet. -/
def SrvTargetsValid (rs : List RR) : Prop :=
  ∀ r ∈ rs, r.type.val = 33 → ∀ fixed n, r.rdata = .fields fixed [n] [] → n ≠ [] →
    ¬ isAlias rs n r.rclass ∧ hasAddress rs n r.rclass

/- RFC text (verbatim):
RFC 2181 10.2:
  Note that while the value of a PTR record must not be an alias, there
  is no requirement that the process of resolving a PTR record not
  encounter any aliases.  The label that is being looked up for a PTR
  value might have a CNAME record.  That is, it might be an alias.  The
  value of that CNAME RR, if not another alias, which it should not be,
  will give the location where the PTR record is found.  That record
  gives the result of the PTR type lookup.  This final result, the
  value of the PTR RR, is the label which must not be an alias.

RFC 2181 10.3:
  The domain name used as the value of a NS resource record, or part of
  the value of a MX resource record must not be an alias.  Not only is
  the specification clear on this point, but using an alias in either
  of these positions neither works as well as might be hoped, nor well
  fulfills the ambition that may have led to this approach.  This
  domain name must have as its value one or more address records.
  Currently those will be A records, however in the future other record
  types giving addressing information may be acceptable.  It can also
  have other RRs, but never a CNAME RR.

RFC 2782 "The format of the SRV RR":
  Target
       The domain name of the target host.  There MUST be one or more
       address records for this name, the name MUST NOT be an alias (in
       the sense of RFC 1034 or RFC 2181).  Implementors are urged, but
       not required, to return the address record(s) in the Additional
       Data section.  Unless and until permitted by future standards
       action, name compression is not to be used for this field.

RFC 2782 "The format of the SRV RR":
  A Target of "." means that the service is decidedly not
  available at this domain.
-/
/-- The targets of an RR that RFC 2181 10.2 and 10.3 and RFC 2782 constrain,
each with whether it also needs an address.
* RFC 2181 10.2: "the value of a PTR record must not be an alias" (RFC 2181 10.2).
* RFC 2181 10.3: "The domain name used as the value of a NS resource
  record, or part of the value of a MX resource record must not be an
  alias. ... This domain name must have as its value one or more address
  records." (RFC 2181 10.3)
* RFC 2782 Target: "The domain name of the target host. There MUST be one or
  more address records for this name, the name MUST NOT be an alias (in the
  sense of RFC 1034 or RFC 2181)." ... “A Target of "." means that the
  service is decidedly not available at this domain” (RFC 2782 Target), so a root target has
  no requirement. -/
def targetRequirements (r : RR) : List (Name × Bool) :=
  match r.rdata with
  | .ns n | .mx _ n => [(n, true)]
  | .ptr n => [(n, false)]
  | .fields _ [n] [] => if r.type.val = 33 ∧ n ≠ [] then [(n, true)] else []
  | _ => []

/- RFC text (verbatim):
RFC 2181 10.2:
  Confusion about canonical names has lead to a belief that a PTR
  record should have exactly one RR in its RRSet.  This is incorrect,
  the relevant section of RFC1034 (section 3.6.2) indicates that the
  value of a PTR record should be a canonical name.  That is, it should
  not be an alias.  There is no implication in that section that only
  one PTR record is permitted for a name.  No such restriction should
  be inferred.

  Note that while the value of a PTR record must not be an alias, there
  is no requirement that the process of resolving a PTR record not
  encounter any aliases.  The label that is being looked up for a PTR
  value might have a CNAME record.  That is, it might be an alias.  The
  value of that CNAME RR, if not another alias, which it should not be,
  will give the location where the PTR record is found.  That record
  gives the result of the PTR type lookup.  This final result, the
  value of the PTR RR, is the label which must not be an alias.

RFC 2181 10.3:
  The domain name used as the value of a NS resource record, or part of
  the value of a MX resource record must not be an alias.  Not only is
  the specification clear on this point, but using an alias in either
  of these positions neither works as well as might be hoped, nor well
  fulfills the ambition that may have led to this approach.  This
  domain name must have as its value one or more address records.
  Currently those will be A records, however in the future other record
  types giving addressing information may be acceptable.  It can also
  have other RRs, but never a CNAME RR.

  Searching for either NS or MX records causes "additional section
  processing" in which address records associated with the value of the
  record sought are appended to the answer.  This helps avoid needless
  extra queries that are easily anticipated when the first was made.

  Additional section processing does not include CNAME records, let
  alone the address records that may be associated with the canonical
  name derived from the alias.  Thus, if an alias is used as the value
  of an NS or MX record, no address will be returned with the NS or MX
  value.  This can cause extra queries, and extra network burden, on
  every query.  It is trivial for the DNS administrator to avoid this
  by resolving the alias and placing the canonical name directly in the
  affected record just once when it is updated or installed.  In some
  particular hard cases the lack of the additional section address
  records in the results of a NS lookup can cause the request to fail.

RFC 2782 "The format of the SRV RR":
  Target
       The domain name of the target host.  There MUST be one or more
       address records for this name, the name MUST NOT be an alias (in
       the sense of RFC 1034 or RFC 2181).  Implementors are urged, but
       not required, to return the address record(s) in the Additional
       Data section.  Unless and until permitted by future standards
       action, name compression is not to be used for this field.

       A Target of "." means that the service is decidedly not
       available at this domain.
-/
/-- RFC 2181 10.2 and 10.3 and RFC 2782 Target, for the records `served` that
a server holds: no target is an alias, and each NS, MX and SRV target has an
address, in the server's data together with `external`, the data of the
other authorities for the names the server holds no data for. -/
def TargetRules (served external : List RR) : Prop :=
  ∀ r ∈ served, ∀ target ∈ targetRequirements r,
    ¬ isAlias (served ++ external) target.1 r.rclass ∧
    (target.2 = true → hasAddress (served ++ external) target.1 r.rclass)

/- RFC text (verbatim):
RFC 2181 10.2:
  Confusion about canonical names has lead to a belief that a PTR
  record should have exactly one RR in its RRSet.  This is incorrect,
  the relevant section of RFC1034 (section 3.6.2) indicates that the
  value of a PTR record should be a canonical name.  That is, it should
  not be an alias.  There is no implication in that section that only
  one PTR record is permitted for a name.  No such restriction should
  be inferred.

  Note that while the value of a PTR record must not be an alias, there
  is no requirement that the process of resolving a PTR record not
  encounter any aliases.  The label that is being looked up for a PTR
  value might have a CNAME record.  That is, it might be an alias.  The
  value of that CNAME RR, if not another alias, which it should not be,
  will give the location where the PTR record is found.  That record
  gives the result of the PTR type lookup.  This final result, the
  value of the PTR RR, is the label which must not be an alias.

RFC 2181 10.3:
  The domain name used as the value of a NS resource record, or part of
  the value of a MX resource record must not be an alias.  Not only is
  the specification clear on this point, but using an alias in either
  of these positions neither works as well as might be hoped, nor well
  fulfills the ambition that may have led to this approach.  This
  domain name must have as its value one or more address records.
  Currently those will be A records, however in the future other record
  types giving addressing information may be acceptable.  It can also
  have other RRs, but never a CNAME RR.

  Searching for either NS or MX records causes "additional section
  processing" in which address records associated with the value of the
  record sought are appended to the answer.  This helps avoid needless
  extra queries that are easily anticipated when the first was made.

  Additional section processing does not include CNAME records, let
  alone the address records that may be associated with the canonical
  name derived from the alias.  Thus, if an alias is used as the value
  of an NS or MX record, no address will be returned with the NS or MX
  value.  This can cause extra queries, and extra network burden, on
  every query.  It is trivial for the DNS administrator to avoid this
  by resolving the alias and placing the canonical name directly in the
  affected record just once when it is updated or installed.  In some
  particular hard cases the lack of the additional section address
  records in the results of a NS lookup can cause the request to fail.

RFC 2782 "The format of the SRV RR":
  Target
       The domain name of the target host.  There MUST be one or more
       address records for this name, the name MUST NOT be an alias (in
       the sense of RFC 1034 or RFC 2181).  Implementors are urged, but
       not required, to return the address record(s) in the Additional
       Data section.  Unless and until permitted by future standards
       action, name compression is not to be used for this field.

       A Target of "." means that the service is decidedly not
       available at this domain.
-/
/-- The part of RFC 2181 10.2 and 10.3 and RFC 2782 Target that the other
authorities' data `external` meets, for the targets of `served` that the
server holds no authoritative data for (`held n cls` says it does). The
facts about those targets are theirs: `external` holds nothing for a name
the server holds, and for each other target of a served record it holds no
alias and, where an address is required, an address. -/
def ExternalTargetsValid (held : Name → Fin (2 ^ 16) → Prop) (served external : List RR) : Prop :=
  (∀ x ∈ external, ¬ held x.name x.rclass) ∧
  ∀ r ∈ served, ∀ target ∈ targetRequirements r, ¬ held target.1 r.rclass →
    ¬ isAlias external target.1 r.rclass ∧
    (target.2 = true → hasAddress external target.1 r.rclass)

/- RFC text (verbatim):
RFC 2874 3.1.1:
  o  An IPv6 address suffix, encoded in network order (high-order octet
     first).  There MUST be exactly enough octets in this field to
     contain a number of bits equal to 128 minus prefix length, with 0
     to 7 leading pad bits to make this field an integral number of
     octets.  Pad bits, if present, MUST be set to zero when loading a
     zone file and ignored (other than for SIG [DNSSEC] verification)
     on reception.
-/
/-- RFC 2874 3.1.1, the A6 address suffix: "There MUST be exactly enough
octets in this field to contain a number of bits equal to 128 minus prefix
length, with 0 to 7 leading pad bits to make this field an integral number
of octets. Pad bits, if present, MUST be set to zero when loading a zone
file and ignored (other than for SIG [DNSSEC] verification) on reception."
This is the loading half: in a loaded IN A6 record the leading pad bits of
the first suffix octet are zero. Reception does not check them. -/
def A6PadsOnLoad (r : RR) : Prop :=
  r.type.val = 38 → r.rclass.val = 1 →
    ∀ plen address names tail, r.rdata = .fields (plen :: address) names tail →
      plen.toNat % 8 ≠ 0 → (address.headD 0).toNat < 2 ^ (8 - plen.toNat % 8)

/- RFC text (verbatim):
RFC 1035 3.3:
  The following RR definitions are expected to occur, at least
  potentially, in all classes.  In particular, NS, SOA, CNAME, and PTR
  will be used in all classes, and have the same format in all classes.
  Because their RDATA format is known, all domain names in the RDATA
  section of these RRs may be compressed.

  <domain-name> is a domain name represented as a series of labels, and
  terminated by a label with zero length.  <character-string> is a single
  length octet followed by that number of characters.  <character-string>
  is treated as binary information, and can be up to 256 characters in
  length (including the length octet).

RFC 1035 3.2.1:
  RDATA           a variable length string of octets that describes the
                  resource.  The format of this information varies
                  according to the TYPE and CLASS of the resource record.
-/
/-- The RDATA octets of an RR written out in place, every embedded name
in full (no message-relative pointer): RFC 1035 3.3 and 3.4 give each
layout, RFC 3597 3 keeps unknown RDATA as its octets. -/
def flatRData : RData → Bytes
  | .a a => beBytes 4 a.val
  | .ns n | .md n | .mf n | .cname n | .mb n | .mg n | .mr n | .ptr n => n.flat
  | .soa mn rn serial refresh retry expire minimum =>
      mn.flat ++ rn.flat ++
        ([serial, refresh, retry, expire, minimum].flatMap fun n => beBytes 4 n.val)
  | .null b | .unknown b => b
  | .wks a p bitmap => beBytes 4 a.val ++ [p.val.toUInt8] ++ bitmap
  | .hinfo cpu os => (cpu.length.toUInt8 :: cpu) ++ (os.length.toUInt8 :: os)
  | .minfo rn en => rn.flat ++ en.flat
  | .mx p n => beBytes 2 p.val ++ n.flat
  | .txt strings => strings.flatMap fun s => s.length.toUInt8 :: s
  | .aaaa a => beBytes 16 a.val
  | .fields fixed names suffix => fixed ++ (names.flatMap Name.flat) ++ suffix

/- RFC text (verbatim):
RFC 1035 3.2.1:
  RDLENGTH        an unsigned 16 bit integer that specifies the length in
                  octets of the RDATA field.

RFC 1035 3.2.1:
  RDATA           a variable length string of octets that describes the
                  resource.  The format of this information varies
                  according to the TYPE and CLASS of the resource record.
-/
/-- A loaded RR has the RDATA layout of its TYPE and CLASS. RFC 1035 3.2.1
and 4.1.3: "RDLENGTH an unsigned 16 bit integer that specifies the length in
octets of the RDATA field", and "RDATA a variable length string of octets
that describes the resource. The format of this information varies
according to the TYPE and CLASS of the resource record." The RDATA written
out in place (`flatRData`) fits RDLENGTH and reads back, with the sender's
decoder for its TYPE and CLASS (`rdataFormat`), as the same RDATA.
At the provisioning/zone-loading boundary, RFC 8659 4.1 also requires CAA
records to clear all reserved flag bits, and RFC 4034 4.1.2 / RFC 6895 3.1
require NSEC type bit maps to clear pseudo-type bits (OPT, TKEY, TSIG, QTYPEs);
resolvers relaying upstream records ignore those bits instead of rejecting them. -/
def RDataOnLoad (r : RR) : Prop :=
  let b := flatRData r.rdata
  b.length < 2 ^ 16 ∧
    (match decodeRData b false [] (rdataFormat r.type.val r.rclass.val) 0 b.length with
     | .ok (rd, _) => rd = r.rdata
     | .error _ => False) ∧
    (r.type.val = 257 → match r.rdata with | .fields f _ _ => octet f 0 % 128 = 0 | _ => True) ∧
    (r.type.val = 47 → match r.rdata with | .fields _ _ t => typeBitmapsNoPseudo t = true | _ => True)

instance (r : RR) : Decidable (RDataOnLoad r) := by
  unfold RDataOnLoad
  dsimp only
  cases decodeRData (flatRData r.rdata) false [] (rdataFormat r.type.val r.rclass.val)
    0 (flatRData r.rdata).length with
  | error _ => cases r.rdata <;> infer_instance
  | ok p => cases p; cases r.rdata <;> infer_instance

/- RFC text (verbatim):
RFC 1034 4.1:
  A given zone will be available from several name servers to insure its
  availability in spite of host or communication link failure.  By
  administrative fiat, we require every zone to be available on at least
  two servers, and many zones have more redundancy than that.
-/
/-- RFC 1034 4.1: "A given zone will be available from several name servers
to insure its availability in spite of host or communication link failure.
By administrative fiat, we require every zone to be available on at least
two servers, and many zones have more redundancy than that." The rule binds
the zone's administration across servers. `available server origin cls`
is the deployment's actual service relation, indexed by server identity:
servers are hosts, not NS names or interface addresses, so two aliases for
one server are one server. -/
def ZoneAvailableOnTwoServers {Server : Type}
    (available : Server → Name → Fin (2 ^ 16) → Prop) (origin : Name) (cls : Fin (2 ^ 16)) :
    Prop :=
  ∃ first second, first ≠ second ∧ available first origin cls ∧ available second origin cls

/- RFC text (verbatim):
RFC 1035 3.3.1:
  CNAME RRs cause no additional section processing, but name servers may
  choose to restart the query at the canonical name in certain cases.  See
  the description of name server logic in [RFC-1034] for details.

RFC 3596 2.3:
  A type AAAA query does not trigger additional section processing.

RFC 1035 3.3.9:
  MX records cause type A additional section processing for the host
  specified by EXCHANGE.  The use of MX RRs is explained in detail in
  [RFC-974].
-/
/-- RFC 1035 section 3.3 and RFC 3596 2.3: whether an RR of this TYPE in a
response triggers additional section processing. NS (3.3.11), MD (3.3.4),
MF (3.3.5), MB (3.3.3) and MX (3.3.9) do. CNAME, SOA, MG, MR, NULL, PTR,
HINFO, MINFO, TXT, A and WKS "cause no additional section processing"
(3.3.1-3.4.2), and "A type AAAA query does not trigger additional section
processing" (RFC 3596 2.3). RFC 3596 3 adds SRV (33) to the types that "perform
type A additional section processing" (RFC 3596 3). What the processing adds is
`AdditionalAddresses`. -/
def triggersAdditional (type : Nat) : Bool :=
  type == RRType.ns || type == RRType.md || type == RRType.mf || type == RRType.mb ||
    type == RRType.mx || type == 33

/- RFC text (verbatim):
RFC 1035 3.3.11:
  NS records cause both the usual additional section processing to locate
  a type A record, and, when used in a referral, a special search of the
  zone in which they reside for glue information.

RFC 1035 3.3.9:
  MX records cause type A additional section processing for the host
  specified by EXCHANGE.  The use of MX RRs is explained in detail in
  [RFC-974].

RFC 1035 3.3.3:
  MB records cause additional section processing which looks up an A type
  RRs corresponding to MADNAME.

RFC 3596 3:
  All existing query types that perform type A additional section
  processing, i.e., name server (NS), location of services (SRV) and
  mail exchange (MX) query types, must be redefined to perform both
  type A and type AAAA additional section processing.  These
  definitions mean that a name server must add any relevant IPv4
  addresses and any relevant IPv6 addresses available locally to the
  additional section of a response when processing any one of the above
  queries.
-/
/-- The name whose addresses additional section processing looks up for an
RR, and whether AAAA records are looked up as well as A.
* RFC 1035 3.3.11 (NS: "the usual additional section processing to locate a
  type A record", RFC 1035 3.3.11), RFC 1035 3.3.9 (MX: "type A additional section processing for the
  host specified by EXCHANGE", RFC 1035 3.3.9), RFC 1035 3.3.3, 3.3.4, 3.3.5 (MB, MD, MF: "looks up an
  A type" record for MADNAME, RFC 1035 3.3.3).
* RFC 3596 3: NS, SRV and MX "must be redefined to perform both type A and
  type AAAA additional section processing". MB, MD and MF are not
  redefined, so they stay A only. RFC 2782 Target uses root as the unavailable
  service sentinel, rather than a host whose addresses should be added. -/
def additionalTarget (r : RR) : Option (Name × Bool) :=
  match r.rdata with
  | .ns n => some (n, true)
  | .mx _ n => some (n, true)
  | .mb n => some (n, false)
  | .md n => some (n, false)
  | .mf n => some (n, false)
  | .fields _ [n] [] => if r.type.val = 33 ∧ n ≠ [] then some (n, true) else none
  | _ => none

/- RFC text (verbatim):
RFC 3596 3:
  All existing query types that perform type A additional section
  processing, i.e., name server (NS), location of services (SRV) and
  mail exchange (MX) query types, must be redefined to perform both
  type A and type AAAA additional section processing.  These
  definitions mean that a name server must add any relevant IPv4
  addresses and any relevant IPv6 addresses available locally to the
  additional section of a response when processing any one of the above
  queries.
-/
/-- RFC 3596 3: "a name server must add any relevant IPv4 addresses and any
relevant IPv6 addresses available locally to the additional section of a
response when processing any one of the above queries", and RFC 1035 3.3
for the A lookup of MB, MD and MF. `held` is the data available to the
server (its zones and its cache); `full` is the response it built, before
any truncation drops additional data (RFC 2181 9 lets a response that does
not fit leave such data out, `Truncation`). For each NS, MD, MF, MB, MX and
SRV record in the answer or authority section, every A record, and for NS,
MX and SRV every AAAA record, that `held` contains for the target name in the
record's class is in the response: in the additional section, or already
in the answer section (where RFC 2181 5.5 forbids repeating it,
`ResponseRRSetRules`). -/
def AdditionalAddresses (held : List RR) (full : Message) : Prop :=
  ∀ r ∈ full.answer ++ full.authority, ∀ n six, additionalTarget r = some (n, six) →
    ∀ a ∈ held, Name.Equiv a.name n → a.rclass = r.rclass →
      (a.type.val = RRType.a ∨ (six = true ∧ a.type.val = RRType.aaaa)) →
      ∃ x ∈ full.answer ++ full.additionalRRs, SameRR x a

/- RFC text (verbatim):
RFC 1035 3.2.3:
  QTYPE fields appear in the question part of a query.  QTYPES are a
  superset of TYPEs, hence all TYPEs are valid QTYPEs.  In addition, the
  following QTYPEs are defined:

  AXFR            252 A request for a transfer of an entire zone

  MAILB           253 A request for mailbox-related records (MB, MG or MR)

  MAILA           254 A request for mail agent RRs (Obsolete - see MX)

  *               255 A request for all records

RFC 1035 3.2.3:
  QTYPE fields appear in the question part of a query.  QTYPES are a
  superset of TYPEs, hence all TYPEs are valid QTYPEs.  In addition, the
  following QTYPEs are defined:
-/
/-- RFC 1035 3.2.3: the record types selected by an ordinary or meta QTYPE. -/
def QuestionSelectsType (qtype type : Nat) : Prop :=
  qtype = type ∨ qtype = RRType.any ∨
  (qtype = RRType.mailb ∧ (type = RRType.mb ∨ type = RRType.mg ∨ type = RRType.mr)) ∨
  (qtype = RRType.maila ∧ (type = RRType.md ∨ type = RRType.mf))

instance (qtype type : Nat) : Decidable (QuestionSelectsType qtype type) := by
  unfold QuestionSelectsType; infer_instance

/- RFC text (verbatim):
RFC 2181 5.1:
  A query for a specific (or non-specific) label, class, and type, will
  always return all records in the associated RRSet - whether that be
  one or more RRs.  The response must be marked as "truncated" if the
  entire RRSet will not fit in the response.

RFC 2181 5.3.1:
  Thus, it is specifically permitted for the authority section to
  contain only those SIG RRs with the "type covered" field equal to the
  type field of an answer being returned.  However, where SIG records
  are being returned in the answer section, in response to a query for
  SIG records, or a query for all records associated with a name
  (type=ANY) the entire SIG RRSet must be included, as for any other RR
  type.
-/
/-- RFC 2181 5.1: "A query for a specific (or non-specific) label, class,
and type, will always return all records in the associated RRSet", and
RFC 2181 5.3.1: "where SIG records are being returned in the answer section, in
response to a query for SIG records, or a query for all records associated
with a name (type=ANY) the entire SIG RRSet must be included, as for any
other RR type". Stated against `held`, the data the server answers from,
for the response `full` it built before truncation (RFC 2181 5.1: “The response must
be marked as "truncated" if the entire RRSet will not fit” (RFC 2181 5.1), `Truncation`).
Every RRSet (`SameRRSet`) that has an RR in the answer section is there
whole; for a SIG or ANY query, every SIG at the owner name of a SIG in the
answer is there (`SameOwnerType`). -/
def AnswerRRSetsComplete (held : List RR) (q full : Message) : Prop :=
  (∀ a ∈ full.answer, ∀ b ∈ held, SameRRSet a b → ∃ x ∈ full.answer, SameRR x b) ∧
  (∀ qn ∈ q.question, (qn.qtype.val = 24 ∨ qn.qtype.val = RRType.any) →
    ∀ a ∈ full.answer, a.type.val = 24 → ∀ b ∈ held, SameOwnerType a b →
      ∃ x ∈ full.answer, SameRR x b)

/- RFC text (verbatim):
RFC 2181 5.3.2:
  Next Resource Records (NXT) are even more peculiar.  There will only
  ever be one NXT record in a zone for a particular label, so
  superficially, the RRSet problem is trivial.  However, at a zone cut,
  both the parent zone, and the child zone (superzone and subzone in
  RFC2065 terminology) will have NXT records for the same name.  Those
  two NXT records do not form an RRSet, even where both zones are
  housed at the same server.  NXT RRSets always contain just a single
  RR.  Where both NXT records are visible, two RRSets exist.  However,
  servers are not required to treat this as a special case when
  receiving NXT records in a response.  They may elect to notice the
  existence of two different NXT RRSets, and treat that as they would
  two different RRSets of any other type.  That is, cache one, and
  ignore the other.  Security aware servers will need to correctly
  process the NXT record in the received response though.
-/
/-- RFC 2181 5.3.2: one zone has only one NXT record at a given owner and
class. Differing NXT records at a parent/child boundary belong to different
zones. This predicate applies separately to each zone's configured data. -/
def ZoneNxtUnique (rs : List RR) : Prop :=
  ∀ a ∈ rs, a.type.val = 30 → ∀ b ∈ rs, SameOwnerType a b → a.rdata = b.rdata

/- RFC text (verbatim):
RFC 2181 5.2:
  Resource Records also have a time to live (TTL).  It is possible for
  the RRs in an RRSet to have different TTLs.  No uses for this have
  been found that cannot be better accomplished in other ways.  This
  can, however, cause partial replies (not marked "truncated") from a
  caching server, where the TTLs for some but not all the RRs in the
  RRSet have expired.

  Consequently the use of differing TTLs in an RRSet is hereby
  deprecated, the TTLs of all RRs in an RRSet must be the same.

  Should a client receive a response containing RRs from an RRSet with
  differing TTLs, it should treat this as an error.  If the RRSet
  concerned is from a non-authoritative source for this data, the
  client should simply ignore the RRSet, and if the values were
  required, seek to acquire them from an authoritative source.  Clients
  that are configured to send all queries to one, or more, particular
  servers should treat those servers as authoritative for this purpose.
  Should an authoritative source send such a malformed RRSet, the
  client should treat the RRs for all purposes as if all TTLs in the
  RRSet had been set to the value of the lowest TTL in the RRSet.  In
  no case may a server send an RRSet with TTLs not all equal.

RFC 2181 5.3.2:
  Next Resource Records (NXT) are even more peculiar.  There will only
  ever be one NXT record in a zone for a particular label, so
  superficially, the RRSet problem is trivial.  However, at a zone cut,
  both the parent zone, and the child zone (superzone and subzone in
  RFC2065 terminology) will have NXT records for the same name.  Those
  two NXT records do not form an RRSet, even where both zones are
  housed at the same server.  NXT RRSets always contain just a single
  RR.  Where both NXT records are visible, two RRSets exist.  However,
  servers are not required to treat this as a special case when
  receiving NXT records in a response.  They may elect to notice the
  existence of two different NXT RRSets, and treat that as they would
  two different RRSets of any other type.  That is, cache one, and
  ignore the other.  Security aware servers will need to correctly
  process the NXT record in the received response though.
-/
/-- RFC 2181 5.2 and 5.3.2: uniform TTLs, with the NXT singleton rule
checked within this zone before using the special RRSet identity. -/
def ZoneTtlsUniform (rs : List RR) : Prop :=
  ZoneNxtUnique rs ∧
  ∀ a ∈ rs, ∀ b ∈ rs, SameRRSet a b → a.ttlRaw = b.ttlRaw

/- RFC text (verbatim):
RFC 1035 2.3.3:
  For all parts of the DNS that are part of the official protocol, all
  comparisons between character strings (e.g., labels, domain names, etc.)
  are done in a case-insensitive manner.  At present, this rule is in
  force throughout the domain system without exception.  However, future
  additions beyond current usage may need to use the full binary octet
  capabilities in names, so attempts to store domain names in 7-bit ASCII
  or use of special bytes to terminate labels, etc., should be avoided.

RFC 2181 6:
  The DNS tree is divided into "zones", which are collections of
  domains that are treated as a unit for certain management purposes.
  Zones are delimited by "zone cuts".  Each zone cut separates a
  "child" zone (below the cut) from a "parent" zone (above the cut).
  The domain name that appears at the top of a zone (just below the cut
  that separates the zone from its parent) is called the zone's
  "origin".  The name of the zone is the same as the name of the domain
  at the zone's origin.  Each zone comprises that subset of the DNS
  tree that is at or below the zone's origin, and that is above the
  cuts that separate the zone from its children (if any).  The
  existence of a zone cut is indicated in the parent zone by the
  existence of NS records specifying the origin of the child zone.  A
  child zone does not contain any explicit reference to its parent.
-/
/-- `n` is at or below `o` in the DNS tree: the labels of `o` end the labels
of `n`, compared case-insensitively (RFC 1035 2.3.3, 3.1). -/
def Name.AtOrBelow (n o : Name) : Prop := (Name.canon o).IsSuffix (Name.canon n)

/- RFC text (verbatim):
RFC 2181 6:
  The DNS tree is divided into "zones", which are collections of
  domains that are treated as a unit for certain management purposes.
  Zones are delimited by "zone cuts".  Each zone cut separates a
  "child" zone (below the cut) from a "parent" zone (above the cut).
  The domain name that appears at the top of a zone (just below the cut
  that separates the zone from its parent) is called the zone's
  "origin".  The name of the zone is the same as the name of the domain
  at the zone's origin.  Each zone comprises that subset of the DNS
  tree that is at or below the zone's origin, and that is above the
  cuts that separate the zone from its children (if any).  The
  existence of a zone cut is indicated in the parent zone by the
  existence of NS records specifying the origin of the child zone.  A
  child zone does not contain any explicit reference to its parent.
-/
/-- RFC 2181 6: a zone, named by its origin, with the origins of its child
zones (its zone cuts, each "indicated in the parent zone by the existence of
NS records specifying the origin of the child zone"). -/
structure Zone where
  origin : Name
  cuts : List Name

/- RFC text (verbatim):
RFC 2181 6:
  The DNS tree is divided into "zones", which are collections of
  domains that are treated as a unit for certain management purposes.
  Zones are delimited by "zone cuts".  Each zone cut separates a
  "child" zone (below the cut) from a "parent" zone (above the cut).
  The domain name that appears at the top of a zone (just below the cut
  that separates the zone from its parent) is called the zone's
  "origin".  The name of the zone is the same as the name of the domain
  at the zone's origin.  Each zone comprises that subset of the DNS
  tree that is at or below the zone's origin, and that is above the
  cuts that separate the zone from its children (if any).  The
  existence of a zone cut is indicated in the parent zone by the
  existence of NS records specifying the origin of the child zone.  A
  child zone does not contain any explicit reference to its parent.

RFC 2181 6.1:
  The authoritative servers for a zone are enumerated in the NS records
  for the origin of the zone, which, along with a Start of Authority
  (SOA) record are the mandatory records in every zone.  Such a server
  is authoritative for all resource records in a zone that are not in
  another zone.  The NS records that indicate a zone cut are the
  property of the child zone created, as are any other records for the
  origin of that child zone, or any sub-domains of it.  A server for a
  zone should not return authoritative answers for queries related to
  names in another zone, which includes the NS, and perhaps A, records
  at a zone cut, unless it also happens to be a server for the other
  zone.
-/
/-- RFC 2181 6: "Each zone comprises that subset of the DNS tree that is at
or below the zone's origin, and that is above the cuts that separate the
zone from its children". 6.1: "The NS records that indicate a zone cut are
the property of the child zone created, as are any other records for the
origin of that child zone, or any sub-domains of it", so a cut's own name
is not in the parent zone. -/
def Zone.Contains (z : Zone) (n : Name) : Prop :=
  Name.AtOrBelow n z.origin ∧ ∀ c ∈ z.cuts, ¬ Name.AtOrBelow n c

/- RFC text (verbatim):
RFC 2181 6.1:
  The authoritative servers for a zone are enumerated in the NS records
  for the origin of the zone, which, along with a Start of Authority
  (SOA) record are the mandatory records in every zone.  Such a server
  is authoritative for all resource records in a zone that are not in
  another zone.  The NS records that indicate a zone cut are the
  property of the child zone created, as are any other records for the
  origin of that child zone, or any sub-domains of it.  A server for a
  zone should not return authoritative answers for queries related to
  names in another zone, which includes the NS, and perhaps A, records
  at a zone cut, unless it also happens to be a server for the other
  zone.

RFC 2181 6.2:
  Note that in none of these cases should a server for the parent zone,
  not also being a server for the subzone, set the AA bit in any
  response for a label at a zone cut.
-/
/- RFC text (verbatim):
RFC 1034 3.7.1:
  Note that the QCLASS=* construct requires special interpretation
  regarding authority.  Since a particular name server may not know all of
  the classes available in the domain system, it can never know if it is
  authoritative for all classes.  Hence responses to QCLASS=* queries can
  never be authoritative.

RFC 1035 6.2:
  When processing queries with QCLASS=*, or some other QCLASS which
  matches multiple classes, the response should never be authoritative
  unless the server can guarantee that the response covers all classes.
-/
/-- RFC 2181 6.1: "A server for a zone should not return authoritative
answers for queries related to names in another zone, which includes the NS,
and perhaps A, records at a zone cut, unless it also happens to be a server
for the other zone." (RFC 2181 6.1) RFC 2181 6.2: "in none of these cases should a server for the
parent zone, not also being a server for the subzone, set the AA bit in any
response for a label at a zone cut." (RFC 2181 6.2) Both are requirements (RFC 2181 3).
`served` pairs each zone with its class (RFC 1035 3.3.11); serving a name
in IN does not confer authority in CH. It is empty for a resolver
answering from its cache. The names AA speaks for are the query name and the first
owner name in the answer section (RFC 1035 4.1.1, `AaCovers`); with AA set,
each lies in a zone the server serves. -/
def AaOnlyForServedZones (served : List (Zone × Fin (2 ^ 16))) (r : Message) : Prop :=
  r.header.aa = true →
    -- RFC 1034 3.7.1: "responses to QCLASS=* queries can never be
    -- authoritative", so the question's class is the served zone's own.
    -- RFC 4035 2.6: DS (43) and NSEC (47) at the parent side of a zone cut
    -- are authoritative for the parent zone.
    (∀ q ∈ r.question, ∃ z ∈ served,
      (z.1.Contains q.qname ∨
        ∃ c ∈ z.1.cuts, Name.Equiv q.qname c ∧ (q.qtype.val = 43 ∨ q.qtype.val = 47)) ∧
      q.qclass = z.2) ∧
    (∀ a ∈ r.answer, AaCovers r a →
      ∃ z ∈ served,
        (z.1.Contains a.name ∨
          ∃ c ∈ z.1.cuts, Name.Equiv a.name c ∧
            (a.type.val = 43 ∨ a.type.val = 47 ∨
              (a.type.val = 46 ∧ (a.covered = some [0, 43] ∨ a.covered = some [0, 47])))) ∧
        a.rclass = z.2)

/- RFC text (verbatim):
RFC 2181 6.1:
  Other than the DNSSEC cases mentioned immediately below, servers
  should ignore data other than NS records, and necessary A records to
  locate the servers listed in the NS records, that may happen to be
  configured in a zone at a zone cut.

RFC 2181 5.4.1:
  "Glue" above includes any record in a zone file that is not properly
  part of that zone, including nameserver records of delegated sub-
  zones (NS records), address records that accompany those NS records
  (A, AAAA, etc), and any other stray data that might appear.
-/
/- RFC text (verbatim):
RFC 4035 2.6:
  DNSSEC introduced two new RR types that are unusual in that they can
  appear at the parental side of a zone cut.  At the parental side of a
  zone cut (that is, at a delegation point), NSEC RRs are REQUIRED at
  the owner name.  A DS RR could also be present if the zone being
  delegated is signed and seeks to have a chain of authentication to
  the parent zone.  This is an exception to the original DNS
  specification ([RFC1034]), which states that only NS RRsets could
  appear at the parental side of a zone cut.

  This specification updates the original DNS specification to allow
  NSEC and DS RR types at the parent side of a zone cut.  These RRsets
  are authoritative for the parent when they appear at the parent side
  of a zone cut.

RFC 4035 2.2:
  For each authoritative RRset in a signed zone, there MUST be at least
  one RRSIG record that meets the following requirements:

RFC 4035 2.2:
  The NS RRset that appears at the zone apex name MUST be signed, but
  the NS RRsets that appear at delegation points (that is, the NS
  RRsets in the parent zone that delegate the name to the child zone's
  name servers) MUST NOT be signed.  Glue address RRsets associated
  with delegations MUST NOT be signed.
-/
/-- RFC 2181 6.1 and 6.2: the data configured in zone `z` at or below one of
its cuts that a server may use. 6.1: "Other than the DNSSEC cases mentioned
immediately below, servers should ignore data other than NS records, and
necessary A records to locate the servers listed in the NS records, that may
happen to be configured in a zone at a zone cut." The DNSSEC cases of 6.2
are the KEY (25) and SIG (24) records at the cut, and NXT (30), which may
differ between parent and child. The address records that locate a server
are A and AAAA (RFC 2181 5.4.1 names "address records that accompany those NS records
(A, AAAA, etc)" as glue, and RFC 3596 adds AAAA) for the target of an NS
record at the cut. -/
def CutDataUsable (z : Zone) (configured : List RR) (r : RR) : Prop :=
  (∃ c ∈ z.cuts, Name.Equiv r.name c ∧
    (r.type.val = RRType.ns ∨ r.type.val = 24 ∨ r.type.val = 25 ∨ r.type.val = 30 ∨
      -- RFC 4035 2.6: NSEC (47) and DS (43) at the parent side of a cut
      -- "are authoritative for the parent" (RFC 4035 2.6), and RFC 4035 2.2 signs every
      -- authoritative RRset, so their RRSIGs (46) too; not the delegation
      -- NS RRset, which "MUST NOT be signed" (RFC 4035 2.2).
      r.type.val = 47 ∨ r.type.val = 43 ∨
      (r.type.val = 46 ∧ (r.covered = some [0, 47] ∨ r.covered = some [0, 43])))) ∨
  ((r.type.val = RRType.a ∨ r.type.val = RRType.aaaa) ∧
    ∃ ns ∈ configured, ∃ n, ns.rdata = .ns n ∧ (∃ c ∈ z.cuts, Name.Equiv ns.name c) ∧
      Name.Equiv r.name n ∧ ns.rclass = r.rclass)

/- RFC text (verbatim):
RFC 2181 6:
  The DNS tree is divided into "zones", which are collections of
  domains that are treated as a unit for certain management purposes.
  Zones are delimited by "zone cuts".  Each zone cut separates a
  "child" zone (below the cut) from a "parent" zone (above the cut).
  The domain name that appears at the top of a zone (just below the cut
  that separates the zone from its parent) is called the zone's
  "origin".  The name of the zone is the same as the name of the domain
  at the zone's origin.  Each zone comprises that subset of the DNS
  tree that is at or below the zone's origin, and that is above the
  cuts that separate the zone from its children (if any).  The
  existence of a zone cut is indicated in the parent zone by the
  existence of NS records specifying the origin of the child zone.  A
  child zone does not contain any explicit reference to its parent.

RFC 2181 6.1:
  The authoritative servers for a zone are enumerated in the NS records
  for the origin of the zone, which, along with a Start of Authority
  (SOA) record are the mandatory records in every zone.  Such a server
  is authoritative for all resource records in a zone that are not in
  another zone.  The NS records that indicate a zone cut are the
  property of the child zone created, as are any other records for the
  origin of that child zone, or any sub-domains of it.  A server for a
  zone should not return authoritative answers for queries related to
  names in another zone, which includes the NS, and perhaps A, records
  at a zone cut, unless it also happens to be a server for the other
  zone.

  Other than the DNSSEC cases mentioned immediately below, servers
  should ignore data other than NS records, and necessary A records to
  locate the servers listed in the NS records, that may happen to be
  configured in a zone at a zone cut.

RFC 2181 6.2:
  The DNS security mechanisms [RFC2065] complicate this somewhat, as
  some of the new resource record types added are very unusual when
  compared with other DNS RRs.  In particular the NXT ("next") RR type
  contains information about which names exist in a zone, and hence
  which do not, and thus must necessarily relate to the zone in which
  it exists.  The same domain name may have different NXT records in
  the parent zone and the child zone, and both are valid, and are not
  an RRSet.  See also section 5.3.2.

  Since NXT records are intended to be automatically generated, rather
  than configured by DNS operators, servers may, but are not required
  to, retain all differing NXT records they receive regardless of the
  rules in section 5.4.

  For a secure parent zone to securely indicate that a subzone is
  insecure, DNSSEC requires that a KEY RR indicating that the subzone
  is insecure, and the parent zone's authenticating SIG RR(s) be
  present in the parent zone, as they by definition cannot be in the
  subzone.  Where a subzone is secure, the KEY and SIG records will be
  present, and authoritative, in that zone, but should also always be
  present in the parent zone (if secure).

  Note that in none of these cases should a server for the parent zone,
  not also being a server for the subzone, set the AA bit in any
  response for a label at a zone cut.
-/
/-- RFC 2181 6.1 (a requirement, RFC 2181 3): of the data `configured` in
zone `z`, the server may use as a source exactly
`eligible`: everything not at or below a cut, and at or below a cut only
`CutDataUsable`. -/
def ZoneCutDataIgnored (z : Zone) (configured eligible : List RR) : Prop :=
  (∀ r ∈ eligible, r ∈ configured) ∧
  ∀ r ∈ configured,
    (r ∈ eligible ↔ ((∀ c ∈ z.cuts, ¬ Name.AtOrBelow r.name c) ∨ CutDataUsable z configured r))

/- RFC text (verbatim):
RFC 2181 7.3:
  It is quite clear in the specifications, yet seems to have been
  widely ignored, that the MNAME field of the SOA record should contain
  the name of the primary (master) server for the zone identified by
  the SOA.  It should not contain the name of the zone itself.  That
  information would be useless, as to discover it, one needs to start
  with the domain name of the SOA record - that is the name of the
  zone.
-/
/-- RFC 2181 7.3 (requirements, RFC 2181 3): "the MNAME field of the SOA
record should contain the name of the primary (master) server for the zone
identified by the SOA. It should not contain the name of the zone itself." (RFC 2181 7.3)
`primary` is the name of the zone's primary server, and `configured` the
zone's data. -/
def SoaMnameRule (z : Zone) (primary : Name) (configured : List RR) : Prop :=
  ∀ r ∈ configured, Name.Equiv r.name z.origin →
    ∀ mn rn s rf rt ex mi, r.rdata = .soa mn rn s rf rt ex mi →
      Name.Equiv mn primary ∧ ¬ Name.Equiv mn z.origin

/- RFC text (verbatim):
RFC 2181 6:
  The DNS tree is divided into "zones", which are collections of
  domains that are treated as a unit for certain management purposes.
  Zones are delimited by "zone cuts".  Each zone cut separates a
  "child" zone (below the cut) from a "parent" zone (above the cut).
  The domain name that appears at the top of a zone (just below the cut
  that separates the zone from its parent) is called the zone's
  "origin".  The name of the zone is the same as the name of the domain
  at the zone's origin.  Each zone comprises that subset of the DNS
  tree that is at or below the zone's origin, and that is above the
  cuts that separate the zone from its children (if any).  The
  existence of a zone cut is indicated in the parent zone by the
  existence of NS records specifying the origin of the child zone.  A
  child zone does not contain any explicit reference to its parent.

RFC 2181 6.1:
  The authoritative servers for a zone are enumerated in the NS records
  for the origin of the zone, which, along with a Start of Authority
  (SOA) record are the mandatory records in every zone.  Such a server
  is authoritative for all resource records in a zone that are not in
  another zone.  The NS records that indicate a zone cut are the
  property of the child zone created, as are any other records for the
  origin of that child zone, or any sub-domains of it.  A server for a
  zone should not return authoritative answers for queries related to
  names in another zone, which includes the NS, and perhaps A, records
  at a zone cut, unless it also happens to be a server for the other
  zone.

  Other than the DNSSEC cases mentioned immediately below, servers
  should ignore data other than NS records, and necessary A records to
  locate the servers listed in the NS records, that may happen to be
  configured in a zone at a zone cut.

RFC 2181 7.2:
  It may be observed that in section 3.2.1 of RFC1035, which defines
  the format of a Resource Record, that the definition of the TTL field
  contains a throw away line which states that the TTL of an SOA record
  should always be sent as zero to prevent caching.  This is mentioned
  nowhere else, and has not generally been implemented.
  Implementations should not assume that SOA records will have a TTL of
  zero, nor are they required to send SOA records with a TTL of zero.

RFC 2181 7.3:
  It is quite clear in the specifications, yet seems to have been
  widely ignored, that the MNAME field of the SOA record should contain
  the name of the primary (master) server for the zone identified by
  the SOA.  It should not contain the name of the zone itself.  That
  information would be useless, as to discover it, one needs to start
  with the domain name of the SOA record - that is the name of the
  zone.

RFC 2181 5.3.2:
  Next Resource Records (NXT) are even more peculiar.  There will only
  ever be one NXT record in a zone for a particular label, so
  superficially, the RRSet problem is trivial.  However, at a zone cut,
  both the parent zone, and the child zone (superzone and subzone in
  RFC2065 terminology) will have NXT records for the same name.  Those
  two NXT records do not form an RRSet, even where both zones are
  housed at the same server.  NXT RRSets always contain just a single
  RR.  Where both NXT records are visible, two RRSets exist.  However,
  servers are not required to treat this as a special case when
  receiving NXT records in a response.  They may elect to notice the
  existence of two different NXT RRSets, and treat that as they would
  two different RRSets of any other type.  That is, cache one, and
  ignore the other.  Security aware servers will need to correctly
  process the NXT record in the received response though.

RFC 4034 5:
  The DS RR and its corresponding DNSKEY RR have the same owner name,
  but they are stored in different locations.  The DS RR appears only
  on the upper (parental) side of a delegation, and is authoritative
  data in the parent zone.
-/
/-- RFC 2181 6 and 6.1: a zone has apex NS and one SOA, and each declared
child cut has delegation NS records. A cut is strictly below the origin;
child cuts are not descendants of one another. RFC 2181 5.3.2 supplies
NXT uniqueness separately for this zone. RFC 4034 5: every DS RR (TYPE 43)
of the zone is at one of its cuts, the parent side of a delegation: not at
the origin, not at a name with no delegation, not below a cut. -/
def ZoneStructure (z : Zone) (cls : Fin (2 ^ 16)) (configured : List RR) : Prop :=
  Name.Valid z.origin ∧
  (∃ r ∈ configured, Name.Equiv r.name z.origin ∧ r.rclass = cls ∧ r.type.val = RRType.ns) ∧
  (∃ s ∈ configured, Name.Equiv s.name z.origin ∧ s.rclass = cls ∧ s.type.val = RRType.soa ∧
    ∀ r ∈ configured, z.Contains r.name → r.rclass = cls →
      r.type.val = RRType.soa → SameRR s r) ∧
  (∀ c ∈ z.cuts, Name.Valid c ∧ Name.AtOrBelow c z.origin ∧ ¬ Name.Equiv c z.origin ∧
    ∃ r ∈ configured, Name.Equiv r.name c ∧ r.rclass = cls ∧ r.type.val = RRType.ns) ∧
  z.cuts.Pairwise (fun a b => ¬ Name.AtOrBelow a b ∧ ¬ Name.AtOrBelow b a) ∧
  (∀ r ∈ configured, r.rclass = cls → r.type.val = RRType.ns →
    Name.AtOrBelow r.name z.origin → ¬ Name.Equiv r.name z.origin →
    ∃ c ∈ z.cuts, Name.AtOrBelow r.name c) ∧
  ZoneNxtUnique configured ∧
  (∀ r ∈ configured, r.rclass = cls → r.type.val = 43 → ∃ c ∈ z.cuts, Name.Equiv r.name c)

/- RFC text (verbatim):
RFC 2308 4:
  The SOA minimum field has been overloaded in the past to have three
  different meanings, the minimum TTL value of all RRs in a zone, the
  default TTL of RRs which did not contain a TTL value and the TTL of
  negative responses.

  Despite being the original defined meaning, the first of these, the
  minimum TTL value of all RRs in a zone, has never in practice been
  used and is hereby deprecated.

  The second, the default TTL of RRs which contain no explicit TTL in
  the master zone file, is relevant only at the primary server.  After
  a zone transfer all RRs have explicit TTLs and it is impossible to
  determine whether the TTL for a record was explicitly set or derived
  from the default after a zone transfer.  Where a server does not
  require RRs to include the TTL value explicitly, it should provide a
  mechanism, not being the value of the MINIMUM field of the SOA
  record, from which the missing TTL values are obtained.  How this is
  done is implementation dependent.

  The Master File format [RFC 1035 Section 5] is extended to include
  the following directive:

                          $TTL <TTL> [comment]
  All resource records appearing after the directive, and which do not
  explicitly include a TTL value, have their TTL set to the TTL given
  in the $TTL directive.  SIG records without a explicit TTL get their
  TTL from the "original TTL" of the SIG record [RFC 2065 Section 4.5].

  The remaining of the current meanings, of being the TTL to be used
  for negative responses, is the new defined meaning of the SOA minimum
  field.

RFC 2181 8:
  The definition of values appropriate to the TTL field in STD 13 is
  not as clear as it could be, with respect to how many significant
  bits exist, and whether the value is signed or unsigned.  It is
  hereby specified that a TTL value is an unsigned number, with a
  minimum value of 0, and a maximum value of 2147483647.  That is, a
  maximum of 2^31 - 1.  When transmitted, this value shall be encoded
  in the less significant 31 bits of the 32 bit TTL field, with the
  most significant, or sign, bit set to zero.
-/
/-- RFC 1035 section 3.2.1, RFC 2181 section 8 and RFC 2308 section 4:
ordinary zone response TTLs use the configured TTL, without the obsolete
SOA MINIMUM floor. RFC 1034 section 4.3.3 permits synthesizing the owner of
a wildcard RR; TTL provenance compares the source data after that owner
substitution. Whether a substitution is a valid wildcard answer belongs to
the answer selection rules, independently of this TTL rule. Negative SOAs
instead obey `NegativeSoaTtl` below (RFC 2308 section 3). -/
def ZoneResponseTtl (z : Zone) (configured : List RR) (source sent : RR) : Prop :=
  source ∈ configured ∧ Name.AtOrBelow source.name z.origin ∧
  SameRR { source with name := sent.name } sent ∧
  sent.ttlRaw.val = source.ttl ∧ sent.ttlRaw.val ≤ maxTtl

/- RFC text (verbatim):
RFC 2181 10.1:
  An alias name (label of a CNAME record) may,
  if DNSSEC is in use, have SIG, NXT, and KEY RRs, but may have no
  other data.

RFC 4035 2.5:
  If a CNAME RRset is present at a name in a signed zone, appropriate
  RRSIG and NSEC RRsets are REQUIRED at that name.  A KEY RRset at that
  name for secure dynamic update purposes is also allowed ([RFC3007]).
  Other types MUST NOT be present at that name.
-/
/-- The TYPEs that may be at a CNAME's owner beside it: SIG (24), KEY (25)
and NXT (30) by RFC 2181 10.1, RRSIG (46) and NSEC (47) by RFC 4035 2.5
(the same TYPEs `CnameExclusive` lets beside a CNAME). -/
def BesideCnameType (t : Nat) : Prop := t = 24 ∨ t = 25 ∨ t = 30 ∨ t = 46 ∨ t = 47

instance (t : Nat) : Decidable (BesideCnameType t) := by
  unfold BesideCnameType; exact inferInstance

/- RFC text (verbatim):
RFC 1034 4.3.2:
           If the data at the node is a CNAME, and QTYPE doesn't
           match CNAME, copy the CNAME RR into the answer section
           of the response, change QNAME to the canonical name in
           the CNAME RR, and go back to step 1.

           Otherwise, copy all RRs which match QTYPE into the
           answer section and go to step 6.

RFC 4592 3.3.3:
   The change is to add the following text to part 'c' prior to the
   instructions to "go to step 6":

      If the data at the source of synthesis is a CNAME, and QTYPE
      doesn't match CNAME, copy the CNAME RR into the answer section of
      the response changing the owner name to the QNAME, change QNAME to
      the canonical name in the CNAME RR, and go back to step 1.

RFC 4592 4.7:
   Wildcard domain names in DNSSEC signed zones will have an NSEC RRSet.
   Synthesis of these records will only occur when the query exactly
   matches the record.

RFC 4592 4.8:
   RRSIG records will be present at a wildcard domain name in a signed
   zone and will be synthesized along with data sought in a query.
-/
/-- RFC 1034 4.3.2 step 3a "Otherwise" and RFC 4592 3.3.3: the data at node
`n` (a name, or a wildcard's source of synthesis) of `configured` in class
`cls` is not only a CNAME for QTYPE `qt`: `qt` is a TYPE that may be beside
a CNAME (`BesideCnameType`) and `n` owns an RR of that TYPE. The RRs that
match QTYPE are then copied into the answer and the search goes to step 6:
the CNAME at `n` is neither copied nor followed, as an RRSIG or NSEC query
at a signed alias is answered with that RRset (RFC 4592 4.7, 4.8). -/
def BesideCnameAnswers (cls : Fin (2 ^ 16)) (configured : List RR) (qt : Nat) (n : Name) : Prop :=
  BesideCnameType qt ∧
    ∃ a ∈ configured, a.rclass = cls ∧ Name.Equiv a.name n ∧ a.type.val = qt

instance (cls : Fin (2 ^ 16)) (configured : List RR) (qt : Nat) (n : Name) :
    Decidable (BesideCnameAnswers cls configured qt n) := by
  unfold BesideCnameAnswers Name.Equiv; exact inferInstance

/- RFC text (verbatim):
RFC 2181 5.1:
  A query for a specific (or non-specific) label, class, and type, will
  always return all records in the associated RRSet - whether that be
  one or more RRs.  The response must be marked as "truncated" if the
  entire RRSet will not fit in the response.

RFC 2181 6.1:
  The authoritative servers for a zone are enumerated in the NS records
  for the origin of the zone, which, along with a Start of Authority
  (SOA) record are the mandatory records in every zone.  Such a server
  is authoritative for all resource records in a zone that are not in
  another zone.  The NS records that indicate a zone cut are the
  property of the child zone created, as are any other records for the
  origin of that child zone, or any sub-domains of it.  A server for a
  zone should not return authoritative answers for queries related to
  names in another zone, which includes the NS, and perhaps A, records
  at a zone cut, unless it also happens to be a server for the other
  zone.

  Other than the DNSSEC cases mentioned immediately below, servers
  should ignore data other than NS records, and necessary A records to
  locate the servers listed in the NS records, that may happen to be
  configured in a zone at a zone cut.

RFC 3596 2.3:
  An AAAA query for a specified domain name in the Internet class
  returns all associated AAAA resource records in the answer section of
  a response.

  A type AAAA query does not trigger additional section processing.

RFC 1035 4.1.1:
  AA              Authoritative Answer - this bit is valid in responses,
                  and specifies that the responding name server is an
                  authority for the domain name in question section.
-/
/-- RFC 1034 section 4.3.2 step 3: names reached by following answer CNAMEs
from the actual question, in its class. Unrelated answers cannot make a
referral or a negative answer look like a completed positive answer.
Every hop compares names as DNS does, without ASCII case (RFC 1035 2.3.3,
RFC 4343 section 3): a CNAME whose RDATA names `Target.example.` leads to
the RRs owned by `target.example.` (`equiv`), not only to the question.
A CNAME is followed only when QTYPE is neither CNAME nor `*` (RFC 1034
4.3.2 step 3a: "If the data at the node is a CNAME, and QTYPE doesn't match
CNAME, copy the CNAME RR into the answer section of the response, change
QNAME to the canonical name in the CNAME RR, and go back to step 1.
Otherwise, copy all RRs which match QTYPE into the answer section and go to
step 6"): a CNAME or ANY query ends at the name it asked about. -/
inductive AnswerName (q : Question) (answer : List RR) (cls : Fin (2 ^ 16)) : Name → Prop
  | question (n : Name) : Name.Equiv n q.qname → AnswerName q answer cls n
  | cname (r : RR) (n : Name) : r ∈ answer →
      r.rclass = cls →
      r.type.val = RRType.cname → r.rdata = .cname n →
      AnswerName q answer cls r.name → q.qtype.val ≠ RRType.cname → q.qtype.val ≠ RRType.any →
      AnswerName q answer cls n
  | equiv (m n : Name) : AnswerName q answer cls m → Name.Equiv m n → AnswerName q answer cls n

/-- RFC 2181 5.1, 6.1, RFC 1034 4.3.2 step 3a, RFC 2308 2.1, RFC 6604 3 and
RFC 3596 2.3: when answering from this authoritative zone:
* AA is set on authoritative NOERROR/NXDOMAIN/YXDOMAIN answers for names in `z`
  (except QCLASS ANY, RFC 1034 3.7.1);
* an existing terminal name (including an empty non-terminal) reached along the
  answer chain MUST NOT receive NXDOMAIN, whereas an in-zone CNAME chain ending
  at a non-existent name MAY (and MUST, under `ZoneWildcardRules`) receive
  NXDOMAIN (RFC 2308 2.1 Type 2, RFC 6604 3);
* whenever QTYPE is neither CNAME nor ANY and a reached in-zone name owns a
  CNAME in `configured`, that CNAME MUST be copied into `full.answer`
  (RFC 1034 4.3.2 step 3a), unless the name's data is not only a CNAME for
  QTYPE (`BesideCnameAnswers`, step 3a "Otherwise");
* on NOERROR, every directly selected RR at each reached terminal in-zone name
  is returned in `full.answer`; a name whose QTYPE RRset is beside its CNAME
  (`BesideCnameAnswers`) is terminal;
* on NOERROR or NXDOMAIN, the CNAME of such a name is not in `full.answer`
  (step 3a "Otherwise, copy all RRs which match QTYPE into the answer section
  and go to step 6").

The per-name rules skip the zone's origin when `parentDs` holds: a DS query
there whose RRset a served zone above the cut holds (RFC 4035 3.1.4.1,
`Dns.Run.ParentDsAt`); by default `parentDs` is `False`. -/
def ZoneAnswerComplete (z : Zone) (cls : Fin (2 ^ 16)) (configured : List RR)
    (q full : Message) (parentDs : Prop := False) : Prop :=
  ZoneStructure z cls configured ∧
  -- RFC 1035 4.1.1: an answer obtained from this authoritative zone
  -- reports that authority, rather than merely avoiding false AA claims.
  -- Section 7.1 excludes QCLASS ANY: such an answer cannot be authoritative.
  ((full.rcode = Rcode.noError ∨ full.rcode = Rcode.nxDomain ∨ full.rcode = Rcode.yxDomain) →
    (∃ qn ∈ q.question, z.Contains qn.qname ∧ qn.qclass = cls) → full.header.aa = true) ∧
  -- RFC 1034 4.3.2 step 3a, RFC 4592 2.2.2, RFC 8020 3.1, RFC 2308 2.1,
  -- RFC 6604 3: existing terminal names (including ENTs) reached in this zone
  -- MUST NOT receive NXDOMAIN; an alias node being followed to a target is not
  -- terminal, so an in-zone CNAME chain ending at an absent target may get NXDOMAIN.
  (∀ qn ∈ q.question, qn.qclass = cls →
    ∀ n, AnswerName qn full.answer cls n → (z.Contains n ∧ ¬ (parentDs ∧ Name.Equiv n z.origin)) →
      (∃ r ∈ configured, r.rclass = cls ∧ Name.AtOrBelow r.name z.origin ∧
        Name.AtOrBelow r.name n) →
      (qn.qtype.val = RRType.cname ∨ qn.qtype.val = RRType.any ∨
        (¬ ∃ c ∈ configured, c.rclass = cls ∧ Name.Equiv c.name n ∧
          c.type.val = RRType.cname) ∨
        BesideCnameAnswers cls configured qn.qtype.val n) →
      full.rcode ≠ Rcode.nxDomain) ∧
  -- RFC 1034 4.3.2 step 3a: if a reached in-zone node owns a CNAME and QTYPE
  -- is neither CNAME nor ANY, copy that CNAME RR into the answer section,
  -- unless the node's data is not only a CNAME for QTYPE ("Otherwise").
  ((full.rcode = Rcode.noError ∨ full.rcode = Rcode.nxDomain) →
    ∀ qn ∈ q.question, (qn.qclass = cls ∨ qn.qclass.val = RRClass.any) →
      qn.qtype.val ≠ RRType.cname → qn.qtype.val ≠ RRType.any →
      ∀ n, AnswerName qn full.answer cls n → (z.Contains n ∧ ¬ (parentDs ∧ Name.Equiv n z.origin)) →
        ∀ c ∈ configured, c.rclass = cls → Name.Equiv c.name n → c.type.val = RRType.cname →
          ¬ BesideCnameAnswers cls configured qn.qtype.val n →
          ∃ x ∈ full.answer, SameRR x c) ∧
  (full.rcode = Rcode.noError → ∀ qn ∈ q.question,
    (qn.qclass = cls ∨ qn.qclass.val = RRClass.any) →
    ∀ n, AnswerName qn full.answer cls n → (z.Contains n ∧ ¬ (parentDs ∧ Name.Equiv n z.origin)) →
      -- RFC 1034 section 4.3.2 step 3a restarts the search at a CNAME
      -- target unless the question selects the CNAME itself or the node's
      -- data is not only a CNAME for QTYPE: SIG/KEY/NXT (RFC 2181 section
      -- 10.1) or RRSIG/NSEC (RFC 4035 section 2.5) of QTYPE beside the
      -- CNAME, where RFC 1034 4.3.2 step 3a goes on: "Otherwise, copy all
      -- RRs which match QTYPE".
      (qn.qtype.val = RRType.cname ∨ qn.qtype.val = RRType.any ∨
        (¬ ∃ c ∈ configured, c.rclass = cls ∧ Name.Equiv c.name n ∧
          c.type.val = RRType.cname) ∨
        BesideCnameAnswers cls configured qn.qtype.val n) →
      ∀ a ∈ configured, a.rclass = cls → Name.Equiv a.name n →
        QuestionSelectsType qn.qtype.val a.type.val → ∃ x ∈ full.answer, SameRR x a) ∧
  -- RFC 1034 4.3.2 step 3a "Otherwise ... go to step 6": at a node whose
  -- QTYPE RRset is beside its CNAME, the CNAME is neither copied nor followed.
  ((full.rcode = Rcode.noError ∨ full.rcode = Rcode.nxDomain) →
    ∀ qn ∈ q.question, (qn.qclass = cls ∨ qn.qclass.val = RRClass.any) →
      ∀ n, AnswerName qn full.answer cls n → (z.Contains n ∧ ¬ (parentDs ∧ Name.Equiv n z.origin)) →
        BesideCnameAnswers cls configured qn.qtype.val n →
        ∀ x ∈ full.answer, x.rclass = cls → Name.Equiv x.name n → x.type.val ≠ RRType.cname)

/- RFC text (verbatim):
RFC 1034 4.3.3:
  In the previous algorithm, special treatment was given to RRs with owner
  names starting with the label "*".  Such RRs are called wildcards.
  Wildcard RRs can be thought of as instructions for synthesizing RRs.
  When the appropriate conditions are met, the name server creates RRs
  with an owner name equal to the query name and contents taken from the
  wildcard RRs.
-/
/-- The label "*" (RFC 1034 4.3.3: "RRs with owner names starting with the
label "*". Such RRs are called wildcards."). -/
def wildcardLabel : Label := [42]

/- RFC text (verbatim):
RFC 1034 4.3.2:
  3. Start matching down, label by label, in the zone.  The
     matching process can terminate several ways:

        a. If the whole of QNAME is matched, we have found the
           node.

           If the data at the node is a CNAME, and QTYPE doesn't
           match CNAME, copy the CNAME RR into the answer section
           of the response, change QNAME to the canonical name in
           the CNAME RR, and go back to step 1.

           Otherwise, copy all RRs which match QTYPE into the
           answer section and go to step 6.

        b. If a match would take us out of the authoritative data,
           we have a referral.  This happens when we encounter a
           node with NS RRs marking cuts along the bottom of a
           zone.

           Copy the NS RRs for the subzone into the authority
           section of the reply.  Put whatever addresses are
           available into the additional section, using glue RRs
           if the addresses are not available from authoritative
           data or the cache.  Go to step 4.

        c. If at some label, a match is impossible (i.e., the
           corresponding label does not exist), look to see if a
           the "*" label exists.

           If the "*" label does not exist, check whether the name
           we are looking for is the original QNAME in the query
           or a name we have followed due to a CNAME.  If the name
           is original, set an authoritative name error in the
           response and exit.  Otherwise just exit.

           If the "*" label does exist, match RRs at that node
           against QTYPE.  If any match, copy them into the answer
           section, but set the owner of the RR to be QNAME, and
           not the node with the "*" label.  Go to step 6.

RFC 1034 4.3.3:
  The contents of the wildcard RRs follows the usual rules and formats for
  RRs.  The wildcards in the zone have an owner name that controls the
  query names they will match.  The owner name of the wildcard RRs is of
  the form "*.<anydomain>", where <anydomain> is any domain name.
  <anydomain> should not contain other * labels, and should be in the
  authoritative data of the zone.  The wildcards potentially apply to
  descendants of <anydomain>, but not to <anydomain> itself.  Another way
  to look at this is that the "*" label always matches at least one whole
  label and sometimes more, but always whole labels.

  Wildcard RRs do not apply:

     - When the query is in another zone.  That is, delegation cancels
       the wildcard defaults.

     - When the query name or a name between the wildcard domain and
       the query name is know to exist.  For example, if a wildcard
       RR has an owner name of "*.X", and the zone also contains RRs
       attached to B.X, the wildcards would apply to queries for name
       Z.X (presuming there is no explicit information for Z.X), but
       not to B.X, A.B.X, or X.
-/
/-- RFC 1034 4.3.3 (known to exist), and RFC 1034 4.3.2 step 3, "matching down,
label by label, in the zone": a name exists in zone `z`'s data
`configured` of class `cls` when some RR of the zone owns it or a name
below it. A name with no RRs but with RRs below it (an empty nonterminal)
is a node of the tree, so it exists. -/
def Zone.NameExists (z : Zone) (cls : Fin (2 ^ 16)) (configured : List RR) (n : Name) : Prop :=
  ∃ r ∈ configured, r.rclass = cls ∧ Name.AtOrBelow r.name z.origin ∧ Name.AtOrBelow r.name n

/- RFC text (verbatim):
RFC 1034 4.3.2:
  3. Start matching down, label by label, in the zone.  The
     matching process can terminate several ways:

        a. If the whole of QNAME is matched, we have found the
           node.

           If the data at the node is a CNAME, and QTYPE doesn't
           match CNAME, copy the CNAME RR into the answer section
           of the response, change QNAME to the canonical name in
           the CNAME RR, and go back to step 1.

           Otherwise, copy all RRs which match QTYPE into the
           answer section and go to step 6.

        b. If a match would take us out of the authoritative data,
           we have a referral.  This happens when we encounter a
           node with NS RRs marking cuts along the bottom of a
           zone.

           Copy the NS RRs for the subzone into the authority
           section of the reply.  Put whatever addresses are
           available into the additional section, using glue RRs
           if the addresses are not available from authoritative
           data or the cache.  Go to step 4.

        c. If at some label, a match is impossible (i.e., the
           corresponding label does not exist), look to see if a
           the "*" label exists.

           If the "*" label does not exist, check whether the name
           we are looking for is the original QNAME in the query
           or a name we have followed due to a CNAME.  If the name
           is original, set an authoritative name error in the
           response and exit.  Otherwise just exit.

           If the "*" label does exist, match RRs at that node
           against QTYPE.  If any match, copy them into the answer
           section, but set the owner of the RR to be QNAME, and
           not the node with the "*" label.  Go to step 6.

RFC 1034 4.3.3:
  In the previous algorithm, special treatment was given to RRs with owner
  names starting with the label "*".  Such RRs are called wildcards.
  Wildcard RRs can be thought of as instructions for synthesizing RRs.
  When the appropriate conditions are met, the name server creates RRs
  with an owner name equal to the query name and contents taken from the
  wildcard RRs.

RFC 1034 4.3.3:
  The contents of the wildcard RRs follows the usual rules and formats for
  RRs.  The wildcards in the zone have an owner name that controls the
  query names they will match.  The owner name of the wildcard RRs is of
  the form "*.<anydomain>", where <anydomain> is any domain name.
  <anydomain> should not contain other * labels, and should be in the
  authoritative data of the zone.  The wildcards potentially apply to
  descendants of <anydomain>, but not to <anydomain> itself.  Another way
  to look at this is that the "*" label always matches at least one whole
  label and sometimes more, but always whole labels.

  Wildcard RRs do not apply:

     - When the query is in another zone.  That is, delegation cancels
       the wildcard defaults.

     - When the query name or a name between the wildcard domain and
       the query name is know to exist.  For example, if a wildcard
       RR has an owner name of "*.X", and the zone also contains RRs
       attached to B.X, the wildcards would apply to queries for name
       Z.X (presuming there is no explicit information for Z.X), but
       not to B.X, A.B.X, or X.

RFC 1034 4.3.3:
  Note that the contents of the wildcard RRs are not modified when used to
  synthesize RRs.
-/
/- RFC text (verbatim):
RFC 6672 2.4:
  Resource records MUST NOT exist at any subdomain of the owner of a
  DNAME RR.
-/
/-- RFC 6672 2.4 and 3.2: `n` is a strict subdomain of a DNAME RR in zone `z`. -/
def Zone.DnameMatch (z : Zone) (cls : Fin (2 ^ 16)) (configured : List RR) (n : Name) : Prop :=
  ∃ d ∈ configured, d.rclass = cls ∧ d.type.val = 39 ∧
    Name.AtOrBelow d.name z.origin ∧ Name.AtOrBelow n d.name ∧ ¬ Name.Equiv n d.name

/- RFC text (verbatim):
RFC 4592 2.2.2:
  Empty non-terminals [RFC2136, section 7.16] are domain names that own
  no resource records but have subdomains that do.
-/
/-- RFC 1034 4.3.2 step 3c, 4.3.3 and RFC 4592 2.2.2, 3.3.2: the wildcard node
`src` a query name `n` of zone `z` matches. The search for `n` stops at the
first label that does not exist (`n` itself does not exist); the closest
existing node above it is `n.drop k`, and no name between it and `n` exists
("When the query name or a name between the wildcard domain and the query name
is know to exist", wildcards do not apply). The "*" label exists there
(including when `*.<n.drop k>` is itself an empty non-terminal, RFC 4592 3.3.2):
`src` is `*.<n.drop k>` and `z.NameExists cls configured src`. Delegation
cancels the wildcard ("When the query is in another zone"): `n` is in `z`. The
wildcard applies to descendants of `<anydomain>`, never to `<anydomain>`
itself, so `0 < k`. -/
def WildcardSource (z : Zone) (cls : Fin (2 ^ 16)) (configured : List RR) (n src : Name) : Prop :=
  z.Contains n ∧ ¬ z.NameExists cls configured n ∧
  ∃ k, 0 < k ∧ k ≤ n.length ∧ z.NameExists cls configured (n.drop k) ∧
    (∀ j, 0 < j → j < k → ¬ z.NameExists cls configured (n.drop j)) ∧
    src = wildcardLabel :: n.drop k ∧
    z.NameExists cls configured src

/- RFC text (verbatim):
RFC 1034 3.6.2:
  rather than pointing at USC-ISIC.ARPA.  Of course, by the robustness
  principle, domain software should not fail when presented with CNAME
  chains or loops; CNAME chains should be followed and CNAME loops
  signalled as an error.
-/
/-- CNAME RRs `chain`, in order, leading from `start`: each is owned by
the name the previous one pointed to (by `start` for the first), in class
`cls`. -/
def CnameChainFrom (cls : Fin (2 ^ 16)) : Name → List RR → Prop
  | _, [] => True
  | start, r :: rest => r.type.val = RRType.cname ∧ r.rclass = cls ∧ Name.Equiv r.name start ∧
      ∃ t, r.rdata = .cname t ∧ CnameChainFrom cls t rest

/- RFC text (verbatim):
RFC 1034 3.6.2:
  rather than pointing at USC-ISIC.ARPA.  Of course, by the robustness
  principle, domain software should not fail when presented with CNAME
  chains or loops; CNAME chains should be followed and CNAME loops
  signalled as an error.
-/
/-- A CNAME loop among `answer` from the question `qn`: a chain from QNAME
whose last CNAME points back to the owner of one of its CNAMEs. -/
def CnameLoopIn (qn : Question) (answer : List RR) : Prop :=
  ∃ chain last t, (∀ r ∈ chain ++ [last], r ∈ answer) ∧
    CnameChainFrom qn.qclass qn.qname (chain ++ [last]) ∧ last.rdata = .cname t ∧
    ∃ r ∈ chain ++ [last], Name.Equiv r.name t

/- RFC text (verbatim):
RFC 1034 4.3.2:
  3. Start matching down, label by label, in the zone.  The
     matching process can terminate several ways:

        a. If the whole of QNAME is matched, we have found the
           node.

           If the data at the node is a CNAME, and QTYPE doesn't
           match CNAME, copy the CNAME RR into the answer section
           of the response, change QNAME to the canonical name in
           the CNAME RR, and go back to step 1.

           Otherwise, copy all RRs which match QTYPE into the
           answer section and go to step 6.

        b. If a match would take us out of the authoritative data,
           we have a referral.  This happens when we encounter a
           node with NS RRs marking cuts along the bottom of a
           zone.

           Copy the NS RRs for the subzone into the authority
           section of the reply.  Put whatever addresses are
           available into the additional section, using glue RRs
           if the addresses are not available from authoritative
           data or the cache.  Go to step 4.

        c. If at some label, a match is impossible (i.e., the
           corresponding label does not exist), look to see if a
           the "*" label exists.

           If the "*" label does not exist, check whether the name
           we are looking for is the original QNAME in the query
           or a name we have followed due to a CNAME.  If the name
           is original, set an authoritative name error in the
           response and exit.  Otherwise just exit.

           If the "*" label does exist, match RRs at that node
           against QTYPE.  If any match, copy them into the answer
           section, but set the owner of the RR to be QNAME, and
           not the node with the "*" label.  Go to step 6.

RFC 1034 4.3.3:
  In the previous algorithm, special treatment was given to RRs with owner
  names starting with the label "*".  Such RRs are called wildcards.
  Wildcard RRs can be thought of as instructions for synthesizing RRs.
  When the appropriate conditions are met, the name server creates RRs
  with an owner name equal to the query name and contents taken from the
  wildcard RRs.

RFC 1034 4.3.3:
  The contents of the wildcard RRs follows the usual rules and formats for
  RRs.  The wildcards in the zone have an owner name that controls the
  query names they will match.  The owner name of the wildcard RRs is of
  the form "*.<anydomain>", where <anydomain> is any domain name.
  <anydomain> should not contain other * labels, and should be in the
  authoritative data of the zone.  The wildcards potentially apply to
  descendants of <anydomain>, but not to <anydomain> itself.  Another way
  to look at this is that the "*" label always matches at least one whole
  label and sometimes more, but always whole labels.

  Wildcard RRs do not apply:

     - When the query is in another zone.  That is, delegation cancels
       the wildcard defaults.

     - When the query name or a name between the wildcard domain and
       the query name is know to exist.  For example, if a wildcard
       RR has an owner name of "*.X", and the zone also contains RRs
       attached to B.X, the wildcards would apply to queries for name
       Z.X (presuming there is no explicit information for Z.X), but
       not to B.X, A.B.X, or X.

RFC 1034 4.3.3:
  Note that the contents of the wildcard RRs are not modified when used to
  synthesize RRs.

RFC 6672 3.1:
  A CNAME RR with Time to Live (TTL) equal to the corresponding DNAME
  RR is synthesized and included in the answer section when the DNAME
  is employed as a substitution instruction.  The owner name of the
  CNAME is the QNAME of the query.  The DNSSEC specification ([RFC4033]
  [RFC4034] [RFC4035]) says that the synthesized CNAME does not have to
  be signed.  The signed DNAME has an RRSIG, and a validating resolver
  can check the CNAME against the DNAME record and validate the
  signature over the DNAME RR.
-/
/-- RFC 1034 4.3.2 step 3c, 4.3.3, RFC 2308 2.1, RFC 6604 3 and RFC 6672 3.1/3.2,
for a response `full` to `q` from the authoritative data `configured` of zone `z`
in class `cls`. Applied to every name `n` in `z` reached from `qn` along the
answer's CNAME chain (`AnswerName qn full.answer cls n`):
* when `n` does not exist and is below a DNAME `d` of `z` (`DnameMatch`):
  RFC 6672 3.1 and 3.2 step 3.C require copying `d` into `full.answer`, and
  either returning `YXDOMAIN` (when substitution exceeds 255 octets) or
  synthesizing a CNAME (`CnameSynthesizable d c`, matching `d`'s TTL) into
  `full.answer` with `NOERROR` (or `NXDOMAIN` only if the redirected chain ends
  at an absent name, or `YXDOMAIN` when a later DNAME in the answer, above a
  reached name, overflows: RFC 6604 3, the RCODE of the last name; or
  `SERVFAIL` when the answer's CNAMEs make a loop, `CnameLoopIn`, RFC 1034
  3.6.2);
* when `n` does not exist and no DNAME matches:
  - if `WildcardSource` matches `src`, non-CNAME wildcard matches forbid
    `NXDOMAIN`, NOERROR answers synthesize every matching RR (and wildcard CNAMEs)
    at `n`, and even an `NXDOMAIN` after a wildcard CNAME must include the
    synthesized CNAME; when the QTYPE's RRset is beside the wildcard's CNAME
    (`BesideCnameAnswers`, RFC 4592 3.3.3), the CNAME is neither synthesized
    nor followed;
  - if no wildcard matches, `full.rcode = Rcode.nxDomain ∧ full.header.aa = true`
    (RFC 1034 4.3.2 step 3c, RFC 2308 2.1 Type 2, RFC 6604 3);
* when `n` exists: if `n` is terminal (not a followed CNAME), `full.rcode ≠ Rcode.nxDomain`,
  and every answer RR owned by `n` comes from `configured` or DNAME synthesis.

The zone's origin is skipped when `parentDs` holds (RFC 4035 3.1.4.1, as in
`ZoneAnswerComplete`). -/
def ZoneWildcardRules (z : Zone) (cls : Fin (2 ^ 16)) (configured : List RR)
    (q full : Message) (parentDs : Prop := False) : Prop :=
  ∀ qn ∈ q.question, qn.qclass = cls →
    ∀ n, AnswerName qn full.answer cls n → (z.Contains n ∧ ¬ (parentDs ∧ Name.Equiv n z.origin)) →
      -- RFC 6672 3.1 and 3.2 step 3.C: strict subdomain of a DNAME in `z`.
      (¬ z.NameExists cls configured n →
        ∀ d ∈ configured, d.rclass = cls → d.type.val = 39 →
          Name.AtOrBelow d.name z.origin → Name.AtOrBelow n d.name → ¬ Name.Equiv n d.name →
          ∀ target, d.rdata = .fields [] [target] [] →
            (n.dnameSubstitute d.name target = .yxdomain →
              full.rcode = Rcode.yxDomain ∧ full.header.aa = true ∧
              ∃ x ∈ full.answer, SameRR x d) ∧
            (∀ n', n.dnameSubstitute d.name target = .redirected n' →
              -- RFC 6604 3: the RCODE is that of the last name of the chain,
              -- so a later DNAME whose substitution overflows, in the answer
              -- and above a reached name, gives YXDOMAIN (RFC 6672 2.2).
              (full.rcode = Rcode.noError ∨ full.rcode = Rcode.nxDomain ∨
                (full.rcode = Rcode.yxDomain ∧ ∃ d2 ∈ full.answer, d2.type.val = 39 ∧ d2.rclass = cls ∧
                  ∃ n2, AnswerName qn full.answer cls n2 ∧ Name.AtOrBelow n2 d2.name ∧
                    ¬ Name.Equiv n2 d2.name ∧ ∃ t2, d2.rdata = .fields [] [t2] [] ∧
                      n2.dnameSubstitute d2.name t2 = .yxdomain) ∨
                -- The synthesized CNAMEs close a CNAME loop, which RFC 1034
                -- 3.6.2 has "signalled as an error": SERVFAIL (RFC 1035 4.1.1).
                (full.rcode = Rcode.servFail ∧ CnameLoopIn qn full.answer)) ∧
              full.header.aa = true ∧
              (∃ x ∈ full.answer, SameRR x d) ∧
              (∃ c ∈ full.answer, Name.Equiv c.name n ∧ CnameSynthesizable d c ∧
                c.ttlRaw = d.ttlRaw))) ∧
      (¬ z.NameExists cls configured n → ¬ z.DnameMatch cls configured n →
        ((∃ src, WildcardSource z cls configured n src ∧
            (qn.qtype.val = RRType.cname ∨ qn.qtype.val = RRType.any ∨
              (¬ ∃ c ∈ configured, c.rclass = cls ∧ Name.Equiv c.name src ∧
                c.type.val = RRType.cname) ∨
              BesideCnameAnswers cls configured qn.qtype.val src)) →
          full.rcode ≠ Rcode.nxDomain) ∧
        -- RFC 4592 3.3.3: the wildcard's CNAME is copied unless the data at
        -- the source of synthesis is not only a CNAME for QTYPE.
        (∀ src, WildcardSource z cls configured n src → full.rcode = Rcode.noError →
          ∀ a ∈ configured, a.rclass = cls → Name.Equiv a.name src →
            (QuestionSelectsType qn.qtype.val a.type.val ∨ a.type.val = RRType.cname) →
            (a.type.val = RRType.cname → ¬ BesideCnameAnswers cls configured qn.qtype.val src) →
            ∃ x ∈ full.answer, SameRR x { a with name := n }) ∧
        -- RFC 1034 4.3.2 step 3a "Otherwise" with RFC 4592 3.3.3: a wildcard
        -- whose QTYPE RRset is beside its CNAME gives no CNAME owned by `n`.
        (∀ src, WildcardSource z cls configured n src → full.rcode = Rcode.noError →
          BesideCnameAnswers cls configured qn.qtype.val src →
          ∀ x ∈ full.answer, x.rclass = cls → Name.Equiv x.name n → x.type.val ≠ RRType.cname) ∧
        (∀ src, WildcardSource z cls configured n src → full.rcode = Rcode.nxDomain →
          qn.qtype.val ≠ RRType.cname → qn.qtype.val ≠ RRType.any →
          ∀ c ∈ configured, c.rclass = cls → Name.Equiv c.name src →
            c.type.val = RRType.cname →
            ∃ x ∈ full.answer, SameRR x { c with name := n }) ∧
        ((¬ ∃ src, WildcardSource z cls configured n src) →
          full.rcode = Rcode.nxDomain ∧ full.header.aa = true)) ∧
      (z.NameExists cls configured n →
        ((qn.qtype.val = RRType.cname ∨ qn.qtype.val = RRType.any ∨
            (¬ ∃ c ∈ configured, c.rclass = cls ∧ Name.Equiv c.name n ∧
              c.type.val = RRType.cname) ∨
            BesideCnameAnswers cls configured qn.qtype.val n) →
          full.rcode ≠ Rcode.nxDomain) ∧
        ∀ x ∈ full.answer, Name.Equiv x.name n → x.rclass = cls →
          (∃ a ∈ configured, SameRR a x) ∨ (∃ d ∈ configured, CnameSynthesizable d x))

/- RFC text (verbatim):
RFC 1034 3.6.2:
  rather than pointing at USC-ISIC.ARPA.  Of course, by the robustness
  principle, domain software should not fail when presented with CNAME
  chains or loops; CNAME chains should be followed and CNAME loops
  signalled as an error.
-/
/-- RFC 1034 3.6.2: "CNAME chains should be followed and CNAME loops
signalled as an error." The recommended choice (lowercase "should" of RFC
1034, as for RFC 1035 in the header): a response whose answer section
holds a CNAME loop from a question whose chain is followed is not NOERROR.
The chain is followed when the QTYPE is neither CNAME nor `*` (RFC 1034
4.3.2 step 3a: "If the data at the node is a CNAME, and QTYPE doesn't match
CNAME, copy the CNAME RR into the answer section of the response, change
QNAME to the canonical name in the CNAME RR, and go back to step 1"); a
CNAME or `*` query is answered with the CNAME at QNAME and follows nothing. -/
def CnameLoopSignalledRecommended (q full : Message) : Prop :=
  ∀ qn ∈ q.question, qn.qtype.val ≠ RRType.cname → qn.qtype.val ≠ RRType.any →
    CnameLoopIn qn full.answer → full.rcode ≠ Rcode.noError

/- RFC text (verbatim):
RFC 2181 5.4.1:
  When considering whether to accept an RRSet in a reply, or retain an
  RRSet already in its cache instead, a server should consider the
  relative likely trustworthiness of the various data.  An
  authoritative answer from a reply should replace cached data that had
  been obtained from additional information in an earlier reply.
  However additional information from a reply will be ignored if the
  cache contains data from an authoritative answer or a zone file.

  The accuracy of data available is assumed from its source.
  Trustworthiness shall be, in order from most to least:

    + Data from a primary zone file, other than glue data,
    + Data from a zone transfer, other than glue,
    + The authoritative data included in the answer section of an
      authoritative reply.
    + Data from the authority section of an authoritative answer,
    + Glue from a primary zone, or glue from a zone transfer,
    + Data from the answer section of a non-authoritative answer, and
      non-authoritative data from the answer section of authoritative
      answers,
    + Additional information from an authoritative answer,
      Data from the authority section of a non-authoritative answer,
      Additional information from non-authoritative answers.

  Note that the answer section of an authoritative answer normally
  contains only authoritative data.  However when the name sought is an
  alias (see section 10.1.1) only the record describing that alias is
  necessarily authoritative.  Clients should assume that other records
  may have come from the server's cache.  Where authoritative answers
  are required, the client should query again, using the canonical name
  associated with the alias.

  Unauthenticated RRs received and cached from the least trustworthy of
  those groupings, that is data from the additional data section, and
  data from the authority section of a non-authoritative answer, should
  not be cached in such a way that they would ever be returned as
  answers to a received query.  They may be returned as additional
  information where appropriate.  Ignoring this would allow the
  trustworthiness of relatively untrustworthy data to be increased
  without cause or excuse.

  When DNS security [RFC2065] is in use, and an authenticated reply has
  been received and verified, the data thus authenticated shall be
  considered more trustworthy than unauthenticated data of the same
  type.  Note that throughout this document, "authoritative" means a
  reply with the AA bit set.  DNSSEC uses trusted chains of SIG and KEY
  records to determine the authenticity of data, the AA bit is almost
  irrelevant.  However DNSSEC aware servers must still correctly set
  the AA bit in responses to enable correct operation with servers that
  are not security aware (almost all currently).

  Note that, glue excluded, it is impossible for data from two
  correctly configured primary zone files, two correctly configured
  secondary zones (data from zone transfers) or data from correctly
  configured primary and secondary zones to ever conflict.  Where glue
  for the same name exists in multiple zones, and differs in value, the
  nameserver should select data from a primary zone file in preference
  to secondary, but otherwise may choose any single set of such data.
  Choosing that which appears to come from a source nearer the
  authoritative data source may make sense where that can be
  determined.  Choosing primary data over secondary allows the source
  of incorrect glue data to be discovered more readily, when a problem
  with such data exists.  Where a server can detect from two zone files
  that one or more are incorrectly configured, so as to create
  conflicts, it should refuse to load the zones determined to be
  erroneous, and issue suitable diagnostics.

  "Glue" above includes any record in a zone file that is not properly
  part of that zone, including nameserver records of delegated sub-
  zones (NS records), address records that accompany those NS records
  (A, AAAA, etc), and any other stray data that might appear.
-/
/-- RFC 2181 5.4.1: conflicting glue is selected as a complete set from
one zone, preferring a primary source whenever one is present. Each pair
contains whether its source is primary and that source's entire RRSet. -/
def SelectGlue (sources : List (Bool × List RR)) (chosen : List RR) : Prop :=
  ∃ primary, (primary, chosen) ∈ sources ∧
    ((∃ rs, (true, rs) ∈ sources) → primary = true)

/- RFC text (verbatim):
RFC 2181 5.4.1:
  When considering whether to accept an RRSet in a reply, or retain an
  RRSet already in its cache instead, a server should consider the
  relative likely trustworthiness of the various data.  An
  authoritative answer from a reply should replace cached data that had
  been obtained from additional information in an earlier reply.
  However additional information from a reply will be ignored if the
  cache contains data from an authoritative answer or a zone file.

  The accuracy of data available is assumed from its source.
  Trustworthiness shall be, in order from most to least:

    + Data from a primary zone file, other than glue data,
    + Data from a zone transfer, other than glue,
    + The authoritative data included in the answer section of an
      authoritative reply.
    + Data from the authority section of an authoritative answer,
    + Glue from a primary zone, or glue from a zone transfer,
    + Data from the answer section of a non-authoritative answer, and
      non-authoritative data from the answer section of authoritative
      answers,
    + Additional information from an authoritative answer,
      Data from the authority section of a non-authoritative answer,
      Additional information from non-authoritative answers.

  Note that the answer section of an authoritative answer normally
  contains only authoritative data.  However when the name sought is an
  alias (see section 10.1.1) only the record describing that alias is
  necessarily authoritative.  Clients should assume that other records
  may have come from the server's cache.  Where authoritative answers
  are required, the client should query again, using the canonical name
  associated with the alias.

  Unauthenticated RRs received and cached from the least trustworthy of
  those groupings, that is data from the additional data section, and
  data from the authority section of a non-authoritative answer, should
  not be cached in such a way that they would ever be returned as
  answers to a received query.  They may be returned as additional
  information where appropriate.  Ignoring this would allow the
  trustworthiness of relatively untrustworthy data to be increased
  without cause or excuse.

  When DNS security [RFC2065] is in use, and an authenticated reply has
  been received and verified, the data thus authenticated shall be
  considered more trustworthy than unauthenticated data of the same
  type.  Note that throughout this document, "authoritative" means a
  reply with the AA bit set.  DNSSEC uses trusted chains of SIG and KEY
  records to determine the authenticity of data, the AA bit is almost
  irrelevant.  However DNSSEC aware servers must still correctly set
  the AA bit in responses to enable correct operation with servers that
  are not security aware (almost all currently).

  Note that, glue excluded, it is impossible for data from two
  correctly configured primary zone files, two correctly configured
  secondary zones (data from zone transfers) or data from correctly
  configured primary and secondary zones to ever conflict.  Where glue
  for the same name exists in multiple zones, and differs in value, the
  nameserver should select data from a primary zone file in preference
  to secondary, but otherwise may choose any single set of such data.
  Choosing that which appears to come from a source nearer the
  authoritative data source may make sense where that can be
  determined.  Choosing primary data over secondary allows the source
  of incorrect glue data to be discovered more readily, when a problem
  with such data exists.  Where a server can detect from two zone files
  that one or more are incorrectly configured, so as to create
  conflicts, it should refuse to load the zones determined to be
  erroneous, and issue suitable diagnostics.

  "Glue" above includes any record in a zone file that is not properly
  part of that zone, including nameserver records of delegated sub-
  zones (NS records), address records that accompany those NS records
  (A, AAAA, etc), and any other stray data that might appear.
-/
/-- RFC 2181 5.4.1: a zone detected to be erroneous because of conflicting
configuration is refused and produces a diagnostic. This concerns the
loading decision, independently of master-file textual syntax. -/
def ConflictingZoneLoad (detectedErroneous loaded diagnosed : Bool) : Prop :=
  detectedErroneous = true → loaded = false ∧ diagnosed = true

/- RFC text (verbatim):
RFC 2181 11:
  Occasionally it is assumed that the Domain Name System serves only
  the purpose of mapping Internet host names to data, and mapping
  Internet addresses to host names.  This is not correct, the DNS is a
  general (if somewhat limited) hierarchical database, and can store
  almost any kind of data, for almost any purpose.

  The DNS itself places only one restriction on the particular labels
  that can be used to identify resource records.  That one restriction
  relates to the length of the label and the full name.  The length of
  any one label is limited to between 1 and 63 octets.  A full domain
  name is limited to 255 octets (including the separators).  The zero
  length full name is defined as representing the root of the DNS tree,
  and is typically written and displayed as ".".  Those restrictions
  aside, any binary string whatever can be used as the label of any
  resource record.  Similarly, any binary string can serve as the value
  of any record that includes a domain name as some or all of its value
  (SOA, NS, MX, PTR, CNAME, and any others that may be added).
  Implementations of the DNS protocols must not place any restrictions
  on the labels that can be used.  In particular, DNS servers must not
  refuse to serve a zone because it contains labels that might not be
  acceptable to some DNS client programs.  A DNS server may be
  configurable to issue warnings when loading, or even to refuse to
  load, a primary zone containing labels that might be considered
  questionable, however this should not happen by default.

  Note however, that the various applications that make use of DNS data
  can have restrictions imposed on what particular values are
  acceptable in their environment.  For example, that any binary label
  can have an MX record does not imply that any binary name can be used
  as the host part of an e-mail address.  Clients of the DNS can impose
  whatever restrictions are appropriate to their circumstances on the
  values they use as keys for DNS lookup requests, and on the values
  returned by the DNS.  If the client has such restrictions, it is
  solely responsible for validating the data from the DNS to ensure
  that it conforms before it makes any use of that data.

  See also [RFC1123] section 6.1.3.5.
-/
/-- RFC 2181 section 11: by default binary label content alone is never
a reason to refuse a zone. Explicit administrator configuration may impose
such a policy; structural name length checks still apply. -/
def BinaryLabelLoadPolicy (explicitRestriction refusedForLabelContent : Bool) : Prop :=
  explicitRestriction = false → refusedForLabelContent = false

/-! ## Responder rules -/

/- RFC text (verbatim):
RFC 1035 2.3.4:
  UDP messages    512 octets or less

RFC 1035 4.2.1:
  Messages sent using UDP user server port 53 (decimal).

  Messages carried by UDP are restricted to 512 bytes (not counting the IP
  or UDP headers).  Longer messages are truncated and the TC bit is set in
  the header.

  UDP is not acceptable for zone transfers, but is the recommended method
  for standard queries in the Internet.  Queries sent using UDP may be
  lost, and hence a retransmission strategy is required.  Queries or their
  responses may be reordered by the network, or by processing in name
  servers, so resolvers should not depend on them being returned in order.

  The optimal UDP retransmission policy will vary with performance of the
  Internet and the needs of the client, but the following are recommended:

     - The client should try other servers and server addresses
       before repeating a query to a specific address of a server.

     - The retransmission interval should be based on prior
       statistics if possible.  Too aggressive retransmission can
       easily slow responses for the community at large.  Depending
       on how well connected the client is to its expected servers,
       the minimum retransmission interval should be 2-5 seconds.

  More suggestions on server selection and retransmission policy can be
  found in the resolver section of this memo.

RFC 6891 6.2.3:
  The requestor's UDP payload size (encoded in the RR CLASS field) is
  the number of octets of the largest UDP payload that can be
  reassembled and delivered in the requestor's network stack.  Note
  that path MTU, with or without fragmentation, could be smaller than
  this.

  Values lower than 512 MUST be treated as equal to 512.

  The requestor SHOULD place a value in this field that it can actually
  receive.  For example, if a requestor sits behind a firewall that
  will block fragmented IP packets, a requestor SHOULD NOT choose a
  value that will cause fragmentation.  Doing so will prevent large
  responses from being received and can cause fallback to occur.  This
  knowledge may be auto-detected by the implementation or provided by a
  human administrator.

  Note that a 512-octet UDP payload requires a 576-octet IP reassembly
  buffer.  Choosing between 1280 and 1410 bytes for IP (v4 or v6) over
  Ethernet would be reasonable.

  Where fragmentation is not a concern, use of bigger values SHOULD be
  considered by implementers.  Implementations SHOULD use their largest
  configured or implemented values as a starting point in an EDNS
  transaction in the absence of previous knowledge about the
  destination server.

  Choosing a very large value will guarantee fragmentation at the IP
  layer, and may prevent answers from being received due to loss of a
  single fragment or to misconfigured firewalls.

  The requestor's maximum payload size can change over time.  It MUST
  NOT be cached for use beyond the transaction in which it is
  advertised.

RFC 6891 6.2.4:
  The responder's maximum payload size can change over time but can
  reasonably be expected to remain constant between two closely spaced
  sequential transactions, for example, an arbitrary QUERY used as a
  probe to discover a responder's maximum UDP payload size, followed
  immediately by an UPDATE that takes advantage of this size.  This is
  considered preferable to the outright use of TCP for oversized
  requests, if there is any reason to suspect that the responder
  implements EDNS, and if a request will not fit in the default
  512-byte payload size limit.

RFC 6891 6.2.5:
  Due to transaction overhead, it is not recommended to advertise an
  architectural limit as a maximum UDP payload size.  Even on system
  stacks capable of reassembling 64 KB datagrams, memory usage at low
  levels in the system will be a concern.  A good compromise may be the
  use of an EDNS maximum payload size of 4096 octets as a starting
  point.

  A requestor MAY choose to implement a fallback to smaller advertised
  sizes to work around firewall or other network limitations.  A
  requestor SHOULD choose to use a fallback mechanism that begins with
  a large size, such as 4096.  If that fails, a fallback around the
  range of 1280-1410 bytes SHOULD be tried, as it has a reasonable
  chance to fit within a single Ethernet frame.  Failing that, a
  requestor MAY choose a 512-byte packet, which with large answers may
  cause a TCP retry.

  Values of less than 512 bytes MUST be treated as equal to 512 bytes.

RFC 6891 7:
  The presence of an OPT pseudo-RR in a request should be taken as an
  indication that the requestor fully implements the given version of
  EDNS and can correctly understand any response that conforms to that
  feature's specification.

  Lack of presence of an OPT record in a request MUST be taken as an
  indication that the requestor does not implement any part of this
  specification and that the responder MUST NOT include an OPT record
  in its response.

  Extended agents MUST be prepared for handling interactions with
  unextended clients in the face of new protocol elements and fall back
  gracefully to unextended DNS when needed.

  Responders that choose not to implement the protocol extensions
  defined in this document MUST respond with a return code (RCODE) of
  FORMERR to messages containing an OPT record in the additional
  section and MUST NOT include an OPT record in the response.

  If there is a problem with processing the OPT record itself, such as
  an option value that is badly formatted or that includes out-of-range
  values, a FORMERR MUST be returned.  If this occurs, the response
  MUST include an OPT record.  This is intended to allow the requestor
  to distinguish between servers that do not implement EDNS and format
  errors within EDNS.

  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.
-/
/- RFC text (verbatim):
RFC 768 Fields:
  Length  is the length  in octets  of this user datagram  including  this
  header  and the data.   (This  means  the minimum value of the length is
  eight.)

RFC 6891 6.2.3:
  The requestor's UDP payload size (encoded in the RR CLASS field) is
  the number of octets of the largest UDP payload that can be
  reassembled and delivered in the requestor's network stack.  Note
  that path MTU, with or without fragmentation, could be smaller than
  this.
-/
/-- The most DNS octets one UDP datagram carries: its 16-bit Length counts
the 8-octet UDP header too (RFC 768). The payload size field goes to 65535
(RFC 6891 6.2.3), but a UDP payload never passes this. -/
def udpMaxPayload : Nat := 2 ^ 16 - 1 - 8

/-- RFC 6891 7: the UDP response size limit for a query: 512 without OPT
(RFC 1035 2.3.4, 4.2.1), else the requestor's payload size, which is a UDP
payload size and so at most what one datagram carries (RFC 6891 6.2.3,
RFC 768). -/
def udpResponseLimit (q : Message) : Nat :=
  match q.opt? with
  | some o => min o.payloadSize udpMaxPayload
  | none => 512

/- RFC text (verbatim):
RFC 8906 3.1.4:
  The use of previously undefined opcodes is to be expected.  Since the
  DNS was first defined, two new opcodes have been added, UPDATE and
  NOTIFY.

  NOTIMP is the expected rcode to an unknown or unimplemented opcode.

     |  NOTE: while new opcodes will most probably use the current
     |  layout structure for the rest of the message, there is no
     |  requirement that anything other than the DNS header match.

RFC 8906 7:
  Choosing the correct response code when responding to DNS queries is
  important.  Response codes should be chosen considering how clients
  will handle them.

  For unimplemented opcodes, NOTIMP is the expected response code.
  Note: newly implemented opcodes may change the message format by
  extending the header, changing the structure of the records, etc.
  Servers are not expected to be able to parse these and should respond
  with a response code of NOTIMP rather than FORMERR (which would be
  expected if there was a parse error with a known opcode).

  For unimplemented type codes, and in the absence of other errors, the
  only valid response is NOERROR if the qname exists and NXDOMAIN
  otherwise.  For Meta-RRs, NOTIMP may be returned instead.

  If a zone cannot be loaded because it contains unimplemented type
  codes that are not encoded as unknown record types according to
  [RFC3597], then the expected response is SERVFAIL, as the whole zone
  should be rejected (Section 5.2 of [RFC1035]).  If a zone loads, then
  Section 4.3.2 of [RFC1034] applies.

  If the server supports EDNS and receives a query with an unsupported
  EDNS version, the correct response is BADVERS [RFC6891].

  If the server does not support EDNS at all, FORMERR is the expected
  error code.  That said, a minimal EDNS server implementation requires
  parsing the OPT records and responding with an empty OPT record in
  the additional section in most cases.  There is no need to interpret
  any EDNS options present in the request, as unsupported EDNS options
  are expected to be ignored [RFC6891].  Additionally, EDNS flags can
  be ignored.  The only part of the OPT record that needs to be
  examined is the version field to determine if BADVERS needs to be
  sent or not.
-/
/-- RFC 8906 sections 3.1.4 and 7: an operation the primary/stub does not
implement can have an unfamiliar body layout. An operation or EDNS error
does not require echoing that body's question section. Successful supported
operations retain their question rules. -/
def UnsupportedQuestionError (opcode : Fin 16) (rcode : Nat) : Prop :=
  opcode.val ≠ 0 ∧ (rcode = Rcode.formErr ∨ rcode = Rcode.notImp ∨ rcode = Rcode.badVers)

instance (opcode : Fin 16) (rcode : Nat) : Decidable (UnsupportedQuestionError opcode rcode) :=
  inferInstanceAs (Decidable (opcode.val ≠ 0 ∧
    (rcode = Rcode.formErr ∨ rcode = Rcode.notImp ∨ rcode = Rcode.badVers)))

/- RFC text (verbatim):
RFC 6891 7:
  The presence of an OPT pseudo-RR in a request should be taken as an
  indication that the requestor fully implements the given version of
  EDNS and can correctly understand any response that conforms to that
  feature's specification.

  Lack of presence of an OPT record in a request MUST be taken as an
  indication that the requestor does not implement any part of this
  specification and that the responder MUST NOT include an OPT record
  in its response.

  Extended agents MUST be prepared for handling interactions with
  unextended clients in the face of new protocol elements and fall back
  gracefully to unextended DNS when needed.

  Responders that choose not to implement the protocol extensions
  defined in this document MUST respond with a return code (RCODE) of
  FORMERR to messages containing an OPT record in the additional
  section and MUST NOT include an OPT record in the response.

  If there is a problem with processing the OPT record itself, such as
  an option value that is badly formatted or that includes out-of-range
  values, a FORMERR MUST be returned.  If this occurs, the response
  MUST include an OPT record.  This is intended to allow the requestor
  to distinguish between servers that do not implement EDNS and format
  errors within EDNS.

  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.

RFC 9619 4:
  A DNS message with OPCODE = 0 MUST NOT include a QDCOUNT parameter
  whose value is greater than 1.  It follows that the Question section
  of a DNS message with OPCODE = 0 MUST NOT contain more than one
  question.

  A DNS message with OPCODE = 0 and QDCOUNT > 1 MUST be treated as an
  incorrectly formatted message.  The value of the RCODE parameter in
  the response message MUST be set to 1 (FORMERR).

  Middleboxes (e.g., firewalls) that process DNS messages in order to
  eliminate unwanted traffic SHOULD treat messages with OPCODE = 0 and
  QDCOUNT > 1 as malformed traffic and return a FORMERR response as
  described above.  Such firewalls MUST NOT treat messages with OPCODE
  = 0 and QDCOUNT = 0 as malformed.  See Section 4 of [RFC8906] for
  further guidance.

RFC 8906 3.1.4:
  The use of previously undefined opcodes is to be expected.  Since the
  DNS was first defined, two new opcodes have been added, UPDATE and
  NOTIFY.

  NOTIMP is the expected rcode to an unknown or unimplemented opcode.

     |  NOTE: while new opcodes will most probably use the current
     |  layout structure for the rest of the message, there is no
     |  requirement that anything other than the DNS header match.

RFC 5452 4.2:
  DNS packets, both queries and responses, contain a question section.
  Incoming responses should be verified to have a question section that
  is equivalent to that of the outgoing query.

RFC 1034 6.2.1:
  The header of the response looks like the header of the query, except
  that the RESPONSE bit is set, indicating that this message is a
  response, not a query, and the Authoritative Answer (AA) bit is set
  indicating that the address RRs in the answer section are from
  authoritative data.  The question section of the response matches the
  question section of the query.
-/
/-- RFC 6891 section 7 retains the question section. RFC 9619 section 4
forbids copying an invalid multi-question standard query into a response.
For that error, a responder can retain at most one of the received
questions (including an empty section); `SenderRules` enforces the limit.
RFC 8906 sections 3.1.4 and 7 permit an empty question section for errors
in an unimplemented nonstandard operation. No question may be invented. -/
def ResponseQuestions (opcode : Fin 16) (rcode : Nat) (received sent : List Question) : Prop :=
  sent = received ∨
    (opcode.val = 0 ∧ 1 < received.length ∧ sent.Sublist received) ∨
    (UnsupportedQuestionError opcode rcode ∧ sent = [])

/- RFC text (verbatim):
RFC 9619 4:
  A DNS message with OPCODE = 0 MUST NOT include a QDCOUNT parameter
  whose value is greater than 1.  It follows that the Question section
  of a DNS message with OPCODE = 0 MUST NOT contain more than one
  question.

  A DNS message with OPCODE = 0 and QDCOUNT > 1 MUST be treated as an
  incorrectly formatted message.  The value of the RCODE parameter in
  the response message MUST be set to 1 (FORMERR).

  Middleboxes (e.g., firewalls) that process DNS messages in order to
  eliminate unwanted traffic SHOULD treat messages with OPCODE = 0 and
  QDCOUNT > 1 as malformed traffic and return a FORMERR response as
  described above.  Such firewalls MUST NOT treat messages with OPCODE
  = 0 and QDCOUNT = 0 as malformed.  See Section 4 of [RFC8906] for
  further guidance.
-/
/-- RFC 9619 section 4: a standard query with multiple questions is an
incorrectly formatted DNS message, before its EDNS version is negotiated. -/
def StandardQuestionOverflow (q : Message) : Prop :=
  q.header.opcode.val = 0 ∧ 1 < q.question.length

instance (q : Message) : Decidable (StandardQuestionOverflow q) :=
  inferInstanceAs (Decidable (q.header.opcode.val = 0 ∧ 1 < q.question.length))

/- RFC text (verbatim):
RFC 9619 4:
  A DNS message with OPCODE = 0 MUST NOT include a QDCOUNT parameter
  whose value is greater than 1.  It follows that the Question section
  of a DNS message with OPCODE = 0 MUST NOT contain more than one
  question.

  A DNS message with OPCODE = 0 and QDCOUNT > 1 MUST be treated as an
  incorrectly formatted message.  The value of the RCODE parameter in
  the response message MUST be set to 1 (FORMERR).

  Middleboxes (e.g., firewalls) that process DNS messages in order to
  eliminate unwanted traffic SHOULD treat messages with OPCODE = 0 and
  QDCOUNT > 1 as malformed traffic and return a FORMERR response as
  described above.  Such firewalls MUST NOT treat messages with OPCODE
  = 0 and QDCOUNT = 0 as malformed.  See Section 4 of [RFC8906] for
  further guidance.

RFC 1035 4.1.1:
  1               Format error - The name server was
                  unable to interpret the query.
-/
/-- RFC 9619 section 4 requires FORMERR for every standard query with
multiple questions, whether or not it carries OPT. -/
def StandardQuestionError (q r : Message) : Prop :=
  StandardQuestionOverflow q → r.rcode = Rcode.formErr

/- RFC text (verbatim):
RFC 1035 4.1.1:
  The header contains the following fields:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      ID                       |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |QR|   Opcode  |AA|TC|RD|RA|   Z    |   RCODE   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    QDCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ANCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    NSCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ARCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ID              A 16 bit identifier assigned by the program that
                  generates any kind of query.  This identifier is copied
                  the corresponding reply and can be used by the requester
                  to match up replies to outstanding queries.

  QR              A one bit field that specifies whether this message is a
                  query (0), or a response (1).

  OPCODE          A four bit field that specifies kind of query in this
                  message.  This value is set by the originator of a query
                  and copied into the response.  The values are:

                  0               a standard query (QUERY)

                  1               an inverse query (IQUERY)

                  2               a server status request (STATUS)

                  3-15            reserved for future use

  AA              Authoritative Answer - this bit is valid in responses,
                  and specifies that the responding name server is an
                  authority for the domain name in question section.

                  Note that the contents of the answer section may have
                  multiple owner names because of aliases.  The AA bit
                  corresponds to the name which matches the query name, or
                  the first owner name in the answer section.

  TC              TrunCation - specifies that this message was truncated
                  due to length greater than that permitted on the
                  transmission channel.

  RD              Recursion Desired - this bit may be set in a query and
                  is copied into the response.  If RD is set, it directs
                  the name server to pursue the query recursively.
                  Recursive query support is optional.

  RA              Recursion Available - this be is set or cleared in a
                  response, and denotes whether recursive query support is
                  available in the name server.

  Z               Reserved for future use.  Must be zero in all queries
                  and responses.

  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.

                  3               Name Error - Meaningful only for
                                  responses from an authoritative name
                                  server, this code signifies that the
                                  domain name referenced in the query does
                                  not exist.

                  4               Not Implemented - The name server does
                                  not support the requested kind of query.

                  5               Refused - The name server refuses to
                                  perform the specified operation for
                                  policy reasons.  For example, a name
                                  server may not wish to provide the
                                  information to the particular requester,
                                  or a name server may not wish to perform
                                  a particular operation (e.g., zone
                                  transfer) for particular data.

                  6-15            Reserved for future use.

  QDCOUNT         an unsigned 16 bit integer specifying the number of
                  entries in the question section.

  ANCOUNT         an unsigned 16 bit integer specifying the number of
                  resource records in the answer section.

  NSCOUNT         an unsigned 16 bit integer specifying the number of name
                  server resource records in the authority records
                  section.

  ARCOUNT         an unsigned 16 bit integer specifying the number of
                  resource records in the additional records section.

RFC 5452 4.2:
  DNS packets, both queries and responses, contain a question section.
  Incoming responses should be verified to have a question section that
  is equivalent to that of the outgoing query.

RFC 1034 6.2.1:
  The header of the response looks like the header of the query, except
  that the RESPONSE bit is set, indicating that this message is a
  response, not a query, and the Authoritative Answer (AA) bit is set
  indicating that the address RRs in the answer section are from
  authoritative data.  The question section of the response matches the
  question section of the query.

RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.

RFC 6891 6.1.3:
  The extended RCODE and flags, which OPT stores in the RR Time to Live
  (TTL) field, are structured as follows:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |         EXTENDED-RCODE        |            VERSION            |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: | DO|                           Z                               |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  EXTENDED-RCODE
     Forms the upper 8 bits of extended 12-bit RCODE (together with the
     4 bits defined in [RFC1035].  Note that EXTENDED-RCODE value 0
     indicates that an unextended RCODE is in use (values 0 through
     15).

  VERSION
     Indicates the implementation level of the setter.  Full
     conformance with this specification is indicated by version '0'.
     Requestors are encouraged to set this to the lowest implemented
     level capable of expressing a transaction, to minimise the
     responder and network load of discovering the greatest common
     implementation level between requestor and responder.  A
     requestor's version numbering strategy MAY ideally be a run-time
     configuration option.
     If a responder does not implement the VERSION level of the
     request, then it MUST respond with RCODE=BADVERS.  All responses
     MUST be limited in format to the VERSION level of the request, but
     the VERSION of each response SHOULD be the highest implementation
     level of the responder.  In this way, a requestor will learn the
     implementation level of a responder as a side effect of every
     response, including error responses and including RCODE=BADVERS.

RFC 6891 7:
  The presence of an OPT pseudo-RR in a request should be taken as an
  indication that the requestor fully implements the given version of
  EDNS and can correctly understand any response that conforms to that
  feature's specification.

  Lack of presence of an OPT record in a request MUST be taken as an
  indication that the requestor does not implement any part of this
  specification and that the responder MUST NOT include an OPT record
  in its response.

  Extended agents MUST be prepared for handling interactions with
  unextended clients in the face of new protocol elements and fall back
  gracefully to unextended DNS when needed.

  Responders that choose not to implement the protocol extensions
  defined in this document MUST respond with a return code (RCODE) of
  FORMERR to messages containing an OPT record in the additional
  section and MUST NOT include an OPT record in the response.

  If there is a problem with processing the OPT record itself, such as
  an option value that is badly formatted or that includes out-of-range
  values, a FORMERR MUST be returned.  If this occurs, the response
  MUST include an OPT record.  This is intended to allow the requestor
  to distinguish between servers that do not implement EDNS and format
  errors within EDNS.

  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.

RFC 3225 3:
     The mechanism chosen for the explicit notification of the ability of
     the client to accept (if not understand) DNSSEC security RRs is using
     the most significant bit of the Z field on the EDNS0 OPT header in
     the query.  This bit is referred to as the "DNSSEC OK" (DO) bit.  In
     the context of the EDNS0 OPT meta-RR, the DO bit is the first bit of
     the third and fourth bytes of the "extended RCODE and flags" portion
     of the EDNS0 OPT meta-RR, structured as follows:

                  +0 (MSB)                +1 (LSB)
           +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
        0: |   EXTENDED-RCODE      |       VERSION         |
           +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
        2: |DO|                    Z                       |
           +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

     Setting the DO bit to one in a query indicates to the server that the
     resolver is able to accept DNSSEC security RRs.  The DO bit cleared
     (set to zero) indicates the resolver is unprepared to handle DNSSEC
     security RRs and those RRs MUST NOT be returned in the response
     (unless DNSSEC security RRs are explicitly queried for).  The DO bit
     of the query MUST be copied in the response.

     More explicitly, DNSSEC-aware nameservers MUST NOT insert SIG, KEY,
     or NXT RRs to authenticate a response as specified in [RFC2535]
     unless the DO bit was set on the request.  Security records that
     match an explicit SIG, KEY, NXT, or ANY query, or are part of the
     zone data for an AXFR or IXFR query, are included whether or not the
     DO bit was set.

     A recursive DNSSEC-aware server MUST set the DO bit on recursive
     requests, regardless of the status of the DO bit on the initiating
     resolver request.  If the initiating resolver request does not have
     the DO bit set, the recursive DNSSEC-aware server MUST remove DNSSEC
     security RRs before returning the data to the client, however cached
     data MUST NOT be modified.

     In the event a server returns a NOTIMP, FORMERR or SERVFAIL response
     to a query that has the DO bit set, the resolver SHOULD NOT expect
     DNSSEC security RRs and SHOULD retry the query without EDNS0 in
     accordance with section 5.3 of [RFC2671].

RFC 9619 4:
  A DNS message with OPCODE = 0 MUST NOT include a QDCOUNT parameter
  whose value is greater than 1.  It follows that the Question section
  of a DNS message with OPCODE = 0 MUST NOT contain more than one
  question.

  A DNS message with OPCODE = 0 and QDCOUNT > 1 MUST be treated as an
  incorrectly formatted message.  The value of the RCODE parameter in
  the response message MUST be set to 1 (FORMERR).

  Middleboxes (e.g., firewalls) that process DNS messages in order to
  eliminate unwanted traffic SHOULD treat messages with OPCODE = 0 and
  QDCOUNT > 1 as malformed traffic and return a FORMERR response as
  described above.  Such firewalls MUST NOT treat messages with OPCODE
  = 0 and QDCOUNT = 0 as malformed.  See Section 4 of [RFC8906] for
  further guidance.
-/
/-- RFC 1035 4.1.1, RFC 1034 6.2.1, RFC 5452 4.2, RFC 6891 6.1.1, 6.1.3,
section 7, RFC 3225 section 3, and RFC 9619 section 4: a response `r` to a
decoded query `q` from a responder that implements EDNS version 0. -/
def ResponseTo (q r : Message) : Prop :=
  -- 4.1.1: query bit on query, response bit, ID copied, OPCODE copied, RD copied.
  q.header.qr = false ∧ r.header.qr = true ∧ r.header.id = q.header.id ∧
  r.header.opcode = q.header.opcode ∧ r.header.rd = q.header.rd ∧
  -- RFC 1034 6.2.1: "The question section of the response matches the
  -- question section of the query." (RFC 1034 6.2.1) RFC 5452 4.2: "DNS packets, both
  -- queries and responses, contain a question section", and its 9.1 makes
  -- every resolver discard a response whose question differs. RFC 6891 7
  -- repeats it for EDNS ("the DNS header, question section, and an OPT
  -- record"). So the question is echoed with or without OPT, subject to the
  -- sender prohibition of RFC 9619 section 4 (`ResponseQuestions`).
  ResponseQuestions q.header.opcode r.rcode q.question r.question ∧
  -- RFC 9619 section 4: OPCODE = 0 with QDCOUNT > 1 MUST receive FORMERR,
  -- whether or not the query carries OPT, and precedes EDNS version negotiation.
  (StandardQuestionOverflow q → r.rcode = Rcode.formErr) ∧
  -- RFC 6891 7: no OPT in the request means no OPT in the response.
  (q.opt? = none → r.opt? = none) ∧
  -- RFC 6891 6.1.1: OPT in the request means OPT in the response; 6.1.3:
  -- responses are limited to the request's VERSION level and carry the
  -- responder's highest level (0 here); an unimplemented VERSION gets
  -- BADVERS; 7: the response holds at least the header, the question
  -- section and the OPT record, also when truncated. RFC 3225 section 3
  -- (the DO bit RFC 6891 6.1.4 defines by reference): "The DO bit of the
  -- query MUST be copied in the response." (RFC 3225 section 3)
  (∀ o, q.opt? = some o →
    (∃ o', r.opt? = some o' ∧ o'.version.val = 0 ∧ o'.dnssecOk = o.dnssecOk) ∧
    (¬ StandardQuestionOverflow q → (o.version.val ≠ 0 ↔ r.rcode = Rcode.badVers))) ∧
  -- RFC 2181 5, 5.2, 5.5 and 7.1.
  ResponseRRSetRules r ∧
  SenderRules r

/- RFC text (verbatim):
RFC 1035 4.1.1:
  The header contains the following fields:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      ID                       |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |QR|   Opcode  |AA|TC|RD|RA|   Z    |   RCODE   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    QDCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ANCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    NSCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ARCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ID              A 16 bit identifier assigned by the program that
                  generates any kind of query.  This identifier is copied
                  the corresponding reply and can be used by the requester
                  to match up replies to outstanding queries.

  QR              A one bit field that specifies whether this message is a
                  query (0), or a response (1).

  OPCODE          A four bit field that specifies kind of query in this
                  message.  This value is set by the originator of a query
                  and copied into the response.  The values are:

                  0               a standard query (QUERY)

                  1               an inverse query (IQUERY)

                  2               a server status request (STATUS)

                  3-15            reserved for future use

  AA              Authoritative Answer - this bit is valid in responses,
                  and specifies that the responding name server is an
                  authority for the domain name in question section.

                  Note that the contents of the answer section may have
                  multiple owner names because of aliases.  The AA bit
                  corresponds to the name which matches the query name, or
                  the first owner name in the answer section.

  TC              TrunCation - specifies that this message was truncated
                  due to length greater than that permitted on the
                  transmission channel.

  RD              Recursion Desired - this bit may be set in a query and
                  is copied into the response.  If RD is set, it directs
                  the name server to pursue the query recursively.
                  Recursive query support is optional.

  RA              Recursion Available - this be is set or cleared in a
                  response, and denotes whether recursive query support is
                  available in the name server.

  Z               Reserved for future use.  Must be zero in all queries
                  and responses.

  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.

                  3               Name Error - Meaningful only for
                                  responses from an authoritative name
                                  server, this code signifies that the
                                  domain name referenced in the query does
                                  not exist.

                  4               Not Implemented - The name server does
                                  not support the requested kind of query.

                  5               Refused - The name server refuses to
                                  perform the specified operation for
                                  policy reasons.  For example, a name
                                  server may not wish to provide the
                                  information to the particular requester,
                                  or a name server may not wish to perform
                                  a particular operation (e.g., zone
                                  transfer) for particular data.

                  6-15            Reserved for future use.

  QDCOUNT         an unsigned 16 bit integer specifying the number of
                  entries in the question section.

  ANCOUNT         an unsigned 16 bit integer specifying the number of
                  resource records in the answer section.

  NSCOUNT         an unsigned 16 bit integer specifying the number of name
                  server resource records in the authority records
                  section.

  ARCOUNT         an unsigned 16 bit integer specifying the number of
                  resource records in the additional records section.

RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.

RFC 6891 6.1.3:
  The extended RCODE and flags, which OPT stores in the RR Time to Live
  (TTL) field, are structured as follows:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |         EXTENDED-RCODE        |            VERSION            |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: | DO|                           Z                               |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  EXTENDED-RCODE
     Forms the upper 8 bits of extended 12-bit RCODE (together with the
     4 bits defined in [RFC1035].  Note that EXTENDED-RCODE value 0
     indicates that an unextended RCODE is in use (values 0 through
     15).

  VERSION
     Indicates the implementation level of the setter.  Full
     conformance with this specification is indicated by version '0'.
     Requestors are encouraged to set this to the lowest implemented
     level capable of expressing a transaction, to minimise the
     responder and network load of discovering the greatest common
     implementation level between requestor and responder.  A
     requestor's version numbering strategy MAY ideally be a run-time
     configuration option.
     If a responder does not implement the VERSION level of the
     request, then it MUST respond with RCODE=BADVERS.  All responses
     MUST be limited in format to the VERSION level of the request, but
     the VERSION of each response SHOULD be the highest implementation
     level of the responder.  In this way, a requestor will learn the
     implementation level of a responder as a side effect of every
     response, including error responses and including RCODE=BADVERS.

RFC 6891 7:
  The presence of an OPT pseudo-RR in a request should be taken as an
  indication that the requestor fully implements the given version of
  EDNS and can correctly understand any response that conforms to that
  feature's specification.

  Lack of presence of an OPT record in a request MUST be taken as an
  indication that the requestor does not implement any part of this
  specification and that the responder MUST NOT include an OPT record
  in its response.

  Extended agents MUST be prepared for handling interactions with
  unextended clients in the face of new protocol elements and fall back
  gracefully to unextended DNS when needed.

  Responders that choose not to implement the protocol extensions
  defined in this document MUST respond with a return code (RCODE) of
  FORMERR to messages containing an OPT record in the additional
  section and MUST NOT include an OPT record in the response.

  If there is a problem with processing the OPT record itself, such as
  an option value that is badly formatted or that includes out-of-range
  values, a FORMERR MUST be returned.  If this occurs, the response
  MUST include an OPT record.  This is intended to allow the requestor
  to distinguish between servers that do not implement EDNS and format
  errors within EDNS.

  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.

RFC 4035 3.1.6:
  The CD and AD bits are designed for use in communication between
  security-aware resolvers and security-aware recursive name servers.
  These bits are for the most part not relevant to query processing by
  security-aware authoritative name servers.

  A security-aware name server does not perform signature validation
  for authoritative data during query processing, even when the CD bit
  is clear.  A security-aware name server SHOULD clear the CD bit when
  composing an authoritative response.

  A security-aware name server MUST NOT set the AD bit in a response
  unless the name server considers all RRsets in the Answer and
  Authority sections of the response to be authentic.  A security-aware
  name server's local policy MAY consider data from an authoritative
  zone to be authentic without further validation.  However, the name
  server MUST NOT do so unless the name server obtained the
  authoritative zone via secure means (such as a secure zone transfer
  mechanism) and MUST NOT do so unless this behavior has been
  configured explicitly.

  A security-aware name server that supports recursion MUST follow the
  rules for the CD and AD bits given in Section 3.2 when generating a
  response that involves data obtained via recursion.

RFC 4035 3.2.3:
  The name server side of a security-aware recursive name server MUST
  NOT set the AD bit in a response unless the name server considers all
  RRsets in the Answer and Authority sections of the response to be
  authentic.  The name server side SHOULD set the AD bit if and only if
  the resolver side considers all RRsets in the Answer section and any
  relevant negative response RRs in the Authority section to be
  authentic.  The resolver side MUST follow the procedure described in
  Section 5 to determine whether the RRs in question are authentic.
  However, for backward compatibility, a recursive name server MAY set
  the AD bit when a response includes unsigned CNAME RRs if those CNAME
  RRs demonstrably could have been synthesized from an authentic DNAME
  RR that is also included in the response according to the synthesis
  rules described in [RFC2672].
-/
/-- RFC 1035 4.1.1, RFC 6891 6.1.1, 6.1.3, section 7, and RFC 4035 3.1.6 and
3.2.3: a response `r` to a decoded query `q` from a name server that
considers `authentic` the RRs it may vouch for (`AuthenticByPolicy`). A
server that validates nothing and has no configured policy is checked with
`authentic := fun _ => False` (`authentic_none_of_policy`): it may set AD
only on a response with empty Answer and Authority sections. -/
def ServerResponseRules (authentic : RR → Prop) (q r : Message) : Prop :=
  ResponseTo q r ∧ AdResponseRule authentic r

/- RFC text (verbatim):
RFC 1035 4.1.1:
  RD              Recursion Desired - this bit may be set in a query and
                  is copied into the response.  If RD is set, it directs
                  the name server to pursue the query recursively.
                  Recursive query support is optional.

RFC 1035 4.1.1:
  RA              Recursion Available - this be is set or cleared in a
                  response, and denotes whether recursive query support is
                  available in the name server.
-/
/-- RFC 1035 4.1.1: RA reports the server's actual recursion capability.
For an accepted standard query with RD set, an available recursive service
pursues resolution recursively, including attempts ending in SERVFAIL.
Unsupported, refused and malformed requests do not require resolution. -/
def RecursionResponseRules (available pursued : Bool) (q r : Message) : Prop :=
  r.header.ra = available ∧
  (q.header.opcode.val = Opcode.query → q.header.rd = true → available = true →
    (r.rcode = Rcode.noError ∨ r.rcode = Rcode.nxDomain ∨ r.rcode = Rcode.servFail) →
    pursued = true)

/- RFC text (verbatim):
RFC 1035 4.2.1:
  Messages sent using UDP user server port 53 (decimal).

  Messages carried by UDP are restricted to 512 bytes (not counting the IP
  or UDP headers).  Longer messages are truncated and the TC bit is set in
  the header.

  UDP is not acceptable for zone transfers, but is the recommended method
  for standard queries in the Internet.  Queries sent using UDP may be
  lost, and hence a retransmission strategy is required.  Queries or their
  responses may be reordered by the network, or by processing in name
  servers, so resolvers should not depend on them being returned in order.

  The optimal UDP retransmission policy will vary with performance of the
  Internet and the needs of the client, but the following are recommended:

     - The client should try other servers and server addresses
       before repeating a query to a specific address of a server.

     - The retransmission interval should be based on prior
       statistics if possible.  Too aggressive retransmission can
       easily slow responses for the community at large.  Depending
       on how well connected the client is to its expected servers,
       the minimum retransmission interval should be 2-5 seconds.

  More suggestions on server selection and retransmission policy can be
  found in the resolver section of this memo.

RFC 6891 6.2.3:
  The requestor's UDP payload size (encoded in the RR CLASS field) is
  the number of octets of the largest UDP payload that can be
  reassembled and delivered in the requestor's network stack.  Note
  that path MTU, with or without fragmentation, could be smaller than
  this.

  Values lower than 512 MUST be treated as equal to 512.

  The requestor SHOULD place a value in this field that it can actually
  receive.  For example, if a requestor sits behind a firewall that
  will block fragmented IP packets, a requestor SHOULD NOT choose a
  value that will cause fragmentation.  Doing so will prevent large
  responses from being received and can cause fallback to occur.  This
  knowledge may be auto-detected by the implementation or provided by a
  human administrator.

  Note that a 512-octet UDP payload requires a 576-octet IP reassembly
  buffer.  Choosing between 1280 and 1410 bytes for IP (v4 or v6) over
  Ethernet would be reasonable.

  Where fragmentation is not a concern, use of bigger values SHOULD be
  considered by implementers.  Implementations SHOULD use their largest
  configured or implemented values as a starting point in an EDNS
  transaction in the absence of previous knowledge about the
  destination server.

  Choosing a very large value will guarantee fragmentation at the IP
  layer, and may prevent answers from being received due to loss of a
  single fragment or to misconfigured firewalls.

  The requestor's maximum payload size can change over time.  It MUST
  NOT be cached for use beyond the transaction in which it is
  advertised.

RFC 6891 6.2.4:
  The responder's maximum payload size can change over time but can
  reasonably be expected to remain constant between two closely spaced
  sequential transactions, for example, an arbitrary QUERY used as a
  probe to discover a responder's maximum UDP payload size, followed
  immediately by an UPDATE that takes advantage of this size.  This is
  considered preferable to the outright use of TCP for oversized
  requests, if there is any reason to suspect that the responder
  implements EDNS, and if a request will not fit in the default
  512-byte payload size limit.

RFC 6891 6.2.5:
  Due to transaction overhead, it is not recommended to advertise an
  architectural limit as a maximum UDP payload size.  Even on system
  stacks capable of reassembling 64 KB datagrams, memory usage at low
  levels in the system will be a concern.  A good compromise may be the
  use of an EDNS maximum payload size of 4096 octets as a starting
  point.

  A requestor MAY choose to implement a fallback to smaller advertised
  sizes to work around firewall or other network limitations.  A
  requestor SHOULD choose to use a fallback mechanism that begins with
  a large size, such as 4096.  If that fails, a fallback around the
  range of 1280-1410 bytes SHOULD be tried, as it has a reasonable
  chance to fit within a single Ethernet frame.  Failing that, a
  requestor MAY choose a 512-byte packet, which with large answers may
  cause a TCP retry.

  Values of less than 512 bytes MUST be treated as equal to 512 bytes.

RFC 7766 4:
  In the absence of EDNS0 (Extension Mechanisms for DNS 0 [RFC6891];
  see below), the normal behaviour of any DNS server that needs to send
  a UDP response that would exceed the 512-byte limit is for the server
  to truncate the response so that it fits within that limit and then
  set the TC flag in the response header.  When the client receives
  such a response, it takes the TC flag as an indication that it should
  retry over TCP instead.

  RFC 1123 also says:

     ... it is also clear that some new DNS record types defined in the
     future will contain information exceeding the 512 byte limit that
     applies to UDP, and hence will require TCP.  Thus, resolvers and
     name servers should implement TCP services as a backup to UDP
     today, with the knowledge that they will require the TCP service
     in the future.

  Existing deployments of DNSSEC [RFC4033] have shown that truncation
  at the 512-byte boundary is now commonplace.  For example, a Non-
  Existent Domain (NXDOMAIN) (RCODE == 3) response from a DNSSEC-signed
  zone using NextSECure 3 (NSEC3) [RFC5155] is almost invariably larger
  than 512 bytes.

  Since the original core specifications for DNS were written, the
  extension mechanisms for DNS have been introduced.  These extensions
  can be used to indicate that the client is prepared to receive UDP
  responses larger than 512 bytes.  An EDNS0-compatible server
  receiving a request from an EDNS0-compatible client may send UDP
  packets up to that client's announced buffer size without truncation.

  However, transport of UDP packets that exceed the size of the path
  MTU causes IP packet fragmentation, which has been found to be
  unreliable in many circumstances.  Many firewalls routinely block
  fragmented IP packets, and some do not implement the algorithms
  necessary to reassemble fragmented packets.  Worse still, some
  network devices deliberately refuse to handle DNS packets containing
  EDNS0 options.  Other issues relating to UDP transport and packet
  size are discussed in [RFC5625].

  The MTU most commonly found in the core of the Internet is around
  1500 bytes, and even that limit is routinely exceeded by DNSSEC-
  signed responses.

  The future that was anticipated in RFC 1123 has arrived, and the only
  standardised UDP-based mechanism that may have resolved the packet
  size issue has been found inadequate.
-/
/-- RFC 1035 4.2.1, RFC 6891 6.2.3-6.2.5 and RFC 7766 4: a UDP response's
octets fit the limit. -/
def UdpResponseFits (q : Message) (rb : Bytes) : Prop := rb.length ≤ udpResponseLimit q

/- RFC text (verbatim):
RFC 2181 9:
  The TC bit should be set in responses only when an RRSet is required
  as a part of the response, but could not be included in its entirety.
  The TC bit should not be set merely because some extra information
  could have been included, but there was insufficient room.  This
  includes the results of additional section processing.  In such cases
  the entire RRSet that will not fit in the response should be omitted,
  and the reply sent as is, with the TC bit clear.  If the recipient of
  the reply needs the omitted data, it can construct a query for that
  data and send that separately.

  Where TC is set, the partial RRSet that would not completely fit may
  be left in the response.  When a DNS client receives a reply with TC
  set, it should ignore that response, and query again, using a
  mechanism, such as a TCP connection, that will permit larger replies.
-/
/-- Every entry of `full`'s sections is kept in `sent`, in order: the
question and the RRs that went out are drawn from the response the
responder built, and any OPT keeps its header/flags while permitting optional
EDNS0 options to be stripped for a minimal truncated response (RFC 6891 7).
Header fields other than TC are unchanged. -/
def Truncates (full sent : Message) : Prop :=
  sent.header = { full.header with tc := sent.header.tc } ∧
  sent.question.Sublist full.question ∧ sent.answer.Sublist full.answer ∧
  sent.authority.Sublist full.authority ∧
  sent.additionalRRs.Sublist full.additionalRRs ∧
  (∀ o, sent.opt? = some o → ∃ fo, full.opt? = some fo ∧
    o.udpPayloadSize = fo.udpPayloadSize ∧ o.extendedRcode = fo.extendedRcode ∧
    o.version = fo.version ∧ o.dnssecOk = fo.dnssecOk ∧ o.z = fo.z ∧
    o.options.Sublist fo.options)

/- RFC text (verbatim):
RFC 1035 4.2.2:
  Messages sent over TCP connections use server port 53 (decimal).  The
  message is prefixed with a two byte length field which gives the message
  length, excluding the two byte length field.  This length field allows
  the low-level processing to assemble a complete message before beginning
  to parse it.

  Several connection management policies are recommended:

     - The server should not block other activities waiting for TCP
       data.

     - The server should support multiple connections.

     - The server should assume that the client will initiate
       connection closing, and should delay closing its end of the
       connection until all outstanding client requests have been
       satisfied.

     - If the server needs to close a dormant connection to reclaim
       resources, it should wait until the connection has been idle
       for a period on the order of two minutes.  In particular, the
       server should allow the SOA and AXFR request sequence (which
       begins a refresh operation) to be made on a single connection.
       Since the server would be unable to answer queries anyway, a
       unilateral close or reset may be used instead of a graceful
       close.

RFC 7766 8:
  DNS clients and servers SHOULD pass the two-octet length field, and
  the message described by that length field, to the TCP layer at the
  same time (e.g., in a single "write" system call) to make it more
  likely that all the data will be transmitted in a single TCP segment.
  This is for reasons of both efficiency and to avoid problems due to
  some DNS server implementations behaving undesirably when reading
  data from the TCP layer (due to a lack of clarity in previous
  documents).  For example, some DNS server implementations might abort
  a TCP session if the first "read" from the TCP layer does not contain
  both the length field and the entire message.

  To clarify, DNS servers MUST NOT close a connection simply because
  the first "read" from the TCP layer does not contain the entire DNS
  message, and servers SHOULD apply the connection timeouts as
  specified in Section 6.2.3.
-/
/-- RFC 1035 4.2.2, RFC 7766 8: the largest message a TCP channel carries,
bounded by the two-octet length field. -/
def tcpMessageLimit : Nat := 2 ^ 16 - 1

/- RFC text (verbatim):
RFC 1034 4.3.2:
  The actual algorithm used by the name server will depend on the local OS
  and data structures used to store RRs.  The following algorithm assumes
  that the RRs are organized in several tree structures, one for each
  zone, and another for the cache:

     1. Set or clear the value of recursion available in the response
        depending on whether the name server is willing to provide
        recursive service.  If recursive service is available and
        requested via the RD bit in the query, go to step 5,
        otherwise step 2.

     2. Search the available zones for the zone which is the nearest
        ancestor to QNAME.  If such a zone is found, go to step 3,
        otherwise step 4.

     3. Start matching down, label by label, in the zone.  The
        matching process can terminate several ways:

           a. If the whole of QNAME is matched, we have found the
              node.

              If the data at the node is a CNAME, and QTYPE doesn't
              match CNAME, copy the CNAME RR into the answer section
              of the response, change QNAME to the canonical name in
              the CNAME RR, and go back to step 1.

              Otherwise, copy all RRs which match QTYPE into the
              answer section and go to step 6.

           b. If a match would take us out of the authoritative data,
              we have a referral.  This happens when we encounter a
              node with NS RRs marking cuts along the bottom of a
              zone.

              Copy the NS RRs for the subzone into the authority
              section of the reply.  Put whatever addresses are
              available into the additional section, using glue RRs
              if the addresses are not available from authoritative
              data or the cache.  Go to step 4.

           c. If at some label, a match is impossible (i.e., the
              corresponding label does not exist), look to see if a
              the "*" label exists.

              If the "*" label does not exist, check whether the name
              we are looking for is the original QNAME in the query
              or a name we have followed due to a CNAME.  If the name
              is original, set an authoritative name error in the
              response and exit.  Otherwise just exit.

              If the "*" label does exist, match RRs at that node
              against QTYPE.  If any match, copy them into the answer
              section, but set the owner of the RR to be QNAME, and
              not the node with the "*" label.  Go to step 6.

     4. Start matching down in the cache.  If QNAME is found in the
        cache, copy all RRs attached to it that match QTYPE into the
        answer section.  If there was no delegation from
        authoritative data, look for the best one from the cache, and
        put it in the authority section.  Go to step 6.

     5. Using the local resolver or a copy of its algorithm (see
        resolver section of this memo) to answer the query.  Store
        the results, including any intermediate CNAMEs, in the answer
        section of the response.

     6. Using local data only, attempt to add other RRs which may be
        useful to the additional section of the query.  Exit.

RFC 4343 3:
  According to the original DNS design decision, comparisons on name
  lookup for DNS queries should be case insensitive [STD13].  That is
  to say, a lookup string octet with a value in the inclusive range
  from 0x41 to 0x5A, the uppercase ASCII letters, MUST match the
  identical value and also match the corresponding value in the
  inclusive range from 0x61 to 0x7A, the lowercase ASCII letters.  A
  lookup string octet with a lowercase ASCII letter value MUST
  similarly match the identical value and also match the corresponding
  value in the uppercase ASCII letter range.

  (Historical note: The terms "uppercase" and "lowercase" were invented
  after movable type.  The terms originally referred to the two font
  trays for storing, in partitioned areas, the different physical type
  elements.  Before movable type, the nearest equivalent terms were
  "majuscule" and "minuscule".)
  One way to implement this rule would be to subtract 0x20 from all
  octets in the inclusive range from 0x61 to 0x7A before comparing
  octets.  Such an operation is commonly known as "case folding", but
  implementation via case folding is not required.  Note that the DNS
  case insensitivity does NOT correspond to the case folding specified
  in [ISO-8859-1] or [ISO-8859-2].  For example, the octets 0xDD (\221)
  and 0xFD (\253) do NOT match, although in other contexts, where they
  are interpreted as the upper- and lower-case version of "Y" with an
  acute accent, they might.
-/
-- `AnswerName` is defined above `ZoneAnswerComplete` so zone answer and
-- wildcard rules apply along the full CNAME/DNAME chain.

/- RFC text (verbatim):
RFC 1034 4.3.2:
  The actual algorithm used by the name server will depend on the local OS
  and data structures used to store RRs.  The following algorithm assumes
  that the RRs are organized in several tree structures, one for each
  zone, and another for the cache:

     1. Set or clear the value of recursion available in the response
        depending on whether the name server is willing to provide
        recursive service.  If recursive service is available and
        requested via the RD bit in the query, go to step 5,
        otherwise step 2.

     2. Search the available zones for the zone which is the nearest
        ancestor to QNAME.  If such a zone is found, go to step 3,
        otherwise step 4.

     3. Start matching down, label by label, in the zone.  The
        matching process can terminate several ways:

           a. If the whole of QNAME is matched, we have found the
              node.

              If the data at the node is a CNAME, and QTYPE doesn't
              match CNAME, copy the CNAME RR into the answer section
              of the response, change QNAME to the canonical name in
              the CNAME RR, and go back to step 1.

              Otherwise, copy all RRs which match QTYPE into the
              answer section and go to step 6.

           b. If a match would take us out of the authoritative data,
              we have a referral.  This happens when we encounter a
              node with NS RRs marking cuts along the bottom of a
              zone.

              Copy the NS RRs for the subzone into the authority
              section of the reply.  Put whatever addresses are
              available into the additional section, using glue RRs
              if the addresses are not available from authoritative
              data or the cache.  Go to step 4.

           c. If at some label, a match is impossible (i.e., the
              corresponding label does not exist), look to see if a
              the "*" label exists.

              If the "*" label does not exist, check whether the name
              we are looking for is the original QNAME in the query
              or a name we have followed due to a CNAME.  If the name
              is original, set an authoritative name error in the
              response and exit.  Otherwise just exit.

              If the "*" label does exist, match RRs at that node
              against QTYPE.  If any match, copy them into the answer
              section, but set the owner of the RR to be QNAME, and
              not the node with the "*" label.  Go to step 6.

     4. Start matching down in the cache.  If QNAME is found in the
        cache, copy all RRs attached to it that match QTYPE into the
        answer section.  If there was no delegation from
        authoritative data, look for the best one from the cache, and
        put it in the authority section.  Go to step 6.

     5. Using the local resolver or a copy of its algorithm (see
        resolver section of this memo) to answer the query.  Store
        the results, including any intermediate CNAMEs, in the answer
        section of the response.

     6. Using local data only, attempt to add other RRs which may be
        useful to the additional section of the query.  Exit.

RFC 2308 2:
  The most common negative responses indicate that a particular RRset
  does not exist in the DNS.  The first sections of this document deal
  with this case.  Other negative responses can indicate failures of a
  nameserver, those are dealt with in section 7 (Other Negative
  Responses).

  A negative response is indicated by one of the following conditions:

RFC 2308 2.1:
  Name errors (NXDOMAIN) are indicated by the presence of "Name Error"
  in the RCODE field.  In this case the domain referred to by the QNAME
  does not exist.  Note: the answer section may have SIG and CNAME RRs
  and the authority section may have SOA, NXT [RFC2065] and SIG RRsets.

  It is possible to distinguish between a referral and a NXDOMAIN
  response by the presense of NXDOMAIN in the RCODE regardless of the
  presence of NS or SOA records in the authority section.

  NXDOMAIN responses can be categorised into four types by the contents
  of the authority section.  These are shown below along with a
  referral for comparison.  Fields not mentioned are not important in
  terms of the examples.

          NXDOMAIN RESPONSE: TYPE 1.

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
              XX. NS NS1.XX.
              XX. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

          NXDOMAIN RESPONSE: TYPE 2.

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
          Additional:
              <empty>

          NXDOMAIN RESPONSE: TYPE 3.

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              <empty>
          Additional:
              <empty>

          NXDOMAIN RESPONSE: TYPE 4

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. NS NS1.XX.
              XX. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

          REFERRAL RESPONSE.

          Header:
              RDCODE=NOERROR
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. NS NS1.XX.
              XX. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

  Note, in the four examples of NXDOMAIN responses, it is known that
  the name "AN.EXAMPLE." exists, and has as its value a CNAME record.
  The NXDOMAIN refers to "TRIPPLE.XX", which is then known not to
  exist.  On the other hand, in the referral example, it is shown that
  "AN.EXAMPLE" exists, and has a CNAME RR as its value, but nothing is
  known one way or the other about the existence of "TRIPPLE.XX", other
  than that "NS1.XX" or "NS2.XX" can be consulted as the next step in
  obtaining information about it.

  Where no CNAME records appear, the NXDOMAIN response refers to the
  name in the label of the RR in the question section.

RFC 2308 2.2:
  NODATA is indicated by an answer with the RCODE set to NOERROR and no
  relevant answers in the answer section.  The authority section will
  contain an SOA record, or there will be no NS records there.

  NODATA responses have to be algorithmically determined from the
  response's contents as there is no RCODE value to indicate NODATA.
  In some cases to determine with certainty that NODATA is the correct
  response it can be necessary to send another query.

  The authority section may contain NXT and SIG RRsets in addition to
  NS and SOA records.  CNAME and SIG records may exist in the answer
  section.

  It is possible to distinguish between a NODATA and a referral
  response by the presence of a SOA record in the authority section or
  the absence of NS records in the authority section.

  NODATA responses can be categorised into three types by the contents
  of the authority section.  These are shown below along with a
  referral for comparison.  Fields not mentioned are not important in
  terms of the examples.

          NODATA RESPONSE: TYPE 1.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              EXAMPLE. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
              EXAMPLE. NS NS1.XX.
              EXAMPLE. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

          NO DATA RESPONSE: TYPE 2.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              EXAMPLE. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
          Additional:
              <empty>
          NO DATA RESPONSE: TYPE 3.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              <empty>
          Additional:
              <empty>

          REFERRAL RESPONSE.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              EXAMPLE. NS NS1.XX.
              EXAMPLE. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3


  These examples, unlike the NXDOMAIN examples above, have no CNAME
  records, however they could, in just the same way that the NXDOMAIN
  examples did, in which case it would be the value of the last CNAME
  (the QNAME) for which NODATA would be concluded.

RFC 2308 3:
  Name servers authoritative for a zone MUST include the SOA record of
  the zone in the authority section of the response when reporting an
  NXDOMAIN or indicating that no data of the requested type exists.
  This is required so that the response may be cached.  The TTL of this
  record is set from the minimum of the MINIMUM field of the SOA record
  and the TTL of the SOA itself, and indicates how long a resolver may
  cache the negative answer.  The TTL SIG record associated with the
  SOA record should also be trimmed in line with the SOA's TTL.

  If the containing zone is signed [RFC2065] the SOA and appropriate
  NXT and SIG records MUST be added.

RFC 1034 4.3.2:
         a. If the whole of QNAME is matched, we have found the
            node.

            If the data at the node is a CNAME, and QTYPE doesn't
            match CNAME, copy the CNAME RR into the answer section
            of the response, change QNAME to the canonical name in
            the CNAME RR, and go back to step 1.

            Otherwise, copy all RRs which match QTYPE into the
            answer section and go to step 6.

RFC 4035 2.5:
  If a CNAME RRset is present at a name in a signed zone, appropriate
  RRSIG and NSEC RRsets are REQUIRED at that name.  A KEY RRset at that
  name for secure dynamic update purposes is also allowed ([RFC3007]).
  Other types MUST NOT be present at that name.
-/
/-- RFC 1034 section 4.3.2 and RFC 2308 section 2: a positive terminal
answer has the requested type at a name reached from every question. CNAME-only
answers to another QTYPE may instead precede a referral or a negative SOA.
A non-CNAME RR whose owner has a CNAME in the answer does not end the answer:
that CNAME was copied, so step 3a followed it, and the types that may sit
beside a CNAME (SIG, KEY, NXT, RRSIG, NSEC: RFC 2181 10.1, RFC 4035 2.5)
end nothing there. A node whose QTYPE RRset is beside its CNAME answers
without the CNAME (`BesideCnameAnswers`), so that RRset ends the answer. -/
def TerminalAnswer (q full : Message) (cls : Fin (2 ^ 16)) : Prop :=
  ∀ qn ∈ q.question, (qn.qclass = cls ∨ qn.qclass.val = RRClass.any) → ∃ r ∈ full.answer,
    r.rclass = cls ∧
    AnswerName qn full.answer cls r.name ∧ QuestionSelectsType qn.qtype.val r.type.val ∧
    (r.type.val = RRType.cname ∨
      ¬ ∃ c ∈ full.answer, c.rclass = cls ∧ c.type.val = RRType.cname ∧ Name.Equiv c.name r.name)

/- RFC text (verbatim):
RFC 1035 2.3.3:
  For all parts of the DNS that are part of the official protocol, all
  comparisons between character strings (e.g., labels, domain names, etc.)
  are done in a case-insensitive manner.  At present, this rule is in
  force throughout the domain system without exception.  However, future
  additions beyond current usage may need to use the full binary octet
  capabilities in names, so attempts to store domain names in 7-bit ASCII
  or use of special bytes to terminate labels, etc., should be avoided.

RFC 4343 3:
  According to the original DNS design decision, comparisons on name
  lookup for DNS queries should be case insensitive [STD13].  That is
  to say, a lookup string octet with a value in the inclusive range
  from 0x41 to 0x5A, the uppercase ASCII letters, MUST match the
  identical value and also match the corresponding value in the
  inclusive range from 0x61 to 0x7A, the lowercase ASCII letters.  A
  lookup string octet with a lowercase ASCII letter value MUST
  similarly match the identical value and also match the corresponding
  value in the uppercase ASCII letter range.

  (Historical note: The terms "uppercase" and "lowercase" were invented
  after movable type.  The terms originally referred to the two font
  trays for storing, in partitioned areas, the different physical type
  elements.  Before movable type, the nearest equivalent terms were
  "majuscule" and "minuscule".)
  One way to implement this rule would be to subtract 0x20 from all
  octets in the inclusive range from 0x61 to 0x7A before comparing
  octets.  Such an operation is commonly known as "case folding", but
  implementation via case folding is not required.  Note that the DNS
  case insensitivity does NOT correspond to the case folding specified
  in [ISO-8859-1] or [ISO-8859-2].  For example, the octets 0xDD (\221)
  and 0xFD (\253) do NOT match, although in other contexts, where they
  are interpreted as the upper- and lower-case version of "Y" with an
  acute accent, they might.
-/
/-- Two RRs that differ at most in the ASCII case of their owner names
(RFC 1035 2.3.3, RFC 4343 section 3). Class, type, TTL and RDATA, with its
spelling and non-ASCII octets, are equal. -/
def RR.Recased (a b : RR) : Prop := Name.Equiv a.name b.name ∧ { a with name := b.name } = b

theorem RR.Recased.symm {a b : RR} (h : RR.Recased a b) : RR.Recased b a := by
  obtain ⟨he, hr⟩ := h
  refine ⟨he.symm, ?_⟩
  rw [← hr]

/- RFC text (verbatim):
RFC 4343 3:
  According to the original DNS design decision, comparisons on name
  lookup for DNS queries should be case insensitive [STD13].  That is
  to say, a lookup string octet with a value in the inclusive range
  from 0x41 to 0x5A, the uppercase ASCII letters, MUST match the
  identical value and also match the corresponding value in the
  inclusive range from 0x61 to 0x7A, the lowercase ASCII letters.  A
  lookup string octet with a lowercase ASCII letter value MUST
  similarly match the identical value and also match the corresponding
  value in the uppercase ASCII letter range.

  (Historical note: The terms "uppercase" and "lowercase" were invented
  after movable type.  The terms originally referred to the two font
  trays for storing, in partitioned areas, the different physical type
  elements.  Before movable type, the nearest equivalent terms were
  "majuscule" and "minuscule".)
  One way to implement this rule would be to subtract 0x20 from all
  octets in the inclusive range from 0x61 to 0x7A before comparing
  octets.  Such an operation is commonly known as "case folding", but
  implementation via case folding is not required.  Note that the DNS
  case insensitivity does NOT correspond to the case folding specified
  in [ISO-8859-1] or [ISO-8859-2].  For example, the octets 0xDD (\221)
  and 0xFD (\253) do NOT match, although in other contexts, where they
  are interpreted as the upper- and lower-case version of "Y" with an
  acute accent, they might.
-/
/-- Two lists of RRs that pair up, in order, as `RR.Recased`. -/
inductive Recasing : List RR → List RR → Prop
  | nil : Recasing [] []
  | cons {a b : RR} {as bs : List RR} : RR.Recased a b → Recasing as bs →
      Recasing (a :: as) (b :: bs)

theorem Recasing.symm {as bs : List RR} (h : Recasing as bs) : Recasing bs as := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons hab.symm ih

private theorem recased_member {as bs : List RR} (h : Recasing as bs) :
    ∀ a ∈ as, ∃ b ∈ bs, RR.Recased a b := by
  induction h with
  | nil => intro a ha; cases ha
  | cons hab _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- Changing the ASCII case of answer owners, at an intermediate CNAME or at
the final owner, reaches the same names (RFC 4343 section 3). -/
theorem answerName_recase {q : Question} {as bs : List RR} {cls : Fin (2 ^ 16)} {n : Name}
    (h : Recasing as bs) (hn : AnswerName q as cls n) :
    AnswerName q bs cls n := by
  induction hn with
  | question n he => exact .question n he
  | cname r n hr hc ht hd _ hq1 hq2 ih =>
    obtain ⟨b, hb, he, heq⟩ := recased_member h r hr
    have hc' : b.rclass = cls := by rw [← heq]; exact hc
    have ht' : b.type.val = RRType.cname := by rw [← heq]; exact ht
    have hd' : b.rdata = .cname n := by rw [← heq]; exact hd
    exact .cname b n hb hc' ht' hd' (.equiv _ _ ih he) hq1 hq2
  | equiv m n _ he ih => exact .equiv m n ih he

/-- Terminal classification does not depend on the ASCII case of any
answer owner (RFC 1034 section 4.3.2, RFC 4343 section 3). -/
theorem terminalAnswer_recase {q full full' : Message} (cls : Fin (2 ^ 16))
    (h : Recasing full.answer full'.answer) :
    TerminalAnswer q full cls ↔ TerminalAnswer q full' cls := by
  have forward : ∀ {f g : Message}, Recasing f.answer g.answer →
      TerminalAnswer q f cls → TerminalAnswer q g cls := by
    intro f g hfg ht qn hq hcls
    obtain ⟨r, hr, hc, hn, hs, hx⟩ := ht qn hq hcls
    obtain ⟨b, hb, he, heq⟩ := recased_member hfg r hr
    refine ⟨b, hb, ?_, .equiv _ _ (answerName_recase hfg hn) he, ?_, ?_⟩
    · rw [← heq]; exact hc
    · rw [← heq]; exact hs
    · rcases hx with hx | hx
      · left; rw [← heq]; exact hx
      · right
        rintro ⟨c, hcm, hcc, hct, hcn⟩
        obtain ⟨c', hc', hce, hceq⟩ := recased_member hfg.symm c hcm
        apply hx
        refine ⟨c', hc', ?_, ?_, ?_⟩
        · rw [← hceq]; exact hcc
        · rw [← hceq]; exact hct
        · exact Eq.trans (Eq.symm hce) (Eq.trans hcn (Eq.symm he))
  exact ⟨forward h, forward h.symm⟩

/- RFC text (verbatim):
RFC 1034 4.3.2:
  The actual algorithm used by the name server will depend on the local OS
  and data structures used to store RRs.  The following algorithm assumes
  that the RRs are organized in several tree structures, one for each
  zone, and another for the cache:

     1. Set or clear the value of recursion available in the response
        depending on whether the name server is willing to provide
        recursive service.  If recursive service is available and
        requested via the RD bit in the query, go to step 5,
        otherwise step 2.

     2. Search the available zones for the zone which is the nearest
        ancestor to QNAME.  If such a zone is found, go to step 3,
        otherwise step 4.

     3. Start matching down, label by label, in the zone.  The
        matching process can terminate several ways:

           a. If the whole of QNAME is matched, we have found the
              node.

              If the data at the node is a CNAME, and QTYPE doesn't
              match CNAME, copy the CNAME RR into the answer section
              of the response, change QNAME to the canonical name in
              the CNAME RR, and go back to step 1.

              Otherwise, copy all RRs which match QTYPE into the
              answer section and go to step 6.

           b. If a match would take us out of the authoritative data,
              we have a referral.  This happens when we encounter a
              node with NS RRs marking cuts along the bottom of a
              zone.

              Copy the NS RRs for the subzone into the authority
              section of the reply.  Put whatever addresses are
              available into the additional section, using glue RRs
              if the addresses are not available from authoritative
              data or the cache.  Go to step 4.

           c. If at some label, a match is impossible (i.e., the
              corresponding label does not exist), look to see if a
              the "*" label exists.

              If the "*" label does not exist, check whether the name
              we are looking for is the original QNAME in the query
              or a name we have followed due to a CNAME.  If the name
              is original, set an authoritative name error in the
              response and exit.  Otherwise just exit.

              If the "*" label does exist, match RRs at that node
              against QTYPE.  If any match, copy them into the answer
              section, but set the owner of the RR to be QNAME, and
              not the node with the "*" label.  Go to step 6.

     4. Start matching down in the cache.  If QNAME is found in the
        cache, copy all RRs attached to it that match QTYPE into the
        answer section.  If there was no delegation from
        authoritative data, look for the best one from the cache, and
        put it in the authority section.  Go to step 6.

     5. Using the local resolver or a copy of its algorithm (see
        resolver section of this memo) to answer the query.  Store
        the results, including any intermediate CNAMEs, in the answer
        section of the response.

     6. Using local data only, attempt to add other RRs which may be
        useful to the additional section of the query.  Exit.

RFC 2181 5.1:
  A query for a specific (or non-specific) label, class, and type, will
  always return all records in the associated RRSet - whether that be
  one or more RRs.  The response must be marked as "truncated" if the
  entire RRSet will not fit in the response.

RFC 2181 9:
  The TC bit should be set in responses only when an RRSet is required
  as a part of the response, but could not be included in its entirety.
  The TC bit should not be set merely because some extra information
  could have been included, but there was insufficient room.  This
  includes the results of additional section processing.  In such cases
  the entire RRSet that will not fit in the response should be omitted,
  and the reply sent as is, with the TC bit clear.  If the recipient of
  the reply needs the omitted data, it can construct a query for that
  data and send that separately.

  Where TC is set, the partial RRSet that would not completely fit may
  be left in the response.  When a DNS client receives a reply with TC
  set, it should ignore that response, and query again, using a
  mechanism, such as a TCP connection, that will permit larger replies.

RFC 2308 2:
  The most common negative responses indicate that a particular RRset
  does not exist in the DNS.  The first sections of this document deal
  with this case.  Other negative responses can indicate failures of a
  nameserver, those are dealt with in section 7 (Other Negative
  Responses).

  A negative response is indicated by one of the following conditions:

RFC 2308 2.1:
  Name errors (NXDOMAIN) are indicated by the presence of "Name Error"
  in the RCODE field.  In this case the domain referred to by the QNAME
  does not exist.  Note: the answer section may have SIG and CNAME RRs
  and the authority section may have SOA, NXT [RFC2065] and SIG RRsets.

  It is possible to distinguish between a referral and a NXDOMAIN
  response by the presense of NXDOMAIN in the RCODE regardless of the
  presence of NS or SOA records in the authority section.

  NXDOMAIN responses can be categorised into four types by the contents
  of the authority section.  These are shown below along with a
  referral for comparison.  Fields not mentioned are not important in
  terms of the examples.

          NXDOMAIN RESPONSE: TYPE 1.

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
              XX. NS NS1.XX.
              XX. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

          NXDOMAIN RESPONSE: TYPE 2.

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
          Additional:
              <empty>

          NXDOMAIN RESPONSE: TYPE 3.

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              <empty>
          Additional:
              <empty>

          NXDOMAIN RESPONSE: TYPE 4

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. NS NS1.XX.
              XX. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

          REFERRAL RESPONSE.

          Header:
              RDCODE=NOERROR
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. NS NS1.XX.
              XX. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

  Note, in the four examples of NXDOMAIN responses, it is known that
  the name "AN.EXAMPLE." exists, and has as its value a CNAME record.
  The NXDOMAIN refers to "TRIPPLE.XX", which is then known not to
  exist.  On the other hand, in the referral example, it is shown that
  "AN.EXAMPLE" exists, and has a CNAME RR as its value, but nothing is
  known one way or the other about the existence of "TRIPPLE.XX", other
  than that "NS1.XX" or "NS2.XX" can be consulted as the next step in
  obtaining information about it.

  Where no CNAME records appear, the NXDOMAIN response refers to the
  name in the label of the RR in the question section.

RFC 2308 2.2:
  NODATA is indicated by an answer with the RCODE set to NOERROR and no
  relevant answers in the answer section.  The authority section will
  contain an SOA record, or there will be no NS records there.

  NODATA responses have to be algorithmically determined from the
  response's contents as there is no RCODE value to indicate NODATA.
  In some cases to determine with certainty that NODATA is the correct
  response it can be necessary to send another query.

  The authority section may contain NXT and SIG RRsets in addition to
  NS and SOA records.  CNAME and SIG records may exist in the answer
  section.

  It is possible to distinguish between a NODATA and a referral
  response by the presence of a SOA record in the authority section or
  the absence of NS records in the authority section.

  NODATA responses can be categorised into three types by the contents
  of the authority section.  These are shown below along with a
  referral for comparison.  Fields not mentioned are not important in
  terms of the examples.

          NODATA RESPONSE: TYPE 1.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              EXAMPLE. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
              EXAMPLE. NS NS1.XX.
              EXAMPLE. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

          NO DATA RESPONSE: TYPE 2.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              EXAMPLE. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
          Additional:
              <empty>
          NO DATA RESPONSE: TYPE 3.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              <empty>
          Additional:
              <empty>

          REFERRAL RESPONSE.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              EXAMPLE. NS NS1.XX.
              EXAMPLE. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3


  These examples, unlike the NXDOMAIN examples above, have no CNAME
  records, however they could, in just the same way that the NXDOMAIN
  examples did, in which case it would be the value of the last CNAME
  (the QNAME) for which NODATA would be concluded.

RFC 2308 3:
  Name servers authoritative for a zone MUST include the SOA record of
  the zone in the authority section of the response when reporting an
  NXDOMAIN or indicating that no data of the requested type exists.
  This is required so that the response may be cached.  The TTL of this
  record is set from the minimum of the MINIMUM field of the SOA record
  and the TTL of the SOA itself, and indicates how long a resolver may
  cache the negative answer.  The TTL SIG record associated with the
  SOA record should also be trimmed in line with the SOA's TTL.

  If the containing zone is signed [RFC2065] the SOA and appropriate
  NXT and SIG records MUST be added.
-/
/-- DNSSEC authority record types required in signed negative or delegation
responses when the requestor set DO=1 (RFC 2308 3, RFC 4035 3.1.1/3.1.3):
SIG (24), NXT (30), DS (43), RRSIG (46), NSEC (47), NSEC3 (50). -/
def isDnssecAuthorityType (t : Nat) : Bool :=
  t == 24 || t == 30 || t == 43 || t == 46 || t == 47 || t == 50

/-- RFC 1034 section 4.3.2 step 3b, RFC 2181 sections 5.1 and 9, RFC 2308
sections 2 and 3, and RFC 4035 sections 3.1.1 and 3.1.3: derive authority
obligations from the actual full response. A referral requires its delegation
NS RRSets (and DNSSEC DS/NSEC/RRSIG records when DO is set). A negative answer
requires its SOA (and DNSSEC denial/signature records when DO is set),
including NODATA and negative answers following a CNAME. Optional NS data
accompanying a completed positive answer is not required. AA is deliberately
irrelevant: an authoritative CNAME can precede a referral. There is no
caller-supplied requirement predicate. -/
def AuthorityRequired (q full : Message) (r : RR) : Prop :=
  ((r.type.val = RRType.soa ∨ (q.opt?.any Opt.dnssecOk = true ∧ isDnssecAuthorityType r.type.val = true)) ∧
    (full.rcode = Rcode.nxDomain ∨
      (full.rcode = Rcode.noError ∧ ¬ TerminalAnswer q full r.rclass))) ∨
  (r.type.val = RRType.ns ∧ full.rcode = Rcode.noError ∧ ¬ TerminalAnswer q full r.rclass ∧
    ¬ ∃ soa ∈ full.authority, soa.type.val = RRType.soa ∧ soa.rclass = r.rclass)

/-- Required authority is uniform across an RRSet by construction, rather
than a condition that a caller must supply (RFC 2181 sections 5.1 and 9). -/
theorem authorityRequired_sameSet (q full : Message) (a b : RR) (h : SameRRSet a b) :
    AuthorityRequired q full a ↔ AuthorityRequired q full b := by
  unfold AuthorityRequired
  rw [h.2.1, h.2.2.1]

/- RFC text (verbatim):
RFC 2308 3:
  Name servers authoritative for a zone MUST include the SOA record of
  the zone in the authority section of the response when reporting an
  NXDOMAIN or indicating that no data of the requested type exists.
  This is required so that the response may be cached.  The TTL of this
  record is set from the minimum of the MINIMUM field of the SOA record
  and the TTL of the SOA itself, and indicates how long a resolver may
  cache the negative answer.  The TTL SIG record associated with the
  SOA record should also be trimmed in line with the SOA's TTL.

  If the containing zone is signed [RFC2065] the SOA and appropriate
  NXT and SIG records MUST be added.

RFC 2308 4:
  The SOA minimum field has been overloaded in the past to have three
  different meanings, the minimum TTL value of all RRs in a zone, the
  default TTL of RRs which did not contain a TTL value and the TTL of
  negative responses.

  Despite being the original defined meaning, the first of these, the
  minimum TTL value of all RRs in a zone, has never in practice been
  used and is hereby deprecated.

  The second, the default TTL of RRs which contain no explicit TTL in
  the master zone file, is relevant only at the primary server.  After
  a zone transfer all RRs have explicit TTLs and it is impossible to
  determine whether the TTL for a record was explicitly set or derived
  from the default after a zone transfer.  Where a server does not
  require RRs to include the TTL value explicitly, it should provide a
  mechanism, not being the value of the MINIMUM field of the SOA
  record, from which the missing TTL values are obtained.  How this is
  done is implementation dependent.

  The Master File format [RFC 1035 Section 5] is extended to include
  the following directive:

                          $TTL <TTL> [comment]
  All resource records appearing after the directive, and which do not
  explicitly include a TTL value, have their TTL set to the TTL given
  in the $TTL directive.  SIG records without a explicit TTL get their
  TTL from the "original TTL" of the SIG record [RFC 2065 Section 4.5].

  The remaining of the current meanings, of being the TTL to be used
  for negative responses, is the new defined meaning of the SOA minimum
  field.
-/
/- RFC text (verbatim):
RFC 2181 8:
  Implementations should treat TTL values received with the most
  significant bit set as if the entire value received was zero.
-/
/-- RFC 2181 section 8: a 32-bit TTL with its most significant bit set is
treated as zero. -/
def ttlClamp (v : Nat) : Nat := if v < 2 ^ 31 then v else 0

/-- RFC 2308 section 3 and RFC 2181 section 8: the authoritative zone's SOA
must accompany an authoritative NXDOMAIN or NODATA response, including after a
CNAME chain. Its transmitted TTL is the minimum of the SOA TTL and
`ttlClamp SOA.MINIMUM`. The server chooses the actual terminal zone; no cache
or timer is needed to state this per-message encoder obligation. A terminal
name at the zone's origin does not count when `parentDs` holds: the zone above
the cut answers that DS query (RFC 4035 3.1.4.1, `Dns.Run.DsAtCutRules`). -/
def NegativeSoaTtl (z : Zone) (configured : List RR) (q full : Message) (parentDs : Prop := False) :
    Prop :=
  ∀ source ∈ configured, source.type.val = RRType.soa → Name.Equiv source.name z.origin →
    (full.rcode = Rcode.nxDomain ∨
      (full.rcode = Rcode.noError ∧ ¬ TerminalAnswer q full source.rclass)) →
    -- A CNAME-only answer ending outside this zone is not a negative
    -- answer from this zone (RFC 1034 section 4.3.2 step 3a).
    (∃ qn ∈ q.question, (qn.qclass = source.rclass ∨ qn.qclass.val = RRClass.any) ∧
      ∃ n, AnswerName qn full.answer source.rclass n ∧
        (z.Contains n ∧ ¬ (parentDs ∧ Name.Equiv n z.origin)) ∧
        ¬ ∃ c ∈ full.answer, c.type.val = RRType.cname ∧ c.rclass = source.rclass ∧
          Name.Equiv c.name n) →
    ∃ mn rn serial refresh retry expire minimum,
      source.rdata = .soa mn rn serial refresh retry expire minimum ∧
      ∃ sent ∈ full.authority, SameRR source sent ∧
        sent.ttlRaw.val = min source.ttl (ttlClamp minimum.val)

/- RFC text (verbatim):
RFC 9471 2.1:
  The following is a simple example of glue records present in the
  delegating zone "test" for the child zone "foo.test".  The name
  servers for foo.test (ns1.foo.test and ns2.foo.test) are both below
  the delegation point.  They are configured as glue records in the
  "test" zone:

RFC 9471 2.2:
  Sibling domain name servers are NS records that are not contained in
  the delegated zone itself but rather are contained in another zone
  delegated from the same parent.  In many cases, glue for sibling
  domain name servers is not strictly required for resolution, since
  the resolver can make follow-on queries to the sibling zone to
  resolve the name server addresses (after following the referral to
  the sibling zone).  However, most name server implementations today
  provide them as an optimization to obviate the need for extra traffic
  from iterative resolvers.

RFC 9471 3.2:
  This document clarifies that when a name server generates a referral
  response, it SHOULD include all available glue records in the
  additional section.  If, after adding glue for all in-domain name
  servers, the glue for all sibling domain name servers does not fit
  due to message size constraints, the name server MAY set TC=1 but is
  not obligated to do so.
-/
/-- RFC 9471 section 3.1: in-domain glue. In a referral, the delegation NS
RRSets are required (`AuthorityRequired`); an address record (A or AAAA,
RFC 2181 5.4.1, RFC 3596) in the additional section whose owner is the
target of one of them, in its class, and whose target is at or below that
delegation's owner (the delegation point: section 2.1's servers "below the
delegation point", RFC 9471 2.1), is in-domain glue. "When a name server generates a
referral response, it MUST include all available glue records for
in-domain name servers in the additional section, or MUST set TC=1 if
constrained by message size." The delegation is read from the response
itself: its required NS RRs name both the delegation point and the targets.

Sibling glue (section 3.2: targets "contained in another zone delegated from
the same parent") is not in-domain glue. For it the server "SHOULD include
all available glue records" and, when they do not fit, "MAY set TC=1 but is
not obligated to do so". Telling sibling glue from other out-of-domain
addresses needs the parent zone, which the response does not carry, so this
spec takes the choice the MAY permits in every case: omitting it alone
leaves TC clear, as RFC 2181 section 9 also gives for other additional
data. -/
def InDomainGlue (q full : Message) (r : RR) : Prop :=
  (r.type.val = RRType.a ∨ r.type.val = RRType.aaaa) ∧
  ∃ ns ∈ full.authority, AuthorityRequired q full ns ∧ ns.type.val = RRType.ns ∧
    ns.rclass = r.rclass ∧ ∃ t, ns.rdata = .ns t ∧ Name.Equiv r.name t ∧ Name.AtOrBelow t ns.name

/-- In-domain glue is a property of the whole RRSet (RFC 2181 sections 5.1
and 9): it depends on the owner only up to case, the class and the type. -/
theorem inDomainGlue_sameSet (q full : Message) (a b : RR) (h : SameRRSet a b) :
    InDomainGlue q full a ↔ InDomainGlue q full b := by
  obtain ⟨hn, hc, ht, _, _⟩ := h
  unfold InDomainGlue
  rw [← ht, ← hc]
  constructor
  · rintro ⟨hty, ns, hns, hreq, hnt, hcls, t, hd, he, hb⟩
    exact ⟨hty, ns, hns, hreq, hnt, hcls, t, hd, hn.symm.trans he, hb⟩
  · rintro ⟨hty, ns, hns, hreq, hnt, hcls, t, hd, he, hb⟩
    exact ⟨hty, ns, hns, hreq, hnt, hcls, t, hd, hn.trans he, hb⟩

/- RFC text (verbatim):
RFC 2181 9:
  The TC bit should be set in responses only when an RRSet is required
  as a part of the response, but could not be included in its entirety.
  The TC bit should not be set merely because some extra information
  could have been included, but there was insufficient room.  This
  includes the results of additional section processing.  In such cases
  the entire RRSet that will not fit in the response should be omitted,
  and the reply sent as is, with the TC bit clear.  If the recipient of
  the reply needs the omitted data, it can construct a query for that
  data and send that separately.

RFC 2181 5.1:
  A query for a specific (or non-specific) label, class, and type, will
  always return all records in the associated RRSet - whether that be
  one or more RRs.  The response must be marked as "truncated" if the
  entire RRSet will not fit in the response.

RFC 9471 3.1:
  This document clarifies that when a name server generates a referral
  response, it MUST include all available glue records for in-domain
  name servers in the additional section or MUST set TC=1 if
  constrained by message size.
-/
/-- RFC 2181 5.1 and 9: whether the RR `r` of the full response belongs to
an RRSet "required as a part of the response". Every answer RR is (5.1: a
query "will always return all records in the associated RRSet"). In the
authority section, `AuthorityRequired` derives which RRSets the response
needs. In the additional section, in-domain glue of a referral is
(`InDomainGlue`, RFC 9471 section 3.1: include it "or MUST set TC=1").
Other additional section data is not: RFC 2181 9,
"The TC bit should not be set merely because some extra information could
have been included, but there was insufficient room. This includes the
results of additional section processing." -/
def NeededInResponse (q full : Message) (r : RR) : Prop :=
  r ∈ full.answer ∨ (r ∈ full.authority ∧ AuthorityRequired q full r) ∨
  (r ∈ full.additionalRRs ∧ InDomainGlue q full r)

/- RFC text (verbatim):
RFC 2181 9:
  The TC bit should be set in responses only when an RRSet is required
  as a part of the response, but could not be included in its entirety.
  The TC bit should not be set merely because some extra information
  could have been included, but there was insufficient room.  This
  includes the results of additional section processing.  In such cases
  the entire RRSet that will not fit in the response should be omitted,
  and the reply sent as is, with the TC bit clear.  If the recipient of
  the reply needs the omitted data, it can construct a query for that
  data and send that separately.

  Where TC is set, the partial RRSet that would not completely fit may
  be left in the response.  When a DNS client receives a reply with TC
  set, it should ignore that response, and query again, using a
  mechanism, such as a TCP connection, that will permit larger replies.

RFC 6891 7:
  The presence of an OPT pseudo-RR in a request should be taken as an
  indication that the requestor fully implements the given version of
  EDNS and can correctly understand any response that conforms to that
  feature's specification.

  Lack of presence of an OPT record in a request MUST be taken as an
  indication that the requestor does not implement any part of this
  specification and that the responder MUST NOT include an OPT record
  in its response.

  Extended agents MUST be prepared for handling interactions with
  unextended clients in the face of new protocol elements and fall back
  gracefully to unextended DNS when needed.

  Responders that choose not to implement the protocol extensions
  defined in this document MUST respond with a return code (RCODE) of
  FORMERR to messages containing an OPT record in the additional
  section and MUST NOT include an OPT record in the response.

  If there is a problem with processing the OPT record itself, such as
  an option value that is badly formatted or that includes out-of-range
  values, a FORMERR MUST be returned.  If this occurs, the response
  MUST include an OPT record.  This is intended to allow the requestor
  to distinguish between servers that do not implement EDNS and format
  errors within EDNS.

  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.

RFC 9471 3.1:
  This document clarifies that when a name server generates a referral
  response, it MUST include all available glue records for in-domain
  name servers in the additional section or MUST set TC=1 if
  constrained by message size.

  At the time of this writing, most iterative clients send initial
  queries over UDP and retry over TCP upon receiving a response with
  the TC flag set.  UDP responses are generally limited to between 1232
  and 4096 bytes, due to values commonly used for the EDNS0 UDP Message
  Size field [RFC6891] [FLAGDAY2020].  TCP responses are limited to
  65,535 bytes.

RFC 9471 3.2:
  This document clarifies that when a name server generates a referral
  response, it SHOULD include all available glue records in the
  additional section.  If, after adding glue for all in-domain name
  servers, the glue for all sibling domain name servers does not fit
  due to message size constraints, the name server MAY set TC=1 but is
  not obligated to do so.

  Note that users may experience resolution failures for domains with
  cyclically dependent sibling name servers when the delegating name
  server chooses to omit the corresponding glue in a referral response.
  As described in Section 2.3, such domains are rare.
-/
/-- RFC 2181 section 9: remove optional authority and additional data when
checking whether the required response itself exceeds the channel limit.
RFC 6891 section 7 keeps OPT, and RFC 9471 section 3.1 keeps in-domain
glue. This prevents optional additional data from being the sole
justification for dropping an answer and setting TC, and lets in-domain
glue that does not fit justify it. -/
noncomputable def RequiredPart (q full : Message) : Message :=
  open Classical in
  { full with authority := full.authority.filter (fun r => decide (AuthorityRequired q full r))
              additional := full.additional.filter (fun a => match a with
                | .opt _ => true
                | .rr r => decide (InDomainGlue q full r)) }

/- RFC text (verbatim):
RFC 1035 4.1.1:
  The header contains the following fields:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      ID                       |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |QR|   Opcode  |AA|TC|RD|RA|   Z    |   RCODE   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    QDCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ANCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    NSCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ARCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ID              A 16 bit identifier assigned by the program that
                  generates any kind of query.  This identifier is copied
                  the corresponding reply and can be used by the requester
                  to match up replies to outstanding queries.

  QR              A one bit field that specifies whether this message is a
                  query (0), or a response (1).

  OPCODE          A four bit field that specifies kind of query in this
                  message.  This value is set by the originator of a query
                  and copied into the response.  The values are:

                  0               a standard query (QUERY)

                  1               an inverse query (IQUERY)

                  2               a server status request (STATUS)

                  3-15            reserved for future use

  AA              Authoritative Answer - this bit is valid in responses,
                  and specifies that the responding name server is an
                  authority for the domain name in question section.

                  Note that the contents of the answer section may have
                  multiple owner names because of aliases.  The AA bit
                  corresponds to the name which matches the query name, or
                  the first owner name in the answer section.

  TC              TrunCation - specifies that this message was truncated
                  due to length greater than that permitted on the
                  transmission channel.

  RD              Recursion Desired - this bit may be set in a query and
                  is copied into the response.  If RD is set, it directs
                  the name server to pursue the query recursively.
                  Recursive query support is optional.

  RA              Recursion Available - this be is set or cleared in a
                  response, and denotes whether recursive query support is
                  available in the name server.

  Z               Reserved for future use.  Must be zero in all queries
                  and responses.

  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.

                  3               Name Error - Meaningful only for
                                  responses from an authoritative name
                                  server, this code signifies that the
                                  domain name referenced in the query does
                                  not exist.

                  4               Not Implemented - The name server does
                                  not support the requested kind of query.

                  5               Refused - The name server refuses to
                                  perform the specified operation for
                                  policy reasons.  For example, a name
                                  server may not wish to provide the
                                  information to the particular requester,
                                  or a name server may not wish to perform
                                  a particular operation (e.g., zone
                                  transfer) for particular data.

                  6-15            Reserved for future use.

  QDCOUNT         an unsigned 16 bit integer specifying the number of
                  entries in the question section.

  ANCOUNT         an unsigned 16 bit integer specifying the number of
                  resource records in the answer section.

  NSCOUNT         an unsigned 16 bit integer specifying the number of name
                  server resource records in the authority records
                  section.

  ARCOUNT         an unsigned 16 bit integer specifying the number of
                  resource records in the additional records section.
-/
/-- RFC 1035 section 4.1.1: each section count occupies sixteen bits.
This bounds a wire message, not the logical response selected from a zone. -/
def CountsFit (m : Message) : Prop :=
  m.question.length < 2 ^ 16 ∧ m.answer.length < 2 ^ 16 ∧
  m.authority.length < 2 ^ 16 ∧ m.additional.length < 2 ^ 16

private theorem decodeRecords_count {msg : Bytes} {opq : Bool} :
    ∀ n {tbl : Table} {pos : Nat} {rs : List AdditionalRecord} {p : Nat} {t : Table},
    decodeRecords msg opq n tbl pos = .ok (rs, p, t) → rs.length = n
  | 0, _, _, _, _, _, h => by cases h; rfl
  | n + 1, tbl, pos, rs, p, t, h => by
    simp only [decodeRecords, bind, Except.bind] at h
    split at h
    · cases h
    rename_i v hd
    obtain ⟨r, p1, t1⟩ := v
    split at h
    · cases h
    rename_i v hr
    obtain ⟨rest, p2, t2⟩ := v
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _, _⟩ := h
    exact congrArg Nat.succ (decodeRecords_count n hr)

private theorem plainRRs_count : ∀ {rs : List AdditionalRecord} {rrs : List RR},
    plainRRs rs = .ok rrs → rrs.length = rs.length
  | [], _, h => by cases h; rfl
  | .opt _ :: _, _, h => by cases h
  | .rr r :: rs, _, h => by
    simp only [plainRRs, bind, Except.bind] at h
    split at h
    · cases h
    rename_i rest hr
    cases h
    exact congrArg Nat.succ (plainRRs_count hr)

private theorem be16_bound (msg : Bytes) (i : Nat) : be16 msg i < 2 ^ 16 := by
  have hl : (slice msg i 2).length ≤ 2 := List.length_take_le _ _
  unfold be16
  generalize slice msg i 2 = bs at *
  rcases bs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · decide
  · simp only [beNat, List.foldl_cons, List.foldl_nil]
    have ha : a.toNat < 256 := a.toNat_lt_size
    omega
  · simp only [beNat, List.foldl_cons, List.foldl_nil]
    have ha : a.toNat < 256 := a.toNat_lt_size
    have hb : b.toNat < 256 := b.toNat_lt_size
    omega
  · simp at hl

/-- Every actual answer count fits ANCOUNT, independently of compression.
A logical answer list of 65,536 records therefore has no full encoding
(RFC 1035 section 4.1.1). -/
theorem encodes_answer_count {m : Message} {b : Bytes} (h : Encodes m b) :
    m.answer.length < 2 ^ 16 := by
  obtain ⟨⟨actual, hd, hc⟩, _, _⟩ := h
  have heq : actual.answer.length = m.answer.length := by
    have := congrArg (fun m : Message => m.answer.length) hc
    simpa [Message.canon] using this
  suffices actual.answer.length = be16 b 6 by rw [← heq, this]; exact be16_bound b 6
  simp only [decode, decodeWith, bind, Except.bind, pure, Except.pure] at hd
  split at hd
  · cases hd
  split at hd
  · cases hd
  rename_i v hq
  obtain ⟨qs, p1, t1⟩ := v
  split at hd
  · cases hd
  rename_i v ha
  obtain ⟨an, p2, t2⟩ := v
  split at hd
  · cases hd
  rename_i rrs hp
  have hn := (plainRRs_count hp).trans (decodeRecords_count _ ha)
  repeat' split at hd
  all_goals first | (cases hd; exact hn) | (cases hd)

/- RFC text (verbatim):
RFC 1035 4.1.1:
  The header contains the following fields:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      ID                       |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |QR|   Opcode  |AA|TC|RD|RA|   Z    |   RCODE   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    QDCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ANCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    NSCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                    ARCOUNT                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  ID              A 16 bit identifier assigned by the program that
                  generates any kind of query.  This identifier is copied
                  the corresponding reply and can be used by the requester
                  to match up replies to outstanding queries.

  QR              A one bit field that specifies whether this message is a
                  query (0), or a response (1).

  OPCODE          A four bit field that specifies kind of query in this
                  message.  This value is set by the originator of a query
                  and copied into the response.  The values are:

                  0               a standard query (QUERY)

                  1               an inverse query (IQUERY)

                  2               a server status request (STATUS)

                  3-15            reserved for future use

  AA              Authoritative Answer - this bit is valid in responses,
                  and specifies that the responding name server is an
                  authority for the domain name in question section.

                  Note that the contents of the answer section may have
                  multiple owner names because of aliases.  The AA bit
                  corresponds to the name which matches the query name, or
                  the first owner name in the answer section.

  TC              TrunCation - specifies that this message was truncated
                  due to length greater than that permitted on the
                  transmission channel.

  RD              Recursion Desired - this bit may be set in a query and
                  is copied into the response.  If RD is set, it directs
                  the name server to pursue the query recursively.
                  Recursive query support is optional.

  RA              Recursion Available - this be is set or cleared in a
                  response, and denotes whether recursive query support is
                  available in the name server.

  Z               Reserved for future use.  Must be zero in all queries
                  and responses.

  RCODE           Response code - this 4 bit field is set as part of
                  responses.  The values have the following
                  interpretation:

                  0               No error condition

                  1               Format error - The name server was
                                  unable to interpret the query.

                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.

                  3               Name Error - Meaningful only for
                                  responses from an authoritative name
                                  server, this code signifies that the
                                  domain name referenced in the query does
                                  not exist.

                  4               Not Implemented - The name server does
                                  not support the requested kind of query.

                  5               Refused - The name server refuses to
                                  perform the specified operation for
                                  policy reasons.  For example, a name
                                  server may not wish to provide the
                                  information to the particular requester,
                                  or a name server may not wish to perform
                                  a particular operation (e.g., zone
                                  transfer) for particular data.

                  6-15            Reserved for future use.

  QDCOUNT         an unsigned 16 bit integer specifying the number of
                  entries in the question section.

  ANCOUNT         an unsigned 16 bit integer specifying the number of
                  resource records in the answer section.

  NSCOUNT         an unsigned 16 bit integer specifying the number of name
                  server resource records in the authority records
                  section.

  ARCOUNT         an unsigned 16 bit integer specifying the number of
                  resource records in the additional records section.

RFC 2181 9:
  The TC bit should be set in responses only when an RRSet is required
  as a part of the response, but could not be included in its entirety.
  The TC bit should not be set merely because some extra information
  could have been included, but there was insufficient room.  This
  includes the results of additional section processing.  In such cases
  the entire RRSet that will not fit in the response should be omitted,
  and the reply sent as is, with the TC bit clear.  If the recipient of
  the reply needs the omitted data, it can construct a query for that
  data and send that separately.

  Where TC is set, the partial RRSet that would not completely fit may
  be left in the response.  When a DNS client receives a reply with TC
  set, it should ignore that response, and query again, using a
  mechanism, such as a TCP connection, that will permit larger replies.
-/
/-- The encoder's full-size witness before truncation. With representable
counts it chooses an actual encoding, retaining its compression freedom.
When a logical section overflows its count, there is no full wire message:
the individual records and names must still be valid, and truncation works
directly on those logical sections (RFC 1035 sections 4.1.1 and 4.2.1,
RFC 2181 sections 5.1 and 9). -/
def FullEncoding (m : Message) : Option Bytes → Prop
  | some b => Encodes m b
  | none => ¬ CountsFit m ∧ (∀ r ∈ m.records, r.WireValid) ∧
      ∀ q ∈ m.question, q.qname.Valid

/- RFC text (verbatim):
RFC 2181 9:
  The TC bit should be set in responses only when an RRSet is required
  as a part of the response, but could not be included in its entirety.
  The TC bit should not be set merely because some extra information
  could have been included, but there was insufficient room.  This
  includes the results of additional section processing.  In such cases
  the entire RRSet that will not fit in the response should be omitted,
  and the reply sent as is, with the TC bit clear.  If the recipient of
  the reply needs the omitted data, it can construct a query for that
  data and send that separately.

  Where TC is set, the partial RRSet that would not completely fit may
  be left in the response.  When a DNS client receives a reply with TC
  set, it should ignore that response, and query again, using a
  mechanism, such as a TCP connection, that will permit larger replies.
-/
/-- Required data cannot be sent whole when either a section count cannot
represent it or a permitted encoding exceeds the channel's byte budget.
Optional section overflow alone cannot justify TC (RFC 2181 section 9). -/
def Exceeds (limit : Nat) (m : Message) : Prop :=
  ¬ CountsFit m ∨ ∃ b, Encodes m b ∧ limit < b.length

/- RFC text (verbatim):
RFC 6891 7:
  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.

RFC 1035 4.2.1:
  Messages carried by UDP are restricted to 512 bytes (not counting the IP
  or UDP headers).  Longer messages are truncated and the TC bit is set in
  the header.

RFC 2181 9:
  The TC bit should be set in responses only when an RRSet is required
  as a part of the response, but could not be included in its entirety.
  The TC bit should not be set merely because some extra information
  could have been included, but there was insufficient room.  This
  includes the results of additional section processing.  In such cases
  the entire RRSet that will not fit in the response should be omitted,
  and the reply sent as is, with the TC bit clear.  If the recipient of
  the reply needs the omitted data, it can construct a query for that
  data and send that separately.

RFC 2181 5.1:
  A query for a specific (or non-specific) label, class, and type, will
  always return all records in the associated RRSet - whether that be
  one or more RRs.  The response must be marked as "truncated" if the
  entire RRSet will not fit in the response.

RFC 1035 4.1.1:
  TC              TrunCation - specifies that this message was truncated
                  due to length greater than that permitted on the
                  transmission channel.

RFC 2181 9:
  Where TC is set, the partial RRSet that would not completely fit may
  be left in the response.  When a DNS client receives a reply with TC
  set, it should ignore that response, and query again, using a
  mechanism, such as a TCP connection, that will permit larger replies.
-/
/-- A response sent on a channel that carries messages of at most `limit`
octets, stated against the full response `full` the responder built for
query `q` (with TC clear) and its chosen full-size witness `fb`; `sent` is what goes
out, encoded as `rb`. The channel is UDP (`UdpTruncation`, limit
`udpResponseLimit q`) or TCP (`TcpTruncation`, limit `tcpMessageLimit`).
Required authority is derived by `AuthorityRequired`.
`fb = some b` chooses a full encoding; `fb = none` is permitted only when
a logical section count overflows, with valid records and question names
(`FullEncoding`). Required count overflow is a reason to truncate just as
an oversized encoding is (`Exceeds`); no full wire message is needed first.
* RFC 1035 4.2.1, RFC 6891 7: `rb` fits the limit; with OPT in the query,
  `sent` still holds the header, the question section and an OPT record
  ("This MUST also occur when a truncated response ... is returned", RFC 6891 7), which
  `ResponseTo q sent` states.
* RFC 1035 4.2.1: "Longer messages are truncated": a full response whose
  encoding fits goes out whole; otherwise `sent` keeps a subset of it.
* RFC 2181 9 (requirements, RFC 2181 3): "The TC bit should be set in
  responses only when an RRSet is required as a part of the response, but
  could not be included in its entirety" (RFC 2181 9), and RFC 2181 5.1: “The response must be
  marked as "truncated" if the entire RRSet will not fit” (RFC 2181 5.1). So TC is set
  exactly when an RR of a needed RRSet is missing from `sent`. This narrows
  RFC 1035 4.2.1 ("the TC bit is set") and agrees with RFC 1035 4.1.1 (TC:
  "this message was truncated due to length"): a message sent whole has TC
  clear, on every channel.
* RFC 2181 9: "In such cases the entire RRSet that will not fit in the
  response should be omitted, and the reply sent as is, with the TC bit
  clear", and 5.1 makes the RRSet the unit sent: an RRSet of `full` is in
  `sent` whole or not at all. The one choice: "Where TC is set, the partial
  RRSet that would not completely fit may be left in the response" (RFC 2181 9), for a
  needed RRSet.
* RFC 9471 3.1: in-domain glue of a referral is needed data
  (`NeededInResponse`, `RequiredPart`): a referral sent without some of it
  has TC set. 3.2: sibling glue is not, so its omission alone leaves TC
  clear, one of the two choices that section permits. -/
def Truncation (limit : Nat) (q full : Message) (fb : Option Bytes)
    (sent : Message) (rb : Bytes) : Prop :=
  ResponseTo q full ∧ full.header.tc = false ∧ FullEncoding full fb ∧
  ResponseTo q sent ∧ Encodes sent rb ∧ rb.length ≤ limit ∧
  (∀ b, fb = some b → b.length ≤ limit → sent = full) ∧
  -- RFC 1035 4.1.4 permits avoiding compression. The size witness uses
  -- an actual permitted encoding of required data, or section counts
  -- that cannot be encoded, not the size of unrelated optional records
  -- or an unconstrained supplied number.
  (sent.header.tc = true →
    Exceeds limit (RequiredPart q full)) ∧
  Truncates full sent ∧
  (sent.header.tc = true ↔
    ∃ r ∈ full.records, NeededInResponse q full r ∧ r ∉ sent.records) ∧
  (∀ r ∈ full.records, r ∉ sent.records →
    (∀ x ∈ sent.records, ¬ SameRRSet x r) ∨
    (sent.header.tc = true ∧ NeededInResponse q full r))

/-- RFC 2181 section 9: omission of derived required data forces TC.
In particular a caller cannot elect to drop a referral NS or negative SOA
with TC clear by supplying a different requirement predicate. -/
theorem truncation_required_tc {limit : Nat} {q full sent : Message} {fb : Option Bytes} {rb : Bytes}
    (h : Truncation limit q full fb sent rb) (r : RR)
    (hr : r ∈ full.records) (needed : NeededInResponse q full r) (missing : r ∉ sent.records) :
    sent.header.tc = true := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, tc, _⟩
  exact tc.mpr ⟨r, hr, needed, missing⟩

/- RFC text (verbatim):
RFC 1035 4.2.1:
  Messages sent using UDP user server port 53 (decimal).

  Messages carried by UDP are restricted to 512 bytes (not counting the IP
  or UDP headers).  Longer messages are truncated and the TC bit is set in
  the header.

  UDP is not acceptable for zone transfers, but is the recommended method
  for standard queries in the Internet.  Queries sent using UDP may be
  lost, and hence a retransmission strategy is required.  Queries or their
  responses may be reordered by the network, or by processing in name
  servers, so resolvers should not depend on them being returned in order.

  The optimal UDP retransmission policy will vary with performance of the
  Internet and the needs of the client, but the following are recommended:

     - The client should try other servers and server addresses
       before repeating a query to a specific address of a server.

     - The retransmission interval should be based on prior
       statistics if possible.  Too aggressive retransmission can
       easily slow responses for the community at large.  Depending
       on how well connected the client is to its expected servers,
       the minimum retransmission interval should be 2-5 seconds.

  More suggestions on server selection and retransmission policy can be
  found in the resolver section of this memo.

RFC 6891 6.2.3:
  The requestor's UDP payload size (encoded in the RR CLASS field) is
  the number of octets of the largest UDP payload that can be
  reassembled and delivered in the requestor's network stack.  Note
  that path MTU, with or without fragmentation, could be smaller than
  this.

  Values lower than 512 MUST be treated as equal to 512.

  The requestor SHOULD place a value in this field that it can actually
  receive.  For example, if a requestor sits behind a firewall that
  will block fragmented IP packets, a requestor SHOULD NOT choose a
  value that will cause fragmentation.  Doing so will prevent large
  responses from being received and can cause fallback to occur.  This
  knowledge may be auto-detected by the implementation or provided by a
  human administrator.

  Note that a 512-octet UDP payload requires a 576-octet IP reassembly
  buffer.  Choosing between 1280 and 1410 bytes for IP (v4 or v6) over
  Ethernet would be reasonable.

  Where fragmentation is not a concern, use of bigger values SHOULD be
  considered by implementers.  Implementations SHOULD use their largest
  configured or implemented values as a starting point in an EDNS
  transaction in the absence of previous knowledge about the
  destination server.

  Choosing a very large value will guarantee fragmentation at the IP
  layer, and may prevent answers from being received due to loss of a
  single fragment or to misconfigured firewalls.

  The requestor's maximum payload size can change over time.  It MUST
  NOT be cached for use beyond the transaction in which it is
  advertised.

RFC 6891 6.2.4:
  The responder's maximum payload size can change over time but can
  reasonably be expected to remain constant between two closely spaced
  sequential transactions, for example, an arbitrary QUERY used as a
  probe to discover a responder's maximum UDP payload size, followed
  immediately by an UPDATE that takes advantage of this size.  This is
  considered preferable to the outright use of TCP for oversized
  requests, if there is any reason to suspect that the responder
  implements EDNS, and if a request will not fit in the default
  512-byte payload size limit.

RFC 6891 6.2.5:
  Due to transaction overhead, it is not recommended to advertise an
  architectural limit as a maximum UDP payload size.  Even on system
  stacks capable of reassembling 64 KB datagrams, memory usage at low
  levels in the system will be a concern.  A good compromise may be the
  use of an EDNS maximum payload size of 4096 octets as a starting
  point.

  A requestor MAY choose to implement a fallback to smaller advertised
  sizes to work around firewall or other network limitations.  A
  requestor SHOULD choose to use a fallback mechanism that begins with
  a large size, such as 4096.  If that fails, a fallback around the
  range of 1280-1410 bytes SHOULD be tried, as it has a reasonable
  chance to fit within a single Ethernet frame.  Failing that, a
  requestor MAY choose a 512-byte packet, which with large answers may
  cause a TCP retry.

  Values of less than 512 bytes MUST be treated as equal to 512 bytes.

RFC 6891 7:
  The presence of an OPT pseudo-RR in a request should be taken as an
  indication that the requestor fully implements the given version of
  EDNS and can correctly understand any response that conforms to that
  feature's specification.

  Lack of presence of an OPT record in a request MUST be taken as an
  indication that the requestor does not implement any part of this
  specification and that the responder MUST NOT include an OPT record
  in its response.

  Extended agents MUST be prepared for handling interactions with
  unextended clients in the face of new protocol elements and fall back
  gracefully to unextended DNS when needed.

  Responders that choose not to implement the protocol extensions
  defined in this document MUST respond with a return code (RCODE) of
  FORMERR to messages containing an OPT record in the additional
  section and MUST NOT include an OPT record in the response.

  If there is a problem with processing the OPT record itself, such as
  an option value that is badly formatted or that includes out-of-range
  values, a FORMERR MUST be returned.  If this occurs, the response
  MUST include an OPT record.  This is intended to allow the requestor
  to distinguish between servers that do not implement EDNS and format
  errors within EDNS.

  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.
-/
/-- A UDP response (RFC 1035 4.2.1, RFC 6891 6.2.3-6.2.5, 7). -/
def UdpTruncation (q full : Message) (fb : Option Bytes) (sent : Message)
    (rb : Bytes) : Prop :=
  Truncation (udpResponseLimit q) q full fb sent rb

/- RFC text (verbatim):
RFC 2181 5.1:
  A query for a specific (or non-specific) label, class, and type, will
  always return all records in the associated RRSet - whether that be
  one or more RRs.  The response must be marked as "truncated" if the
  entire RRSet will not fit in the response.

RFC 2181 9:
  The TC bit should be set in responses only when an RRSet is required
  as a part of the response, but could not be included in its entirety.
  The TC bit should not be set merely because some extra information
  could have been included, but there was insufficient room.  This
  includes the results of additional section processing.  In such cases
  the entire RRSet that will not fit in the response should be omitted,
  and the reply sent as is, with the TC bit clear.  If the recipient of
  the reply needs the omitted data, it can construct a query for that
  data and send that separately.

  Where TC is set, the partial RRSet that would not completely fit may
  be left in the response.  When a DNS client receives a reply with TC
  set, it should ignore that response, and query again, using a
  mechanism, such as a TCP connection, that will permit larger replies.
-/
/-- RFC 2181 5.1 and 9: for a referral, its delegation NS RRSets are
required authority data. This specialization cannot make them optional by
supplying a constantly false requirement predicate. It applies to the full
referral the server produces, before section truncation, including a
referral after an authoritative CNAME. It does not force AA clear. -/
def ReferralTruncation (limit : Nat) (q full : Message) (fb : Option Bytes)
    (sent : Message) (rb : Bytes) : Prop :=
  full.rcode = Rcode.noError ∧
  (∃ ns ∈ full.authority, ns.type.val = RRType.ns ∧ AuthorityRequired q full ns) ∧
  Truncation limit q full fb sent rb

/- RFC text (verbatim):
RFC 2308 2:
  The most common negative responses indicate that a particular RRset
  does not exist in the DNS.  The first sections of this document deal
  with this case.  Other negative responses can indicate failures of a
  nameserver, those are dealt with in section 7 (Other Negative
  Responses).

  A negative response is indicated by one of the following conditions:

RFC 2308 2.1:
  Name errors (NXDOMAIN) are indicated by the presence of "Name Error"
  in the RCODE field.  In this case the domain referred to by the QNAME
  does not exist.  Note: the answer section may have SIG and CNAME RRs
  and the authority section may have SOA, NXT [RFC2065] and SIG RRsets.

  It is possible to distinguish between a referral and a NXDOMAIN
  response by the presense of NXDOMAIN in the RCODE regardless of the
  presence of NS or SOA records in the authority section.

  NXDOMAIN responses can be categorised into four types by the contents
  of the authority section.  These are shown below along with a
  referral for comparison.  Fields not mentioned are not important in
  terms of the examples.

          NXDOMAIN RESPONSE: TYPE 1.

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
              XX. NS NS1.XX.
              XX. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

          NXDOMAIN RESPONSE: TYPE 2.

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
          Additional:
              <empty>

          NXDOMAIN RESPONSE: TYPE 3.

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              <empty>
          Additional:
              <empty>

          NXDOMAIN RESPONSE: TYPE 4

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. NS NS1.XX.
              XX. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

          REFERRAL RESPONSE.

          Header:
              RDCODE=NOERROR
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. NS NS1.XX.
              XX. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

  Note, in the four examples of NXDOMAIN responses, it is known that
  the name "AN.EXAMPLE." exists, and has as its value a CNAME record.
  The NXDOMAIN refers to "TRIPPLE.XX", which is then known not to
  exist.  On the other hand, in the referral example, it is shown that
  "AN.EXAMPLE" exists, and has a CNAME RR as its value, but nothing is
  known one way or the other about the existence of "TRIPPLE.XX", other
  than that "NS1.XX" or "NS2.XX" can be consulted as the next step in
  obtaining information about it.

  Where no CNAME records appear, the NXDOMAIN response refers to the
  name in the label of the RR in the question section.

RFC 2308 2.2:
  NODATA is indicated by an answer with the RCODE set to NOERROR and no
  relevant answers in the answer section.  The authority section will
  contain an SOA record, or there will be no NS records there.

  NODATA responses have to be algorithmically determined from the
  response's contents as there is no RCODE value to indicate NODATA.
  In some cases to determine with certainty that NODATA is the correct
  response it can be necessary to send another query.

  The authority section may contain NXT and SIG RRsets in addition to
  NS and SOA records.  CNAME and SIG records may exist in the answer
  section.

  It is possible to distinguish between a NODATA and a referral
  response by the presence of a SOA record in the authority section or
  the absence of NS records in the authority section.

  NODATA responses can be categorised into three types by the contents
  of the authority section.  These are shown below along with a
  referral for comparison.  Fields not mentioned are not important in
  terms of the examples.

          NODATA RESPONSE: TYPE 1.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              EXAMPLE. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
              EXAMPLE. NS NS1.XX.
              EXAMPLE. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

          NO DATA RESPONSE: TYPE 2.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              EXAMPLE. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
          Additional:
              <empty>
          NO DATA RESPONSE: TYPE 3.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              <empty>
          Additional:
              <empty>

          REFERRAL RESPONSE.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              EXAMPLE. NS NS1.XX.
              EXAMPLE. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3


  These examples, unlike the NXDOMAIN examples above, have no CNAME
  records, however they could, in just the same way that the NXDOMAIN
  examples did, in which case it would be the value of the last CNAME
  (the QNAME) for which NODATA would be concluded.

RFC 2308 3:
  Name servers authoritative for a zone MUST include the SOA record of
  the zone in the authority section of the response when reporting an
  NXDOMAIN or indicating that no data of the requested type exists.
  This is required so that the response may be cached.  The TTL of this
  record is set from the minimum of the MINIMUM field of the SOA record
  and the TTL of the SOA itself, and indicates how long a resolver may
  cache the negative answer.  The TTL SIG record associated with the
  SOA record should also be trimmed in line with the SOA's TTL.

  If the containing zone is signed [RFC2065] the SOA and appropriate
  NXT and SIG records MUST be added.
-/
/-- RFC 2308 sections 2 and 3: a negative response's SOA is required,
on UDP and TCP alike. A NOERROR positive answer is not a negative answer. -/
def NegativeTruncation (limit : Nat) (q full : Message) (fb : Option Bytes)
    (sent : Message) (rb : Bytes) : Prop :=
  (∃ soa ∈ full.authority, soa.type.val = RRType.soa ∧ AuthorityRequired q full soa) ∧
  Truncation limit q full fb sent rb

/- RFC text (verbatim):
RFC 1035 4.1.2:
  The question section is used to carry the "question" in most queries,
  i.e., the parameters that define what is being asked.  The section
  contains QDCOUNT (usually 1) entries, each of the following format:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                     QNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QTYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QCLASS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  QNAME           a domain name represented as a sequence of labels, where
                  each label consists of a length octet followed by that
                  number of octets.  The domain name terminates with the
                  zero length octet for the null label of the root.  Note
                  that this field may be an odd number of octets; no
                  padding is used.

  QTYPE           a two octet code which specifies the type of the query.
                  The values for this field include all codes valid for a
                  TYPE field, together with some more general codes which
                  can match more than one type of RR.

  QCLASS          a two octet code that specifies the class of the query.
                  For example, the QCLASS field is IN for the Internet.
-/
/-- The question section of a received octet string, when it decodes
(RFC 1035 4.1.2). -/
def receivedQuestions (b : Bytes) : Option (List Question) :=
  match decodeQuestions b (be16 b 4) [] 12 with
  | .ok (qs, _, _) => some qs
  | .error _ => none

/- RFC text (verbatim):
RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.

RFC 6891 7:
  The presence of an OPT pseudo-RR in a request should be taken as an
  indication that the requestor fully implements the given version of
  EDNS and can correctly understand any response that conforms to that
  feature's specification.

  Lack of presence of an OPT record in a request MUST be taken as an
  indication that the requestor does not implement any part of this
  specification and that the responder MUST NOT include an OPT record
  in its response.

  Extended agents MUST be prepared for handling interactions with
  unextended clients in the face of new protocol elements and fall back
  gracefully to unextended DNS when needed.

  Responders that choose not to implement the protocol extensions
  defined in this document MUST respond with a return code (RCODE) of
  FORMERR to messages containing an OPT record in the additional
  section and MUST NOT include an OPT record in the response.

  If there is a problem with processing the OPT record itself, such as
  an option value that is badly formatted or that includes out-of-range
  values, a FORMERR MUST be returned.  If this occurs, the response
  MUST include an OPT record.  This is intended to allow the requestor
  to distinguish between servers that do not implement EDNS and format
  errors within EDNS.

  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.
-/
/-- What the OPT records of a received octet string show, as far as its
octets can be read (RFC 6891 6.1.1, 7). -/
structure OptScan where
  /-- OPT records read: decoded, or rejected for a problem in the OPT
  record itself (which needs TYPE 41 to have been read). -/
  count : Nat
  /-- One of them has a problem in itself: an error in its octets, or it
  sits in the answer or authority section. -/
  problem : Bool
  /-- Every counted entry of every section decoded, so `count` covers the
  whole message. -/
  complete : Bool

/- RFC text (verbatim):
RFC 1035 4.1.3:
  The answer, authority, and additional sections all share the same
  format: a variable number of resource records, where the number of
  records is specified in the corresponding count field in the header.
  Each resource record has the following format:
                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                                               /
      /                      NAME                     /
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     CLASS                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TTL                      |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                   RDLENGTH                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--|
      /                     RDATA                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  NAME            a domain name to which this resource record pertains.

  TYPE            two octets containing one of the RR type codes.  This
                  field specifies the meaning of the data in the RDATA
                  field.

  CLASS           two octets which specify the class of the data in the
                  RDATA field.

  TTL             a 32 bit unsigned integer that specifies the time
                  interval (in seconds) that the resource record may be
                  cached before it should be discarded.  Zero values are
                  interpreted to mean that the RR can only be used for the
                  transaction in progress, and should not be cached.

  RDLENGTH        an unsigned 16 bit integer that specifies the length in
                  octets of the RDATA field.

  RDATA           a variable length string of octets that describes the
                  resource.  The format of this information varies
                  according to the TYPE and CLASS of the resource record.
                  For example, the if the TYPE is A and the CLASS is IN,
                  the RDATA field is a 4 octet ARPA Internet address.

RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.

RFC 6891 7:
  The presence of an OPT pseudo-RR in a request should be taken as an
  indication that the requestor fully implements the given version of
  EDNS and can correctly understand any response that conforms to that
  feature's specification.

  Lack of presence of an OPT record in a request MUST be taken as an
  indication that the requestor does not implement any part of this
  specification and that the responder MUST NOT include an OPT record
  in its response.

  Extended agents MUST be prepared for handling interactions with
  unextended clients in the face of new protocol elements and fall back
  gracefully to unextended DNS when needed.

  Responders that choose not to implement the protocol extensions
  defined in this document MUST respond with a return code (RCODE) of
  FORMERR to messages containing an OPT record in the additional
  section and MUST NOT include an OPT record in the response.

  If there is a problem with processing the OPT record itself, such as
  an option value that is badly formatted or that includes out-of-range
  values, a FORMERR MUST be returned.  If this occurs, the response
  MUST include an OPT record.  This is intended to allow the requestor
  to distinguish between servers that do not implement EDNS and format
  errors within EDNS.

  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.
-/
/-- Walk `k` entries of a section from `pos` with the receiver's chosen table
(`opq`, `ReceiverDecodes`), counting OPT records as `OptScan` does.
`inAdditional` says whether this is the additional section. Returns the
count, whether an OPT problem was seen, and the position and table after the
section when all `k` entries decoded. RFC 1035 4.1.3, RFC 6891 6.1.1,
6.1.2. -/
def scanSection (msg : Bytes) (opq inAdditional : Bool) :
    Nat → Table → Nat → Nat × Bool × Option (Nat × Table)
  | 0, tbl, pos => (0, false, some (pos, tbl))
  | k + 1, tbl, pos =>
    match decodeRecord msg opq tbl pos with
    | .ok (r, pos', tbl') =>
      let (n, bad, rest) := scanSection msg opq inAdditional k tbl' pos'
      match r with
      | .opt _ => (n + 1, bad || !inAdditional, rest)
      | .rr _ => (n, bad, rest)
    | .error err =>
      -- RFC 6891 section 7 also covers a truncated OPT envelope. TYPE can
      -- already identify OPT before its fixed fields or RDATA are complete.
      let isOpt := match decodeName msg tbl msg.length pos with
        | .ok (_, e, _) => e + 2 ≤ msg.length && be16 msg e == RRType.opt
        | .error _ => false
      let bad := err.isOptProblem || isOpt
      (if bad then 1 else 0, bad, none)

/- RFC text (verbatim):
RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.

RFC 6891 7:
  The presence of an OPT pseudo-RR in a request should be taken as an
  indication that the requestor fully implements the given version of
  EDNS and can correctly understand any response that conforms to that
  feature's specification.

  Lack of presence of an OPT record in a request MUST be taken as an
  indication that the requestor does not implement any part of this
  specification and that the responder MUST NOT include an OPT record
  in its response.

  Extended agents MUST be prepared for handling interactions with
  unextended clients in the face of new protocol elements and fall back
  gracefully to unextended DNS when needed.

  Responders that choose not to implement the protocol extensions
  defined in this document MUST respond with a return code (RCODE) of
  FORMERR to messages containing an OPT record in the additional
  section and MUST NOT include an OPT record in the response.

  If there is a problem with processing the OPT record itself, such as
  an option value that is badly formatted or that includes out-of-range
  values, a FORMERR MUST be returned.  If this occurs, the response
  MUST include an OPT record.  This is intended to allow the requestor
  to distinguish between servers that do not implement EDNS and format
  errors within EDNS.

  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.
-/
/-- The OPT records a received octet string carries, read section by section
until decoding stops (RFC 6891 6.1.1, 7). -/
def optScan (opq : Bool) (b : Bytes) : OptScan :=
  if b.length < 12 then ⟨0, false, false⟩ else
  match decodeQuestions b (be16 b 4) [] 12 with
  | .error _ => ⟨0, false, false⟩
  | .ok (_, p, tbl) =>
    match scanSection b opq false (be16 b 6) tbl p with
    | (n1, x1, none) => ⟨n1, x1, false⟩
    | (n1, x1, some (p, tbl)) =>
      match scanSection b opq false (be16 b 8) tbl p with
      | (n2, x2, none) => ⟨n1 + n2, x1 || x2, false⟩
      | (n2, x2, some (p, tbl)) =>
        match scanSection b opq true (be16 b 10) tbl p with
        | (n3, x3, rest) => ⟨n1 + n2 + n3, x1 || x2 || x3, rest.isSome⟩

/- RFC text (verbatim):
RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.

RFC 6891 7:
  If there is a problem with processing the OPT record itself, such as
  an option value that is badly formatted or that includes out-of-range
  values, a FORMERR MUST be returned.  If this occurs, the response
  MUST include an OPT record.  This is intended to allow the requestor
  to distinguish between servers that do not implement EDNS and format
  errors within EDNS.

  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.
-/
/-- Retain a decoded additional OPT even if a subsequent record fails.
An undecodable record terminates recovery; its octets cannot supply OPT
fields. Multiplicity is checked separately by `optScan`. -/
def recoverAdditionalOpt (msg : Bytes) (opq : Bool) : Nat → Table → Nat → Option Opt
  | 0, _, _ => none
  | k + 1, tbl, pos =>
    match decodeRecord msg opq tbl pos with
    | .error _ => none
    | .ok (.opt o, _, _) => some o
    | .ok (.rr _, pos', tbl') => recoverAdditionalOpt msg opq k tbl' pos'

/- RFC text (verbatim):
RFC 3225 3:
  Setting the DO bit to one in a query indicates to the server that the
  resolver is able to accept DNSSEC security RRs.  The DO bit cleared
  (set to zero) indicates the resolver is unprepared to handle DNSSEC
  security RRs and those RRs MUST NOT be returned in the response
  (unless DNSSEC security RRs are explicitly queried for).  The DO bit
  of the query MUST be copied in the response.
-/
/-- The OPT recoverable from octets that fail message decoding (RFC 6891
sections 6.1.1 and 7, RFC 3225 section 3). The preceding sections must
decode and the OPT scan must identify exactly one OPT. A later record's
failure cannot erase that OPT's safely decoded DO bit or payload size. -/
def recoveredOpt (opq : Bool) (b : Bytes) : Option Opt :=
  if b.length < 12 then none else
  match decodeQuestions b (be16 b 4) [] 12 with
  | .error _ => none
  | .ok (_, p, tbl) =>
    match decodeRecords b opq (be16 b 6) tbl p with
    | .error _ => none
    | .ok (_, p, tbl) =>
      match decodeRecords b opq (be16 b 8) tbl p with
      | .error _ => none
      | .ok (_, p, tbl) =>
        if (optScan opq b).count = 1 then
          recoverAdditionalOpt b opq (be16 b 10) tbl p
        else none

/- RFC text (verbatim):
RFC 1035 4.1.1:
  1               Format error - The name server was
                  unable to interpret the query.

RFC 1035 4.1.1:
  RD              Recursion Desired - this bit may be set in a query and
                  is copied into the response.  If RD is set, it directs
                  the name server to pursue the query recursively.
                  Recursive query support is optional.

RFC 6891 6.1.1:
  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

RFC 6891 7:
  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.

RFC 6891 7:
  Lack of presence of an OPT record in a request MUST be taken as an
  indication that the requestor does not implement any part of this
  specification and that the responder MUST NOT include an OPT record
  in its response.

RFC 3225 3:
  Setting the DO bit to one in a query indicates to the server that the
  resolver is able to accept DNSSEC security RRs.  The DO bit cleared
  (set to zero) indicates the resolver is unprepared to handle DNSSEC
  security RRs and those RRs MUST NOT be returned in the response
  (unless DNSSEC security RRs are explicitly queried for).  The DO bit
  of the query MUST be copied in the response.

RFC 1034 6.2.1:
  The header of the response looks like the header of the query, except
  that the RESPONSE bit is set, indicating that this message is a
  response, not a query, and the Authoritative Answer (AA) bit is set
  indicating that the address RRs in the answer section are from
  authoritative data.  The question section of the response matches the
  question section of the query.
-/
/-- RFC 1035 4.1.1 (FORMERR), RFC 6891 6.1.1 and 7, RFC 3225 3: the reply to a
query `b` that does not decode, read with the receiver's table `opq`. ID, OPCODE
and RD are copied from the received header (RFC 1035 4.1.1: OPCODE "copied into
the response", RD "is copied into the response"); RCODE is FORMERR. OPT
presence follows the received octets, for every error:
* an OPT record was received: "If an OPT record is present in a received
  request, compliant responders MUST include an OPT record in their
  respective responses" (6.1.1), at the responder's VERSION 0 (6.1.3);
  section 7 also says so for a problem in the OPT record itself, and "The
  minimal response MUST be the DNS header, question section, and an OPT
  record": an OPT record is only found after the question section has
  decoded. When a single OPT is recovered (`recoveredOpt`), RFC 3225 section 3
  requires copying its DO bit into the response OPT;
* every RR decoded and none was OPT: "Lack of presence of an OPT record in a
  request MUST be taken as an indication that ... the responder MUST NOT
  include an OPT record in its response" (RFC 6891 7);
* decoding stopped before the octets show either: both are allowed, since
  the received octets do not say which case holds.
With or without OPT, a question section that decoded is echoed (RFC 1034
6.2.1: "The question section of the response matches the question section of
the query", RFC 1034 6.2.1; RFC 5452 4.2), subject to the sender prohibition in RFC 9619
section 4 (`ResponseQuestions`). -/
def FormErrReply (opq : Bool) (b : Bytes) (r : Message) : Prop :=
  12 ≤ b.length ∧ octet b 2 / 128 = 0 ∧
  (∃ err, decodeWith opq b = .error err) ∧
  r.header.qr = true ∧ r.header.id.val = be16 b 0 ∧ r.header.opcode.val = octet b 2 / 8 % 16 ∧
  r.header.rd = (octet b 2 % 2 == 1) ∧
  r.rcode = Rcode.formErr ∧
  (∀ qs, receivedQuestions b = some qs →
    ResponseQuestions r.header.opcode r.rcode qs r.question) ∧
  (1 ≤ (optScan opq b).count → ∃ o, r.opt? = some o ∧ o.version.val = 0) ∧
  (∀ qo, recoveredOpt opq b = some qo → ∃ ro, r.opt? = some ro ∧ ro.dnssecOk = qo.dnssecOk) ∧
  ((optScan opq b).count = 0 → (optScan opq b).complete = true → r.opt? = none) ∧
  SenderRules r

/- RFC text (verbatim):
RFC 6891 6.1.1:
  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.

RFC 6891 7:
  If there is a problem with processing the OPT record itself, such as
  an option value that is badly formatted or that includes out-of-range
  values, a FORMERR MUST be returned.  If this occurs, the response
  MUST include an OPT record.  This is intended to allow the requestor
  to distinguish between servers that do not implement EDNS and format
  errors within EDNS.
-/
/-- RFC 6891 6.1.1: "If a query message with more than one OPT RR is
received, a FORMERR (RCODE=1) MUST be returned" (RFC 6891 6.1.1), and RFC 6891 7: "If there is a
problem with processing the OPT record itself ... a FORMERR MUST be
returned". The obligation follows the OPT records the octets carry
(`optScan`), whatever other errors the message also has: two OPT records
read before a later malformed RR still oblige the FORMERR. For other format
errors a FORMERR reply is allowed (RFC 1035 4.1.1) and so is no reply. A
reply needs the 12 header octets to copy the ID from, and is only for
queries (QR 0). -/
def MustReplyFormErr (opq : Bool) (b : Bytes) : Prop :=
  12 ≤ b.length ∧ octet b 2 / 128 = 0 ∧
  (2 ≤ (optScan opq b).count ∨ (optScan opq b).problem = true)

/- RFC text (verbatim):
RFC 1035 4.1.1:
  1               Format error - The name server was
                  unable to interpret the query.
-/
/-- The response code for each rejection (RFC 1035 4.1.1: "Format error -
The name server was unable to interpret the query"). -/
def requiredRcode (_err : DecodeError) : Nat := Rcode.formErr

/- RFC text (verbatim):
RFC 1035 4.1.1:
  4               Not Implemented - The name server does
                  not support the requested kind of query.
-/
/-- RFC 1035 4.1.1: a responder that "does not support the requested kind of
query" (a reserved or unimplemented OPCODE, 0-15) answers NOTIMP. The
response copies the query's OPCODE, whatever its value (`ResponseTo`); only
queries the stack originates are limited to the defined OPCODEs. -/
def NotImpResponse (q r : Message) : Prop :=
  ResponseTo q r ∧
  -- RFC 6891 6.1.3 requires BADVERS for an unsupported EDNS version.
  ((∃ o, q.opt? = some o ∧ o.version.val ≠ 0) → r.rcode = Rcode.badVers) ∧
  ((¬ ∃ o, q.opt? = some o ∧ o.version.val ≠ 0) → r.rcode = Rcode.notImp)

/- RFC text (verbatim):
RFC 6891 7:
  The presence of an OPT pseudo-RR in a request should be taken as an
  indication that the requestor fully implements the given version of
  EDNS and can correctly understand any response that conforms to that
  feature's specification.

  Lack of presence of an OPT record in a request MUST be taken as an
  indication that the requestor does not implement any part of this
  specification and that the responder MUST NOT include an OPT record
  in its response.

  Extended agents MUST be prepared for handling interactions with
  unextended clients in the face of new protocol elements and fall back
  gracefully to unextended DNS when needed.

  Responders that choose not to implement the protocol extensions
  defined in this document MUST respond with a return code (RCODE) of
  FORMERR to messages containing an OPT record in the additional
  section and MUST NOT include an OPT record in the response.

  If there is a problem with processing the OPT record itself, such as
  an option value that is badly formatted or that includes out-of-range
  values, a FORMERR MUST be returned.  If this occurs, the response
  MUST include an OPT record.  This is intended to allow the requestor
  to distinguish between servers that do not implement EDNS and format
  errors within EDNS.

  The minimal response MUST be the DNS header, question section, and an
  OPT record.  This MUST also occur when a truncated response (using
  the DNS header's TC bit) is returned.
-/
/-- RFC 6891 7: a responder that does not implement EDNS answers a query with
an OPT record with FORMERR and no OPT record. Stated so the two responder
kinds are both defined. Like every response it copies ID, OPCODE and RD
(RFC 1035 4.1.1), echoes the question (RFC 1034 6.2.1, `ResponseQuestions`)
and meets the sender rules (Z zero among them). -/
def NonEdnsResponse (q r : Message) : Prop :=
  q.opt?.isSome ∧ r.header.qr = true ∧ r.header.id = q.header.id ∧
  r.header.opcode = q.header.opcode ∧ r.header.rd = q.header.rd ∧
  ResponseQuestions q.header.opcode r.rcode q.question r.question ∧
  r.rcode = Rcode.formErr ∧ r.opt? = none ∧ SenderRules r

/- RFC text (verbatim):
RFC 2181 9:
  Where TC is set, the partial RRSet that would not completely fit may
  be left in the response.  When a DNS client receives a reply with TC
  set, it should ignore that response, and query again, using a
  mechanism, such as a TCP connection, that will permit larger replies.
-/
/-- RFC 2181 section 9 (a requirement, RFC 2181 3): "When a DNS client
receives a reply with TC set, it should ignore that response, and query
again, using a mechanism, such as a TCP connection, that will permit larger
replies" (RFC 2181 9). `replyLimit` is the size limit of the channel the reply came on,
`usedReply` says whether the client used the reply, and `requeryLimit` the
limit of the channel of the client's new query (`none`: no new query). A
channel that permits larger replies is one with a larger limit (TCP, or a
larger EDNS payload size). Where the reply came on a channel already at the
TCP limit no larger one exists, and only the first part applies. -/
def TcReplyHandling (r : Message) (replyLimit : Nat) (usedReply : Bool)
    (requeryLimit : Option Nat) : Prop :=
  -- RFC 1035 4.2.2 and RFC 6891 6.1.2: both supported transports bound
  -- their DNS capacity by a 16-bit size. An imaginary larger channel
  -- cannot discharge the retry obligation.
  replyLimit ≤ tcpMessageLimit ∧
  (∀ n, requeryLimit = some n → n ≤ tcpMessageLimit) ∧
  (r.header.tc = true →
    usedReply = false ∧
    (replyLimit < 2 ^ 16 - 1 → ∃ n, requeryLimit = some n ∧ replyLimit < n))

/- RFC text (verbatim):
RFC 6891 6.2.1:
  The OPT record MUST NOT be cached.

RFC 6891 6.2.3:
  The requestor's UDP payload size (encoded in the RR CLASS field) is
  the number of octets of the largest UDP payload that can be
  reassembled and delivered in the requestor's network stack.  Note
  that path MTU, with or without fragmentation, could be smaller than
  this.

  Values lower than 512 MUST be treated as equal to 512.

  The requestor SHOULD place a value in this field that it can actually
  receive.  For example, if a requestor sits behind a firewall that
  will block fragmented IP packets, a requestor SHOULD NOT choose a
  value that will cause fragmentation.  Doing so will prevent large
  responses from being received and can cause fallback to occur.  This
  knowledge may be auto-detected by the implementation or provided by a
  human administrator.

  Note that a 512-octet UDP payload requires a 576-octet IP reassembly
  buffer.  Choosing between 1280 and 1410 bytes for IP (v4 or v6) over
  Ethernet would be reasonable.

  Where fragmentation is not a concern, use of bigger values SHOULD be
  considered by implementers.  Implementations SHOULD use their largest
  configured or implemented values as a starting point in an EDNS
  transaction in the absence of previous knowledge about the
  destination server.

  Choosing a very large value will guarantee fragmentation at the IP
  layer, and may prevent answers from being received due to loss of a
  single fragment or to misconfigured firewalls.

  The requestor's maximum payload size can change over time.  It MUST
  NOT be cached for use beyond the transaction in which it is
  advertised.
-/
/-- RFC 6891 6.2.3: stored requestor payload advertisements are tied to
currently active transactions, never to an address for later reuse.
`active` pairs each local transaction identity with its received request;
when that transaction completes, its advertisement cannot remain in `saved`.
The responder's separately learned size in section 6.2.4 is not this state. -/
def RequestorPayloadState (active : List (Nat × Message))
    (saved : List (Nat × Nat)) : Prop :=
  active.Pairwise (fun a b => a.1 ≠ b.1) ∧
  ∀ entry ∈ saved, ∃ q o, (entry.1, q) ∈ active ∧ q.opt? = some o ∧ entry.2 = o.payloadSize

/- RFC text (verbatim):
RFC 6891 6.2.2:
  If a requestor detects that the remote end does not support EDNS(0),
  it MAY issue queries without an OPT record.  It MAY cache this
  knowledge for a brief time in order to avoid fallback delays in the
  future.  However, if DNSSEC or any future option using EDNS is
  required, no fallback should be performed, as these options are only
  signaled through EDNS.  If an implementation detects that some
  servers for the zone support EDNS(0) while others would force the use
  of TCP to fetch all data, preference MAY be given to servers that
  support EDNS(0).  Implementers SHOULD analyse this choice and the
  impact on both endpoints.
-/
/-- RFC 6891 6.2.2: fallback without OPT is permitted after learning that
the peer lacks EDNS. If the transaction requires an EDNS feature, the
recommended behavior is to retain EDNS rather than silently discard it. -/
def EdnsFallbackRecommended (requiresEdns fallbackWithoutOpt : Bool) : Prop :=
  requiresEdns = true → fallbackWithoutOpt = false

/- RFC text (verbatim):
RFC 6891 6.2.3:
  The requestor's UDP payload size (encoded in the RR CLASS field) is
  the number of octets of the largest UDP payload that can be
  reassembled and delivered in the requestor's network stack.  Note
  that path MTU, with or without fragmentation, could be smaller than
  this.

  Values lower than 512 MUST be treated as equal to 512.

  The requestor SHOULD place a value in this field that it can actually
  receive.  For example, if a requestor sits behind a firewall that
  will block fragmented IP packets, a requestor SHOULD NOT choose a
  value that will cause fragmentation.  Doing so will prevent large
  responses from being received and can cause fallback to occur.  This
  knowledge may be auto-detected by the implementation or provided by a
  human administrator.

  Note that a 512-octet UDP payload requires a 576-octet IP reassembly
  buffer.  Choosing between 1280 and 1410 bytes for IP (v4 or v6) over
  Ethernet would be reasonable.

  Where fragmentation is not a concern, use of bigger values SHOULD be
  considered by implementers.  Implementations SHOULD use their largest
  configured or implemented values as a starting point in an EDNS
  transaction in the absence of previous knowledge about the
  destination server.

  Choosing a very large value will guarantee fragmentation at the IP
  layer, and may prevent answers from being received due to loss of a
  single fragment or to misconfigured firewalls.

  The requestor's maximum payload size can change over time.  It MUST
  NOT be cached for use beyond the transaction in which it is
  advertised.
-/
/-- RFC 6891 6.2.3: advertise a size the requestor can actually receive.
The limit includes known network and firewall restrictions. -/
def PayloadAdvertisementRecommended (receivable : Nat) (o : Opt) : Prop :=
  o.payloadSize ≤ receivable

/- RFC text (verbatim):
RFC 6891 6.1.2:
  An OPT RR has a fixed part and a variable set of options expressed as
  {attribute, value} pairs.  The fixed part holds some DNS metadata,
  and also a small collection of basic extension elements that we
  expect to be so popular that it would be a waste of wire space to
  encode them as {attribute, value} pairs.

  The fixed part of an OPT RR is structured as follows:

      +------------+--------------+------------------------------+
      | Field Name | Field Type   | Description                  |
      +------------+--------------+------------------------------+
      | NAME       | domain name  | MUST be 0 (root domain)      |
      | TYPE       | u_int16_t    | OPT (41)                     |
      | CLASS      | u_int16_t    | requestor's UDP payload size |
      | TTL        | u_int32_t    | extended RCODE and flags     |
      | RDLEN      | u_int16_t    | length of all RDATA          |
      | RDATA      | octet stream | {attribute,value} pairs      |
      +------------+--------------+------------------------------+

                              OPT RR Format
  The variable part of an OPT RR may contain zero or more options in
  the RDATA.  Each option MUST be treated as a bit field.  Each option
  is encoded as:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |                          OPTION-CODE                          |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: |                         OPTION-LENGTH                         |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   4: |                                                               |
      /                          OPTION-DATA                          /
      /                                                               /
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  OPTION-CODE
     Assigned by the Expert Review process as defined by the DNSEXT
     working group and the IESG.

  OPTION-LENGTH
     Size (in octets) of OPTION-DATA.

  OPTION-DATA
     Varies per OPTION-CODE.  MUST be treated as a bit field.

  The order of appearance of option tuples is not defined.  If one
  option modifies the behaviour of another or multiple options are
  related to one another in some way, they have the same effect
  regardless of ordering in the RDATA wire encoding.

  Any OPTION-CODE values not understood by a responder or requestor
  MUST be ignored.  Specifications of such options might wish to
  include some kind of signaled acknowledgement.  For example, an
  option specification might say that if a responder sees and supports
  option XYZ, it MUST include option XYZ in its response.

RFC 6891 6.1.4:
  DO
     DNSSEC OK bit as defined by [RFC3225].

  Z
     Set to zero by senders and ignored by receivers, unless modified
     in a subsequent specification.
-/
/-- RFC 6891 6.1.2 and 6.1.4: processing is insensitive to unknown options,
reserved flags, option order, and sub-512 advertisements normalized to 512.
`known` is the implemented option vocabulary, not an input-validation oracle. -/
def OptProcessing {α : Type} (known : Nat → Bool) (process : Opt → α) : Prop :=
  ∀ a b, a.payloadSize = b.payloadSize → a.extendedRcode = b.extendedRcode →
    a.version = b.version → a.dnssecOk = b.dnssecOk →
    (a.understood known).Perm (b.understood known) → process a = process b

/-! ## Requestor rules -/

/- RFC text (verbatim):
RFC 7766 7:
  RFC 1035 is ambiguous on the question of whether TCP responses may be
  reordered -- the only relevant text is in Section 4.2.1, which
  relates to UDP:

     Queries or their responses may be reordered by the network, or by
     processing in name servers, so resolvers should not depend on them
     being returned in order.

  For the avoidance of future doubt, this requirement is clarified.
  Authoritative servers and recursive resolvers are RECOMMENDED to
  support the preparing of responses in parallel and sending them out
  of order, regardless of the transport protocol in use.  Stub and
  recursive resolvers MUST be able to process responses that arrive in
  a different order than that in which the requests were sent,
  regardless of the transport protocol in use.

  In order to achieve performance on par with UDP, recursive resolvers
  SHOULD process TCP queries in parallel and return individual
  responses as soon as they are available, possibly out of order.

  Since pipelined responses can arrive out of order, clients MUST match
  responses to outstanding queries on the same TCP connection using the
  Message ID.  If the response contains a question section, the client
  MUST match the QNAME, QCLASS, and QTYPE fields.  Failure by clients
  to properly match responses to outstanding queries can have serious
  consequences for interoperability.
-/
/-- Two lists related entry by entry, with equal lengths. -/
def Pairwise₂ {α : Type} (R : α → α → Prop) : List α → List α → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Pairwise₂ R as bs
  | _, _ => False

/- RFC text (verbatim):
RFC 7766 7:
  RFC 1035 is ambiguous on the question of whether TCP responses may be
  reordered -- the only relevant text is in Section 4.2.1, which
  relates to UDP:

     Queries or their responses may be reordered by the network, or by
     processing in name servers, so resolvers should not depend on them
     being returned in order.

  For the avoidance of future doubt, this requirement is clarified.
  Authoritative servers and recursive resolvers are RECOMMENDED to
  support the preparing of responses in parallel and sending them out
  of order, regardless of the transport protocol in use.  Stub and
  recursive resolvers MUST be able to process responses that arrive in
  a different order than that in which the requests were sent,
  regardless of the transport protocol in use.

  In order to achieve performance on par with UDP, recursive resolvers
  SHOULD process TCP queries in parallel and return individual
  responses as soon as they are available, possibly out of order.

  Since pipelined responses can arrive out of order, clients MUST match
  responses to outstanding queries on the same TCP connection using the
  Message ID.  If the response contains a question section, the client
  MUST match the QNAME, QCLASS, and QTYPE fields.  Failure by clients
  to properly match responses to outstanding queries can have serious
  consequences for interoperability.

RFC 5452 4.2:
  DNS packets, both queries and responses, contain a question section.
  Incoming responses should be verified to have a question section that
  is equivalent to that of the outgoing query.
-/
def QuestionMatches (a b : Question) : Prop :=
  Name.Equiv a.qname b.qname ∧ a.qtype = b.qtype ∧ a.qclass = b.qclass

/- RFC text (verbatim):
RFC 1035 4.1.1:
  ID              A 16 bit identifier assigned by the program that
                  generates any kind of query.  This identifier is copied
                  the corresponding reply and can be used by the requester
                  to match up replies to outstanding queries.

RFC 7766 7:
  RFC 1035 is ambiguous on the question of whether TCP responses may be
  reordered -- the only relevant text is in Section 4.2.1, which
  relates to UDP:

     Queries or their responses may be reordered by the network, or by
     processing in name servers, so resolvers should not depend on them
     being returned in order.

  For the avoidance of future doubt, this requirement is clarified.
  Authoritative servers and recursive resolvers are RECOMMENDED to
  support the preparing of responses in parallel and sending them out
  of order, regardless of the transport protocol in use.  Stub and
  recursive resolvers MUST be able to process responses that arrive in
  a different order than that in which the requests were sent,
  regardless of the transport protocol in use.

  In order to achieve performance on par with UDP, recursive resolvers
  SHOULD process TCP queries in parallel and return individual
  responses as soon as they are available, possibly out of order.

  Since pipelined responses can arrive out of order, clients MUST match
  responses to outstanding queries on the same TCP connection using the
  Message ID.  If the response contains a question section, the client
  MUST match the QNAME, QCLASS, and QTYPE fields.  Failure by clients
  to properly match responses to outstanding queries can have serious
  consequences for interoperability.
-/
/-- RFC 1035 4.1.1 and RFC 7766 7: a response belongs to a query when its ID
matches and, if it has a question section, QNAME, QCLASS and QTYPE match. -/
def ResponseMatches (q r : Message) : Prop :=
  r.header.qr = true ∧ r.header.id = q.header.id ∧
  (r.question ≠ [] → Pairwise₂ QuestionMatches q.question r.question)

/- RFC text (verbatim):
RFC 7766 6.2.1:
  One perceived disadvantage to DNS over TCP is the added connection
  setup latency, generally equal to one RTT.  To amortise connection
  setup costs, both clients and servers SHOULD support connection reuse
  by sending multiple queries and responses over a single persistent
  TCP connection.

  When sending multiple queries over a TCP connection, clients MUST NOT
  reuse the DNS Message ID of an in-flight query on that connection in
  order to avoid Message ID collisions.  This is especially important
  if the server could be performing out-of-order processing (see
  Section 7).
-/
/-- RFC 7766 6.2.1: on one TCP connection a client MUST NOT reuse the ID of a
query still in flight. -/
def MayIssueOnConnection (inFlight : List Message) (q : Message) : Prop :=
  ∀ p ∈ inFlight, p.header.id ≠ q.header.id

/- RFC text (verbatim):
RFC 7766 7:
  RFC 1035 is ambiguous on the question of whether TCP responses may be
  reordered -- the only relevant text is in Section 4.2.1, which
  relates to UDP:

     Queries or their responses may be reordered by the network, or by
     processing in name servers, so resolvers should not depend on them
     being returned in order.

  For the avoidance of future doubt, this requirement is clarified.
  Authoritative servers and recursive resolvers are RECOMMENDED to
  support the preparing of responses in parallel and sending them out
  of order, regardless of the transport protocol in use.  Stub and
  recursive resolvers MUST be able to process responses that arrive in
  a different order than that in which the requests were sent,
  regardless of the transport protocol in use.

  In order to achieve performance on par with UDP, recursive resolvers
  SHOULD process TCP queries in parallel and return individual
  responses as soon as they are available, possibly out of order.

  Since pipelined responses can arrive out of order, clients MUST match
  responses to outstanding queries on the same TCP connection using the
  Message ID.  If the response contains a question section, the client
  MUST match the QNAME, QCLASS, and QTYPE fields.  Failure by clients
  to properly match responses to outstanding queries can have serious
  consequences for interoperability.
-/
/-- RFC 7766 7: responses may arrive in any order; the client matches each to
an in-flight query on the same connection by ID and question. -/
def MatchOnConnection (inFlight : List Message) (r : Message) (q : Message) : Prop :=
  q ∈ inFlight ∧ ResponseMatches q r

/- RFC text (verbatim):
RFC 7766 7:
  RFC 1035 is ambiguous on the question of whether TCP responses may be
  reordered -- the only relevant text is in Section 4.2.1, which
  relates to UDP:

     Queries or their responses may be reordered by the network, or by
     processing in name servers, so resolvers should not depend on them
     being returned in order.

  For the avoidance of future doubt, this requirement is clarified.
  Authoritative servers and recursive resolvers are RECOMMENDED to
  support the preparing of responses in parallel and sending them out
  of order, regardless of the transport protocol in use.  Stub and
  recursive resolvers MUST be able to process responses that arrive in
  a different order than that in which the requests were sent,
  regardless of the transport protocol in use.

  In order to achieve performance on par with UDP, recursive resolvers
  SHOULD process TCP queries in parallel and return individual
  responses as soon as they are available, possibly out of order.

  Since pipelined responses can arrive out of order, clients MUST match
  responses to outstanding queries on the same TCP connection using the
  Message ID.  If the response contains a question section, the client
  MUST match the QNAME, QCLASS, and QTYPE fields.  Failure by clients
  to properly match responses to outstanding queries can have serious
  consequences for interoperability.
-/
/-- RFC 7766 section 7: processing any matching response removes that
query, regardless of its position in the outstanding list. An unmatched
response cannot complete a query. This is a state transition, not merely
permission to match an out-of-order response. -/
def TcpResponseStep (before : List Message) (r : Message) (matched : Option Message)
    (after : List Message) : Prop :=
  (∃ q, matched = some q ∧ MatchOnConnection before r q ∧ after = before.erase q) ∨
  (matched = none ∧ (∀ q ∈ before, ¬ ResponseMatches q r) ∧ after = before)

/- RFC text (verbatim):
RFC 6891 6.1.1:
  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.
-/
/-- RFC 6891 6.1.1: "OPT RRs MUST NOT be cached, forwarded, or stored in or
loaded from master files." Whether an additional entry may be cached, stored
or loaded from a master file: only ordinary RRs. -/
def Storable : AdditionalRecord → Bool
  | .rr _ => true
  | .opt _ => false

/- RFC text (verbatim):
RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.
-/
/-- A message with its OPT record removed. -/
def Message.withoutOpt (m : Message) : Message :=
  { m with additional := m.additionalRRs.map .rr }

/- RFC text (verbatim):
RFC 6891 6.1.2:
  An OPT RR has a fixed part and a variable set of options expressed as
  {attribute, value} pairs.  The fixed part holds some DNS metadata,
  and also a small collection of basic extension elements that we
  expect to be so popular that it would be a waste of wire space to
  encode them as {attribute, value} pairs.

  The fixed part of an OPT RR is structured as follows:

      +------------+--------------+------------------------------+
      | Field Name | Field Type   | Description                  |
      +------------+--------------+------------------------------+
      | NAME       | domain name  | MUST be 0 (root domain)      |
      | TYPE       | u_int16_t    | OPT (41)                     |
      | CLASS      | u_int16_t    | requestor's UDP payload size |
      | TTL        | u_int32_t    | extended RCODE and flags     |
      | RDLEN      | u_int16_t    | length of all RDATA          |
      | RDATA      | octet stream | {attribute,value} pairs      |
      +------------+--------------+------------------------------+

                              OPT RR Format
  The variable part of an OPT RR may contain zero or more options in
  the RDATA.  Each option MUST be treated as a bit field.  Each option
  is encoded as:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |                          OPTION-CODE                          |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: |                         OPTION-LENGTH                         |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   4: |                                                               |
      /                          OPTION-DATA                          /
      /                                                               /
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  OPTION-CODE
     Assigned by the Expert Review process as defined by the DNSEXT
     working group and the IESG.

  OPTION-LENGTH
     Size (in octets) of OPTION-DATA.

  OPTION-DATA
     Varies per OPTION-CODE.  MUST be treated as a bit field.

  The order of appearance of option tuples is not defined.  If one
  option modifies the behaviour of another or multiple options are
  related to one another in some way, they have the same effect
  regardless of ordering in the RDATA wire encoding.

  Any OPTION-CODE values not understood by a responder or requestor
  MUST be ignored.  Specifications of such options might wish to
  include some kind of signaled acknowledgement.  For example, an
  option specification might say that if a responder sees and supports
  option XYZ, it MUST include option XYZ in its response.

RFC 6891 6.1.3:
  The extended RCODE and flags, which OPT stores in the RR Time to Live
  (TTL) field, are structured as follows:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |         EXTENDED-RCODE        |            VERSION            |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: | DO|                           Z                               |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  EXTENDED-RCODE
     Forms the upper 8 bits of extended 12-bit RCODE (together with the
     4 bits defined in [RFC1035].  Note that EXTENDED-RCODE value 0
     indicates that an unextended RCODE is in use (values 0 through
     15).

  VERSION
     Indicates the implementation level of the setter.  Full
     conformance with this specification is indicated by version '0'.
     Requestors are encouraged to set this to the lowest implemented
     level capable of expressing a transaction, to minimise the
     responder and network load of discovering the greatest common
     implementation level between requestor and responder.  A
     requestor's version numbering strategy MAY ideally be a run-time
     configuration option.
     If a responder does not implement the VERSION level of the
     request, then it MUST respond with RCODE=BADVERS.  All responses
     MUST be limited in format to the VERSION level of the request, but
     the VERSION of each response SHOULD be the highest implementation
     level of the responder.  In this way, a requestor will learn the
     implementation level of a responder as a side effect of every
     response, including error responses and including RCODE=BADVERS.
-/
/-- The parts of an OPT record that describe its sender: payload size,
VERSION and options (RFC 6891 6.1.2, 6.1.3). -/
def Opt.senderPart (o : Opt) : Fin (2 ^ 16) × Fin (2 ^ 8) × List EdnsOption :=
  (o.udpPayloadSize, o.version, o.options)

/- RFC text (verbatim):
RFC 6891 6.1.1:
  An OPT pseudo-RR (sometimes called a meta-RR) MAY be added to the
  additional data section of a request.

  The OPT RR has RR type 41.

  If an OPT record is present in a received request, compliant
  responders MUST include an OPT record in their respective responses.

  An OPT record does not carry any DNS data.  It is used only to
  contain control information pertaining to the question-and-answer
  sequence of a specific transaction.  OPT RRs MUST NOT be cached,
  forwarded, or stored in or loaded from master files.

  The OPT RR MAY be placed anywhere within the additional data section.
  When an OPT RR is included within any DNS message, it MUST be the
  only OPT RR in that message.  If a query message with more than one
  OPT RR is received, a FORMERR (RCODE=1) MUST be returned.  The
  placement flexibility for the OPT RR does not override the need for
  the TSIG or SIG(0) RRs to be the last in the additional section
  whenever they are present.

RFC 6891 6.1.3:
  The extended RCODE and flags, which OPT stores in the RR Time to Live
  (TTL) field, are structured as follows:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |         EXTENDED-RCODE        |            VERSION            |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: | DO|                           Z                               |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  EXTENDED-RCODE
     Forms the upper 8 bits of extended 12-bit RCODE (together with the
     4 bits defined in [RFC1035].  Note that EXTENDED-RCODE value 0
     indicates that an unextended RCODE is in use (values 0 through
     15).

  VERSION
     Indicates the implementation level of the setter.  Full
     conformance with this specification is indicated by version '0'.
     Requestors are encouraged to set this to the lowest implemented
     level capable of expressing a transaction, to minimise the
     responder and network load of discovering the greatest common
     implementation level between requestor and responder.  A
     requestor's version numbering strategy MAY ideally be a run-time
     configuration option.
     If a responder does not implement the VERSION level of the
     request, then it MUST respond with RCODE=BADVERS.  All responses
     MUST be limited in format to the VERSION level of the request, but
     the VERSION of each response SHOULD be the highest implementation
     level of the responder.  In this way, a requestor will learn the
     implementation level of a responder as a side effect of every
     response, including error responses and including RCODE=BADVERS.

RFC 6891 6.2.6:
  In a network that carries DNS traffic, there could be active
  equipment other than that participating directly in the DNS
  resolution process (stub and caching resolvers, authoritative
  servers) that affects the transmission of DNS messages (e.g.,
  firewalls, load balancers, proxies, etc.), referred to here as
  "middleboxes".

  Conformant middleboxes MUST NOT limit DNS messages over UDP to 512
  bytes.

  Middleboxes that simply forward requests to a recursive resolver MUST
  NOT modify and MUST NOT delete the OPT record contents in either
  direction.

  Middleboxes that have additional functionality, such as answering
  queries or acting as intelligent forwarders, SHOULD be able to
  process the OPT record and act based on its contents.  These
  middleboxes MUST consider the incoming request and any outgoing
  requests as separate transactions if the characteristics of the
  messages are different.

  A more in-depth discussion of this type of equipment and other
  considerations regarding their interaction with DNS traffic is found
  in [RFC5625].
-/
/-- RFC 6891 6.1.1, 6.1.3 and 6.2.6: a participating forwarder generates
OPT for its own hop, advertising its own receive capability and implemented
version. `payload` is the forwarder's configured receive size for this
transaction. Options and OPT presence may depend on the incoming request:
section 6.1.2 explicitly permits option acknowledgements, and section 7
requires response OPT presence to follow request OPT presence. Equality of
two independently generated OPT records is not forbidden. -/
def OptNotForwarded (payload : Fin (2 ^ 16)) (outgoing : Message) : Prop :=
  ∀ o, outgoing.opt? = some o → o.udpPayloadSize = payload ∧ o.version.val = 0

/- RFC text (verbatim):
RFC 6891 6.2.6:
  In a network that carries DNS traffic, there could be active
  equipment other than that participating directly in the DNS
  resolution process (stub and caching resolvers, authoritative
  servers) that affects the transmission of DNS messages (e.g.,
  firewalls, load balancers, proxies, etc.), referred to here as
  "middleboxes".

  Conformant middleboxes MUST NOT limit DNS messages over UDP to 512
  bytes.

  Middleboxes that simply forward requests to a recursive resolver MUST
  NOT modify and MUST NOT delete the OPT record contents in either
  direction.

  Middleboxes that have additional functionality, such as answering
  queries or acting as intelligent forwarders, SHOULD be able to
  process the OPT record and act based on its contents.  These
  middleboxes MUST consider the incoming request and any outgoing
  requests as separate transactions if the characteristics of the
  messages are different.

  A more in-depth discussion of this type of equipment and other
  considerations regarding their interaction with DNS traffic is found
  in [RFC5625].
-/
/-- RFC 6891 6.2.6: an intelligent forwarder with changed message
characteristics uses separate transactions. These are local transaction
identities, not the 16-bit wire ID, which may coincide on different hops. -/
def ForwarderTransactions (incoming outgoing : Message) (receivedOn sentOn : Nat) : Prop :=
  incoming ≠ outgoing → receivedOn ≠ sentOn

/- RFC text (verbatim):
RFC 6891 6.2.6:
  Middleboxes that simply forward requests to a recursive resolver MUST
  NOT modify and MUST NOT delete the OPT record contents in either
  direction.
-/
/-- RFC 6891 6.2.6: "Middleboxes that simply forward requests to a recursive
resolver MUST NOT modify and MUST NOT delete the OPT record contents in
either direction." `pass` maps each message such a middlebox receives, a
query on its way to the resolver or a response on its way back, to the
message it passes on. The OPT record is passed exactly as received, and
none is added where none was received. This is the case where the OPT
record of one transaction reaches the other end unchanged, because the
middlebox is not a party to the transaction (6.2.6 sets it apart from the
DNS agents of 6.1.1, `OptNotForwarded`). -/
def PureForwarder (pass : Message → Message) : Prop :=
  ∀ m, (pass m).opt? = m.opt?

/- RFC text (verbatim):
RFC 6891 6.2.6:
  Conformant middleboxes MUST NOT limit DNS messages over UDP to 512
  bytes.
-/
/-- RFC 6891 6.2.6: "Conformant middleboxes MUST NOT limit DNS messages over
UDP to 512 bytes." `passes b` says the middlebox passes the UDP DNS message
`b` on unchanged, and `limit` is the size up to which it does so for every
valid message. A limit is still allowed (a path has one, and RFC 6891 6.2.5
discusses sizes), but it is above 512. -/
def MiddleboxUdpLimit (passes : Bytes → Prop) (limit : Nat) : Prop :=
  512 < limit ∧ ∀ b, Valid b → b.length ≤ limit → passes b

/-! ### Binary labels in messages passed as octets (RFC 6891 section 5)

A binary label is the extended label type 0b000001 (RFC 2673 section 3,
deprecated by RFC 6891 section 5): a name field label whose first octet is
0x41. Finding the labels of a message does not need the message to be
valid. A fault that leaves the rest of the message delimited (an OPT RR
outside the additional section, a second OPT RR, a name over 255 octets,
a pointer to no prior name, RDATA that does not fill RDLENGTH, octets after
the last entry) does not stop the search, so the walk below is not
`decodeWith`, which stops at the first fault. It stops only where the
message no longer says where the next field starts: a label or pointer past
its bound, a label with a reserved or extended type (whose length this
scope does not define), a question or RR fixed part cut short, or RDATA
past the end. Inside one RDATA, a fault in the fixed octets before the
names (`extensionLayout`) ends the search of that RDATA only; the next RR
starts at the end RDLENGTH gives.

A pointer gives the offset of the rest of the name (RFC 1035 4.1.4), and a
receiver that follows it reads labels there, wherever that is: a name field,
the header, or an opaque RDATA tail. So the labels a pointer leads to are
label positions too, and the walk follows every pointer (`pointsToBinaryLabel`),
whether or not its target is a prior name. -/

/- RFC text (verbatim):
RFC 6891 5:
  The first octet in the on-the-wire representation of a DNS label
  specifies the label type; the basic DNS specification [RFC1035]
  dedicates the 2 most significant bits of that octet for this purpose.

  [RFC2671] defined DNS label type 0b01 for use as an indication for
  extended label types.  A specific extended label type was selected by
  the 6 least significant bits of the first octet.  Thus, extended
  label types were indicated by the values 64-127 (0b01xxxxxx) in the
  first octet of the label.

  Extended label types are extremely difficult to deploy due to lack of
  support in clients and intermediate gateways, as described in
  [RFC3363], which moved [RFC2673] to Experimental status; and
  [RFC3364], which describes the pros and cons.  As such, proposals
  that contemplate extended labels SHOULD weigh this deployment cost
  against the possibility of implementing functionality in other ways.

  Finally, implementations MUST NOT generate or pass Binary Labels in
  their communications, as they are now deprecated.

RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.
-/
/-- Whether the name read from `pos` by following labels and pointers
through the whole message (RFC 1035 4.1.4) reaches a binary label, within
`fuel` steps. Each step reads one label or pointer at a position inside the
message, and the next position depends only on the current one. So with
`msg.length` steps the walk reads every position it can reach: until it
repeats a position it reads a new one each step, and after a repeat it only
cycles. A label or pointer past the end of the message, a reserved or
other extended label, or the root octet ends the name without a binary
label. -/
def pointsToBinaryLabel (msg : Bytes) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, pos =>
    if pos < msg.length then
      let b := octet msg pos
      if b = 0 then false
      else if b < 64 then
        if pos + 1 + b ≤ msg.length then pointsToBinaryLabel msg fuel (pos + 1 + b) else false
      else if 192 ≤ b then
        if pos + 2 ≤ msg.length then
          pointsToBinaryLabel msg fuel ((b - 192) * 256 + octet msg (pos + 1))
        else false
      else b == 65
    else false

/- RFC text (verbatim):
RFC 6891 5:
  The first octet in the on-the-wire representation of a DNS label
  specifies the label type; the basic DNS specification [RFC1035]
  dedicates the 2 most significant bits of that octet for this purpose.

  [RFC2671] defined DNS label type 0b01 for use as an indication for
  extended label types.  A specific extended label type was selected by
  the 6 least significant bits of the first octet.  Thus, extended
  label types were indicated by the values 64-127 (0b01xxxxxx) in the
  first octet of the label.

  Extended label types are extremely difficult to deploy due to lack of
  support in clients and intermediate gateways, as described in
  [RFC3363], which moved [RFC2673] to Experimental status; and
  [RFC3364], which describes the pros and cons.  As such, proposals
  that contemplate extended labels SHOULD weigh this deployment cost
  against the possibility of implementing functionality in other ways.

  Finally, implementations MUST NOT generate or pass Binary Labels in
  their communications, as they are now deprecated.

RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.
-/
/-- One name field at `pos` inside `[pos, limit)`: `.ok` is the offset after
the field, `.error true` a binary label at a label position, and
`.error false` a field whose end the octets do not give. A pointer ends the
field whatever its target (RFC 1035 4.1.4), and the name it points to is
read by `pointsToBinaryLabel`. -/
def scanName (msg : Bytes) (limit pos : Nat) : Except Bool Nat :=
  if _h : pos < limit then
    let b := octet msg pos
    if b = 0 then .ok (pos + 1)
    else if b < 64 then
      if pos + 1 + b ≤ limit then scanName msg limit (pos + 1 + b) else .error false
    else if 192 ≤ b then
      if pos + 2 ≤ limit then
        if pointsToBinaryLabel msg msg.length ((b - 192) * 256 + octet msg (pos + 1)) then
          .error true
        else .ok (pos + 2)
      else .error false
    else .error (b == 65)
  else .error false
termination_by limit - pos
decreasing_by omega

/- RFC text (verbatim):
RFC 6891 5:
  The first octet in the on-the-wire representation of a DNS label
  specifies the label type; the basic DNS specification [RFC1035]
  dedicates the 2 most significant bits of that octet for this purpose.

  [RFC2671] defined DNS label type 0b01 for use as an indication for
  extended label types.  A specific extended label type was selected by
  the 6 least significant bits of the first octet.  Thus, extended
  label types were indicated by the values 64-127 (0b01xxxxxx) in the
  first octet of the label.

  Extended label types are extremely difficult to deploy due to lack of
  support in clients and intermediate gateways, as described in
  [RFC3363], which moved [RFC2673] to Experimental status; and
  [RFC3364], which describes the pros and cons.  As such, proposals
  that contemplate extended labels SHOULD weigh this deployment cost
  against the possibility of implementing functionality in other ways.

  Finally, implementations MUST NOT generate or pass Binary Labels in
  their communications, as they are now deprecated.
-/
/-- `count` adjacent name fields from `pos` inside `[pos, limit)`. -/
def scanNames (msg : Bytes) (limit : Nat) : Nat → Nat → Except Bool Nat
  | 0, pos => .ok pos
  | k + 1, pos => do scanNames msg limit k (← scanName msg limit pos)

/- RFC text (verbatim):
RFC 1035 3.3:
  The following RR definitions are expected to occur, at least
  potentially, in all classes.  In particular, NS, SOA, CNAME, and PTR
  will be used in all classes, and have the same format in all classes.
  Because their RDATA format is known, all domain names in the RDATA
  section of these RRs may be compressed.

RFC 3597 4:
  RRs containing compression pointers in the RDATA part cannot be
  treated transparently, as the compression pointers are only
  meaningful within the context of a DNS message.  Transparently
  copying the RDATA into a new DNS message would cause the compression
  pointers to point at the corresponding location in the new message,
  which now contains unrelated data.  This would cause the compressed
  name to be corrupted.

  To avoid such corruption, servers MUST NOT compress domain names
  embedded in the RDATA of types that are class-specific or not well-
  known.  This requirement was stated in [RFC1123] without defining the
  term "well-known"; it is hereby specified that only the RR types
  defined in [RFC1035] are to be considered "well-known".

  The specifications of a few existing RR types have explicitly allowed
  compression contrary to this specification: [RFC2163] specified that
  compression applies to the PX RR, and [RFC2535] allowed compression
  in SIG RRs and NXT RRs records.  Since this specification disallows
  compression in these cases, it is an update to [RFC2163] (section 4)
  and [RFC2535] (sections 4.1.7 and 5.2).

  Receiving servers MUST decompress domain names in RRs of well-known
  type, and SHOULD also decompress RRs of type RP, AFSDB, RT, SIG, PX,
  NXT, NAPTR, and SRV (although the current specification of the SRV RR
  in [RFC2782] prohibits compression, [RFC2052] mandated it, and some
  servers following that earlier specification are still in use).

  Future specifications for new RR types that contain domain names
  within their RDATA MUST NOT allow the use of name compression for
  those names, and SHOULD explicitly state that the embedded domain
  names MUST NOT be compressed.

  As noted in [RFC1123], the owner name of an RR is always eligible for
  compression.
-/
/-- The fixed octets before the name fields of RDATA of format `fmt` at
`[s, e)`, and the number of name fields: the layouts `decodeRData` reads
(RFC 1035 3.3, 3.4) and, for extension formats, `extensionLayout`. -/
def rdataNameLayout (msg : Bytes) (fmt : RDataFormat) (s e : Nat) :
    Except DecodeError (Nat × Nat) :=
  match fmt with
  | .ns | .md | .mf | .cname | .mb | .mg | .mr | .ptr => pure (0, 1)
  | .soa | .minfo => pure (0, 2)
  | .mx => pure (2, 1)
  | .a | .wks | .hinfo | .txt | .null | .aaaa | .unknown => pure (0, 0)
  | fmt => extensionLayout msg fmt s e

/- RFC text (verbatim):
RFC 6891 5:
  The first octet in the on-the-wire representation of a DNS label
  specifies the label type; the basic DNS specification [RFC1035]
  dedicates the 2 most significant bits of that octet for this purpose.

  [RFC2671] defined DNS label type 0b01 for use as an indication for
  extended label types.  A specific extended label type was selected by
  the 6 least significant bits of the first octet.  Thus, extended
  label types were indicated by the values 64-127 (0b01xxxxxx) in the
  first octet of the label.

  Extended label types are extremely difficult to deploy due to lack of
  support in clients and intermediate gateways, as described in
  [RFC3363], which moved [RFC2673] to Experimental status; and
  [RFC3364], which describes the pros and cons.  As such, proposals
  that contemplate extended labels SHOULD weigh this deployment cost
  against the possibility of implementing functionality in other ways.

  Finally, implementations MUST NOT generate or pass Binary Labels in
  their communications, as they are now deprecated.
-/
/-- Search the name fields of RDATA at `[s, e)`. Only a binary label is
reported; any other fault ends the search of this RDATA. -/
def scanRData (msg : Bytes) (fmt : RDataFormat) (s e : Nat) : Except Bool Unit :=
  match rdataNameLayout msg fmt s e with
  | .ok (prefixLen, count) =>
    if s + prefixLen ≤ e then
      match scanNames msg e count (s + prefixLen) with
      | .error true => .error true
      | _ => .ok ()
    else .ok ()
  | .error _ => .ok ()

/- RFC text (verbatim):
RFC 1035 4.1.2:
  The question section is used to carry the "question" in most queries,
  i.e., the parameters that define what is being asked.  The section
  contains QDCOUNT (usually 1) entries, each of the following format:

                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                     QNAME                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QTYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     QCLASS                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  QNAME           a domain name represented as a sequence of labels, where
                  each label consists of a length octet followed by that
                  number of octets.  The domain name terminates with the
                  zero length octet for the null label of the root.  Note
                  that this field may be an odd number of octets; no
                  padding is used.

  QTYPE           a two octet code which specifies the type of the query.
                  The values for this field include all codes valid for a
                  TYPE field, together with some more general codes which
                  can match more than one type of RR.

  QCLASS          a two octet code that specifies the class of the query.
                  For example, the QCLASS field is IN for the Internet.
-/
/-- One question (RFC 1035 4.1.2). -/
def scanQuestion (msg : Bytes) (pos : Nat) : Except Bool Nat := do
  let e ← scanName msg msg.length pos
  if e + 4 > msg.length then throw false
  pure (e + 4)

/- RFC text (verbatim):
RFC 1035 4.1.3:
  The answer, authority, and additional sections all share the same
  format: a variable number of resource records, where the number of
  records is specified in the corresponding count field in the header.
  Each resource record has the following format:
                                      1  1  1  1  1  1
        0  1  2  3  4  5  6  7  8  9  0  1  2  3  4  5
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                                               |
      /                                               /
      /                      NAME                     /
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TYPE                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                     CLASS                     |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                      TTL                      |
      |                                               |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      |                   RDLENGTH                    |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--|
      /                     RDATA                     /
      /                                               /
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  where:

  NAME            a domain name to which this resource record pertains.

  TYPE            two octets containing one of the RR type codes.  This
                  field specifies the meaning of the data in the RDATA
                  field.

  CLASS           two octets which specify the class of the data in the
                  RDATA field.

  TTL             a 32 bit unsigned integer that specifies the time
                  interval (in seconds) that the resource record may be
                  cached before it should be discarded.  Zero values are
                  interpreted to mean that the RR can only be used for the
                  transaction in progress, and should not be cached.

  RDLENGTH        an unsigned 16 bit integer that specifies the length in
                  octets of the RDATA field.

  RDATA           a variable length string of octets that describes the
                  resource.  The format of this information varies
                  according to the TYPE and CLASS of the resource record.
                  For example, the if the TYPE is A and the CLASS is IN,
                  the RDATA field is a 4 octet ARPA Internet address.

RFC 6891 6.1.2:
  An OPT RR has a fixed part and a variable set of options expressed as
  {attribute, value} pairs.  The fixed part holds some DNS metadata,
  and also a small collection of basic extension elements that we
  expect to be so popular that it would be a waste of wire space to
  encode them as {attribute, value} pairs.

  The fixed part of an OPT RR is structured as follows:

      +------------+--------------+------------------------------+
      | Field Name | Field Type   | Description                  |
      +------------+--------------+------------------------------+
      | NAME       | domain name  | MUST be 0 (root domain)      |
      | TYPE       | u_int16_t    | OPT (41)                     |
      | CLASS      | u_int16_t    | requestor's UDP payload size |
      | TTL        | u_int32_t    | extended RCODE and flags     |
      | RDLEN      | u_int16_t    | length of all RDATA          |
      | RDATA      | octet stream | {attribute,value} pairs      |
      +------------+--------------+------------------------------+

                              OPT RR Format
  The variable part of an OPT RR may contain zero or more options in
  the RDATA.  Each option MUST be treated as a bit field.  Each option
  is encoded as:

                 +0 (MSB)                            +1 (LSB)
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   0: |                          OPTION-CODE                          |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   2: |                         OPTION-LENGTH                         |
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+
   4: |                                                               |
      /                          OPTION-DATA                          /
      /                                                               /
      +---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+---+

  OPTION-CODE
     Assigned by the Expert Review process as defined by the DNSEXT
     working group and the IESG.

  OPTION-LENGTH
     Size (in octets) of OPTION-DATA.

  OPTION-DATA
     Varies per OPTION-CODE.  MUST be treated as a bit field.

  The order of appearance of option tuples is not defined.  If one
  option modifies the behaviour of another or multiple options are
  related to one another in some way, they have the same effect
  regardless of ordering in the RDATA wire encoding.

  Any OPTION-CODE values not understood by a responder or requestor
  MUST be ignored.  Specifications of such options might wish to
  include some kind of signaled acknowledgement.  For example, an
  option specification might say that if a responder sees and supports
  option XYZ, it MUST include option XYZ in its response.
-/
/-- One RR or OPT pseudo-RR (RFC 1035 4.1.3; OPT RDATA holds no names,
RFC 6891 6.1.2). -/
def scanRecord (msg : Bytes) (pos : Nat) : Except Bool Nat := do
  let e ← scanName msg msg.length pos
  if e + 10 > msg.length then throw false
  let type := be16 msg e
  let s := e + 10
  let rend := s + be16 msg (e + 8)
  if rend > msg.length then throw false
  if type ≠ RRType.opt then scanRData msg (rdataFormat type (be16 msg (e + 2))) s rend
  pure rend

/- RFC text (verbatim):
RFC 6891 5:
  The first octet in the on-the-wire representation of a DNS label
  specifies the label type; the basic DNS specification [RFC1035]
  dedicates the 2 most significant bits of that octet for this purpose.

  [RFC2671] defined DNS label type 0b01 for use as an indication for
  extended label types.  A specific extended label type was selected by
  the 6 least significant bits of the first octet.  Thus, extended
  label types were indicated by the values 64-127 (0b01xxxxxx) in the
  first octet of the label.

  Extended label types are extremely difficult to deploy due to lack of
  support in clients and intermediate gateways, as described in
  [RFC3363], which moved [RFC2673] to Experimental status; and
  [RFC3364], which describes the pros and cons.  As such, proposals
  that contemplate extended labels SHOULD weigh this deployment cost
  against the possibility of implementing functionality in other ways.

  Finally, implementations MUST NOT generate or pass Binary Labels in
  their communications, as they are now deprecated.

RFC 1035 4.1:
  All communications inside of the domain protocol are carried in a single
  format called a message.  The top level format of message is divided
  into 5 sections (some of which are empty in certain cases) shown below:

      +---------------------+
      |        Header       |
      +---------------------+
      |       Question      | the question for the name server
      +---------------------+
      |        Answer       | RRs answering the question
      +---------------------+
      |      Authority      | RRs pointing toward an authority
      +---------------------+
      |      Additional     | RRs holding additional information
      +---------------------+

  The header section is always present.  The header includes fields that
  specify which of the remaining sections are present, and also specify
  whether the message is a query or a response, a standard query or some
  other opcode, etc.

  The names of the sections after the header are derived from their use in
  standard queries.  The question section contains fields that describe a
  question to a name server.  These fields are a query type (QTYPE), a
  query class (QCLASS), and a query domain name (QNAME).  The last three
  sections have the same format: a possibly empty list of concatenated
  resource records (RRs).  The answer section contains RRs that answer the
  question; the authority section contains RRs that point toward an
  authoritative name server; the additional records section contains RRs
  which relate to the query, but are not strictly answers for the
  question.
-/
def scanEntries (step : Nat → Except Bool Nat) : Nat → Nat → Except Bool Nat
  | 0, pos => .ok pos
  | k + 1, pos => do scanEntries step k (← step pos)

/- RFC text (verbatim):
RFC 6891 5:
  The first octet in the on-the-wire representation of a DNS label
  specifies the label type; the basic DNS specification [RFC1035]
  dedicates the 2 most significant bits of that octet for this purpose.

  [RFC2671] defined DNS label type 0b01 for use as an indication for
  extended label types.  A specific extended label type was selected by
  the 6 least significant bits of the first octet.  Thus, extended
  label types were indicated by the values 64-127 (0b01xxxxxx) in the
  first octet of the label.

  Extended label types are extremely difficult to deploy due to lack of
  support in clients and intermediate gateways, as described in
  [RFC3363], which moved [RFC2673] to Experimental status; and
  [RFC3364], which describes the pros and cons.  As such, proposals
  that contemplate extended labels SHOULD weigh this deployment cost
  against the possibility of implementing functionality in other ways.

  Finally, implementations MUST NOT generate or pass Binary Labels in
  their communications, as they are now deprecated.

RFC 1035 4.1:
  All communications inside of the domain protocol are carried in a single
  format called a message.  The top level format of message is divided
  into 5 sections (some of which are empty in certain cases) shown below:

      +---------------------+
      |        Header       |
      +---------------------+
      |       Question      | the question for the name server
      +---------------------+
      |        Answer       | RRs answering the question
      +---------------------+
      |      Authority      | RRs pointing toward an authority
      +---------------------+
      |      Additional     | RRs holding additional information
      +---------------------+

  The header section is always present.  The header includes fields that
  specify which of the remaining sections are present, and also specify
  whether the message is a query or a response, a standard query or some
  other opcode, etc.

  The names of the sections after the header are derived from their use in
  standard queries.  The question section contains fields that describe a
  question to a name server.  These fields are a query type (QTYPE), a
  query class (QCLASS), and a query domain name (QNAME).  The last three
  sections have the same format: a possibly empty list of concatenated
  resource records (RRs).  The answer section contains RRs that answer the
  question; the authority section contains RRs that point toward an
  authoritative name server; the additional records section contains RRs
  which relate to the query, but are not strictly answers for the
  question.
-/
/-- Whether the message structure places a binary label: the header, then
QDCOUNT questions and ANCOUNT + NSCOUNT + ARCOUNT records (RFC 1035 4.1). -/
def placesBinaryLabel (msg : Bytes) : Bool :=
  let walk : Except Bool Nat := do
    if msg.length < 12 then throw false
    let p ← scanEntries (scanQuestion msg) (be16 msg 4) 12
    scanEntries (scanRecord msg) (be16 msg 6 + be16 msg 8 + be16 msg 10) p
  match walk with
  | .error true => true
  | _ => false

/- RFC text (verbatim):
RFC 6891 5:
  Finally, implementations MUST NOT generate or pass Binary Labels in
  their communications, as they are now deprecated.
-/
/-- RFC 6891 section 5: implementations "MUST NOT generate or pass Binary
Labels in their communications" as they are now deprecated. This is the rule for an agent that passes
DNS messages on as octets without decoding them, such as a middlebox that
only forwards queries to a recursive resolver: `passes b` says it passes
`b` on. It passes no message whose structure places a binary label
(`placesBinaryLabel`), valid or not, in a name field or in a name a
pointer leads to. No valid message places one
(`placesBinaryLabel_eq_false_of_valid`), so this rule and
`MiddleboxUdpLimit` hold together. The MUST names binary labels only;
other extended label types (0x40, 0x42-0x7F) get no MUST in section 5, so
this rule lets a forwarder pass them. Agents that decode pass on no
extended label at all, since `readLabels` rejects every one: no extended
label type is defined for use, so a decoder cannot find where such a label
ends. -/
def ForwarderNoBinaryLabels (passes : Bytes → Prop) : Prop :=
  ∀ b, passes b → placesBinaryLabel b = false

/-! ### No valid message places a binary label

Decoding (either profile) and `placesBinaryLabel` read the same name fields:
every name field `decodeWith` decodes, `scanName` steps over to the same
end. A pointer that decodes targets a table entry, and every table entry is
a position some earlier name field read without an extended label, so
following the pointer through the message (`pointsToBinaryLabel`) finds no
binary label either. -/

/- RFC text (verbatim):
RFC 1035 4.1.4:
  In order to reduce the size of messages, the domain system utilizes a
  compression scheme which eliminates the repetition of domain names in a
  message.  In this scheme, an entire domain name or a list of labels at
  the end of a domain name is replaced with a pointer to a prior occurance
  of the same name.

  The pointer takes the form of a two octet sequence:

      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      | 1  1|                OFFSET                   |
      +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The first two bits are ones.  This allows a pointer to be distinguished
  from a label, since the label must begin with two zero bits because
  labels are restricted to 63 octets or less.  (The 10 and 01 combinations
  are reserved for future use.)  The OFFSET field specifies an offset from
  the start of the message (i.e., the first octet of the ID field in the
  domain header).  A zero offset specifies the first byte of the ID field,
  etc.

  The compression scheme allows a domain name in a message to be
  represented as either:

     - a sequence of labels ending in a zero octet

     - a pointer

     - a sequence of labels ending with a pointer

  Pointers can only be used for occurances of a domain name where the
  format is not class specific.  If this were not the case, a name server
  or resolver would be required to know the format of all RRs it handled.
  As yet, there are no such cases, but they may occur in future RDATA
  formats.

  If a domain name is contained in a part of the message subject to a
  length field (such as the RDATA section of an RR), and compression is
  used, the length of the compressed name is used in the length
  calculation, rather than the length of the expanded name.

  Programs are free to avoid using pointers in messages they generate,
  although this will reduce datagram capacity, and may cause truncation.
  However all programs are required to understand arriving messages that
  contain pointers.

  For example, a datagram might need to use the domain names F.ISI.ARPA,
  FOO.F.ISI.ARPA, ARPA, and the root.  Ignoring the other fields of the
  message, these domain names might be represented as:

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      20 |           1           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      22 |           3           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      24 |           S           |           I           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      26 |           4           |           A           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      28 |           R           |           P           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      30 |           A           |           0           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      40 |           3           |           F           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      42 |           O           |           O           |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      44 | 1  1|                20                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      64 | 1  1|                26                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
      92 |           0           |                       |
         +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

  The domain name for F.ISI.ARPA is shown at offset 20.  The domain name
  FOO.F.ISI.ARPA is shown at offset 40; this definition uses a pointer to
  concatenate a label for FOO to the previously defined F.ISI.ARPA.  The
  domain name ARPA is defined at offset 64 using a pointer to the ARPA
  component of the name F.ISI.ARPA at 20; note that this pointer relies on
  ARPA being the last label in the string at 20.  The root domain name is
  defined by a single octet of zeros at 92; the root domain name has no
  labels.
-/
/-- No name read from a table entry's offset reaches a binary label. -/
private def TableClean (msg : Bytes) (tbl : Table) : Prop :=
  ∀ p n, (p, n) ∈ tbl → ∀ fuel, pointsToBinaryLabel msg fuel p = false

private theorem mem_of_lookup {a : Nat} {t : Name} : ∀ {tbl : Table},
    tbl.lookup a = some t → (a, t) ∈ tbl
  | [], h => by simp [List.lookup] at h
  | (k, v) :: rest, h => by
    by_cases hk : a = k
    · subst hk
      simp [List.lookup] at h
      subst h
      exact List.mem_cons_self
    · have hk' : (a == k) = false := by simp [hk]
      have : List.lookup a rest = some t := by
        simpa [List.lookup, hk'] using h
      exact List.mem_cons_of_mem _ (mem_of_lookup this)

/-- A name field that `readLabels` reads ends where `scanName` ends it, and no
name read from its start, its labels or its terminator reaches a binary
label. -/
private theorem readLabels_clean (msg : Bytes) (tbl : Table) (htbl : TableClean msg tbl)
    (limit : Nat) (hlim : limit ≤ msg.length) (pos : Nat) :
    ∀ ls tpos tail e, readLabels msg tbl limit pos = .ok (ls, tpos, tail, e) →
      scanName msg limit pos = .ok e ∧
      (∀ fuel, pointsToBinaryLabel msg fuel pos = false) ∧
      (∀ p l, (p, l) ∈ ls → ∀ fuel, pointsToBinaryLabel msg fuel p = false) ∧
      (∀ fuel, pointsToBinaryLabel msg fuel tpos = false) := by
  intro ls tpos tail e h
  rw [readLabels] at h
  split at h
  case isFalse => cases h
  case isTrue hp =>
  have hpl : pos < msg.length := by omega
  dsimp only at h
  split at h
  case isTrue h0 =>
    cases h
    have hc : ∀ fuel, pointsToBinaryLabel msg fuel pos = false := by
      intro fuel
      cases fuel with
      | zero => rfl
      | succ k => rw [pointsToBinaryLabel]; simp [hpl, h0]
    exact ⟨by rw [scanName]; simp [hp, h0], hc, by simp, hc⟩
  case isFalse h0 =>
  split at h
  case isTrue h64 =>
    split at h
    case isFalse => cases h
    case isTrue hfit =>
    split at h
    case h_2 => cases h
    case h_1 ls' tpos' tail' e' hrec =>
    cases h
    obtain ⟨hs, hnext, hls, ht⟩ :=
      readLabels_clean msg tbl htbl limit hlim (pos + 1 + octet msg pos) ls' tpos tail e hrec
    have hc : ∀ fuel, pointsToBinaryLabel msg fuel pos = false := by
      intro fuel
      cases fuel with
      | zero => rfl
      | succ k =>
        rw [pointsToBinaryLabel]
        have hfl : pos + 1 + octet msg pos ≤ msg.length := by omega
        simp [hpl, h0, h64, hfl, hnext]
    refine ⟨?_, hc, ?_, ht⟩
    · rw [scanName]; simp [hp, h0, h64, hfit, hs]
    · intro p l hmem fuel
      simp only [List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩ | hmem
      · exact hc fuel
      · exact hls p l hmem fuel
  case isFalse h64 =>
  split at h
  case isTrue h192 =>
    split at h
    case isFalse => cases h
    case isTrue hfit =>
    split at h
    case h_2 => cases h
    case h_1 tl hlook =>
    cases h
    have hclean := htbl _ _ (mem_of_lookup hlook)
    have hc : ∀ fuel, pointsToBinaryLabel msg fuel pos = false := by
      intro fuel
      cases fuel with
      | zero => rfl
      | succ k =>
        rw [pointsToBinaryLabel]
        have hfl : pos + 2 ≤ msg.length := by omega
        simp [hpl, h0, h64, h192, hfl, hclean]
    exact ⟨by rw [scanName]; simp [hp, h0, h64, h192, hfit, hclean], hc, by simp, hc⟩
  case isFalse h192 =>
  split at h <;> cases h
termination_by limit - pos
decreasing_by omega


private theorem tableClean_append {msg : Bytes} {a b : Table} (ha : TableClean msg a)
    (hb : TableClean msg b) : TableClean msg (a ++ b) := by
  intro p n hmem
  rcases List.mem_append.mp hmem with h | h
  · exact ha p n h
  · exact hb p n h

private theorem mem_suffixEntries {p : Nat} {n : Name} : ∀ {ls : List (Nat × Label)} {tail : Name},
    (p, n) ∈ suffixEntries ls tail → ∃ l, (p, l) ∈ ls
  | [], _, h => by simp [suffixEntries] at h
  | (q, l) :: rest, tail, h => by
    simp only [suffixEntries, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | h
    · exact ⟨l, List.mem_cons_self⟩
    · obtain ⟨l', hl'⟩ := mem_suffixEntries h
      exact ⟨l', List.mem_cons_of_mem _ hl'⟩

private theorem decodeName_clean {msg : Bytes} {tbl : Table} (htbl : TableClean msg tbl)
    {limit : Nat} (hlim : limit ≤ msg.length) {pos : Nat} {n : Name} {e : Nat} {tbl' : Table}
    (h : decodeName msg tbl limit pos = .ok (n, e, tbl')) :
    scanName msg limit pos = .ok e ∧ TableClean msg tbl' := by
  unfold decodeName at h
  cases hr : readLabels msg tbl limit pos with
  | error err => simp [hr, bind, Except.bind] at h
  | ok v =>
    obtain ⟨ls, tpos, tail, e'⟩ := v
    simp only [hr, bind, Except.bind] at h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, rfl⟩ := h
      obtain ⟨hs, _, hls, ht⟩ := readLabels_clean msg tbl htbl limit hlim pos ls tpos tail e' hr
      refine ⟨hs, ?_⟩
      intro p m hmem
      rcases List.mem_append.mp hmem with hm | hm
      · obtain ⟨l, hl⟩ := mem_suffixEntries hm
        exact hls p l hl
      · simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | hm
        · exact ht
        · exact htbl p m hm

private theorem decodeRDataNames_clean {msg : Bytes} {compressed : Bool} {e : Nat}
    (hlim : e ≤ msg.length) : ∀ (k p : Nat) (tbl : Table) {ns : List Name} {p' : Nat}
    {tbl' : Table}, TableClean msg tbl →
    decodeRDataNames msg compressed e k p tbl = .ok (ns, p', tbl') →
    scanNames msg e k p = .ok p' ∧ TableClean msg tbl'
  | 0, p, tbl, ns, p', tbl', htbl, h => by
    simp only [decodeRDataNames, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    exact ⟨rfl, htbl⟩
  | k + 1, p, tbl, ns, p', tbl', htbl, h => by
    simp only [decodeRDataNames, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i v hn
      obtain ⟨n, q, entries⟩ := v
      have hlook : TableClean msg (if compressed then tbl else []) := by
        split
        · exact htbl
        · intro _ _ hm; cases hm
      obtain ⟨hs, hent⟩ := decodeName_clean hlook hlim hn
      have hnext : TableClean msg (if compressed then entries else entries ++ tbl) := by
        split
        · exact hent
        · exact tableClean_append hent htbl
      split at h
      · cases h
      · rename_i w hrest
        obtain ⟨ns', q', tbl''⟩ := w
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        obtain ⟨hs', hc⟩ := decodeRDataNames_clean hlim k q _ hnext hrest
        refine ⟨?_, hc⟩
        simp only [scanNames, bind, Except.bind, hs, hs']


private theorem decodeExtension_clean {msg : Bytes} {legacy : Bool} {tbl : Table}
    (htbl : TableClean msg tbl) {fmt : RDataFormat} {s e : Nat} (hlim : e ≤ msg.length)
    {rd : RData} {tbl' : Table} (h : decodeExtension msg legacy tbl fmt s e = .ok (rd, tbl')) :
    ∃ prefixLen count p, extensionLayout msg fmt s e = .ok (prefixLen, count) ∧
      s + prefixLen ≤ e ∧ scanNames msg e count (s + prefixLen) = .ok p ∧
      TableClean msg tbl' := by
  unfold decodeExtension at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hl
    obtain ⟨prefixLen, count⟩ := v
    split at h
    · cases h
    · rename_i hfit
      split at h
      · cases h
      · rename_i w hn
        obtain ⟨names, p, tbl''⟩ := w
        obtain ⟨hs, hc⟩ := decodeRDataNames_clean hlim count _ tbl htbl hn
        have htail : tbl' = tbl'' := by
          revert h
          split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
            expectEnd] <;> (repeat' split) <;> simp_all
        subst htail
        exact ⟨prefixLen, count, p, hl, by omega, hs, hc⟩


private theorem scanNames_one {msg : Bytes} {e s q : Nat} (h : scanName msg e s = .ok q) :
    scanNames msg e 1 s = .ok q := by
  simp only [scanNames, bind, Except.bind, h]

private theorem decodeRData_clean {msg : Bytes} {opq : Bool} {tbl : Table}
    (htbl : TableClean msg tbl) {fmt : RDataFormat} {s e : Nat} (hlim : e ≤ msg.length)
    {rd : RData} {tbl' : Table} (h : decodeRData msg opq tbl fmt s e = .ok (rd, tbl')) :
    scanRData msg fmt s e = .ok () ∧ TableClean msg tbl' := by
  suffices key : ∃ pl c p, rdataNameLayout msg fmt s e = .ok (pl, c) ∧
      (s + pl ≤ e → scanNames msg e c (s + pl) = .ok p) ∧ TableClean msg tbl' by
    obtain ⟨pl, c, p, hl, hs, hc⟩ := key
    refine ⟨?_, hc⟩
    unfold scanRData
    rw [hl]
    by_cases hf : s + pl ≤ e
    · simp [hf, hs hf]
    · simp [hf]
  -- One name field filling the RDATA.
  have one : ∀ {mk : Name → RData},
      (do
        let (n, p, tbl) ← decodeName msg tbl e s
        expectEnd p e
        pure (mk n, tbl) : Except DecodeError (RData × Table)) = .ok (rd, tbl') →
      ∃ p, scanNames msg e 1 (s + 0) = .ok p ∧ TableClean msg tbl' := by
    intro mk hd
    cases hn : decodeName msg tbl e s with
    | error err => simp [hn, bind, Except.bind] at hd
    | ok v =>
      obtain ⟨n, p, t⟩ := v
      obtain ⟨hs, hc⟩ := decodeName_clean htbl hlim hn
      cases hx : expectEnd p e with
      | error err => simp [hn, hx, bind, Except.bind] at hd
      | ok u =>
        simp only [hn, hx, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hd
        obtain ⟨_, rfl⟩ := hd
        exact ⟨p, scanNames_one hs, hc⟩
  -- No name field: the table is unchanged.
  have none : tbl' = tbl → ∃ p, (s + 0 ≤ e → scanNames msg e 0 (s + 0) = .ok p) ∧
      TableClean msg tbl' := by
    intro ht
    subst ht
    exact ⟨s + 0, fun _ => rfl, htbl⟩
  cases fmt
  all_goals simp only [decodeRData] at h
  case ns | md | mf | cname | mb | mg | mr | ptr =>
    obtain ⟨p, hs, hc⟩ := one h
    exact ⟨0, 1, p, rfl, fun _ => hs, hc⟩
  case soa | minfo =>
    cases hn : decodeName msg tbl e s with
    | error err => simp [hn, bind, Except.bind] at h
    | ok v =>
      obtain ⟨n1, p1, t1⟩ := v
      obtain ⟨hs1, hc1⟩ := decodeName_clean htbl hlim hn
      cases hn2 : decodeName msg t1 e p1 with
      | error err => simp [hn, hn2, bind, Except.bind] at h
      | ok w =>
        obtain ⟨n2, p2, t2⟩ := w
        obtain ⟨hs2, hc2⟩ := decodeName_clean hc1 hlim hn2
        have ht : t2 = tbl' := by
          revert h
          simp only [hn, hn2, bind, Except.bind]
          split <;> simp_all [pure, Except.pure]
        subst ht
        exact ⟨0, 2, p2, rfl, fun _ => by simp [scanNames, bind, Except.bind, hs1, hs2], hc2⟩
  case mx =>
    by_cases hg : s + 2 > e
    · simp [hg, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · cases hn : decodeName msg tbl e (s + 2) with
      | error err => simp [hg, hn, bind, Except.bind] at h
      | ok v =>
        obtain ⟨n, p, t⟩ := v
        obtain ⟨hs, hc⟩ := decodeName_clean htbl hlim hn
        have ht : t = tbl' := by
          revert h
          simp only [hg, hn, bind, Except.bind, ↓reduceIte]
          split <;> simp_all [pure, Except.pure]
        subst ht
        exact ⟨2, 1, p, rfl, fun _ => scanNames_one hs, hc⟩
  case a | hinfo | txt | wks | aaaa | null | unknown =>
    obtain ⟨p, hs, hc⟩ := none (by
      revert h
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
        expectEnd]
      repeat' split
      all_goals simp_all)
    exact ⟨0, 0, p, rfl, hs, hc⟩
  all_goals
    obtain ⟨pl, c, p, hl, _, hs, hc⟩ := decodeExtension_clean htbl hlim h
    exact ⟨pl, c, p, hl, fun _ => hs, hc⟩


private theorem decodeQuestion_clean {msg : Bytes} {tbl : Table} (htbl : TableClean msg tbl)
    {pos : Nat} {q : Question} {p : Nat} {tbl' : Table}
    (h : decodeQuestion msg tbl pos = .ok (q, p, tbl')) :
    scanQuestion msg pos = .ok p ∧ TableClean msg tbl' := by
  cases hn : decodeName msg tbl msg.length pos with
  | error err => simp [decodeQuestion, hn, bind, Except.bind] at h
  | ok v =>
    obtain ⟨n, e, t⟩ := v
    obtain ⟨hs, hc⟩ := decodeName_clean htbl (Nat.le_refl _) hn
    by_cases hq : e + 4 > msg.length
    · simp [decodeQuestion, hn, hq, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at h
    · simp only [decodeQuestion, hn, hq, bind, Except.bind, pure, Except.pure] at h
      simp at h
      obtain ⟨_, rfl, rfl⟩ := h
      refine ⟨?_, hc⟩
      simp [scanQuestion, hs, hq, bind, Except.bind, pure, Except.pure]

private theorem decodeQuestions_clean {msg : Bytes} : ∀ (k : Nat) {tbl : Table} {pos : Nat}
    {qs : List Question} {p : Nat} {tbl' : Table}, TableClean msg tbl →
    decodeQuestions msg k tbl pos = .ok (qs, p, tbl') →
    scanEntries (scanQuestion msg) k pos = .ok p ∧ TableClean msg tbl'
  | 0, tbl, pos, qs, p, tbl', htbl, h => by
    simp only [decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    exact ⟨rfl, htbl⟩
  | k + 1, tbl, pos, qs, p, tbl', htbl, h => by
    cases hq : decodeQuestion msg tbl pos with
    | error err => simp [decodeQuestions, hq, bind, Except.bind] at h
    | ok v =>
      obtain ⟨q, p1, t1⟩ := v
      obtain ⟨hs1, hc1⟩ := decodeQuestion_clean htbl hq
      cases hr : decodeQuestions msg k t1 p1 with
      | error err => simp [decodeQuestions, hq, hr, bind, Except.bind] at h
      | ok w =>
        obtain ⟨qs', p2, t2⟩ := w
        obtain ⟨hs2, hc2⟩ := decodeQuestions_clean k hc1 hr
        simp only [decodeQuestions, hq, hr, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        exact ⟨by simp [scanEntries, bind, Except.bind, hs1, hs2], hc2⟩

private theorem decodeRecord_clean {msg : Bytes} {opq : Bool} {tbl : Table}
    (htbl : TableClean msg tbl) {pos : Nat} {r : AdditionalRecord} {p : Nat} {tbl' : Table}
    (h : decodeRecord msg opq tbl pos = .ok (r, p, tbl')) :
    scanRecord msg pos = .ok p ∧ TableClean msg tbl' := by
  cases hn : decodeName msg tbl msg.length pos with
  | error err => simp [decodeRecord, hn, bind, Except.bind] at h
  | ok v =>
    obtain ⟨n, e, t⟩ := v
    obtain ⟨hs, hc⟩ := decodeName_clean htbl (Nat.le_refl _) hn
    by_cases hf : e + 10 > msg.length
    · simp [decodeRecord, hn, hf, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at h
    by_cases he : e + 10 + be16 msg (e + 8) > msg.length
    · simp [decodeRecord, hn, hf, he, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at h
    by_cases ho : be16 msg e = RRType.opt
    · have ht : t = tbl' ∧ p = e + 10 + be16 msg (e + 8) := by
        revert h
        simp only [decodeRecord, hn, hf, he, ho, bind, Except.bind, ↓reduceIte]
        repeat' split
        all_goals simp_all [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
      obtain ⟨rfl, rfl⟩ := ht
      refine ⟨?_, hc⟩
      simp [scanRecord, hs, hf, he, ho, bind, Except.bind, pure, Except.pure]
    · cases hd : decodeRData msg opq t (rdataFormat (be16 msg e) (be16 msg (e + 2)))
          (e + 10) (e + 10 + be16 msg (e + 8)) with
      | error err =>
        simp [decodeRecord, hn, hf, he, ho, hd, bind, Except.bind] at h
      | ok w =>
        obtain ⟨rd, t2⟩ := w
        obtain ⟨hsr, hc2⟩ := decodeRData_clean hc (by omega) hd
        simp only [decodeRecord, hn, hf, he, ho, hd, bind, Except.bind, pure, Except.pure,
          ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        refine ⟨?_, hc2⟩
        simp [scanRecord, hs, hf, he, ho, hsr, bind, Except.bind, pure, Except.pure]

private theorem decodeRecords_clean {msg : Bytes} {opq : Bool} : ∀ (k : Nat) {tbl : Table}
    {pos : Nat} {rs : List AdditionalRecord} {p : Nat} {tbl' : Table}, TableClean msg tbl →
    decodeRecords msg opq k tbl pos = .ok (rs, p, tbl') →
    scanEntries (scanRecord msg) k pos = .ok p ∧ TableClean msg tbl'
  | 0, tbl, pos, rs, p, tbl', htbl, h => by
    simp only [decodeRecords, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    exact ⟨rfl, htbl⟩
  | k + 1, tbl, pos, rs, p, tbl', htbl, h => by
    cases hq : decodeRecord msg opq tbl pos with
    | error err => simp [decodeRecords, hq, bind, Except.bind] at h
    | ok v =>
      obtain ⟨r, p1, t1⟩ := v
      obtain ⟨hs1, hc1⟩ := decodeRecord_clean htbl hq
      cases hr : decodeRecords msg opq k t1 p1 with
      | error err => simp [decodeRecords, hq, hr, bind, Except.bind] at h
      | ok w =>
        obtain ⟨rs', p2, t2⟩ := w
        obtain ⟨hs2, hc2⟩ := decodeRecords_clean k hc1 hr
        simp only [decodeRecords, hq, hr, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        exact ⟨by simp [scanEntries, bind, Except.bind, hs1, hs2], hc2⟩

private theorem scanEntries_add (step : Nat → Except Bool Nat) (b : Nat) :
    ∀ (a pos : Nat), scanEntries step (a + b) pos =
      (scanEntries step a pos >>= scanEntries step b)
  | 0, pos => by simp [scanEntries, bind, Except.bind]
  | a + 1, pos => by
    rw [Nat.add_right_comm, scanEntries, scanEntries]
    cases step pos with
    | error err => rfl
    | ok q => exact scanEntries_add step b a q

/-- A message that decodes in either profile places no binary label. -/
theorem placesBinaryLabel_eq_false_of_decodeWith {opq : Bool} {msg : Bytes} {m : Message}
    (h : decodeWith opq msg = .ok m) : placesBinaryLabel msg = false := by
  have h0 : TableClean msg [] := fun _ _ hm => by cases hm
  unfold decodeWith at h
  by_cases hl : msg.length < 12
  · simp [hl, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [hl, ↓reduceIte, bind, Except.bind] at h
  split at h
  · cases h
  rename_i v1 hq
  obtain ⟨qs, p1, t1⟩ := v1
  obtain ⟨hs1, hc1⟩ := decodeQuestions_clean _ h0 hq
  split at h
  · cases h
  rename_i v2 ha
  obtain ⟨an, p2, t2⟩ := v2
  obtain ⟨hs2, hc2⟩ := decodeRecords_clean _ hc1 ha
  split at h
  · cases h
  split at h
  · cases h
  rename_i v3 hn
  obtain ⟨ns, p3, t3⟩ := v3
  obtain ⟨hs3, hc3⟩ := decodeRecords_clean _ hc2 hn
  split at h
  · cases h
  split at h
  · cases h
  rename_i v4 hr
  obtain ⟨ar, p4, t4⟩ := v4
  obtain ⟨hs4, _⟩ := decodeRecords_clean _ hc3 hr
  unfold placesBinaryLabel
  simp only [hl, ↓reduceIte, bind, Except.bind, hs1, scanEntries_add, hs2,
    hs3, hs4]

/-- RFC 6891 section 5 and 6.2.6 together: no valid message places a binary
label, so a forwarder may pass every valid message, as `MiddleboxUdpLimit`
requires, and still meet `ForwarderNoBinaryLabels`. -/
theorem placesBinaryLabel_eq_false_of_valid {msg : Bytes} (h : Valid msg) :
    placesBinaryLabel msg = false := by
  obtain ⟨m, hm⟩ := h
  exact placesBinaryLabel_eq_false_of_decodeWith hm

/- RFC text (verbatim):
RFC 3597 3:
  To enable new RR types to be deployed without server changes, name
  servers and resolvers MUST handle RRs of unknown type transparently.
  That is, they must treat the RDATA section of such RRs as
  unstructured binary data, storing and transmitting it without change
  [RFC1123].

RFC 3597 3:
  To ensure the correct operation of equality comparison (section 6)
  and of the DNSSEC canonical form (section 7) when an RR type is known
  to some but not all of the servers involved, servers MUST also
  exactly preserve the RDATA of RRs of known type, except for changes
  due to compression or decompression where allowed by section 4 of
  this memo.  In particular, the character case of domain names that
  are not subject to compression MUST be preserved.
-/
/-- RFC 3597 3: "name servers and resolvers MUST handle RRs of unknown type
transparently. That is, they must treat the RDATA section of such RRs as
unstructured binary data, storing and transmitting it without change", and
"servers MUST also exactly preserve the RDATA of RRs of known type, except
for changes due to compression or decompression where allowed by section
4 of this memo. In particular, the character case of domain names that are
not subject to compression MUST be preserved." `src` is an RR the agent
received or holds (a zone, its cache), and `out` the RR it stores or supplies to the encoder
for it. The RDATA is the same: for an unknown format the same octets, for a
known format the same decoded value, names with their case unchanged
(the encoder separately permits case loss caused by actual pointer use,
`Encodes`, while retaining literal label bytes). RFC 3597 4 explains that copied RDATA that held compression
pointers is corrupt in the new message; that is why 3597 4 forbids senders
to compress names in such RDATA (`Encodes`), while this rule still requires
the copy. -/
def RDataTransparent (src out : RR) : Prop := out.rdata = src.rdata

/-! ## Caches (RFC 1035 3.2.1, 4.1.3; RFC 2181 5, 5.3.1, 5.4, 5.4.1, 8)

A cache is a list of entries, each an RR with its trustworthiness, whether
it may be returned as an answer to a query, and the time it expires. Only
RRs can be cached: OPT is not an RR here (`Storable`). Time is a count of
seconds, the unit of the TTL (RFC 1035 4.1.3). -/

/- RFC text (verbatim):
RFC 2181 5.4.1:
  The accuracy of data available is assumed from its source.
  Trustworthiness shall be, in order from most to least:
-/
/-- RFC 2181 5.4.1: "Trustworthiness shall be, in order from most to
least" these levels (the last one groups three kinds of data the RFC lists
together). `rank` orders them. -/
inductive Trust where
  /-- Data from a primary zone file, other than glue. -/
  | primaryZone
  /-- Data from a zone transfer, other than glue. -/
  | zoneTransfer
  /-- The authoritative data included in the answer section of an
  authoritative reply. -/
  | authAnswer
  /-- Data from the authority section of an authoritative answer. -/
  | authAuthority
  /-- Glue from a primary zone, or glue from a zone transfer. -/
  | glue
  /-- Data from the answer section of a non-authoritative answer, and
  non-authoritative data from the answer section of authoritative answers. -/
  | nonAuthAnswer
  /-- Additional information from an authoritative answer, data from the
  authority section of a non-authoritative answer, additional information
  from non-authoritative answers. -/
  | least
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2181 5.4.1:
  When considering whether to accept an RRSet in a reply, or retain an
  RRSet already in its cache instead, a server should consider the
  relative likely trustworthiness of the various data.  An
  authoritative answer from a reply should replace cached data that had
  been obtained from additional information in an earlier reply.
  However additional information from a reply will be ignored if the
  cache contains data from an authoritative answer or a zone file.

  The accuracy of data available is assumed from its source.
  Trustworthiness shall be, in order from most to least:

    + Data from a primary zone file, other than glue data,
    + Data from a zone transfer, other than glue,
    + The authoritative data included in the answer section of an
      authoritative reply.
    + Data from the authority section of an authoritative answer,
    + Glue from a primary zone, or glue from a zone transfer,
    + Data from the answer section of a non-authoritative answer, and
      non-authoritative data from the answer section of authoritative
      answers,
    + Additional information from an authoritative answer,
      Data from the authority section of a non-authoritative answer,
      Additional information from non-authoritative answers.

  Note that the answer section of an authoritative answer normally
  contains only authoritative data.  However when the name sought is an
  alias (see section 10.1.1) only the record describing that alias is
  necessarily authoritative.  Clients should assume that other records
  may have come from the server's cache.  Where authoritative answers
  are required, the client should query again, using the canonical name
  associated with the alias.

  Unauthenticated RRs received and cached from the least trustworthy of
  those groupings, that is data from the additional data section, and
  data from the authority section of a non-authoritative answer, should
  not be cached in such a way that they would ever be returned as
  answers to a received query.  They may be returned as additional
  information where appropriate.  Ignoring this would allow the
  trustworthiness of relatively untrustworthy data to be increased
  without cause or excuse.

  When DNS security [RFC2065] is in use, and an authenticated reply has
  been received and verified, the data thus authenticated shall be
  considered more trustworthy than unauthenticated data of the same
  type.  Note that throughout this document, "authoritative" means a
  reply with the AA bit set.  DNSSEC uses trusted chains of SIG and KEY
  records to determine the authenticity of data, the AA bit is almost
  irrelevant.  However DNSSEC aware servers must still correctly set
  the AA bit in responses to enable correct operation with servers that
  are not security aware (almost all currently).

  Note that, glue excluded, it is impossible for data from two
  correctly configured primary zone files, two correctly configured
  secondary zones (data from zone transfers) or data from correctly
  configured primary and secondary zones to ever conflict.  Where glue
  for the same name exists in multiple zones, and differs in value, the
  nameserver should select data from a primary zone file in preference
  to secondary, but otherwise may choose any single set of such data.
  Choosing that which appears to come from a source nearer the
  authoritative data source may make sense where that can be
  determined.  Choosing primary data over secondary allows the source
  of incorrect glue data to be discovered more readily, when a problem
  with such data exists.  Where a server can detect from two zone files
  that one or more are incorrectly configured, so as to create
  conflicts, it should refuse to load the zones determined to be
  erroneous, and issue suitable diagnostics.

  "Glue" above includes any record in a zone file that is not properly
  part of that zone, including nameserver records of delegated sub-
  zones (NS records), address records that accompany those NS records
  (A, AAAA, etc), and any other stray data that might appear.
-/
def Trust.rank : Trust → Nat
  | .primaryZone => 6
  | .zoneTransfer => 5
  | .authAnswer => 4
  | .authAuthority => 3
  | .glue => 2
  | .nonAuthAnswer => 1
  | .least => 0

/- RFC text (verbatim):
RFC 1035 4.1.3:
  TTL             a 32 bit unsigned integer that specifies the time
                  interval (in seconds) that the resource record may be
                  cached before it should be discarded.  Zero values are
                  interpreted to mean that the RR can only be used for the
                  transaction in progress, and should not be cached.
-/
structure CacheEntry where
  /-- The RR. Its TTL field is not used in the cache: `expires` holds the
  lifetime. -/
  rr : RR
  trust : Trust
  /-- Whether the entry may be returned as an answer to a received query. -/
  answerable : Bool
  /-- The time the entry was cached plus the TTL it was cached with: "the
  time interval (in seconds) that the resource record may be cached before
  it should be discarded" (RFC 1035 4.1.3). -/
  expires : Nat

/- RFC text (verbatim):
RFC 2181 5.4.1:
  When DNS security [RFC2065] is in use, and an authenticated reply has
  been received and verified, the data thus authenticated shall be
  considered more trustworthy than unauthenticated data of the same
  type.  Note that throughout this document, "authoritative" means a
  reply with the AA bit set.  DNSSEC uses trusted chains of SIG and KEY
  records to determine the authenticity of data, the AA bit is almost
  irrelevant.  However DNSSEC aware servers must still correctly set
  the AA bit in responses to enable correct operation with servers that
  are not security aware (almost all currently).

RFC 2181 5.4.1:
  Note that the answer section of an authoritative answer normally
  contains only authoritative data.  However when the name sought is an
  alias (see section 10.1.1) only the record describing that alias is
  necessarily authoritative.  Clients should assume that other records
  may have come from the server's cache.  Where authoritative answers
  are required, the client should query again, using the canonical name
  associated with the alias.
-/
/-- The RRs of a response with the trustworthiness of where each sits
(RFC 2181 5.4.1). "Throughout this document, "authoritative" means a reply
with the AA bit set"; within the answer section only the data AA covers is
authoritative (`AaCovers`; 5.4.1: "when the name sought is an alias ... only
the record describing that alias is necessarily authoritative"). -/
noncomputable def Message.ranked (m : Message) : List (RR × Trust) :=
  open Classical in
  m.answer.map (fun a => (a, if AaCovers m a then Trust.authAnswer else Trust.nonAuthAnswer)) ++
  m.authority.map (fun a => (a, if m.header.aa = true then Trust.authAuthority else Trust.least)) ++
  m.additionalRRs.map (fun a => (a, Trust.least))

/- RFC text (verbatim):
RFC 2181 5.4:
  Servers must never merge RRs from a response with RRs in their cache
  to form an RRSet.  If a response contains data that would form an
  RRSet with data in a server's cache the server must either ignore the
  RRs in the response, or discard the entire RRSet currently in the
  cache, as appropriate.  Consequently the issue of TTLs varying
  between the cache and a response does not cause concern, one will be
  ignored.  That is, one of the data sets is always incorrect if the
  data from an answer differs from the data in the cache.  The
  challenge for the server is to determine which of the data sets is
  correct, if one is, and retain that, while ignoring the other.  Note
  that if a server receives an answer containing an RRSet that is
  identical to that in its cache, with the possible exception of the
  TTL value, it may, optionally, update the TTL in its cache with the
  TTL of the received answer.  It should do this if the received answer
  would be considered more authoritative (as discussed in the next
  section) than the previously cached answer.

RFC 2181 5.4.1:
  When considering whether to accept an RRSet in a reply, or retain an
  RRSet already in its cache instead, a server should consider the
  relative likely trustworthiness of the various data.  An
  authoritative answer from a reply should replace cached data that had
  been obtained from additional information in an earlier reply.
  However additional information from a reply will be ignored if the
  cache contains data from an authoritative answer or a zone file.

  The accuracy of data available is assumed from its source.
  Trustworthiness shall be, in order from most to least:

    + Data from a primary zone file, other than glue data,
    + Data from a zone transfer, other than glue,
    + The authoritative data included in the answer section of an
      authoritative reply.
    + Data from the authority section of an authoritative answer,
    + Glue from a primary zone, or glue from a zone transfer,
    + Data from the answer section of a non-authoritative answer, and
      non-authoritative data from the answer section of authoritative
      answers,
    + Additional information from an authoritative answer,
      Data from the authority section of a non-authoritative answer,
      Additional information from non-authoritative answers.

  Note that the answer section of an authoritative answer normally
  contains only authoritative data.  However when the name sought is an
  alias (see section 10.1.1) only the record describing that alias is
  necessarily authoritative.  Clients should assume that other records
  may have come from the server's cache.  Where authoritative answers
  are required, the client should query again, using the canonical name
  associated with the alias.

  Unauthenticated RRs received and cached from the least trustworthy of
  those groupings, that is data from the additional data section, and
  data from the authority section of a non-authoritative answer, should
  not be cached in such a way that they would ever be returned as
  answers to a received query.  They may be returned as additional
  information where appropriate.  Ignoring this would allow the
  trustworthiness of relatively untrustworthy data to be increased
  without cause or excuse.

  When DNS security [RFC2065] is in use, and an authenticated reply has
  been received and verified, the data thus authenticated shall be
  considered more trustworthy than unauthenticated data of the same
  type.  Note that throughout this document, "authoritative" means a
  reply with the AA bit set.  DNSSEC uses trusted chains of SIG and KEY
  records to determine the authenticity of data, the AA bit is almost
  irrelevant.  However DNSSEC aware servers must still correctly set
  the AA bit in responses to enable correct operation with servers that
  are not security aware (almost all currently).

  Note that, glue excluded, it is impossible for data from two
  correctly configured primary zone files, two correctly configured
  secondary zones (data from zone transfers) or data from correctly
  configured primary and secondary zones to ever conflict.  Where glue
  for the same name exists in multiple zones, and differs in value, the
  nameserver should select data from a primary zone file in preference
  to secondary, but otherwise may choose any single set of such data.
  Choosing that which appears to come from a source nearer the
  authoritative data source may make sense where that can be
  determined.  Choosing primary data over secondary allows the source
  of incorrect glue data to be discovered more readily, when a problem
  with such data exists.  Where a server can detect from two zone files
  that one or more are incorrectly configured, so as to create
  conflicts, it should refuse to load the zones determined to be
  erroneous, and issue suitable diagnostics.

  "Glue" above includes any record in a zone file that is not properly
  part of that zone, including nameserver records of delegated sub-
  zones (NS records), address records that accompany those NS records
  (A, AAAA, etc), and any other stray data that might appear.
-/
/-- The RRs of a cache. -/
def cacheRRs (c : List CacheEntry) : List RR := c.map CacheEntry.rr

/- RFC text (verbatim):
RFC 2181 5.4:
  Servers must never merge RRs from a response with RRs in their cache
  to form an RRSet.  If a response contains data that would form an
  RRSet with data in a server's cache the server must either ignore the
  RRs in the response, or discard the entire RRSet currently in the
  cache, as appropriate.  Consequently the issue of TTLs varying
  between the cache and a response does not cause concern, one will be
  ignored.  That is, one of the data sets is always incorrect if the
  data from an answer differs from the data in the cache.  The
  challenge for the server is to determine which of the data sets is
  correct, if one is, and retain that, while ignoring the other.  Note
  that if a server receives an answer containing an RRSet that is
  identical to that in its cache, with the possible exception of the
  TTL value, it may, optionally, update the TTL in its cache with the
  TTL of the received answer.  It should do this if the received answer
  would be considered more authoritative (as discussed in the next
  section) than the previously cached answer.
-/
/-- Two lists of RRs hold the same data: every RR of each is the same RR
(`SameRR`, TTL aside) as one of the other. -/
def SameData (xs ys : List RR) : Prop :=
  (∀ x ∈ xs, ∃ y ∈ ys, SameRR x y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, SameRR x y)

/- RFC text (verbatim):
RFC 1035 4.1.3:
  TTL             a 32 bit unsigned integer that specifies the time
                  interval (in seconds) that the resource record may be
                  cached before it should be discarded.  Zero values are
                  interpreted to mean that the RR can only be used for the
                  transaction in progress, and should not be cached.

RFC 2181 8:
  Implementations are always free to place an upper bound on any TTL
  received, and treat any larger values as if they were that upper
  bound.  The TTL specifies a maximum time to live, not a mandatory
  time to live.

RFC 1035 3.2.1:
  TTL             a 32 bit signed integer that specifies the time interval
                  that the resource record may be cached before the source
                  of the information should again be consulted.  Zero
                  values are interpreted to mean that the RR can only be
                  used for the transaction in progress, and should not be
                  cached.  For example, SOA records are always distributed
                  with a zero TTL to prohibit caching.  Zero values can
                  also be used for extremely volatile data.
-/
/-- RFC 1035 3.2.1, 4.1.3 and RFC 2181 8: a cache at time `now` holds no
entry past its lifetime. The TTL is "the time interval (in seconds) that
the resource record may be cached before it should be discarded", "a
maximum time to live, not a mandatory time to live" (RFC 2181 8, a
requirement by RFC 2181 3), and "Zero values are interpreted to mean that
the RR can only be used for the transaction in progress, and should not be
cached" (RFC 1035 3.2.1, 4.1.3). An entry lives while `now < expires`, so an
RR cached with TTL 0 is never in a cache. -/
def CacheCurrent (now : Nat) (c : List CacheEntry) : Prop := ∀ e ∈ c, now < e.expires

/- RFC text (verbatim):
RFC 2181 5.4:
  Servers must never merge RRs from a response with RRs in their cache
  to form an RRSet.  If a response contains data that would form an
  RRSet with data in a server's cache the server must either ignore the
  RRs in the response, or discard the entire RRSet currently in the
  cache, as appropriate.  Consequently the issue of TTLs varying
  between the cache and a response does not cause concern, one will be
  ignored.  That is, one of the data sets is always incorrect if the
  data from an answer differs from the data in the cache.  The
  challenge for the server is to determine which of the data sets is
  correct, if one is, and retain that, while ignoring the other.  Note
  that if a server receives an answer containing an RRSet that is
  identical to that in its cache, with the possible exception of the
  TTL value, it may, optionally, update the TTL in its cache with the
  TTL of the received answer.  It should do this if the received answer
  would be considered more authoritative (as discussed in the next
  section) than the previously cached answer.

RFC 2181 5:
  Each DNS Resource Record (RR) has a label, class, type, and data.  It
  is meaningless for two records to ever have label, class, type and
  data all equal - servers should suppress such duplicates if
  encountered.  It is however possible for most record types to exist
  with the same label, class and type, but with different data.  Such a
  group of records is hereby defined to be a Resource Record Set
  (RRSet).

RFC 2181 5.4.1:
  When considering whether to accept an RRSet in a reply, or retain an
  RRSet already in its cache instead, a server should consider the
  relative likely trustworthiness of the various data.  An
  authoritative answer from a reply should replace cached data that had
  been obtained from additional information in an earlier reply.
  However additional information from a reply will be ignored if the
  cache contains data from an authoritative answer or a zone file.

RFC 2181 5.4.1:
  Unauthenticated RRs received and cached from the least trustworthy of
  those groupings, that is data from the additional data section, and
  data from the authority section of a non-authoritative answer, should
  not be cached in such a way that they would ever be returned as
  answers to a received query.  They may be returned as additional
  information where appropriate.  Ignoring this would allow the
  trustworthiness of relatively untrustworthy data to be increased
  without cause or excuse.

RFC 2181 5.3.1:
  Servers that receive responses containing SIG records in the
  authority section, or (probably incorrectly) as additional data, must
  understand that the entire RRSet has almost certainly not been
  included.  Thus, they must not cache that SIG record in a way that
  would permit it to be returned should a query for SIG records be
  received at that server.  RFC2065 actually requires that SIG queries
  be directed only to authoritative servers to avoid the problems that
  could be caused here, and while servers exist that do not understand
  the special properties of SIG records, this will remain necessary.
  However, careful design of SIG record processing in new
  implementations should permit this restriction to be relaxed in the
  future, so resolvers do not need to treat SIG record queries
  specially.

RFC 2181 9:
  Where TC is set, the partial RRSet that would not completely fit may
  be left in the response.  When a DNS client receives a reply with TC
  set, it should ignore that response, and query again, using a
  mechanism, such as a TCP connection, that will permit larger replies.

RFC 1035 7.4:
  - When several RRs of the same type are available for a
    particular owner name, the resolver should either cache them
    all or none at all.  When a response is truncated, and a
    resolver doesn't know whether it has a complete set, it should
    not cache a possibly partial set of RRs.
-/
/-- The rules on a cache `old` that becomes `new` at time `now` on receiving
response `m` (all requirements, RFC 2181 3, except where a choice is named).
`configured` is as in `AuthoritativeSource`.
* Lifetime: `new` is current (`CacheCurrent`), so nothing is kept past its
  TTL and TTL 0 data is not cached. Expired old entries do not compete with
  incoming data. RRSets that section 5.2 requires the receiver to ignore
  do not participate in any replacement, refresh or ranking decision.
* Origin: every entry of `new` is an entry of `old`, keeping its
  trustworthiness and its lifetime, or an RR of `m` with the
  trustworthiness of where it sits (`Message.ranked`) and the lifetime `now`
  plus a TTL allowed for its RRSet by RFC 2181 5.2 and 8 (`RRSetTtl`; an
  RRSet the client must ignore is never cached). RFC 2181 5.4: "if a server receives
  an answer containing an RRSet that is identical to that in its cache, with
  the possible exception of the TTL value, it may, optionally, update the
  TTL in its cache with the TTL of the received answer": a kept entry of an
  RRSet identical in `old` and `m` may instead take the lifetime from `m`.
  No other change to a kept TTL is allowed.
* RFC 2181 5.4: "Servers must never merge RRs from a response with RRs in
  their cache to form an RRSet. If a response contains data that would form
  an RRSet with data in a server's cache the server must either ignore the
  RRs in the response, or discard the entire RRSet currently in the cache",
  and 5.1 makes the RRSet the unit: each RRSet of `new` holds the same data
  as the whole RRSet in `old` or as the whole RRSet in `m`, or is absent.
* RFC 2181 5.2: the RRs of one RRSet share one TTL, so one lifetime.
* RFC 2181 5: "servers should suppress such duplicates if encountered": no
  two entries of `new` are the same RR.
* RFC 2181 5.4.1: "When considering whether to accept an RRSet in a reply,
  or retain an RRSet already in its cache instead, a server should consider
  the relative likely trustworthiness of the various data. An authoritative
  answer from a reply should replace cached data that had been obtained
  from additional information in an earlier reply. However additional
  information from a reply will be ignored if the cache contains data from
  an authoritative answer or a zone file." An RRSet of `new` that differs
  from the one in `old` is at least as trustworthy as every cached RR of
  that RRSet; one that differs from the one in `m` is at least as
  trustworthy as every RR of that RRSet in `m`.
* RFC 2181 5.4: the TTL update "should do this if the received answer would
  be considered more authoritative ... than the previously cached answer":
  for an identical RRSet received with higher trustworthiness, the kept
  entry takes the lifetime and the trustworthiness from `m`.
* RFC 2181 5.4.1: "data from the additional data section, and data from the
  authority section of a non-authoritative answer, should not be cached in
  such a way that they would ever be returned as answers to a received
  query": entries of the least trustworthy level are not answerable.
* RFC 2181 5.3.1: servers that receive "SIG records in the authority
  section, or ... as additional data ... must not cache that SIG record in a
  way that would permit it to be returned should a query for SIG records be
  received". An answerable SIG in `new` was answerable in `old` or came in
  the answer section of `m`.
* RFC 2181 9: "When a DNS client receives a reply with TC set, it should
  ignore that response" (a requirement, RFC 2181 3), and RFC 1035 7.4: "When
  a response is truncated, and a resolver doesn't know whether it has a
  complete set, it should not cache a possibly partial set of RRs." Nothing
  of a response with TC set is received into the cache: its RRs neither
  enter the cache nor refresh, replace or outrank a cached RRSet. -/
noncomputable def CacheUpdate (configured : Bool) (now : Nat) (old : List CacheEntry)
    (m : Message) (new : List CacheEntry) : Prop :=
  open Classical in
  let old := old.filter (fun e => now < e.expires)
  let received := if m.header.tc = true then [] else
    m.ranked.filter (fun p => decide (∃ t, RRSetTtl configured m p.1 (some t)))
  let fromM (e : CacheEntry) (p : RR × Trust) : Prop :=
    ∃ c, RRSetTtl configured m p.1 (some c) ∧ e.expires = now + c
  let identical (e : CacheEntry) : Prop :=
    SameData (rrsetIn (cacheRRs old) e.rr) (rrsetIn (received.map Prod.fst) e.rr)
  CacheCurrent now new ∧
  (∀ e ∈ new,
    (∃ o ∈ old, SameRR o.rr e.rr ∧ o.trust = e.trust ∧ e.answerable = o.answerable ∧
      (e.expires = o.expires ∨
        (identical e ∧ ∃ p ∈ received, SameRR p.1 e.rr ∧ fromM e p))) ∨
    (∃ p ∈ received, SameRR p.1 e.rr ∧ p.2 = e.trust ∧ fromM e p)) ∧
  (∀ e ∈ new,
    SameData (rrsetIn (cacheRRs new) e.rr) (rrsetIn (cacheRRs old) e.rr) ∨
    SameData (rrsetIn (cacheRRs new) e.rr) (rrsetIn (received.map Prod.fst) e.rr)) ∧
  (∀ e ∈ new, ∀ e' ∈ new, SameRRSet e.rr e'.rr → e.expires = e'.expires) ∧
  (cacheRRs new).Pairwise (fun a b => ¬ SameRR a b) ∧
  (∀ e ∈ new, ¬ SameData (rrsetIn (cacheRRs new) e.rr) (rrsetIn (cacheRRs old) e.rr) →
    ∀ o ∈ old, SameRRSet o.rr e.rr → o.trust.rank ≤ e.trust.rank) ∧
  (∀ e ∈ new, ¬ SameData (rrsetIn (cacheRRs new) e.rr) (rrsetIn (received.map Prod.fst) e.rr) →
    ∀ p ∈ received, SameRRSet p.1 e.rr → p.2.rank ≤ e.trust.rank) ∧
  (∀ e ∈ new, ∀ o ∈ old, ∀ p ∈ received, SameRR o.rr e.rr → SameRR p.1 e.rr →
    identical e → o.trust.rank < p.2.rank → e.trust = p.2 ∧ fromM e p) ∧
  (∀ e ∈ new, e.trust = .least → e.answerable = false) ∧
  (∀ e ∈ new, e.answerable = true → (e.rr.type.val = 24 ∨ e.rr.type.val = 46) →
    (∃ o ∈ old, o.answerable = true ∧ SameRR o.rr e.rr) ∨ (∃ r ∈ m.answer, SameRR r e.rr))

/- RFC text (verbatim):
RFC 2181 5.4.1:
  Unauthenticated RRs received and cached from the least trustworthy of
  those groupings, that is data from the additional data section, and
  data from the authority section of a non-authoritative answer, should
  not be cached in such a way that they would ever be returned as
  answers to a received query.  They may be returned as additional
  information where appropriate.  Ignoring this would allow the
  trustworthiness of relatively untrustworthy data to be increased
  without cause or excuse.
-/
/-- RFC 1035 3.2.1, 4.1.3, RFC 2181 8 and 5.4.1: an RR `r` a server sends at
time `now` from its cache `c`. It comes from an entry that is still alive,
its TTL is at most the time the entry has left (the TTL is a maximum time
to live, so returned TTLs count down and never pass the cached lifetime),
and, sent as an answer to a received query (`asAnswer`), the entry is
answerable (5.4.1: least trustworthy data "may be returned as additional
information where appropriate", never as answers). -/
def CacheServes (now : Nat) (c : List CacheEntry) (asAnswer : Bool) (r : RR) : Prop :=
  ∃ e ∈ c, SameRR e.rr r ∧ now < e.expires ∧ r.ttlRaw.val ≤ e.expires - now ∧
    (asAnswer = true → e.answerable = true)

/- RFC text (verbatim):
RFC 2181 5.1:
  A query for a specific (or non-specific) label, class, and type, will
  always return all records in the associated RRSet - whether that be
  one or more RRs.  The response must be marked as "truncated" if the
  entire RRSet will not fit in the response.

RFC 2181 5.4.1:
  When considering whether to accept an RRSet in a reply, or retain an
  RRSet already in its cache instead, a server should consider the
  relative likely trustworthiness of the various data.  An
  authoritative answer from a reply should replace cached data that had
  been obtained from additional information in an earlier reply.
  However additional information from a reply will be ignored if the
  cache contains data from an authoritative answer or a zone file.

  The accuracy of data available is assumed from its source.
  Trustworthiness shall be, in order from most to least:

    + Data from a primary zone file, other than glue data,
    + Data from a zone transfer, other than glue,
    + The authoritative data included in the answer section of an
      authoritative reply.
    + Data from the authority section of an authoritative answer,
    + Glue from a primary zone, or glue from a zone transfer,
    + Data from the answer section of a non-authoritative answer, and
      non-authoritative data from the answer section of authoritative
      answers,
    + Additional information from an authoritative answer,
      Data from the authority section of a non-authoritative answer,
      Additional information from non-authoritative answers.

  Note that the answer section of an authoritative answer normally
  contains only authoritative data.  However when the name sought is an
  alias (see section 10.1.1) only the record describing that alias is
  necessarily authoritative.  Clients should assume that other records
  may have come from the server's cache.  Where authoritative answers
  are required, the client should query again, using the canonical name
  associated with the alias.

  Unauthenticated RRs received and cached from the least trustworthy of
  those groupings, that is data from the additional data section, and
  data from the authority section of a non-authoritative answer, should
  not be cached in such a way that they would ever be returned as
  answers to a received query.  They may be returned as additional
  information where appropriate.  Ignoring this would allow the
  trustworthiness of relatively untrustworthy data to be increased
  without cause or excuse.

  When DNS security [RFC2065] is in use, and an authenticated reply has
  been received and verified, the data thus authenticated shall be
  considered more trustworthy than unauthenticated data of the same
  type.  Note that throughout this document, "authoritative" means a
  reply with the AA bit set.  DNSSEC uses trusted chains of SIG and KEY
  records to determine the authenticity of data, the AA bit is almost
  irrelevant.  However DNSSEC aware servers must still correctly set
  the AA bit in responses to enable correct operation with servers that
  are not security aware (almost all currently).

  Note that, glue excluded, it is impossible for data from two
  correctly configured primary zone files, two correctly configured
  secondary zones (data from zone transfers) or data from correctly
  configured primary and secondary zones to ever conflict.  Where glue
  for the same name exists in multiple zones, and differs in value, the
  nameserver should select data from a primary zone file in preference
  to secondary, but otherwise may choose any single set of such data.
  Choosing that which appears to come from a source nearer the
  authoritative data source may make sense where that can be
  determined.  Choosing primary data over secondary allows the source
  of incorrect glue data to be discovered more readily, when a problem
  with such data exists.  Where a server can detect from two zone files
  that one or more are incorrectly configured, so as to create
  conflicts, it should refuse to load the zones determined to be
  erroneous, and issue suitable diagnostics.

  "Glue" above includes any record in a zone file that is not properly
  part of that zone, including nameserver records of delegated sub-
  zones (NS records), address records that accompany those NS records
  (A, AAAA, etc), and any other stray data that might appear.

RFC 3596 2.3:
  An AAAA query for a specified domain name in the Internet class
  returns all associated AAAA resource records in the answer section of
  a response.

  A type AAAA query does not trigger additional section processing.
-/
/-- RFC 2181 5.1, 5.4.1 and RFC 3596 2.3: a successful answer served from
this cache contains all directly selected, current, answerable records.
Delegation glue and expired entries cannot seed this obligation. The
source is the actual cache used for this response, not arbitrary local
data from another source with a different trust level. -/
def CacheAnswerComplete (now : Nat) (c : List CacheEntry) (q full : Message) : Prop :=
  full.rcode = Rcode.noError → ∀ qn ∈ q.question, ∀ e ∈ c,
    now < e.expires → e.answerable = true → Name.Equiv e.rr.name qn.qname →
    (qn.qclass = e.rr.rclass ∨ qn.qclass.val = RRClass.any) →
    QuestionSelectsType qn.qtype.val e.rr.type.val → ∃ x ∈ full.answer, SameRR x e.rr

/- RFC text (verbatim):
RFC 1035 7.4:
  In general, we expect a resolver to cache all data which it receives in
  responses since it may be useful in answering future client requests.
  However, there are several types of data which should not be cached:

RFC 1035 7.4:
  - The results of an inverse query should not be cached.

RFC 1035 7.4:
  - The results of standard queries where the QNAME contains "*"
    labels if the data might be used to construct wildcards.  The
    reason is that the cache does not necessarily contain existing
    RRs or zone boundary information which is necessary to
    restrict the application of the wildcard RRs.
-/
/-- RFC 1035 7.4, the recommended choices (RFC 1035's lowercase "should"):
"there are several types of data which should not be cached". `q` is the
query the response `m` answers, `old` and `new` the cache before and after.
* "The results of an inverse query should not be cached."
* "The results of standard queries where the QNAME contains "*" labels if
  the data might be used to construct wildcards. The reason is that the
  cache does not necessarily contain existing RRs or zone boundary
  information which is necessary to restrict the application of the
  wildcard RRs." `constructsWildcards` says whether this resolver could use
  cached data to construct wildcards; a `*` label is the single octet 42.
In both cases nothing of `m` enters the cache: every entry of `new` is an
entry of `old`. The other two items of 7.4 are requirements of RFC 2181 and
are in `CacheUpdate` (whole RRSets or none, section 5.4; nothing from a
truncated response, section 9). -/
def CacheSkipRecommended (constructsWildcards : Bool) (q m : Message)
    (old new : List CacheEntry) : Prop :=
  (m.header.opcode.val = Opcode.iquery ∨
    (constructsWildcards = true ∧ q.header.opcode.val = Opcode.query ∧
      ∃ qn ∈ q.question, ∃ l ∈ qn.qname, l = [42])) →
  ∀ e ∈ new, e ∈ old

/- RFC text (verbatim):
RFC 1035 7.4:
  - Cached data should never be used in preference to
    authoritative data, so if caching would cause this to happen
    the data should not be cached.
-/
/-- RFC 1035 7.4, the recommended choice: "Cached data should never be used
in preference to authoritative data, so if caching would cause this to
happen the data should not be cached." `served` pairs each zone the server
is authoritative for with its class (as in `AaOnlyForServedZones`). No
entry learned from a response (trustworthiness below zone data, RFC 2181
5.4.1) is held for a name in a served zone. -/
def CacheBelowAuthorityRecommended (served : List (Zone × Fin (2 ^ 16)))
    (c : List CacheEntry) : Prop :=
  ∀ e ∈ c, e.trust.rank < Trust.zoneTransfer.rank →
    ¬ ∃ z ∈ served, z.1.Contains e.rr.name ∧ e.rr.rclass = z.2

/-! ## Negative caches (RFC 2308 sections 5-8; RFC 8020 section 2)

RFC 2308 8: "Negative caching in resolvers is no-longer optional, if a
resolver caches anything it must also cache negative answers." A negative
cache is a list of entries, each a denial with the SOA record that carries
its lifetime. Time is a count of seconds, as for `CacheEntry`. -/

/- RFC text (verbatim):
RFC 2308 2.1:
  Name errors (NXDOMAIN) are indicated by the presence of "Name Error"
  in the RCODE field.  In this case the domain referred to by the QNAME
  does not exist.  Note: the answer section may have SIG and CNAME RRs
  and the authority section may have SOA, NXT [RFC2065] and SIG RRsets.

  It is possible to distinguish between a referral and a NXDOMAIN
  response by the presense of NXDOMAIN in the RCODE regardless of the
  presence of NS or SOA records in the authority section.

  NXDOMAIN responses can be categorised into four types by the contents
  of the authority section.  These are shown below along with a
  referral for comparison.  Fields not mentioned are not important in
  terms of the examples.

          NXDOMAIN RESPONSE: TYPE 1.

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
              XX. NS NS1.XX.
              XX. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

          NXDOMAIN RESPONSE: TYPE 2.

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
          Additional:
              <empty>

          NXDOMAIN RESPONSE: TYPE 3.

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              <empty>
          Additional:
              <empty>

          NXDOMAIN RESPONSE: TYPE 4

          Header:
              RDCODE=NXDOMAIN
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. NS NS1.XX.
              XX. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

          REFERRAL RESPONSE.

          Header:
              RDCODE=NOERROR
          Query:
              AN.EXAMPLE. A
          Answer:
              AN.EXAMPLE. CNAME TRIPPLE.XX.
          Authority:
              XX. NS NS1.XX.
              XX. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

  Note, in the four examples of NXDOMAIN responses, it is known that
  the name "AN.EXAMPLE." exists, and has as its value a CNAME record.
  The NXDOMAIN refers to "TRIPPLE.XX", which is then known not to
  exist.  On the other hand, in the referral example, it is shown that
  "AN.EXAMPLE" exists, and has a CNAME RR as its value, but nothing is
  known one way or the other about the existence of "TRIPPLE.XX", other
  than that "NS1.XX" or "NS2.XX" can be consulted as the next step in
  obtaining information about it.

  Where no CNAME records appear, the NXDOMAIN response refers to the
  name in the label of the RR in the question section.

RFC 2308 2.2:
  NODATA is indicated by an answer with the RCODE set to NOERROR and no
  relevant answers in the answer section.  The authority section will
  contain an SOA record, or there will be no NS records there.

  NODATA responses have to be algorithmically determined from the
  response's contents as there is no RCODE value to indicate NODATA.
  In some cases to determine with certainty that NODATA is the correct
  response it can be necessary to send another query.

  The authority section may contain NXT and SIG RRsets in addition to
  NS and SOA records.  CNAME and SIG records may exist in the answer
  section.

  It is possible to distinguish between a NODATA and a referral
  response by the presence of a SOA record in the authority section or
  the absence of NS records in the authority section.

  NODATA responses can be categorised into three types by the contents
  of the authority section.  These are shown below along with a
  referral for comparison.  Fields not mentioned are not important in
  terms of the examples.

          NODATA RESPONSE: TYPE 1.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              EXAMPLE. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
              EXAMPLE. NS NS1.XX.
              EXAMPLE. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3

          NO DATA RESPONSE: TYPE 2.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              EXAMPLE. SOA NS1.XX. HOSTMASTER.NS1.XX. ....
          Additional:
              <empty>
          NO DATA RESPONSE: TYPE 3.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              <empty>
          Additional:
              <empty>

          REFERRAL RESPONSE.

          Header:
              RDCODE=NOERROR
          Query:
              ANOTHER.EXAMPLE. A
          Answer:
              <empty>
          Authority:
              EXAMPLE. NS NS1.XX.
              EXAMPLE. NS NS2.XX.
          Additional:
              NS1.XX. A 127.0.0.2
              NS2.XX. A 127.0.0.3


  These examples, unlike the NXDOMAIN examples above, have no CNAME
  records, however they could, in just the same way that the NXDOMAIN
  examples did, in which case it would be the value of the last CNAME
  (the QNAME) for which NODATA would be concluded.
-/
/-- What a negative answer denies (RFC 2308 2.1, 2.2): the name (name error,
NXDOMAIN), or one type at a name (NODATA). -/
inductive Denial where
  | nameError
  | noData (qtype : Fin (2 ^ 16))
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 2308 1:
  "QNAME" - the name in the query section of an answer, or where this
  resolves to a CNAME, or CNAME chain, the data field of the last
  CNAME.  The last CNAME in this sense is that which contains a value
  which does not resolve to another CNAME.  Implementations should note
  that including CNAME records in responses in order, so that the first
  has the label from the query section, and then each in sequence has
  the label from the data section of the previous (where more than one
  CNAME is needed) allows the sequence to be processed in one pass, and
  considerably eases the task of the receiver.  Other relevant records
  (such as SIG RRs [RFC2065]) can be interspersed amongst the CNAMEs.

RFC 8020 2:
  Warning: if there is a chain of CNAME (or DNAME), the name that does
  not exist is the last of the chain ([RFC6604]) and not the QNAME.
  The NXDOMAIN stored in the cache is for the denied name, not always
  for the QNAME.
-/
/-- RFC 2308 section 1: "QNAME" is "the name in the query section of an
answer, or where this resolves to a CNAME, or CNAME chain, the data field of
the last CNAME. The last CNAME in this sense is that which contains a value
which does not resolve to another CNAME." (RFC 2308 1) RFC 8020 2 repeats it: "if there
is a chain of CNAME (or DNAME), the name that does not exist is the last of
the chain ([RFC6604]) and not the QNAME. The NXDOMAIN stored in the cache is
for the denied name". `n` is reached from the question through the answer's
CNAMEs (`AnswerName`) and owns no CNAME in the answer. -/
def DeniedName (qn : Question) (answer : List RR) (cls : Fin (2 ^ 16)) (n : Name) : Prop :=
  AnswerName qn answer cls n ∧
  ¬ ∃ c ∈ answer, c.type.val = RRType.cname ∧ c.rclass = cls ∧ Name.Equiv c.name n

/- RFC text (verbatim):
RFC 2308 2.1:
  Name errors (NXDOMAIN) are indicated by the presence of "Name Error"
  in the RCODE field.  In this case the domain referred to by the QNAME
  does not exist.  Note: the answer section may have SIG and CNAME RRs
  and the authority section may have SOA, NXT [RFC2065] and SIG RRsets.

RFC 2308 2.2:
  NODATA is indicated by an answer with the RCODE set to NOERROR and no
  relevant answers in the answer section.  The authority section will
  contain an SOA record, or there will be no NS records there.
-/
/-- RFC 2308 2.1 and 2.2: the response `m` to the query `q` denies `d` at
`n` in class `cls`. A name error is "indicated by the presence of "Name
Error" in the RCODE field". "NODATA is indicated by an answer with the RCODE
set to NOERROR and no relevant answers in the answer section. The authority
section will contain an SOA record, or there will be no NS records there." -/
def Denies (q m : Message) (n : Name) (cls : Fin (2 ^ 16)) : Denial → Prop
  | .nameError => m.rcode = Rcode.nxDomain ∧
      ∃ qn ∈ q.question, qn.qclass = cls ∧ DeniedName qn m.answer cls n
  | .noData t => m.rcode = Rcode.noError ∧ ¬ TerminalAnswer q m cls ∧
      ((∃ s ∈ m.authority, s.type.val = RRType.soa ∧ s.rclass = cls) ∨
        ¬ ∃ ns ∈ m.authority, ns.type.val = RRType.ns ∧ ns.rclass = cls) ∧
      ∃ qn ∈ q.question, qn.qclass = cls ∧ qn.qtype = t ∧ DeniedName qn m.answer cls n

/- RFC text (verbatim):
RFC 2308 8:
  The SOA record from the authority section MUST be cached.  Name error
  indications must be cached against the tuple <query name, QCLASS>.
  No data indications must be cached against <query name, QTYPE,
  QCLASS> tuple.

RFC 2308 5:
  The NXT record, if it exists in the authority section of a negative
  answer received, MUST be stored such that it can be be located and
  returned with SOA record in the authority section, as should any SIG
  records in the authority section.  For NXDOMAIN answers there is no
  "necessary" obvious relationship between the NXT records and the
  QNAME.  The NXT record MUST have the same owner name as the query
  name for NODATA responses.

RFC 2308 5:
  Like normal answers negative answers have a time to live (TTL).  As
  there is no record in the answer section to which this TTL can be
  applied, the TTL must be carried by another method.  This is done by
  including the SOA record from the zone in the authority section of
  the reply.  When the authoritative server creates this record its TTL
  is taken from the minimum of the SOA.MINIMUM field and SOA's TTL.
  This TTL decrements in a similar manner to a normal cached answer and
  upon reaching zero (0) indicates the cached negative answer MUST NOT
  be used again.
-/
structure NegativeEntry where
  /-- RFC 2308 8: "Name error indications must be cached against the tuple
  <query name, QCLASS>. No data indications must be cached against <query
  name, QTYPE, QCLASS> tuple." The name is the denied name (`DeniedName`),
  the QTYPE is in `denial`. -/
  name : Name
  rclass : Fin (2 ^ 16)
  denial : Denial
  /-- RFC 2308 8: "The SOA record from the authority section MUST be
  cached." Its TTL as received is the entry's negative TTL (section 5). -/
  soa : RR
  /-- RFC 2308 5: "The NXT record, if it exists in the authority section of
  a negative answer received, MUST be stored such that it can be be located
  and returned with SOA record in the authority section", and the NSEC and
  NSEC3 records RFC 8020 2 has a resolver return with a cached nonexistence. -/
  denialRecords : List RR
  /-- RFC 2308 5: "as should any SIG records in the authority section". -/
  signatures : List RR
  /-- The time the entry was stored. -/
  cached : Nat
  /-- RFC 2308 5: "This TTL decrements in a similar manner to a normal
  cached answer and upon reaching zero (0) indicates the cached negative
  answer MUST NOT be used again." -/
  expires : Nat

/- RFC text (verbatim):
RFC 2308 5:
  Like normal answers negative answers have a time to live (TTL).  As
  there is no record in the answer section to which this TTL can be
  applied, the TTL must be carried by another method.  This is done by
  including the SOA record from the zone in the authority section of
  the reply.  When the authoritative server creates this record its TTL
  is taken from the minimum of the SOA.MINIMUM field and SOA's TTL.
  This TTL decrements in a similar manner to a normal cached answer and
  upon reaching zero (0) indicates the cached negative answer MUST NOT
  be used again.

  A negative answer that resulted from a name error (NXDOMAIN) should
  be cached such that it can be retrieved and returned in response to
  another query for the same <QNAME, QCLASS> that resulted in the
  cached negative response.

  A negative answer that resulted from a no data error (NODATA) should
  be cached such that it can be retrieved and returned in response to
  another query for the same <QNAME, QTYPE, QCLASS> that resulted in
  the cached negative response.

  The NXT record, if it exists in the authority section of a negative
  answer received, MUST be stored such that it can be be located and
  returned with SOA record in the authority section, as should any SIG
  records in the authority section.  For NXDOMAIN answers there is no
  "necessary" obvious relationship between the NXT records and the
  QNAME.  The NXT record MUST have the same owner name as the query
  name for NODATA responses.

  Negative responses without SOA records SHOULD NOT be cached as there
  is no way to prevent the negative responses looping forever between a
  pair of servers even with a short TTL.

  Despite the DNS forming a tree of servers, with various mis-
  configurations it is possible to form a loop in the query graph, e.g.
  two servers listing each other as forwarders, various lame server
  configurations.  Without a TTL count down a cache negative response
  when received by the next server would have its TTL reset.  This
  negative indication could then live forever circulating between the
  servers involved.

  As with caching positive responses it is sensible for a resolver to
  limit for how long it will cache a negative response as the protocol
  supports caching for up to 68 years.  Such a limit should not be
  greater than that applied to positive answers and preferably be
  tunable.  Values of one to three hours have been found to work well
  and would make sensible a default.  Values exceeding one day have
  been found to be problematic.

RFC 8020 2:
  When an iterative caching DNS resolver receives an NXDOMAIN response,
  it SHOULD store it in its cache and then all names and resource
  record sets (RRsets) at or below that node SHOULD be considered
  unreachable.  Subsequent queries for such names SHOULD elicit an
  NXDOMAIN response.

  But, if a resolver has cached data under the NXDOMAIN cut, it MAY
  continue to send it as a reply (until the TTL of this cached data
  expires), since this may avoid additional processing when a query is
  received.  Section 6 provides more information about this.

  Another exception is that a validating resolver MAY decide to
  implement the "NXDOMAIN cut" behavior (described in the first
  paragraph of this section) only when the NXDOMAIN response has been
  validated with DNSSEC.  See Section 7 for the rationale.

  The fact that a subtree does not exist is not forever: [RFC2308],
  Section 3, already describes the amount of time that an NXDOMAIN
  response may be cached (the "negative TTL").

  If the NXDOMAIN response due to a cached nonexistence is from a
  DNSSEC-signed zone, then it will have accompanying NSEC or NSEC3
  records that authenticate the nonexistence of the name.  For a
  descendant name of the original NXDOMAIN name, the same set of NSEC
  or NSEC3 records proves the nonexistence of the descendant name.  The
  iterative, caching resolver MUST return these NSEC or NSEC3 records
  in the response to the triggering query if the query had the DNSSEC
  OK (DO) bit set.

  Warning: if there is a chain of CNAME (or DNAME), the name that does
  not exist is the last of the chain ([RFC6604]) and not the QNAME.
  The NXDOMAIN stored in the cache is for the denied name, not always
  for the QNAME.

  As an example of the consequence of these rules, consider two
  successive queries to a resolver with a nonexisting domain
  'foo.example': the first is for 'foo.example' (which results in an
  NXDOMAIN) and the second for 'bar.foo.example' (which also results in
  an NXDOMAIN).  Many resolvers today will forward both queries.
  However, following the rules in this document ("NXDOMAIN cut"), a
  resolver would cache the first NXDOMAIN response, as a sign of
  nonexistence, and then immediately return an NXDOMAIN response for
  the second query, without transmitting it to an authoritative server.

  If the first request is for 'bar.foo.example' and the second for
  'baz.foo.example', then the first NXDOMAIN response won't tell
  anything about 'baz.foo.example'; therefore, the second query will be
  transmitted as it was before the use of "NXDOMAIN cut" optimization
  (see Appendix A).
-/
/-- An NXT (30, RFC 2308 5), NSEC (47) or NSEC3 (50) record (RFC 8020 2). -/
def isDenialRecord (r : RR) : Bool := r.type.val == 30 || r.type.val == 47 || r.type.val == 50

/- RFC text (verbatim):
RFC 2308 5:
  Like normal answers negative answers have a time to live (TTL).  As
  there is no record in the answer section to which this TTL can be
  applied, the TTL must be carried by another method.  This is done by
  including the SOA record from the zone in the authority section of
  the reply.  When the authoritative server creates this record its TTL
  is taken from the minimum of the SOA.MINIMUM field and SOA's TTL.
  This TTL decrements in a similar manner to a normal cached answer and
  upon reaching zero (0) indicates the cached negative answer MUST NOT
  be used again.

  A negative answer that resulted from a name error (NXDOMAIN) should
  be cached such that it can be retrieved and returned in response to
  another query for the same <QNAME, QCLASS> that resulted in the
  cached negative response.

  A negative answer that resulted from a no data error (NODATA) should
  be cached such that it can be retrieved and returned in response to
  another query for the same <QNAME, QTYPE, QCLASS> that resulted in
  the cached negative response.

  The NXT record, if it exists in the authority section of a negative
  answer received, MUST be stored such that it can be be located and
  returned with SOA record in the authority section, as should any SIG
  records in the authority section.  For NXDOMAIN answers there is no
  "necessary" obvious relationship between the NXT records and the
  QNAME.  The NXT record MUST have the same owner name as the query
  name for NODATA responses.

  Negative responses without SOA records SHOULD NOT be cached as there
  is no way to prevent the negative responses looping forever between a
  pair of servers even with a short TTL.

  Despite the DNS forming a tree of servers, with various mis-
  configurations it is possible to form a loop in the query graph, e.g.
  two servers listing each other as forwarders, various lame server
  configurations.  Without a TTL count down a cache negative response
  when received by the next server would have its TTL reset.  This
  negative indication could then live forever circulating between the
  servers involved.

  As with caching positive responses it is sensible for a resolver to
  limit for how long it will cache a negative response as the protocol
  supports caching for up to 68 years.  Such a limit should not be
  greater than that applied to positive answers and preferably be
  tunable.  Values of one to three hours have been found to work well
  and would make sensible a default.  Values exceeding one day have
  been found to be problematic.
-/
/-- A SIG (24) or RRSIG (46) record (RFC 2308 5; RFC 4034 3). -/
def isSignature (r : RR) : Bool := r.type.val == 24 || r.type.val == 46

/- RFC text (verbatim):
RFC 2308 8:
  The SOA record from the authority section MUST be cached.  Name error
  indications must be cached against the tuple <query name, QCLASS>.
  No data indications must be cached against <query name, QTYPE,
  QCLASS> tuple.

RFC 2308 5:
  Negative responses without SOA records SHOULD NOT be cached as there
  is no way to prevent the negative responses looping forever between a
  pair of servers even with a short TTL.

RFC 2308 5:
  As with caching positive responses it is sensible for a resolver to
  limit for how long it will cache a negative response as the protocol
  supports caching for up to 68 years.  Such a limit should not be
  greater than that applied to positive answers and preferably be
  tunable.  Values of one to three hours have been found to work well
  and would make sensible a default.  Values exceeding one day have
  been found to be problematic.

RFC 2308 5:
  The NXT record, if it exists in the authority section of a negative
  answer received, MUST be stored such that it can be be located and
  returned with SOA record in the authority section, as should any SIG
  records in the authority section.  For NXDOMAIN answers there is no
  "necessary" obvious relationship between the NXT records and the
  QNAME.  The NXT record MUST have the same owner name as the query
  name for NODATA responses.
-/
/-- RFC 2308 5 and 8: the entry `e` that caching the negative response `m`
to the query `q` at time `now` gives.
* It records what `m` denies (`Denies`), against the tuple of section 8.
* "The SOA record from the authority section MUST be cached": `e.soa` is an
  SOA of that class in `m`'s authority section. "Negative responses without
  SOA records SHOULD NOT be cached as there is no way to prevent the
  negative responses looping forever" (RFC 2308 5): an entry is made only with one.
* The lifetime is at most the SOA's TTL as received (`RR.ttl`, RFC 2181 8),
  and may be less: "it is sensible for a resolver to limit for how long it
  will cache a negative response" (RFC 2308 5). TTL zero gives no entry (`now < expires`
  is required of every held entry, `NegativeCacheUpdate`).
* The NXT, NSEC and NSEC3 records and the signatures of `m`'s authority
  section are stored with it.
* "The NXT record MUST have the same owner name as the query name for
  NODATA responses": a NODATA response whose NXT is owned by another name
  gives no entry. -/
def NegativeCacheAdmit (now : Nat) (q m : Message) (e : NegativeEntry) : Prop :=
  Denies q m e.name e.rclass e.denial ∧
  e.soa ∈ m.authority ∧ e.soa.type.val = RRType.soa ∧ e.soa.rclass = e.rclass ∧
  e.cached = now ∧ e.expires ≤ now + e.soa.ttl ∧
  e.denialRecords = m.authority.filter isDenialRecord ∧
  e.signatures = m.authority.filter isSignature ∧
  (∀ t, e.denial = .noData t → ∀ r ∈ e.denialRecords, r.type.val = 30 →
    Name.Equiv r.name e.name)

/- RFC text (verbatim):
RFC 2308 5:
  Like normal answers negative answers have a time to live (TTL).  As
  there is no record in the answer section to which this TTL can be
  applied, the TTL must be carried by another method.  This is done by
  including the SOA record from the zone in the authority section of
  the reply.  When the authoritative server creates this record its TTL
  is taken from the minimum of the SOA.MINIMUM field and SOA's TTL.
  This TTL decrements in a similar manner to a normal cached answer and
  upon reaching zero (0) indicates the cached negative answer MUST NOT
  be used again.

RFC 2181 9:
  Where TC is set, the partial RRSet that would not completely fit may
  be left in the response.  When a DNS client receives a reply with TC
  set, it should ignore that response, and query again, using a
  mechanism, such as a TCP connection, that will permit larger replies.

RFC 2308 8:
  Negative caching in resolvers is no-longer optional, if a resolver
  caches anything it must also cache negative answers.

RFC 2308 8:
  Non-authoritative negative answers MAY be cached.
-/
/-- RFC 2308 5 and 8, RFC 2181 9: a negative cache `old` that becomes `new`
at time `now` on receiving the response `m` to the query `q`.
* No entry is held past its lifetime ("MUST NOT be used again", RFC 2308 5).
* Every entry of `new` is an unexpired entry of `old`, unchanged, or the
  entry `m` gives (`NegativeCacheAdmit`). A response with TC set gives none
  (the client "should ignore that response", RFC 2181 9).
* RFC 2308 8: "if a resolver caches anything it must also cache negative
  answers" (`caches`), and "Non-authoritative negative answers MAY be
  cached": an authoritative (AA) negative answer that is not truncated and
  carries an SOA with a nonzero TTL leaves an entry for each denial it
  makes, the one it gives or an unexpired one already held. -/
def NegativeCacheUpdate (caches : Bool) (now : Nat) (old : List NegativeEntry)
    (q m : Message) (new : List NegativeEntry) : Prop :=
  (∀ e ∈ new, now < e.expires) ∧
  (∀ e ∈ new, e ∈ old ∨ (m.header.tc = false ∧ NegativeCacheAdmit now q m e)) ∧
  (caches = true → m.header.tc = false → m.header.aa = true →
    ∀ n cls d, Denies q m n cls d →
      (∃ s ∈ m.authority, s.type.val = RRType.soa ∧ s.rclass = cls ∧ 0 < s.ttl) →
      (∀ t, d = .noData t → ∀ r ∈ m.authority, r.type.val = 30 → Name.Equiv r.name n) →
      ∃ e ∈ new, Name.Equiv e.name n ∧ e.rclass = cls ∧ e.denial = d)

/- RFC text (verbatim):
RFC 8020 3.2:
  A negative answer that resulted from a name error (NXDOMAIN)
  should be cached such that it can be retrieved and returned in
  response to another query for the same <QNAME, QCLASS> that
  resulted in the cached negative response, or where the QNAME is a
  descendant of the original QNAME and the QCLASS is the same.

RFC 2308 5:
  A negative answer that resulted from a no data error (NODATA) should
  be cached such that it can be retrieved and returned in response to
  another query for the same <QNAME, QTYPE, QCLASS> that resulted in
  the cached negative response.
-/
/-- RFC 2308 5, as revised by RFC 8020 3.2: the questions a cached negative
answer answers. A name error "should be cached such that it can be retrieved
and returned in response to another query for the same <QNAME, QCLASS> that
resulted in the cached negative response, or where the QNAME is a descendant
of the original QNAME and the QCLASS is the same." A NODATA answers "another
query for the same <QNAME, QTYPE, QCLASS>". -/
def NegativeEntry.Covers (e : NegativeEntry) (qn : Question) : Prop :=
  qn.qclass = e.rclass ∧
  match e.denial with
  | .nameError => Name.AtOrBelow qn.qname e.name
  | .noData t => Name.Equiv qn.qname e.name ∧ qn.qtype = t

/- RFC text (verbatim):
RFC 3225 3:
     The mechanism chosen for the explicit notification of the ability of
     the client to accept (if not understand) DNSSEC security RRs is using
     the most significant bit of the Z field on the EDNS0 OPT header in
     the query.  This bit is referred to as the "DNSSEC OK" (DO) bit.  In
     the context of the EDNS0 OPT meta-RR, the DO bit is the first bit of
     the third and fourth bytes of the "extended RCODE and flags" portion
     of the EDNS0 OPT meta-RR, structured as follows:

                  +0 (MSB)                +1 (LSB)
           +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
        0: |   EXTENDED-RCODE      |       VERSION         |
           +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+
        2: |DO|                    Z                       |
           +--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+--+

     Setting the DO bit to one in a query indicates to the server that the
     resolver is able to accept DNSSEC security RRs.  The DO bit cleared
     (set to zero) indicates the resolver is unprepared to handle DNSSEC
     security RRs and those RRs MUST NOT be returned in the response
     (unless DNSSEC security RRs are explicitly queried for).  The DO bit
     of the query MUST be copied in the response.

     More explicitly, DNSSEC-aware nameservers MUST NOT insert SIG, KEY,
     or NXT RRs to authenticate a response as specified in [RFC2535]
     unless the DO bit was set on the request.  Security records that
     match an explicit SIG, KEY, NXT, or ANY query, or are part of the
     zone data for an AXFR or IXFR query, are included whether or not the
     DO bit was set.

     A recursive DNSSEC-aware server MUST set the DO bit on recursive
     requests, regardless of the status of the DO bit on the initiating
     resolver request.  If the initiating resolver request does not have
     the DO bit set, the recursive DNSSEC-aware server MUST remove DNSSEC
     security RRs before returning the data to the client, however cached
     data MUST NOT be modified.

     In the event a server returns a NOTIMP, FORMERR or SERVFAIL response
     to a query that has the DO bit set, the resolver SHOULD NOT expect
     DNSSEC security RRs and SHOULD retry the query without EDNS0 in
     accordance with section 5.3 of [RFC2671].
-/
/-- RFC 3225 section 3: the query says the requestor accepts DNSSEC security
RRs (an OPT record with DO set). -/
def Message.dnssecOk (q : Message) : Bool := q.opt?.any Opt.dnssecOk

/- RFC text (verbatim):
RFC 2308 5:
  As with caching positive responses it is sensible for a resolver to
  limit for how long it will cache a negative response as the protocol
  supports caching for up to 68 years.  Such a limit should not be
  greater than that applied to positive answers and preferably be
  tunable.  Values of one to three hours have been found to work well
  and would make sensible a default.

RFC 2181 8:
  Implementations are always free to place an upper bound on any TTL
  received, and treat any larger values as if they were that upper
  bound.  The TTL specifies a maximum time to live, not a mandatory
  time to live.

RFC 2308 6:
  When a server, in answering a query, encounters a cached negative
  response it MUST add the cached SOA record to the authority section
  of the response with the TTL decremented by the amount of time it was
  stored in the cache.  This allows the NXDOMAIN / NODATA response to
  time out correctly.

RFC 2308 6:
  If a NXT record was cached along with SOA record it MUST be added to
  the authority section.  If a SIG record was cached along with a NXT
  record it SHOULD be added to the authority section.

RFC 8020 2:
  If the NXDOMAIN response due to a cached nonexistence is from a
  DNSSEC-signed zone, then it will have accompanying NSEC or NSEC3
  records that authenticate the nonexistence of the name.  For a
  descendant name of the original NXDOMAIN name, the same set of NSEC
  or NSEC3 records proves the nonexistence of the descendant name.  The
  iterative, caching resolver MUST return these NSEC or NSEC3 records
  in the response to the triggering query if the query had the DNSSEC
  OK (DO) bit set.

RFC 3225 3:
  Setting the DO bit to one in a query indicates to the server that the
  resolver is able to accept DNSSEC security RRs.  The DO bit cleared
  (set to zero) indicates the resolver is unprepared to handle DNSSEC
  security RRs and those RRs MUST NOT be returned in the response
  (unless DNSSEC security RRs are explicitly queried for).  The DO bit
  of the query MUST be copied in the response.
-/
/-- RFC 2308 5, 6 and RFC 2181 8: a response `r` a server sends at time `now`
to the query `q` from the entry `e` of its negative cache `c`.
* The entry is alive and covers every question (`NegativeEntry.Covers`).
* The RCODE is the denial's: NXDOMAIN for a name error, NOERROR with no
  answer of the type for NODATA (RFC 2308 2.1, 2.2).
* "it MUST add the cached SOA record to the authority section of the
  response with the TTL decremented by the amount of time it was stored in
  the cache" (RFC 2308 6), bounded by the entry's remaining lifetime `e.expires - now`
  (respecting local TTL capping under RFC 2308 5 and RFC 2181 8, matching
  `CacheServes`).
* "If a NXT record was cached along with SOA record it MUST be added to the
  authority section" (RFC 2308 6), and RFC 8020 2: the "resolver MUST return these NSEC or
  NSEC3 records in the response to the triggering query if the query had the
  DNSSEC OK (DO) bit set." (RFC 8020 2) RFC 3225 section 3 limits both to such queries:
  with DO clear "those RRs MUST NOT be returned in the response (unless
  DNSSEC security RRs are explicitly queried for)". -/
def NegativeCacheServes (now : Nat) (c : List NegativeEntry) (e : NegativeEntry)
    (q r : Message) : Prop :=
  e ∈ c ∧ now < e.expires ∧ q.question ≠ [] ∧ (∀ qn ∈ q.question, e.Covers qn) ∧
  (match e.denial with
    | .nameError => r.rcode = Rcode.nxDomain
    | .noData _ => r.rcode = Rcode.noError ∧ ¬ TerminalAnswer q r e.rclass) ∧
  (∃ s ∈ r.authority, SameRR s e.soa ∧ s.ttlRaw.val = e.expires - now) ∧
  (q.dnssecOk = true → ∀ x ∈ e.denialRecords, ∃ y ∈ r.authority, SameRR y x) ∧
  (q.dnssecOk = false →
    (∀ qn ∈ q.question, ¬ QuestionSelectsType qn.qtype.val 24 ∧
      ¬ QuestionSelectsType qn.qtype.val 30 ∧ ¬ QuestionSelectsType qn.qtype.val 47 ∧
      ¬ QuestionSelectsType qn.qtype.val 50 ∧ ¬ QuestionSelectsType qn.qtype.val 46) →
    ∀ y ∈ r.authority, isDenialRecord y = false ∧ isSignature y = false)

/- RFC text (verbatim):
RFC 2308 6:
  If a NXT record was cached along with SOA record it MUST be added to
  the authority section.  If a SIG record was cached along with a NXT
  record it SHOULD be added to the authority section.

RFC 2308 6:
  As with all answers coming from the cache, negative answers SHOULD
  have an implicit referral built into the answer.  This enables the
  resolver to locate an authoritative source.  An implicit referral is
  characterised by NS records in the authority section referring the
  resolver towards a authoritative source.  NXDOMAIN types 1 and 4
  responses contain implicit referrals as does NODATA type 1 response.
-/
/-- RFC 2308 6, the recommended choices: "If a SIG record was cached along
with a NXT record it SHOULD be added to the authority section" (RFC 2308 6; for the
queries RFC 3225 section 3 lets carry it, DO set), and "As with all answers
coming from the cache, negative answers SHOULD have an implicit referral
built into the answer ... characterised by NS records in the authority
section referring the resolver towards a authoritative source." (RFC 2308 6) -/
def NegativeCacheServesRecommended (e : NegativeEntry) (q r : Message) : Prop :=
  (q.dnssecOk = true → ∀ x ∈ e.signatures, ∃ y ∈ r.authority, SameRR y x) ∧
  ∃ ns ∈ r.authority, ns.type.val = RRType.ns ∧ ns.rclass = e.rclass

/- RFC text (verbatim):
RFC 8020 2:
  When an iterative caching DNS resolver receives an NXDOMAIN response,
  it SHOULD store it in its cache and then all names and resource
  record sets (RRsets) at or below that node SHOULD be considered
  unreachable.  Subsequent queries for such names SHOULD elicit an
  NXDOMAIN response.

RFC 8020 2:
  But, if a resolver has cached data under the NXDOMAIN cut, it MAY
  continue to send it as a reply (until the TTL of this cached data
  expires), since this may avoid additional processing when a query is
  received.  Section 6 provides more information about this.

RFC 8020 2:
  Another exception is that a validating resolver MAY decide to
  implement the "NXDOMAIN cut" behavior (described in the first
  paragraph of this section) only when the NXDOMAIN response has been
  validated with DNSSEC.  See Section 7 for the rationale.
-/
/-- RFC 8020 2, the recommended choice ("NXDOMAIN cut"): "When an iterative
caching DNS resolver receives an NXDOMAIN response, it SHOULD store it in
its cache and then all names and resource record sets (RRsets) at or below
that node SHOULD be considered unreachable. Subsequent queries for such
names SHOULD elicit an NXDOMAIN response." Storing it is
`NegativeCacheUpdate` with `caches`. `r` is the resolver's response at time
`now` to the query `q`, with the name errors `neg` and the data `cache` it
holds. The two exceptions the section gives are choices:
* "if a resolver has cached data under the NXDOMAIN cut, it MAY continue to
  send it as a reply (until the TTL of this cached data expires)": the
  answer is then served from `cache` (`CacheServes`);
* "a validating resolver MAY decide to implement the "NXDOMAIN cut" behavior
  ... only when the NXDOMAIN response has been validated with DNSSEC":
  `onlyValidated` is that decision, open to a validating resolver only, and
  `validated` says which entries were validated. -/
def NxDomainCutRecommended (validating onlyValidated : Bool)
    (validated : NegativeEntry → Prop) (now : Nat) (neg : List NegativeEntry)
    (cache : List CacheEntry) (q r : Message) : Prop :=
  (onlyValidated = true → validating = true) ∧
  ∀ e ∈ neg, now < e.expires → e.denial = .nameError →
    (onlyValidated = true → validated e) →
    ∀ qn ∈ q.question, qn.qclass = e.rclass → Name.AtOrBelow qn.qname e.name →
      r.rcode = Rcode.nxDomain ∨
        (r.answer ≠ [] ∧ ∀ a ∈ r.answer, CacheServes now cache true a)

/- RFC text (verbatim):
RFC 2308 7.2:
  A server MAY cache a dead server indication.  If it does so it MUST
  NOT be deemed dead for longer than five (5) minutes.  The indication
  MUST be stored against query tuple <query name, type, class, server
  IP address> unless there was a transport layer indication that the
  server does not exist, in which case it applies to all queries to
  that specific IP address.
-/
/-- RFC 2308 7.1 and 7.2: an optionally cached server failure or dead server
indication. -/
structure FailureEntry where
  /-- The server's IP address. -/
  server : Bytes
  /-- The query tuple <query name, type, class> the indication is stored
  against; `none` only for a dead server indication that "applies to all
  queries to that specific IP address". -/
  question : Option Question
  cached : Nat
  expires : Nat

/- RFC text (verbatim):
RFC 2308 7.1:
  In either case a resolver MAY cache a server failure response.  If it
  does so it MUST NOT cache it for longer than five (5) minutes, and it
  MUST be cached against the specific query tuple <query name, type,
  class, server IP address>.
-/
/-- RFC 2308 7.1: "a resolver MAY cache a server failure response. If it
does so it MUST NOT cache it for longer than five (5) minutes, and it MUST
be cached against the specific query tuple <query name, type, class, server
IP address>." -/
def ServerFailureCache (c : List FailureEntry) : Prop :=
  ∀ e ∈ c, e.expires ≤ e.cached + 300 ∧ e.question.isSome

/- RFC text (verbatim):
RFC 2308 7.2:
  Dead / Unreachable servers are servers that fail to respond in any
  way to a query or where the transport layer has provided an
  indication that the server does not exist or is unreachable.  A
  server may be deemed to be dead or unreachable if it has not
  responded to an outstanding query within 120 seconds.
-/
/-- RFC 2308 7.2: "A server may be deemed to be dead or unreachable if it
has not responded to an outstanding query within 120 seconds", or on a
transport layer indication "that the server does not exist or is
unreachable". `waited` is how long the query has been outstanding, in
seconds. -/
def DeadServerIndication (waited : Nat) (transportIndication : Bool) : Prop :=
  transportIndication = true ∨ 120 ≤ waited

/- RFC text (verbatim):
RFC 2308 7.2:
  A server MAY cache a dead server indication.  If it does so it MUST
  NOT be deemed dead for longer than five (5) minutes.  The indication
  MUST be stored against query tuple <query name, type, class, server
  IP address> unless there was a transport layer indication that the
  server does not exist, in which case it applies to all queries to
  that specific IP address.
-/
/-- RFC 2308 7.2: "A server MAY cache a dead server indication. If it does
so it MUST NOT be deemed dead for longer than five (5) minutes. The
indication MUST be stored against query tuple <query name, type, class,
server IP address> unless there was a transport layer indication that the
server does not exist, in which case it applies to all queries to that
specific IP address." `absent` says which entries rest on such an
indication. -/
def DeadServerCache (absent : FailureEntry → Prop) (c : List FailureEntry) : Prop :=
  ∀ e ∈ c, e.expires ≤ e.cached + 300 ∧ (e.question = none → absent e)

/- RFC text (verbatim):
RFC 2308 7.1:
  Server failures fall into two major classes.  The first is where a
  server can determine that it has been misconfigured for a zone.  This
  may be where it has been listed as a server, but not configured to be
  a server for the zone, or where it has been configured to be a server
  for the zone, but cannot obtain the zone data for some reason.  This
  can occur either because the zone file does not exist or contains
  errors, or because another server from which the zone should have
  been available either did not respond or was unable or unwilling to
  supply the zone.

  The second class is where the server needs to obtain an answer from
  elsewhere, but is unable to do so, due to network failures, other
  servers that don't reply, or return server failure errors, or
  similar.

  In either case a resolver MAY cache a server failure response.  If it
  does so it MUST NOT cache it for longer than five (5) minutes, and it
  MUST be cached against the specific query tuple <query name, type,
  class, server IP address>.

RFC 2308 7.2:
  Dead / Unreachable servers are servers that fail to respond in any
  way to a query or where the transport layer has provided an
  indication that the server does not exist or is unreachable.  A
  server may be deemed to be dead or unreachable if it has not
  responded to an outstanding query within 120 seconds.

  Examples of transport layer indications are:

     ICMP error messages indicating host, net or port unreachable.
     TCP resets
     IP stack error messages providing similar indications to those above.

  A server MAY cache a dead server indication.  If it does so it MUST
  NOT be deemed dead for longer than five (5) minutes.  The indication
  MUST be stored against query tuple <query name, type, class, server
  IP address> unless there was a transport layer indication that the
  server does not exist, in which case it applies to all queries to
  that specific IP address.
-/
/-- RFC 2308 7.1 and 7.2: admitting a failure or dead-server cache entry at
time `now` pins `e.cached = now` and caps `e.expires ≤ now + 300` (five minutes),
preventing future-dated `cached` timestamps from extending the five-minute limit. -/
def FailureCacheAdmit (now : Nat) (e : FailureEntry) : Prop :=
  e.cached = now ∧ e.expires ≤ now + 300

/-- RFC 2308 7.1: updating a server-failure cache at time `now`. Every retained
entry is active (`e.cached ≤ now < e.expires`), bounded by 5 minutes, and keyed
by a query tuple; every entry in `new` was either already active in `old` or
freshly admitted at `now` (`FailureCacheAdmit`). -/
def ServerFailureCacheUpdate (now : Nat) (old new : List FailureEntry) : Prop :=
  ServerFailureCache new ∧
  (∀ e ∈ new, e.cached ≤ now ∧ now < e.expires) ∧
  ∀ e ∈ new, (e ∈ old ∧ e.cached ≤ now ∧ now < e.expires) ∨ FailureCacheAdmit now e

/-- RFC 2308 7.2: updating a dead-server cache at time `now`. Every retained
entry is active (`e.cached ≤ now < e.expires`), bounded by 5 minutes, and
wildcard-question entries require a transport absence indication; every entry in
`new` was either already active in `old` or freshly admitted at `now`. -/
def DeadServerCacheUpdate (absent : FailureEntry → Prop) (now : Nat)
    (old new : List FailureEntry) : Prop :=
  DeadServerCache absent new ∧
  (∀ e ∈ new, e.cached ≤ now ∧ now < e.expires) ∧
  ∀ e ∈ new, (e ∈ old ∧ e.cached ≤ now ∧ now < e.expires) ∨ FailureCacheAdmit now e

/-- RFC 2308 7.1 and 7.2: the cached indication `e` applies at time `now`
to the question `qn` asked of `server`: the entry was cached no later than
`now` and has not expired (`e.cached ≤ now < e.expires`), is for that server
address, and is for that query tuple or for every query to the address. -/
def FailureEntry.Applies (e : FailureEntry) (now : Nat) (qn : Question) (server : Bytes) :
    Prop :=
  e.cached ≤ now ∧ now < e.expires ∧ e.server = server ∧
    ∀ t, e.question = some t → QuestionMatches t qn

/-! ## Transport -/

/- RFC text (verbatim):
RFC 791 3.1:
  Source Address:  32 bits

    The source address.  See section 3.2.

  Destination Address:  32 bits

    The destination address.  See section 3.2.

RFC 8200 3:
  Source Address      128-bit address of the originator of the
                      packet.  See [RFC4291].

  Destination Address 128-bit address of the intended recipient of
                      the packet (possibly not the ultimate
                      recipient, if a Routing header is present).
                      See [RFC4291] and Section 4.4.

RFC 1035 4.2.1:
  Messages sent using UDP user server port 53 (decimal).

  Messages carried by UDP are restricted to 512 bytes (not counting the IP
  or UDP headers).  Longer messages are truncated and the TC bit is set in
  the header.

  UDP is not acceptable for zone transfers, but is the recommended method
  for standard queries in the Internet.  Queries sent using UDP may be
  lost, and hence a retransmission strategy is required.  Queries or their
  responses may be reordered by the network, or by processing in name
  servers, so resolvers should not depend on them being returned in order.

  The optimal UDP retransmission policy will vary with performance of the
  Internet and the needs of the client, but the following are recommended:

     - The client should try other servers and server addresses
       before repeating a query to a specific address of a server.

     - The retransmission interval should be based on prior
       statistics if possible.  Too aggressive retransmission can
       easily slow responses for the community at large.  Depending
       on how well connected the client is to its expected servers,
       the minimum retransmission interval should be 2-5 seconds.

  More suggestions on server selection and retransmission policy can be
  found in the resolver section of this memo.

RFC 1035 4.2.2:
  Messages sent over TCP connections use server port 53 (decimal).  The
  message is prefixed with a two byte length field which gives the message
  length, excluding the two byte length field.  This length field allows
  the low-level processing to assemble a complete message before beginning
  to parse it.

  Several connection management policies are recommended:

     - The server should not block other activities waiting for TCP
       data.

     - The server should support multiple connections.

     - The server should assume that the client will initiate
       connection closing, and should delay closing its end of the
       connection until all outstanding client requests have been
       satisfied.

     - If the server needs to close a dormant connection to reclaim
       resources, it should wait until the connection has been idle
       for a period on the order of two minutes.  In particular, the
       server should allow the SOA and AXFR request sequence (which
       begins a refresh operation) to be made on a single connection.
       Since the server would be unable to answer queries anyway, a
       unilateral close or reset may be used instead of a graceful
       close.
-/
structure Endpoint where
  addr : Bytes
  port : Fin (2 ^ 16)
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 1035 4.2.1:
  Messages sent using UDP user server port 53 (decimal).

RFC 1035 4.2.2:
  Messages sent over TCP connections use server port 53 (decimal).  The
  message is prefixed with a two byte length field which gives the message
  length, excluding the two byte length field.  This length field allows
  the low-level processing to assemble a complete message before beginning
  to parse it.
-/
/-- RFC 1035 4.2.1: "Messages sent using UDP user server port 53 (decimal)." (RFC 1035 4.2.1)
RFC 1035 4.2.2: "Messages sent over TCP connections use server port 53 (decimal)." -/
def serverPort : Nat := 53

/- RFC text (verbatim):
RFC 1035 4.2.1:
  Messages sent using UDP user server port 53 (decimal).

RFC 1035 4.2.2:
  Messages sent over TCP connections use server port 53 (decimal).  The
  message is prefixed with a two byte length field which gives the message
  length, excluding the two byte length field.  This length field allows
  the low-level processing to assemble a complete message before beginning
  to parse it.
-/
/-- RFC 1035 4.2.1, 4.2.2: a query goes, over UDP or TCP, to one of the servers
the client configured (`servers`), at its address and the port configured for
it (any port; 53, `serverPort`, is the default a server entry gets when the
client names no port). With no configured server nothing is sent. With
`UdpReplyAddressing` the UDP reply then comes from that port. -/
def QueryAddressing (servers : List Endpoint) (dst : Endpoint) : Prop := dst ∈ servers

instance (servers : List Endpoint) (dst : Endpoint) : Decidable (QueryAddressing servers dst) :=
  inferInstanceAs (Decidable (dst ∈ servers))

/- RFC text (verbatim):
RFC 2181 4.2:
  Replies to all queries must be directed to the port from which they
  were sent.  When queries are received via TCP this is an inherent
  part of the transport protocol.  For queries received by UDP the
  server must take note of the source port and use that as the
  destination port in the response.  Replies should always be sent from
  the port to which they were directed.  Except in extraordinary
  circumstances, this will be the well known port assigned for DNS
  queries [RFC1700].

RFC 2181 4.1:
  To avoid these problems, servers when responding to queries using UDP
  must cause the reply to be sent with the source address field in the
  IP header set to the address that was in the destination address
  field of the IP header of the packet containing the query causing the
  response.  If this would cause the response to be sent from an IP
  address that is not permitted for this purpose, then the response may
  be sent from any legal IP address allocated to the server.  That
  address should be chosen to maximise the possibility that the client
  will be able to use it for further queries.  Servers configured in
  such a way that not all their addresses are equally reachable from
  all potential clients need take particular care when responding to
  queries sent to anycast, multicast, or similar, addresses.
-/
/-- RFC 2181 4.1, 4.2 (requirements, RFC 2181 3): a UDP reply goes to the
query's source address and port ("Replies to all queries must be directed
to the port from which they were sent", RFC 2181 4.2), from the address the query was
sent to ("must cause the reply to be sent with the source address field
... set to the address that was in the destination address field", RFC 2181 4.1), or, if
that address "is not permitted for this purpose" (RFC 2181 4.1), from "any legal IP
address allocated to the server" (RFC 2181 4.1), and from the port the query was sent to
("Replies should always be sent from the port to which they were
directed", RFC 2181 4.2). -/
def UdpReplyAddressing (permitted : Bytes → Prop) (serverAddrs : List Bytes)
    (qSrc qDst rSrc rDst : Endpoint) : Prop :=
  rDst = qSrc ∧
  permitted rSrc.addr ∧
  (rSrc.addr = qDst.addr ∨ (¬ permitted qDst.addr ∧ rSrc.addr ∈ serverAddrs)) ∧
  rSrc.port = qDst.port

/-! ### Forgery resilience (RFC 5452 section 9) -/

/- RFC text (verbatim):
RFC 1035 7.3:
  - Check the header for reasonableness.  Discard datagrams which
    are queries when responses are expected.

RFC 5452 4.2:
  DNS packets, both queries and responses, contain a question section.
  Incoming responses should be verified to have a question section that
  is equivalent to that of the outgoing query.

RFC 5452 9.1:
  A resolver implementation MUST match responses to all of the
  following attributes of the query:

  o  Source address against query destination address

  o  Destination address against query source address

  o  Destination port against query source port

  o  Query ID

  o  Query name

  o  Query class and type

  before applying DNS trustworthiness rules (see Section 5.4.1 of
  [RFC2181]).

  A mismatch and the response MUST be considered invalid.
-/
/-- RFC 1035 7.3 and RFC 5452 9.1: the outgoing message `q` is a query (`QR = 0`),
the incoming message `r` is a response (`QR = 1`; RFC 1035 7.3: "Discard
datagrams which are queries when responses are expected"), and `r` matches all
attributes RFC 5452 9.1 requires: Source address against query destination
address; Destination address against query source address; Destination port
against query source port; Query ID; Query name; Query class and type. `qSrc`
and `qDst` are the endpoints the query `q` went from and to, `rSrc` and `rDst`
those the response `r` came from and to. The query name, class and type are
those of the question section, which every response carries (RFC 5452 4.2);
names compare without ASCII case (RFC 1035 2.3.3). A response with no question
section therefore matches no query that has one. -/
def ResolverResponseMatches (qSrc qDst rSrc rDst : Endpoint) (q r : Message) : Prop :=
  q.header.qr = false ∧ r.header.qr = true ∧
  rSrc.addr = qDst.addr ∧ rDst.addr = qSrc.addr ∧ rDst.port = qSrc.port ∧
  r.header.id = q.header.id ∧
  Pairwise₂ QuestionMatches q.question r.question

/- RFC text (verbatim):
RFC 5452 9.1:
  before applying DNS trustworthiness rules (see Section 5.4.1 of
  [RFC2181]).

RFC 5452 9.1:
  A mismatch and the response MUST be considered invalid.

RFC 5452 9.2:
  In case a cryptographic verification of response validity is
  available (TSIG, SIG(0)), resolver implementations MAY waive above
  rules, and rely on this guarantee instead.
-/
/-- RFC 5452 9.1: the match is made "before applying DNS trustworthiness
rules" (RFC 5452 9.1; see Section 5.4.1 of RFC 2181), and "A mismatch and the response
MUST be considered invalid." (RFC 5452 9.1) `accepted` says whether the resolver takes `r`
as the response to `q`: uses it for the lookup, or lets it into a cache
(`CacheUpdate`, `NegativeCacheUpdate`). RFC 5452 9.2: "In case a cryptographic
verification of response validity is available (TSIG, SIG(0)), resolver
implementations MAY waive above rules, and rely on this guarantee instead":
`verified` says the response passed such a verification. -/
def ResolverResponseValid (verified : Bool) (qSrc qDst rSrc rDst : Endpoint)
    (q r : Message) (accepted : Bool) : Prop :=
  accepted = true → verified = true ∨ ResolverResponseMatches qSrc qDst rSrc rDst q r

/- RFC text (verbatim):
RFC 5452 9.2:
  o  Use an unpredictable source port for outgoing queries from the
     range of available ports (53, or 1024 and above) that is as large
     as possible and practicable;
-/
/-- RFC 5452 9.2: query source ports come from "the range of available ports
(53, or 1024 and above)". -/
def QueryPortRange (port : Fin (2 ^ 16)) : Prop := port.val = 53 ∨ 1024 ≤ port.val

/- RFC text (verbatim):
RFC 5452 9.2:
  Resolver implementations SHOULD provide means to avoid usage of
  certain ports.

RFC 5452 9.2:
  o  Use an unpredictable source port for outgoing queries from the
     range of available ports (53, or 1024 and above) that is as large
     as possible and practicable;
-/
/-- RFC 5452 9.2: "Resolver implementations SHOULD provide means to avoid
usage of certain ports", while the source port range MUST be "as large as
possible and practicable". `excluded` are the ports a resolver is set to
avoid, and `unavailable port` says the platform cannot use `port` for
queries (another service holds it, or the administrator reserved it). Each
excluded port is one the platform cannot use, so the range left is every
port of `QueryPortRange` the platform can use. -/
def PortExclusionsUnavailable (excluded : List (Fin (2 ^ 16)))
    (unavailable : Fin (2 ^ 16) → Prop) : Prop :=
  ∀ port ∈ excluded, unavailable port

/- RFC text (verbatim):
RFC 791 3.1:
  Source Address:  32 bits

RFC 791 3.1:
  Destination Address:  32 bits

RFC 8200 3:
  Source Address      128-bit address of the originator of the
                      packet.  See [RFC4291].

RFC 8200 3:
  Destination Address 128-bit address of the intended recipient of
                      the packet (possibly not the ultimate
                      recipient, if a Routing header is present).
                      See [RFC4291] and Section 4.4.
-/
/-- An endpoint is an actual IP endpoint. RFC 791 3.1: "Source Address: 32
bits", "Destination Address: 32 bits" (RFC 791 3.1); RFC 8200 3: "Source Address 128-bit
address of the originator of the packet", "Destination Address 128-bit
address of the intended recipient of the packet (possibly not the ultimate
recipient, if a Routing header is present)". So the address is four or
sixteen octets. The port is the UDP or TCP port of RFC 1035 4.2.1 and 4.2.2,
and an endpoint the transport supplies has a nonzero one. -/
def Endpoint.Valid (e : Endpoint) : Prop :=
  (e.addr.length = 4 ∨ e.addr.length = 16) ∧ 0 < e.port.val

/- RFC text (verbatim):
RFC 791 3.1:
  Source Address:  32 bits

    The source address.  See section 3.2.

  Destination Address:  32 bits

    The destination address.  See section 3.2.

RFC 8200 3:
  Source Address      128-bit address of the originator of the
                      packet.  See [RFC4291].

  Destination Address 128-bit address of the intended recipient of
                      the packet (possibly not the ultimate
                      recipient, if a Routing header is present).
                      See [RFC4291] and Section 4.4.
-/
/-- RFC 791 3.1 and RFC 8200 3: one IP header carries the source and the
destination address, both of its own version (32 bits in IPv4, 128 bits in
IPv6). So a datagram between `l` and `r` needs addresses of one family. -/
def Endpoint.SameFamily (l r : Endpoint) : Prop := l.addr.length = r.addr.length

instance (l r : Endpoint) : Decidable (Endpoint.SameFamily l r) :=
  inferInstanceAs (Decidable (l.addr.length = r.addr.length))

/- RFC text (verbatim):
RFC 5452 9.2:
  o  Use an unpredictable query ID for outgoing queries, utilizing the
     full range available (0-65535).

RFC 5452 9.2:
  o  Use an unpredictable source port for outgoing queries from the
     range of available ports (53, or 1024 and above) that is as large
     as possible and practicable;

RFC 5452 9.2:
  Resolver implementations SHOULD provide means to avoid usage of
  certain ports.
-/
/-- RFC 5452 9.2: "Resolver implementations MUST:" "Use an unpredictable
source port for outgoing queries from the range of available ports (53, or
1024 and above) that is as large as possible and practicable;" ... "Use an
unpredictable query ID for outgoing queries, utilizing the full range
available (0-65535)." `weight history id port` is the relative chance that
the query sent after `history` (everything an observer may have seen: every
earlier query and its ID and port among it) carries `id` from source port
`port`. `unavailable` is the platform/administrator unavailability predicate
shared with `PortExclusionsUnavailable`: every port of `QueryPortRange` that
is not `unavailable` receives the same positive count, and all other ports
receive zero. Thus a fixed-port resolver cannot pass unless the platform
genuinely makes every other port unavailable. -/
def UnpredictableQueryIdentity {History : Type} (unavailable : Fin (2 ^ 16) → Prop)
    (weight : History → Fin (2 ^ 16) → Fin (2 ^ 16) → Nat) : Prop :=
  ∀ history, ∃ count, 0 < count ∧ ∀ id port,
    (QueryPortRange port ∧ ¬ unavailable port → weight history id port = count) ∧
    (¬ (QueryPortRange port ∧ ¬ unavailable port) → weight history id port = 0)

/- RFC text (verbatim):
RFC 5452 9.2:
  Resolver implementations MUST:
-/
/-- RFC 5452 9.2: "Resolver implementations MUST: ... Use multiple different
source ports simultaneously in case of multiple outstanding queries".
`sources` holds the local endpoint of each query outstanding over UDP at one
time, one entry per query: no two share a source port. -/
def OutstandingPortsDiffer (sources : List Endpoint) : Prop :=
  sources.Pairwise fun a b => a.port ≠ b.port

/- RFC text (verbatim):
RFC 5452 9.2:
  Resolvers that have multiple IP addresses SHOULD use them in an
  unpredictable manner for outgoing queries.
-/
/-- RFC 5452 9.2, the recommended choice: "Resolvers that have multiple IP
addresses SHOULD use them in an unpredictable manner for outgoing queries."
`addresses` are the resolver's addresses a query to the server can be sent
from, and `weight history addr` the relative chance that the query sent
after `history` leaves from `addr`: the same positive count for each of
them, whatever came before. -/
def SourceAddressUnpredictableRecommended {History : Type} (addresses : List Bytes)
    (weight : History → Bytes → Nat) : Prop :=
  ∀ history, ∃ count, 0 < count ∧ ∀ addr,
    (addr ∈ addresses → weight history addr = count) ∧
    (addr ∉ addresses → weight history addr = 0)

/- RFC text (verbatim):
RFC 1035 4.2.1:
  Messages sent using UDP user server port 53 (decimal).

  Messages carried by UDP are restricted to 512 bytes (not counting the IP
  or UDP headers).  Longer messages are truncated and the TC bit is set in
  the header.

  UDP is not acceptable for zone transfers, but is the recommended method
  for standard queries in the Internet.  Queries sent using UDP may be
  lost, and hence a retransmission strategy is required.  Queries or their
  responses may be reordered by the network, or by processing in name
  servers, so resolvers should not depend on them being returned in order.

  The optimal UDP retransmission policy will vary with performance of the
  Internet and the needs of the client, but the following are recommended:

     - The client should try other servers and server addresses
       before repeating a query to a specific address of a server.

     - The retransmission interval should be based on prior
       statistics if possible.  Too aggressive retransmission can
       easily slow responses for the community at large.  Depending
       on how well connected the client is to its expected servers,
       the minimum retransmission interval should be 2-5 seconds.

  More suggestions on server selection and retransmission policy can be
  found in the resolver section of this memo.

RFC 6891 6.2.4:
  The responder's maximum payload size can change over time but can
  reasonably be expected to remain constant between two closely spaced
  sequential transactions, for example, an arbitrary QUERY used as a
  probe to discover a responder's maximum UDP payload size, followed
  immediately by an UPDATE that takes advantage of this size.  This is
  considered preferable to the outright use of TCP for oversized
  requests, if there is any reason to suspect that the responder
  implements EDNS, and if a request will not fit in the default
  512-byte payload size limit.
-/
/-- RFC 1035 4.2.1: a UDP message without EDNS is at most 512 octets.
RFC 6891 6.2.4: a requestor may exceed it up to a responder payload size it
has learned, and never past what one UDP datagram carries (RFC 768,
`udpMaxPayload`). -/
def UdpRequestFits (knownResponderPayload : Option Nat) (b : Bytes) : Prop :=
  b.length ≤ 512 ∨ ∃ n, knownResponderPayload = some n ∧ b.length ≤ min n udpMaxPayload

/- RFC text (verbatim):
RFC 1035 4.2.2:
  Messages sent over TCP connections use server port 53 (decimal).  The
  message is prefixed with a two byte length field which gives the message
  length, excluding the two byte length field.  This length field allows
  the low-level processing to assemble a complete message before beginning
  to parse it.

  Several connection management policies are recommended:

     - The server should not block other activities waiting for TCP
       data.

     - The server should support multiple connections.

     - The server should assume that the client will initiate
       connection closing, and should delay closing its end of the
       connection until all outstanding client requests have been
       satisfied.

     - If the server needs to close a dormant connection to reclaim
       resources, it should wait until the connection has been idle
       for a period on the order of two minutes.  In particular, the
       server should allow the SOA and AXFR request sequence (which
       begins a refresh operation) to be made on a single connection.
       Since the server would be unable to answer queries anyway, a
       unilateral close or reset may be used instead of a graceful
       close.

RFC 7766 8:
  DNS clients and servers SHOULD pass the two-octet length field, and
  the message described by that length field, to the TCP layer at the
  same time (e.g., in a single "write" system call) to make it more
  likely that all the data will be transmitted in a single TCP segment.
  This is for reasons of both efficiency and to avoid problems due to
  some DNS server implementations behaving undesirably when reading
  data from the TCP layer (due to a lack of clarity in previous
  documents).  For example, some DNS server implementations might abort
  a TCP session if the first "read" from the TCP layer does not contain
  both the length field and the entire message.

  To clarify, DNS servers MUST NOT close a connection simply because
  the first "read" from the TCP layer does not contain the entire DNS
  message, and servers SHOULD apply the connection timeouts as
  specified in Section 6.2.3.
-/
/-- RFC 1035 4.2.2, RFC 7766 8: on TCP each message is preceded by a two-octet
big-endian length that excludes itself. -/
def tcpFrame (b : Bytes) : Bytes := beBytes 2 b.length ++ b

/- RFC text (verbatim):
RFC 1035 4.2.2:
  Messages sent over TCP connections use server port 53 (decimal).  The
  message is prefixed with a two byte length field which gives the message
  length, excluding the two byte length field.  This length field allows
  the low-level processing to assemble a complete message before beginning
  to parse it.

  Several connection management policies are recommended:

     - The server should not block other activities waiting for TCP
       data.

     - The server should support multiple connections.

     - The server should assume that the client will initiate
       connection closing, and should delay closing its end of the
       connection until all outstanding client requests have been
       satisfied.

     - If the server needs to close a dormant connection to reclaim
       resources, it should wait until the connection has been idle
       for a period on the order of two minutes.  In particular, the
       server should allow the SOA and AXFR request sequence (which
       begins a refresh operation) to be made on a single connection.
       Since the server would be unable to answer queries anyway, a
       unilateral close or reset may be used instead of a graceful
       close.

RFC 7766 8:
  DNS clients and servers SHOULD pass the two-octet length field, and
  the message described by that length field, to the TCP layer at the
  same time (e.g., in a single "write" system call) to make it more
  likely that all the data will be transmitted in a single TCP segment.
  This is for reasons of both efficiency and to avoid problems due to
  some DNS server implementations behaving undesirably when reading
  data from the TCP layer (due to a lack of clarity in previous
  documents).  For example, some DNS server implementations might abort
  a TCP session if the first "read" from the TCP layer does not contain
  both the length field and the entire message.

  To clarify, DNS servers MUST NOT close a connection simply because
  the first "read" from the TCP layer does not contain the entire DNS
  message, and servers SHOULD apply the connection timeouts as
  specified in Section 6.2.3.
-/
/-- What a TCP sender may write for `m`: a framed encoding. The message must
fit the 16-bit length. -/
def TcpEncodes (m : Message) (s : Bytes) : Prop :=
  ∃ b, Encodes m b ∧ b.length < 2 ^ 16 ∧ s = tcpFrame b

/- RFC text (verbatim):
RFC 1035 4.1.1:
  TC              TrunCation - specifies that this message was truncated
                  due to length greater than that permitted on the
                  transmission channel.
-/
/-- A TCP response (RFC 1035 4.2.2, RFC 7766 8) to query `q`, stated against
the full response the responder built as `Truncation` is: `s` is what is
written on the connection, the framed encoding of `sent`. A response whose
encoding fits the length field goes out whole, and then TC is clear (RFC
1035 4.1.1: TC means "truncated due to length greater than that permitted on
the transmission channel"). -/
def TcpTruncation (q full : Message) (fb : Option Bytes) (sent : Message)
    (s : Bytes) : Prop :=
  ∃ rb, Truncation tcpMessageLimit q full fb sent rb ∧ s = tcpFrame rb

/- RFC text (verbatim):
RFC 1035 4.2.2:
  Messages sent over TCP connections use server port 53 (decimal).  The
  message is prefixed with a two byte length field which gives the message
  length, excluding the two byte length field.  This length field allows
  the low-level processing to assemble a complete message before beginning
  to parse it.
-/
/-- Split a received TCP byte stream into the complete messages it holds and
the incomplete rest still awaited (RFC 1035 4.2.2: the length field "allows
the low-level processing to assemble a complete message before beginning to
parse it"). -/
def deframe (s : Bytes) : List Bytes × Bytes :=
  if _h : 2 ≤ s.length ∧ 2 + be16 s 0 ≤ s.length then
    let (ms, rest) := deframe (s.drop (2 + be16 s 0))
    (slice s 2 (be16 s 0) :: ms, rest)
  else ([], s)
termination_by s.length
decreasing_by simp only [List.length_drop]; omega

/- RFC text (verbatim):
RFC 7766 5:
  Section 6.1.3.2 of [RFC1123] is updated: All general-purpose DNS
  implementations MUST support both UDP and TCP transport.

RFC 7766 5:
  o  Authoritative server implementations MUST support TCP so that they
     do not limit the size of responses to what fits in a single UDP
     packet.
-/
/-- RFC 7766 5: "All general-purpose DNS implementations MUST support both
UDP and TCP transport", and authoritative servers, recursive servers,
forwarders and stub resolvers each "MUST support TCP". -/
structure TransportSupport where
  udp : Bool
  tcp : Bool

/- RFC text (verbatim):
RFC 7766 5:
  Section 6.1.3.2 of [RFC1123] is updated: All general-purpose DNS
  implementations MUST support both UDP and TCP transport.

  o  Authoritative server implementations MUST support TCP so that they
     do not limit the size of responses to what fits in a single UDP
     packet.

  o  Recursive server (or forwarder) implementations MUST support TCP
     so that they do not prevent large responses from a TCP-capable
     server from reaching its TCP-capable clients.

  o  Stub resolver implementations (e.g., an operating system's DNS
     resolution library) MUST support TCP since to do otherwise would
     limit the interoperability between their own clients and upstream
     servers.

  Regarding the choice of when to use UDP or TCP, Section 6.1.3.2 of
  RFC 1123 also says:

     ... a DNS resolver or server that is sending a non-zone-transfer
     query MUST send a UDP query first.

  This requirement is hereby relaxed.  Stub resolvers and recursive
  resolvers MAY elect to send either TCP or UDP queries depending on
  local operational reasons.  TCP MAY be used before sending any UDP
  queries.  If the resolver already has an open TCP connection to the
  server, it SHOULD reuse this connection.  In essence, TCP ought to be
  considered a valid alternative transport to UDP, not purely a retry
  option.

  In addition, it is noted that all recursive and authoritative servers
  MUST send responses using the same transport as the query arrived on.
  In the case of TCP, this MUST also be the same connection.
-/
def SupportsBothTransports (t : TransportSupport) : Prop := t.udp = true ∧ t.tcp = true

/- RFC text (verbatim):
RFC 7766 6.2.1.1:
  DNS servers (especially recursive) MUST expect to receive pipelined
  queries.  The server SHOULD process TCP queries concurrently, just as
  it would for UDP.  The server SHOULD answer all pipelined queries,
  even if they are received in quick succession.  The handling of
  responses to pipelined queries is covered in Section 7.
-/
/-- RFC 7766 6.2.1.1: "DNS servers (especially recursive) MUST expect to
receive pipelined queries." `s` is everything the server has received on
one connection and `handled` the messages it has taken up as queries, in
order. Every complete framed message in `s` is taken up, whatever came
before it on the connection and whether or not earlier ones are answered
yet; the incomplete rest is kept for later (`deframe`). -/
def PipelinedQueriesHandled (s : Bytes) (handled : List Bytes) : Prop :=
  handled = (deframe s).1

/- RFC text (verbatim):
RFC 7766 6.2.1.1:
  DNS servers (especially recursive) MUST expect to receive pipelined
  queries.  The server SHOULD process TCP queries concurrently, just as
  it would for UDP.  The server SHOULD answer all pipelined queries,
  even if they are received in quick succession.  The handling of
  responses to pipelined queries is covered in Section 7.
-/
/-- RFC 7766 6.2.1.1, the recommended choice: "The server SHOULD answer all
pipelined queries, even if they are received in quick succession."
`answered` are the queries among the complete messages of `s` that the
server has answered (or will answer) on the connection. -/
def PipelinedQueriesAnsweredRecommended (s : Bytes) (answered : List Bytes) : Prop :=
  ∃ extra, answered.Perm ((deframe s).1 ++ extra)

/- RFC text (verbatim):
RFC 1035 4.2.2:
  Messages sent over TCP connections use server port 53 (decimal).  The
  message is prefixed with a two byte length field which gives the message
  length, excluding the two byte length field.  This length field allows
  the low-level processing to assemble a complete message before beginning
  to parse it.

  Several connection management policies are recommended:

     - The server should not block other activities waiting for TCP
       data.

     - The server should support multiple connections.

     - The server should assume that the client will initiate
       connection closing, and should delay closing its end of the
       connection until all outstanding client requests have been
       satisfied.

     - If the server needs to close a dormant connection to reclaim
       resources, it should wait until the connection has been idle
       for a period on the order of two minutes.  In particular, the
       server should allow the SOA and AXFR request sequence (which
       begins a refresh operation) to be made on a single connection.
       Since the server would be unable to answer queries anyway, a
       unilateral close or reset may be used instead of a graceful
       close.

RFC 7766 6.2.3:
  To mitigate the risk of unintentional server overload, DNS clients
  MUST take care to minimise the idle time of established DNS-over-TCP
  sessions made to any individual server.  DNS clients SHOULD close the
  TCP connection of an idle session, unless an idle timeout has been
  established using some other signalling mechanism, for example,
  [edns-tcp-keepalive].

  To mitigate the risk of unintentional server overload, it is
  RECOMMENDED that the default server application-level idle period be
  on the order of seconds, but no particular value is specified.  In
  practice, the idle period can vary dynamically, and servers MAY allow
  idle connections to remain open for longer periods as resources
  permit.  A timeout of at least a few seconds is advisable for normal
  operations to support those clients that expect the SOA and AXFR
  request sequence to be made on a single connection as originally
  specified in [RFC1035].  Servers MAY use zero timeouts when they are
  experiencing heavy load or are under attack.

  DNS messages delivered over TCP might arrive in multiple segments.  A
  DNS server that resets its idle timeout after receiving a single
  segment might be vulnerable to a "slow-read attack".  For this
  reason, servers SHOULD reset the idle timeout on the receipt of a
  full DNS message, rather than on receipt of any part of a DNS
  message.

RFC 7766 6.2.4:
  Under normal operation DNS clients typically initiate connection
  closing on idle connections; however, DNS servers can close the
  connection if the idle timeout set by local policy is exceeded.
  Also, connections can be closed by either end under unusual
  conditions such as defending against an attack or system failure/
  reboot.

  DNS clients SHOULD retry unanswered queries if the connection closes
  before receiving all outstanding responses.  No specific retry
  algorithm is specified in this document.

  If a DNS server finds that a DNS client has closed a TCP session (or
  if the session has been otherwise interrupted) before all pending
  responses have been sent, then the server MUST NOT attempt to send
  those responses.  Of course, the DNS server MAY cache those
  responses.
-/
/-- Why a server closes its end of a TCP connection. -/
inductive TcpCloseCause where
  /-- The only cause: a read did not hold the length field and the entire
  message. -/
  | incompleteRead
  /-- Any other cause (idle timeout, resource limits, the client closed,
  an error). -/
  | other
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 7766 8:
  To clarify, DNS servers MUST NOT close a connection simply because
  the first "read" from the TCP layer does not contain the entire DNS
  message, and servers SHOULD apply the connection timeouts as
  specified in Section 6.2.3.
-/
/-- RFC 7766 8: "DNS servers MUST NOT close a connection simply because the
first "read" from the TCP layer does not contain the entire DNS message";
the incomplete octets stay buffered (`deframe`). -/
def TcpCloseAllowed (cause : TcpCloseCause) : Prop := cause ≠ .incompleteRead

/- RFC text (verbatim):
RFC 1035 4.2.2:
  - The server should assume that the client will initiate
    connection closing, and should delay closing its end of the
    connection until all outstanding client requests have been
    satisfied.

RFC 1035 4.2.2:
  - If the server needs to close a dormant connection to reclaim
    resources, it should wait until the connection has been idle
    for a period on the order of two minutes.  In particular, the
    server should allow the SOA and AXFR request sequence (which
    begins a refresh operation) to be made on a single connection.
    Since the server would be unable to answer queries anyway, a
    unilateral close or reset may be used instead of a graceful
    close.
-/
/-- RFC 1035 4.2.2, the recommended choice: "The server should assume that
the client will initiate connection closing, and should delay closing its
end of the connection until all outstanding client requests have been
satisfied", and "If the server needs to close a dormant connection to
reclaim resources, it should wait until the connection has been idle".
`outstanding` are the queries received on the connection and not yet
answered; `clientClosed` says the client has closed its end; `dormant` says
the server closes an idle connection to reclaim resources (how long it
waits is listed as left out in the header). -/
def TcpCloseRecommended (cause : TcpCloseCause) (outstanding : List Message)
    (clientClosed dormant : Bool) : Prop :=
  TcpCloseAllowed cause ∧ outstanding = [] ∧ (clientClosed = true ∨ dormant = true)

/- RFC text (verbatim):
RFC 7766 5:
  Section 6.1.3.2 of [RFC1123] is updated: All general-purpose DNS
  implementations MUST support both UDP and TCP transport.

  o  Authoritative server implementations MUST support TCP so that they
     do not limit the size of responses to what fits in a single UDP
     packet.

  o  Recursive server (or forwarder) implementations MUST support TCP
     so that they do not prevent large responses from a TCP-capable
     server from reaching its TCP-capable clients.

  o  Stub resolver implementations (e.g., an operating system's DNS
     resolution library) MUST support TCP since to do otherwise would
     limit the interoperability between their own clients and upstream
     servers.

  Regarding the choice of when to use UDP or TCP, Section 6.1.3.2 of
  RFC 1123 also says:

     ... a DNS resolver or server that is sending a non-zone-transfer
     query MUST send a UDP query first.

  This requirement is hereby relaxed.  Stub resolvers and recursive
  resolvers MAY elect to send either TCP or UDP queries depending on
  local operational reasons.  TCP MAY be used before sending any UDP
  queries.  If the resolver already has an open TCP connection to the
  server, it SHOULD reuse this connection.  In essence, TCP ought to be
  considered a valid alternative transport to UDP, not purely a retry
  option.

  In addition, it is noted that all recursive and authoritative servers
  MUST send responses using the same transport as the query arrived on.
  In the case of TCP, this MUST also be the same connection.

RFC 7766 6.2.4:
  Under normal operation DNS clients typically initiate connection
  closing on idle connections; however, DNS servers can close the
  connection if the idle timeout set by local policy is exceeded.
  Also, connections can be closed by either end under unusual
  conditions such as defending against an attack or system failure/
  reboot.

  DNS clients SHOULD retry unanswered queries if the connection closes
  before receiving all outstanding responses.  No specific retry
  algorithm is specified in this document.

  If a DNS server finds that a DNS client has closed a TCP session (or
  if the session has been otherwise interrupted) before all pending
  responses have been sent, then the server MUST NOT attempt to send
  those responses.  Of course, the DNS server MAY cache those
  responses.
-/
/-- RFC 7766 5: responses use the transport, and for TCP the connection, the
query arrived on. RFC 7766 6.2.4: once the client has closed the connection
or the session has otherwise been interrupted, pending responses must not
be sent. -/
inductive Transport where
  | udp
  | tcp (connection : Nat)
deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 7766 5:
  Section 6.1.3.2 of [RFC1123] is updated: All general-purpose DNS
  implementations MUST support both UDP and TCP transport.

  o  Authoritative server implementations MUST support TCP so that they
     do not limit the size of responses to what fits in a single UDP
     packet.

  o  Recursive server (or forwarder) implementations MUST support TCP
     so that they do not prevent large responses from a TCP-capable
     server from reaching its TCP-capable clients.

  o  Stub resolver implementations (e.g., an operating system's DNS
     resolution library) MUST support TCP since to do otherwise would
     limit the interoperability between their own clients and upstream
     servers.

  Regarding the choice of when to use UDP or TCP, Section 6.1.3.2 of
  RFC 1123 also says:

     ... a DNS resolver or server that is sending a non-zone-transfer
     query MUST send a UDP query first.

  This requirement is hereby relaxed.  Stub resolvers and recursive
  resolvers MAY elect to send either TCP or UDP queries depending on
  local operational reasons.  TCP MAY be used before sending any UDP
  queries.  If the resolver already has an open TCP connection to the
  server, it SHOULD reuse this connection.  In essence, TCP ought to be
  considered a valid alternative transport to UDP, not purely a retry
  option.

  In addition, it is noted that all recursive and authoritative servers
  MUST send responses using the same transport as the query arrived on.
  In the case of TCP, this MUST also be the same connection.
-/
def ResponseTransportOk (queryOn responseOn : Transport) (sessionUnavailable : Bool) : Prop :=
  responseOn = queryOn ∧ (∀ c, queryOn = .tcp c → sessionUnavailable = false)

/- RFC text (verbatim):
RFC 7766 6.2.4:
  Under normal operation DNS clients typically initiate connection
  closing on idle connections; however, DNS servers can close the
  connection if the idle timeout set by local policy is exceeded.
  Also, connections can be closed by either end under unusual
  conditions such as defending against an attack or system failure/
  reboot.

  DNS clients SHOULD retry unanswered queries if the connection closes
  before receiving all outstanding responses.  No specific retry
  algorithm is specified in this document.

  If a DNS server finds that a DNS client has closed a TCP session (or
  if the session has been otherwise interrupted) before all pending
  responses have been sent, then the server MUST NOT attempt to send
  those responses.  Of course, the DNS server MAY cache those
  responses.
-/
/-- RFC 7766 6.2.4: derive unavailability from both closure and interruption
rather than letting an interrupted connection appear available. -/
def SessionUnavailable (clientClosed interrupted : Bool) : Bool := clientClosed || interrupted

/- RFC text (verbatim):
RFC 1035 4.2:
  The DNS assumes that messages will be transmitted as datagrams or in a
  byte stream carried by a virtual circuit.  While virtual circuits can be
  used for any DNS activity, datagrams are preferred for queries due to
  their lower overhead and better performance.  Zone refresh activities
  must use virtual circuits because of the need for reliable transfer.

RFC 1035 4.2.1:
  UDP is not acceptable for zone transfers, but is the recommended method
  for standard queries in the Internet.  Queries sent using UDP may be
  lost, and hence a retransmission strategy is required.  Queries or their
  responses may be reordered by the network, or by processing in name
  servers, so resolvers should not depend on them being returned in order.
-/
/-- RFC 1035 4.2: "Zone refresh activities must use virtual circuits because
of the need for reliable transfer", and 4.2.1: "UDP is not acceptable for
zone transfers". The receiving side: `q` is a query received on `on`, and
`r` the response the server sends for it (`none`: no response). A server
that receives a query whose QTYPE is AXFR (252) over UDP does not transfer
the zone over UDP: its response carries no answer RRs. -/
def AxfrTransportOk (q : Message) (on : Transport) (r : Option Message) : Prop :=
  (∃ qn ∈ q.question, qn.qtype.val = RRType.axfr) → on = .udp →
    (∀ x, r = some x → x.answer = [])

/- RFC text (verbatim):
RFC 1035 4.2.1:
  UDP is not acceptable for zone transfers, but is the recommended method
  for standard queries in the Internet.  Queries sent using UDP may be
  lost, and hence a retransmission strategy is required.  Queries or their
  responses may be reordered by the network, or by processing in name
  servers, so resolvers should not depend on them being returned in order.
-/
/-- The sending side of RFC 1035 4.2 and 4.2.1: the stack sends no query
whose QTYPE is AXFR over UDP. -/
def AxfrQueryTransportOk (q : Message) (on : Transport) : Prop :=
  (∃ qn ∈ q.question, qn.qtype.val = RRType.axfr) → on ≠ .udp

/- RFC text (verbatim):
RFC 7766 5:
  This requirement is hereby relaxed.  Stub resolvers and recursive
  resolvers MAY elect to send either TCP or UDP queries depending on
  local operational reasons.  TCP MAY be used before sending any UDP
  queries.  If the resolver already has an open TCP connection to the
  server, it SHOULD reuse this connection.  In essence, TCP ought to be
  considered a valid alternative transport to UDP, not purely a retry
  option.

RFC 7766 6.2.1:
  One perceived disadvantage to DNS over TCP is the added connection
  setup latency, generally equal to one RTT.  To amortise connection
  setup costs, both clients and servers SHOULD support connection reuse
  by sending multiple queries and responses over a single persistent
  TCP connection.
-/
/-- RFC 7766 5: "If the resolver already has an open TCP connection to the
server, it SHOULD reuse this connection", and RFC 7766 6.2.1: "both clients and
servers SHOULD support connection reuse". The recommended choice:
`openToServer` counts the client's open TCP connections to the server that
can take the query (not being closed by either end), and `opensNew` says
whether the client opens a new connection for the query. -/
def ConnectionReuseRecommended (openToServer : Nat) (opensNew : Bool) : Prop :=
  0 < openToServer → opensNew = false

/- RFC text (verbatim):
RFC 7766 6.2.2:
  To mitigate the risk of unintentional server overload, DNS clients
  MUST take care to minimize the number of concurrent TCP connections
  made to any individual server.  It is RECOMMENDED that for any given
  client/server interaction there SHOULD be no more than one connection
  for regular queries, one for zone transfers, and one for each
  protocol that is being used on top of TCP (for example, if the
  resolver was using TLS).  However, it is noted that certain primary/
  secondary configurations with many busy zones might need to use more
  than one TCP connection for zone transfers for operational reasons
  (for example, to support concurrent transfers of multiple zones).
-/
/-- RFC 7766 6.2.2: "DNS clients MUST take care to minimize the number of
concurrent TCP connections made to any individual server. It is RECOMMENDED
that for any given client/server interaction there SHOULD be no more than
one connection for regular queries". The MUST sets no number of its own;
this recommendation is a concrete way to reduce it, not a definition of
the qualitative MUST. `regular` counts the
client's concurrent TCP connections to one server for regular queries.
(Zone transfer connections and connections for protocols over TCP such as
TLS are left out, see the header.) -/
def ConcurrentConnectionsRecommended (regular : Nat) : Prop := regular ≤ 1

/- RFC text (verbatim):
RFC 7766 3:
  o  Idle DNS-over-TCP session: Clients and servers view application-
     level idleness differently.  A DNS client considers an established
     DNS-over-TCP session to be idle when it has no pending queries to
     send and there are no outstanding responses.  A DNS server
     considers an established DNS-over-TCP session to be idle when it
     has sent responses to all the queries it has received on that
     connection.

RFC 7766 6.2.3:
  To mitigate the risk of unintentional server overload, DNS clients
  MUST take care to minimise the idle time of established DNS-over-TCP
  sessions made to any individual server.  DNS clients SHOULD close the
  TCP connection of an idle session, unless an idle timeout has been
  established using some other signalling mechanism, for example,
  [edns-tcp-keepalive].

  To mitigate the risk of unintentional server overload, it is
  RECOMMENDED that the default server application-level idle period be
  on the order of seconds, but no particular value is specified.  In
  practice, the idle period can vary dynamically, and servers MAY allow
  idle connections to remain open for longer periods as resources
  permit.  A timeout of at least a few seconds is advisable for normal
  operations to support those clients that expect the SOA and AXFR
  request sequence to be made on a single connection as originally
  specified in [RFC1035].  Servers MAY use zero timeouts when they are
  experiencing heavy load or are under attack.

  DNS messages delivered over TCP might arrive in multiple segments.  A
  DNS server that resets its idle timeout after receiving a single
  segment might be vulnerable to a "slow-read attack".  For this
  reason, servers SHOULD reset the idle timeout on the receipt of a
  full DNS message, rather than on receipt of any part of a DNS
  message.
-/
/-- RFC 7766 sections 3 and 6.2.3: a client session is idle only when no
queries await sending and no responses are outstanding. -/
def ClientSessionIdle (queued outstanding : List Message) : Prop :=
  queued = [] ∧ outstanding = []

/- RFC text (verbatim):
RFC 7766 6.2.3:
  To mitigate the risk of unintentional server overload, DNS clients
  MUST take care to minimise the idle time of established DNS-over-TCP
  sessions made to any individual server.  DNS clients SHOULD close the
  TCP connection of an idle session, unless an idle timeout has been
  established using some other signalling mechanism, for example,
  [edns-tcp-keepalive].

  To mitigate the risk of unintentional server overload, it is
  RECOMMENDED that the default server application-level idle period be
  on the order of seconds, but no particular value is specified.  In
  practice, the idle period can vary dynamically, and servers MAY allow
  idle connections to remain open for longer periods as resources
  permit.  A timeout of at least a few seconds is advisable for normal
  operations to support those clients that expect the SOA and AXFR
  request sequence to be made on a single connection as originally
  specified in [RFC1035].  Servers MAY use zero timeouts when they are
  experiencing heavy load or are under attack.

  DNS messages delivered over TCP might arrive in multiple segments.  A
  DNS server that resets its idle timeout after receiving a single
  segment might be vulnerable to a "slow-read attack".  For this
  reason, servers SHOULD reset the idle timeout on the receipt of a
  full DNS message, rather than on receipt of any part of a DNS
  message.
-/
/-- RFC 7766 6.2.3: the recommended client action closes an idle session
unless an idle timeout was established by a signalling mechanism. This is
a connection-state obligation even though the RFC sets no numeric timeout. -/
def ClientIdleCloseRecommended (queued outstanding : List Message)
    (negotiatedIdleTimeout : Option Nat) (closed : Bool) : Prop :=
  ClientSessionIdle queued outstanding → negotiatedIdleTimeout = none → closed = true

/- RFC text (verbatim):
RFC 7766 6.2.3:
  To mitigate the risk of unintentional server overload, DNS clients
  MUST take care to minimise the idle time of established DNS-over-TCP
  sessions made to any individual server.  DNS clients SHOULD close the
  TCP connection of an idle session, unless an idle timeout has been
  established using some other signalling mechanism, for example,
  [edns-tcp-keepalive].

  To mitigate the risk of unintentional server overload, it is
  RECOMMENDED that the default server application-level idle period be
  on the order of seconds, but no particular value is specified.  In
  practice, the idle period can vary dynamically, and servers MAY allow
  idle connections to remain open for longer periods as resources
  permit.  A timeout of at least a few seconds is advisable for normal
  operations to support those clients that expect the SOA and AXFR
  request sequence to be made on a single connection as originally
  specified in [RFC1035].  Servers MAY use zero timeouts when they are
  experiencing heavy load or are under attack.

  DNS messages delivered over TCP might arrive in multiple segments.  A
  DNS server that resets its idle timeout after receiving a single
  segment might be vulnerable to a "slow-read attack".  For this
  reason, servers SHOULD reset the idle timeout on the receipt of a
  full DNS message, rather than on receipt of any part of a DNS
  message.
-/
/-- RFC 7766 6.2.3: reset the server idle timer on complete messages, not
individual TCP segments. `buffer` is the previous incomplete frame suffix
and `segment` newly received bytes. -/
def IdleTimerResetRecommended (buffer segment : Bytes) (reset : Bool) : Prop :=
  reset = (!(deframe (buffer ++ segment)).1.isEmpty)

/- RFC text (verbatim):
RFC 7766 6.2.3:
  To mitigate the risk of unintentional server overload, it is
  RECOMMENDED that the default server application-level idle period be
  on the order of seconds, but no particular value is specified.

RFC 7766 6.2.4:
  Under normal operation DNS clients typically initiate connection
  closing on idle connections; however, DNS servers can close the
  connection if the idle timeout set by local policy is exceeded.

RFC 1035 4.2.2:
  - If the server needs to close a dormant connection to reclaim
    resources, it should wait until the connection has been idle
    for a period on the order of two minutes.  In particular, the
    server should allow the SOA and AXFR request sequence (which
    begins a refresh operation) to be made on a single connection.
    Since the server would be unable to answer queries anyway, a
    unilateral close or reset may be used instead of a graceful
    close.
-/
/-- The server has an application-level idle period, `idle` milliseconds
("it is RECOMMENDED that the default server application-level idle period
be on the order of seconds, but no particular value is specified", RFC 7766
6.2.3), and a connection that has received no whole DNS message for that
long is no longer open: the server closes it ("DNS servers can close the
connection if the idle timeout set by local policy is exceeded", RFC 7766
6.2.4; "a unilateral close or reset may be used", RFC 1035 4.2.2).
`last` is when the connection last received a whole message, or opened
(`IdleTimerResetRecommended` says when the timer restarts), `now` the
time, and `connOpen` whether the server still holds the connection open
then. -/
def ServerIdleTimeoutRecommended (idle last now : Nat) (connOpen : Bool) : Prop :=
  last + idle ≤ now → connOpen = false

/- RFC text (verbatim):
RFC 7766 6.2.1.1:
  Due to the historical use of TCP primarily for zone transfer and
  truncated responses, no existing RFC discusses the idea of pipelining
  DNS queries over a TCP connection.

  In order to achieve performance on par with UDP, DNS clients SHOULD
  pipeline their queries.  When a DNS client sends multiple queries to
  a server, it SHOULD NOT wait for an outstanding reply before sending
  the next query.  Clients SHOULD treat TCP and UDP equivalently when
  considering the time at which to send a particular query.

  It is likely that DNS servers need to process pipelined queries
  concurrently and also send out-of-order responses over TCP in order
  to provide the level of performance possible with UDP transport.  If
  TCP performance is of importance, clients might find it useful to use
  server processing times as input to server and transport selection
  algorithms.

  DNS servers (especially recursive) MUST expect to receive pipelined
  queries.  The server SHOULD process TCP queries concurrently, just as
  it would for UDP.  The server SHOULD answer all pipelined queries,
  even if they are received in quick succession.  The handling of
  responses to pipelined queries is covered in Section 7.
-/
/-- RFC 7766 6.2.1.1: clients should not defer a ready query solely to await
another response; servers should process queries concurrently. The inputs
identify the scheduling cause, independently of unrelated resource limits. -/
def PipeliningRecommended (waitingOnlyForReply serializingOnlyForOrder : Bool) : Prop :=
  waitingOnlyForReply = false ∧ serializingOnlyForOrder = false

/- RFC text (verbatim):
RFC 1035 4.2.2:
  Messages sent over TCP connections use server port 53 (decimal).  The
  message is prefixed with a two byte length field which gives the message
  length, excluding the two byte length field.  This length field allows
  the low-level processing to assemble a complete message before beginning
  to parse it.

  Several connection management policies are recommended:

     - The server should not block other activities waiting for TCP
       data.

     - The server should support multiple connections.

     - The server should assume that the client will initiate
       connection closing, and should delay closing its end of the
       connection until all outstanding client requests have been
       satisfied.

     - If the server needs to close a dormant connection to reclaim
       resources, it should wait until the connection has been idle
       for a period on the order of two minutes.  In particular, the
       server should allow the SOA and AXFR request sequence (which
       begins a refresh operation) to be made on a single connection.
       Since the server would be unable to answer queries anyway, a
       unilateral close or reset may be used instead of a graceful
       close.
-/
/-- RFC 1035 4.2.2: TCP reads should not block other server activities and
the server should support multiple connections. RFC 7766 6.2.2 permits a
server connection limit, so this is a capability, not unlimited acceptance. -/
def TcpServerSchedulingRecommended (blocksOtherWork supportsMultiple : Bool) : Prop :=
  blocksOtherWork = false ∧ supportsMultiple = true

/- RFC 7766 6.2.2: "To mitigate the risk of unintentional server overload,
DNS clients MUST take care to minimize the number of concurrent TCP
connections made to any individual server. It is RECOMMENDED that for any
given client/server interaction there SHOULD be no more than one connection
for regular queries, one for zone transfers, and one for each protocol that
is being used on top of TCP (for example, if the resolver was using TLS)." (RFC 7766 6.2.2)
RFC 7766 6.2.3: "To mitigate the risk of unintentional server overload, DNS clients
MUST take care to minimise the idle time of established DNS-over-TCP
sessions made to any individual server. DNS clients SHOULD close the TCP
connection of an idle session, unless an idle timeout has been established
using some other signalling mechanism, for example, [edns-tcp-keepalive]."
The two MUSTs give neither a number nor an optimum: what they require is
care, and the RFC itself names the measures that take it. Those measures are
stated above: `ConnectionReuseRecommended` and
`ConcurrentConnectionsRecommended` (6.2.2: at most one connection for
regular queries, reusing an open one), and `ClientSessionIdle` with
`ClientIdleCloseRecommended` (6.2.3: close an idle session unless an idle
timeout was negotiated). A client meets the MUSTs by meeting them. -/

/- RFC text (verbatim):
RFC 7766 6.2.4:
  DNS clients SHOULD retry unanswered queries if the connection closes
  before receiving all outstanding responses.  No specific retry
  algorithm is specified in this document.
-/
/-- RFC 7766 6.2.4: "DNS clients SHOULD retry unanswered queries if the
connection closes before receiving all outstanding responses." The
recommended choice: `outstanding` are the queries on the connection still
unanswered when it closed, and `retried` the queries the client sends again
afterwards; each unanswered question is asked again. -/
def RetryAfterCloseRecommended (outstanding retried : List Message) : Prop :=
  ∀ q ∈ outstanding, ∃ q' ∈ retried, Pairwise₂ QuestionMatches q.question q'.question

/- RFC text (verbatim):
RFC 7766 8:
  DNS clients and servers SHOULD pass the two-octet length field, and
  the message described by that length field, to the TCP layer at the
  same time (e.g., in a single "write" system call) to make it more
  likely that all the data will be transmitted in a single TCP segment.
  This is for reasons of both efficiency and to avoid problems due to
  some DNS server implementations behaving undesirably when reading
  data from the TCP layer (due to a lack of clarity in previous
  documents).  For example, some DNS server implementations might abort
  a TCP session if the first "read" from the TCP layer does not contain
  both the length field and the entire message.
-/
/-- RFC 7766 8: "DNS clients and servers SHOULD pass the two-octet length
field, and the message described by that length field, to the TCP layer at
the same time (e.g., in a single "write" system call)". The recommended
choice: `writes` are the octet strings handed to the TCP layer, in order;
each is one or more whole framed messages, so no length field is handed
over apart from its message. -/
def TcpWritesRecommended (writes : List Bytes) : Prop :=
  ∀ w ∈ writes, w ≠ [] ∧ (deframe w).2 = []

/-! ## Wire examples from the format rules

These examples check boundary distinctions, including recognizable OPT
errors and a later pointer to an SRV target. -/

section
set_option maxRecDepth 8192

private def sampleHeader : Header := ⟨0, false, 0, false, false, false, false, 0, 0⟩
private def sampleQuery : Message := ⟨sampleHeader, [⟨[[97]], 1, 1⟩], [], [], []⟩
private def sampleNs : RR := ⟨[[116]], 2, 1, 60, .ns [[110]]⟩
private def sampleSoa : RR := ⟨[], 6, 1, 3600, .soa [[110]] [[114]] 1 60 30 3600 90⟩
private def sampleAlias : RR := ⟨[[97]], 5, 1, 60, .cname [[116]]⟩
private def sampleFull (answers authority : List RR) (code : Fin 16 := 0)
    (aa : Bool := false) : Message :=
  ⟨{ sampleHeader with qr := true, aa := aa, rcode := code },
    sampleQuery.question, answers, authority, []⟩

/-- Octet 3 of the header is RA, Z, AD, CD and RCODE from the most
significant bit (RFC 2535 6.1): 0x20 is AD, 0x10 is CD, 0x40 is Z. -/
example : (decodeHeader [0, 0, 1, 0x20]).ad = true ∧ (decodeHeader [0, 0, 1, 0x20]).zBit = false ∧
    (decodeHeader [0, 0, 1, 0x10]).cd = true ∧ (decodeHeader [0, 0, 1, 0x10]).zBit = false ∧
    (decodeHeader [0, 0, 1, 0x40]).zBit = true ∧ (decodeHeader [0, 0, 1, 0x40]).ad = false ∧
    (decodeHeader [0, 0, 1, 0x40]).cd = false := by
  decide

/-- RFC 6840 5.7, RFC 4035 4.6: a query with AD set, and one with AD and CD
set, meet the sender rules for queries. -/
example : QuerySenderRules { sampleQuery with header := { sampleHeader with z := 2 } } ∧
    QuerySenderRules { sampleQuery with header := { sampleHeader with z := 3 } } := by
  simp +decide [QuerySenderRules, SenderRules, sampleQuery, sampleHeader, Message.records,
    Message.additionalRRs]

/-- RFC 1035 4.1.1, RFC 6895 2: a query with the Z bit (header bit 9) set
breaks the sender rules, with or without AD and CD. -/
example : ∀ z : Fin 8, 4 ≤ z.val →
    ¬ SenderRules { sampleQuery with header := { sampleHeader with z := z } } := by
  intro z hz h
  exact absurd h.1 (by simpa [sampleQuery] using hz)

/-- A response with AD clear meets the AD rule even when nothing is
authentic; one with AD set and an answer does not. -/
example : AdResponseRule (fun _ => False) (sampleFull [sampleAlias] []) ∧
    ¬ AdResponseRule (fun _ => False)
      { sampleFull [sampleAlias] [] with header := { sampleHeader with qr := true, z := 2 } } := by
  refine ⟨adResponseRule_of_ad_false _ (by decide), ?_⟩
  intro h
  have := h rfl (by decide) sampleAlias (by simp [sampleFull])
  simp [CnameSynthesizable, sampleAlias] at this

/-- The same two responses, decided: a server that considers nothing
authentic may not set AD on an answer. -/
example : AdResponseRule (fun _ => False) (sampleFull [sampleAlias] []) ∧
    ¬ AdResponseRule (fun _ => False)
      { sampleFull [sampleAlias] [] with header := { sampleHeader with qr := true, z := 2 } } := by
  decide

/-- RFC 2308 section 2: both ordinary and CNAME-preceded referrals need
their NS, including the mixed authoritative-CNAME case with AA set. -/
example : AuthorityRequired sampleQuery (sampleFull [] [sampleNs]) sampleNs ∧
    AuthorityRequired sampleQuery (sampleFull [sampleAlias] [sampleNs] 0 true) sampleNs := by
  simp +decide [AuthorityRequired, TerminalAnswer, QuestionSelectsType, sampleQuery,
    sampleFull, sampleAlias, sampleNs, RRType.any, RRType.mailb, RRType.maila,
    RRType.mb, RRType.mg, RRType.mr, RRType.md, RRType.mf]

/-- RFC 2308 sections 2 and 3: NXDOMAIN, NODATA and a CNAME followed by
NODATA all require SOA; accompanying NS data does not become a referral. -/
example : AuthorityRequired sampleQuery (sampleFull [] [sampleSoa] 3 true) sampleSoa ∧
    AuthorityRequired sampleQuery (sampleFull [] [sampleSoa] 0 true) sampleSoa ∧
    AuthorityRequired sampleQuery (sampleFull [sampleAlias] [sampleNs, sampleSoa] 0 true) sampleSoa ∧
    ¬ AuthorityRequired sampleQuery (sampleFull [sampleAlias] [sampleNs, sampleSoa] 0 true) sampleNs := by
  simp +decide [AuthorityRequired, TerminalAnswer, QuestionSelectsType, sampleQuery,
    sampleFull, sampleAlias, sampleNs, sampleSoa, RRType.any, RRType.mailb,
    RRType.maila, RRType.mb, RRType.mg, RRType.mr, RRType.md, RRType.mf]

/-! RFC 1034 4.3.2 step 3a and RFC 4035 2.5: a query for `a` RRSIG answered
with an RRSIG and a CNAME to `t`, both owned by `a`; `t` is a zone cut.
`TerminalAnswer` reads the answer as given: a CNAME in it was followed. The
zone rules decide whether the CNAME belongs there (`BesideCnameAnswers`: an
RRSIG beside the CNAME at the node answers without it). -/

private def sigQuery : Message := ⟨sampleHeader, [⟨[[97]], 46, 1⟩], [], [], []⟩
private def sigA : RR := ⟨[[97]], 46, 1, 60, .unknown [0]⟩
private def sigFull (answers authority : List RR) : Message :=
  ⟨{ sampleHeader with qr := true, aa := true }, sigQuery.question, answers, authority, []⟩

/-- The RRSIG beside the CNAME does not end the answer: the referral at the
CNAME's target needs its NS. -/
example : AuthorityRequired sigQuery (sigFull [sigA, sampleAlias] [sampleNs]) sampleNs := by
  refine Or.inr ⟨rfl, rfl, ?_, ?_⟩
  · intro ht
    obtain ⟨r, hr, -, -, hs, hx⟩ := ht ⟨[[97]], 46, 1⟩ (by simp [sigQuery]) (Or.inl rfl)
    simp only [sigFull, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rcases hx with hx | hx
      · exact absurd hx (by decide)
      · exact hx ⟨sampleAlias, by simp [sigFull], rfl, rfl, rfl⟩
    · exact absurd hs (by decide)
  · rintro ⟨x, hx, hxt, -⟩
    simp only [sigFull, List.mem_singleton] at hx
    subst hx
    exact absurd hxt (by decide)

/-- The same RRSIG at a name with no CNAME is the terminal answer: NS data
beside it is optional. -/
example : ¬ AuthorityRequired sigQuery (sigFull [sigA] [sampleNs]) sampleNs := by
  have terminal : TerminalAnswer sigQuery (sigFull [sigA] [sampleNs]) 1 := by
    intro qn hqn _
    have eq : qn = ⟨[[97]], 46, 1⟩ := by simpa [sigQuery] using hqn
    subst qn
    refine ⟨sigA, by simp [sigFull], rfl, .question _ rfl, Or.inl rfl, Or.inr ?_⟩
    rintro ⟨c, hc, -, hct, -⟩
    simp only [sigFull, List.mem_singleton] at hc
    subst hc
    exact absurd hct (by decide)
  rintro (h | h)
  · rcases h.1 with h | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · exact h.2.2.1 terminal

/-- QTYPE ANY matches the CNAME (step 3a): the CNAME itself ends the
answer, with the RRSIG beside it. -/
example : TerminalAnswer { sigQuery with question := [⟨[[97]], 255, 1⟩] }
    (sigFull [sampleAlias, sigA] []) 1 := by
  intro qn hqn _
  have eq : qn = ⟨[[97]], 255, 1⟩ := by simpa using hqn
  subst qn
  exact ⟨sampleAlias, by simp [sigFull], rfl, .question _ rfl, by decide, Or.inl rfl⟩

/-- RFC 2181 section 9: NS authority beside a completed positive answer
is optional. Its mere presence must not force TC if it is omitted. -/
example : let a : RR := ⟨[[97]], 1, 1, 60, .a 1⟩
    ¬ AuthorityRequired sampleQuery (sampleFull [a] [sampleNs] 0 true) sampleNs := by
  dsimp
  have terminal : TerminalAnswer sampleQuery
      (sampleFull [⟨[[97]], 1, 1, 60, .a 1⟩] [sampleNs] 0 true) 1 := by
    intro qn hqn
    have eq : qn = ⟨[[97]], 1, 1⟩ := by simpa [sampleQuery] using hqn
    subst qn
    intro _
    refine ⟨⟨[[97]], 1, 1, 60, .a 1⟩, by simp [sampleFull], rfl, ?_, Or.inl rfl, ?_⟩
    · exact AnswerName.question _ (by rfl)
    · right
      rintro ⟨c, hc, -, hct, -⟩
      simp only [sampleFull, List.mem_singleton] at hc
      subst hc
      exact absurd hct (by decide)
  intro required
  rcases required with required | required
  · rcases required.1 with h | ⟨-, h⟩
    · exact (by decide : sampleNs.type.val ≠ RRType.soa) h
    · exact (by decide : isDnssecAuthorityType sampleNs.type.val ≠ true) h
  · exact required.2.2.1 terminal

/-- CLASS ANY can combine a positive answer in one class and a referral in
another. Neither that answer nor an SOA in another class makes the NS
optional (RFC 1035 section 4.1.2; RFC 2181 sections 5.1 and 6). -/
example : let q := { sampleQuery with question := [⟨[[97]], 1, 255⟩] }
    let ns := { sampleNs with rclass := 3 }
    let a : RR := ⟨[[97]], 1, 1, 60, .a 1⟩
    let full := { sampleFull [a] [ns, sampleSoa] with question := q.question }
    AuthorityRequired q full ns := by
  simp +decide [AuthorityRequired, TerminalAnswer, sampleQuery, sampleFull, sampleNs, sampleSoa]

/-- RFC 2308 sections 3 and 4: the ordinary TTL is not raised to MINIMUM;
the negative SOA instead uses min(3600, 90). -/
example : ZoneResponseTtl ⟨[], []⟩ [sampleNs]
      sampleNs sampleNs ∧
    NegativeSoaTtl ⟨[], []⟩ [sampleSoa] sampleQuery
      (sampleFull [] [{ sampleSoa with ttlRaw := 90 }] 3 true) := by
  constructor
  · simp +decide [ZoneResponseTtl, SameRR, SameRRSet, Name.AtOrBelow, Name.Equiv]
  · intro source member _ _ _ _
    have eq : source = sampleSoa := by simpa using member
    subst source
    refine ⟨[[110]], [[114]], 1, 60, 30, 3600, 90,
      rfl, { sampleSoa with ttlRaw := 90 }, by simp [sampleFull], ?_, rfl⟩
    simp +decide [SameRR, SameRRSet, Name.Equiv]

/-- RFC 2782 Target: root denotes unavailable service and causes no address
lookups. Other parsed SRV targets retain dual-stack additional processing. -/
example : additionalTarget ⟨[], 33, 1, 60, .fields [0, 0, 0, 0, 0, 80] [[]] []⟩ = none ∧
    additionalTarget ⟨[], 33, 1, 60, .fields [0, 0, 0, 0, 0, 80] [[[120]]] []⟩ =
      some ([[120]], true) := by decide +kernel

/-- A mixed CNAME/referral with its NS omitted and TC clear is forbidden,
for every channel limit and every pair of encoder byte strings. -/
example (limit : Nat) (fb : Option Bytes) (rb : Bytes) :
    ¬ Truncation limit sampleQuery (sampleFull [sampleAlias] [sampleNs] 0 true) fb
      (sampleFull [sampleAlias] [] 0 true) rb := by
  intro h
  have needed : AuthorityRequired sampleQuery
      (sampleFull [sampleAlias] [sampleNs] 0 true) sampleNs := by
    simp +decide [AuthorityRequired, TerminalAnswer, QuestionSelectsType, sampleQuery,
      sampleFull, sampleAlias, sampleNs, RRType.any, RRType.mailb, RRType.maila,
      RRType.mb, RRType.mg, RRType.mr, RRType.md, RRType.mf]
  have tc := truncation_required_tc h sampleNs
    (by simp [Message.records, sampleFull])
    (Or.inr (Or.inl ⟨by simp [sampleFull], needed⟩))
    (by decide +kernel)
  cases tc

/-- The same rejection applies to a negative response that silently drops
its required SOA. An external authority predicate cannot bypass this rule. -/
example (limit : Nat) (fb : Option Bytes) (rb : Bytes) :
    ¬ Truncation limit sampleQuery (sampleFull [] [sampleSoa] 3 true) fb
      (sampleFull [] [] 3 true) rb := by
  intro h
  have needed : AuthorityRequired sampleQuery (sampleFull [] [sampleSoa] 3 true) sampleSoa := by
    simp +decide [AuthorityRequired, sampleFull, sampleSoa]
  have tc := truncation_required_tc h sampleSoa
    (by simp [Message.records, sampleFull])
    (Or.inr (Or.inl ⟨by simp [sampleFull], needed⟩))
    (by simp [Message.records, sampleFull, Message.additionalRRs])
  cases tc


/-! RFC 9471 sections 3.1 and 3.2: one referral for `w.t` with the same
delegation of `t` in each case: `t NS n.t` (in-domain) and `t NS s`
(outside `t`, the sibling case). -/

private def glueQuery : Message := ⟨sampleHeader, [⟨[[119], [116]], 1, 1⟩], [], [], []⟩
private def inDomainNs : RR := ⟨[[116]], 2, 1, 60, .ns [[110], [116]]⟩
private def siblingNs : RR := ⟨[[116]], 2, 1, 60, .ns [[115]]⟩
private def inDomainGlue : RR := ⟨[[110], [116]], 1, 1, 60, .a 1⟩
private def siblingGlue : RR := ⟨[[115]], 1, 1, 60, .a 2⟩
private def glueReferral (glue : List RR) (tc : Bool) : Message :=
  ⟨{ sampleHeader with qr := true, tc := tc }, glueQuery.question, [],
    [inDomainNs, siblingNs], glue.map .rr⟩

private theorem findSome_none {α β : Type} (l : List α) :
    l.findSome? (fun _ => (none : Option β)) = none :=
  List.findSome?_eq_none_iff.mpr fun _ _ => rfl

private theorem glue_ns_required (glue : List RR) (tc : Bool) :
    AuthorityRequired glueQuery (glueReferral glue tc) inDomainNs := by
  simp +decide [AuthorityRequired, TerminalAnswer, QuestionSelectsType, glueQuery,
    glueReferral, inDomainNs, siblingNs, RRType.any, RRType.mailb, RRType.maila,
    RRType.mb, RRType.mg, RRType.mr, RRType.md, RRType.mf, Message.rcode, Message.opt?,
    List.findSome?_map, Function.comp_def, findSome_none]

/-- The address of `n.t` is in-domain glue; the address of `s` is not. -/
example (glue : List RR) (tc : Bool) :
    InDomainGlue glueQuery (glueReferral glue tc) inDomainGlue ∧
      ¬ InDomainGlue glueQuery (glueReferral glue tc) siblingGlue := by
  refine ⟨⟨by decide, inDomainNs, by simp [glueReferral], glue_ns_required glue tc, by decide,
    rfl, [[110], [116]], rfl, rfl, by simp +decide [Name.AtOrBelow]⟩, ?_⟩
  rintro ⟨_, ns, hns, _, _, _, t, hd, he, hb⟩
  simp only [glueReferral, List.mem_cons, List.not_mem_nil, or_false] at hns
  rcases hns with rfl | rfl
  · simp only [inDomainNs, RData.ns.injEq] at hd
    subst hd
    exact absurd he (by simp +decide [Name.Equiv])
  · simp only [siblingNs, RData.ns.injEq] at hd
    subst hd
    exact absurd hb (by simp +decide [Name.AtOrBelow])

/-- Case 2: only the in-domain glue does not fit. A referral sent without
it and with TC clear is forbidden, for every limit and encoding. -/
example (limit : Nat) (fb : Option Bytes) (rb : Bytes) :
    ¬ Truncation limit glueQuery (glueReferral [inDomainGlue, siblingGlue] false) fb
      (glueReferral [siblingGlue] false) rb := by
  intro h
  have tc := truncation_required_tc h inDomainGlue
    (by simp [Message.records, glueReferral, Message.additionalRRs])
    (Or.inr (Or.inr ⟨by simp [glueReferral, Message.additionalRRs],
      by decide, inDomainNs, by simp [glueReferral], glue_ns_required _ _, by decide,
      rfl, [[110], [116]], rfl, rfl, by simp +decide [Name.AtOrBelow]⟩))
    (by simp +decide)
  cases tc

/-- Case 3: only the sibling glue does not fit. Its omission alone is no
reason for TC, so a referral sent without it has TC clear. -/
example (limit : Nat) (fb : Option Bytes) (rb : Bytes) (tc : Bool)
    (h : Truncation limit glueQuery (glueReferral [inDomainGlue, siblingGlue] false) fb
      (glueReferral [inDomainGlue] tc) rb) : tc = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, htc, _⟩ := h
  cases tc
  · rfl
  · obtain ⟨r, hr, hneed, hmiss⟩ := htc.mp rfl
    have hr' : r = siblingGlue := by
      simp [Message.records, glueReferral, Message.additionalRRs] at hr hmiss
      rcases hr with rfl | rfl | rfl | rfl <;> simp_all
    subst hr'
    rcases hneed with ha | ⟨ha, _⟩ | ⟨_, ⟨_, ns, hns, _, _, _, t, hd, he, hb⟩⟩
    · simp [glueReferral] at ha
    · simp [glueReferral, siblingGlue, inDomainNs, siblingNs] at ha
    · simp only [glueReferral, List.mem_cons, List.not_mem_nil, or_false] at hns
      rcases hns with rfl | rfl
      · simp only [inDomainNs, RData.ns.injEq] at hd
        subst hd
        exact absurd he (by simp +decide [Name.Equiv])
      · simp only [siblingNs, RData.ns.injEq] at hd
        subst hd
        exact absurd hb (by simp +decide [Name.AtOrBelow])

/-- RFC 1034 section 4.3.2 and RFC 4343 section 3: an alias of `a` whose
target is spelled `T` reaches the A RR owned by `t`, so the response is a
positive terminal answer, not a negative one. -/
example :
    TerminalAnswer sampleQuery
      (sampleFull [⟨[[97]], 5, 1, 60, .cname [[84]]⟩, ⟨[[116]], 1, 1, 60, .a 1⟩] []) 1 := by
  intro qn hq _
  have hqn : qn = ⟨[[97]], 1, 1⟩ := by simpa [sampleQuery] using hq
  subst hqn
  refine ⟨⟨[[116]], 1, 1, 60, .a 1⟩, by simp [sampleFull], rfl, ?_, by decide, ?_⟩
  · exact .equiv [[84]] [[116]]
      (.cname ⟨[[97]], 5, 1, 60, .cname [[84]]⟩ [[84]] (by simp [sampleFull]) rfl rfl rfl
        (.question _ rfl) (by decide) (by decide))
      (by unfold Name.Equiv; decide)
  · right
    rintro ⟨c, hc, -, hct, hcn⟩
    simp only [sampleFull, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact absurd hcn (by unfold Name.Equiv; decide)
    · exact absurd hct (by decide)
/-- A complete two-answer packet: one extension RR followed by an A RR
whose owner points into the preceding RDATA. The first RDATA starts at 23. -/
private def extensionPacket (type : Nat) (data : Bytes) (target : Nat) : Bytes :=
  [0, 0, 128, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] ++ beBytes 2 type ++
  [0, 1, 0, 0, 0, 60] ++ beBytes 2 data.length ++ data ++
  [192, target.toUInt8, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 1, 2, 3, 4]

/-- RFC 3597 section 3: opaque bytes, even pointer-shaped ones, are retained
exactly. Unknown RDATA never mutates the table of parsed name fields. -/
example : decodeRData [192, 12, 1, 120, 0] true [] .unknown 0 5 =
    .ok (.unknown [192, 12, 1, 120, 0], []) := by rfl

/-- RFC 2230 section 3 and RFC 2874 section 3.1: KX/A6 are IN-specific;
other classes are unknown formats. A6 reception ignores leading pad bits. -/
example : rdataFormat 36 3 = .unknown ∧ rdataFormat 38 3 = .unknown ∧
    (decodeRData [127, 255, 0] true [] .a6 0 3).isOk = true := by decide +kernel

/-- RFC 3597 section 4: every named legacy format is decompressed by the
recommended receiver, while the same bytes cannot be emitted by a sender.
The pointer refers to a completed root owner at offset 12. -/
example : (let cases : List (RDataFormat × Bytes) :=
    [(.rp, [192, 12, 192, 12]), (.afsdb, [0, 1, 192, 12]),
     (.rt, [0, 1, 192, 12]), (.sig, List.replicate 18 0 ++ [192, 12, 1]),
     (.px, [0, 1, 192, 12, 192, 12]), (.nxt, [192, 12, 0, 0, 0, 2]),
     (.naptr, [0, 1, 0, 1, 0, 0, 0, 192, 12]),
     (.srv, [0, 1, 0, 2, 0, 80, 192, 12])]
    cases.all (fun (fmt, data) =>
      let msg := List.replicate 23 0 ++ data
      (decodeRData msg true [(12, [])] fmt 23 msg.length).isOk &&
      !(decodeRData msg false [(12, [])] fmt 23 msg.length).isOk)) = true := by decide +kernel

/-- RFC 3597 sections 3 and 4: legacy SRV is expanded to a relocatable
target, preserving its fixed fields; the received pointer is not copied. -/
example : (let wire := extensionPacket 33 [0, 1, 0, 2, 0, 80, 192, 12] 29
    match decodeLenient wire with
    | .ok m => (m.answer.map RR.rdata).head? ==
        some (.fields [0, 1, 0, 2, 0, 80] [[]] [])
    | .error _ => false) = true := by decide +kernel

/-- RFC 4034 section 3.1.7 and RFC 1035 section 4.1.4: an actual RRSIG
signer name is available to a later compressed owner. -/
example : (match decode (extensionPacket 46 (List.replicate 18 0 ++ [1, 120, 0, 7]) 41) with
    | .ok m => m.answer.map RR.name == [[], [[120]]]
    | .error _ => false) = true := by decide +kernel

/-- A signature's coincidental name-shaped bytes are not a name field.
Both profiles reject the pointer, rather than scanning binary payloads. -/
example : (let wire := extensionPacket 46 (List.replicate 18 0 ++ [1, 120, 0, 1, 121, 0]) 44
    match decode wire, decodeLenient wire with
    | .error .pointerNotPrior, .error .pointerNotPrior => true
    | _, _ => false) = true := by decide +kernel

/-- RFC 1183 section 2.2: both RP names introduce exact occurrences. -/
example : (match decode (extensionPacket 17 [1, 120, 0, 1, 121, 0] 26) with
    | .ok m => m.answer.map RR.name == [[], [[121]]]
    | .error _ => false) = true := by decide +kernel

/-- RFC 3597 sections 2 and 3: unknown binary data stays exact, and its
name-shaped bytes do not introduce pointer targets in either profile. -/
example : (let wire := extensionPacket 65400 [1, 120, 0] 23
    match decode wire, decodeLenient wire with
    | .error .pointerNotPrior, .error .pointerNotPrior => true
    | _, _ => false) = true := by decide +kernel

/-- RFC 3403 section 4.1: an overrun character-string cannot swallow the
NAPTR replacement; RFC 2782 Target: the target must fill RDLENGTH. -/
example : (match decodeRData [0, 0, 0, 0, 8] true [] .naptr 0 5,
    decodeRData [0, 0, 0, 0, 0, 80, 0, 0] true [] .srv 0 8 with
    | .error .characterStringPastEnd, .error .rdataLengthMismatch => true
    | _, _ => false) = true := by decide +kernel

/-- RFC 3597 section 4: unlike legacy SIG, RRSIG compression is not
enabled by the recommended compatibility profile. -/
example : (decodeRData (List.replicate 18 0 ++ [192, 0, 1]) true [(0, [])]
    .rrsig 0 21).isOk = false := by decide +kernel

/-- RFC 9460 section 2.2: duplicate service parameter keys fail the wire
envelope grammar, while unknown parameter values are retained. -/
example : (decodeRData [0, 1, 0, 0, 9, 0, 0, 0, 9, 0, 0] false []
      .svcb 0 11).isOk = false ∧
    (decodeRData [0, 1, 0, 0, 9, 0, 1, 255] false [] .svcb 0 8).isOk = true :=
  by decide +kernel

/-- RFC 1035 4.1.1: the header is mandatory. -/
example : decode [] = .error .headerTooShort := by rfl

/-- RFC 6891 section 7: an OPT identified by TYPE still requires FORMERR
when the rest of its fixed fields is missing. -/
example : MustReplyFormErr false
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 41] := by
  unfold MustReplyFormErr
  decide +kernel

/-- RFC 6891 section 7: an OPT RDLENGTH extending beyond the datagram also
requires FORMERR, even though option parsing has not started. -/
example : MustReplyFormErr false
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
     0, 0, 41, 2, 0, 0, 0, 0, 0, 0, 1] := by
  unfold MustReplyFormErr
  decide +kernel

/-- RFC 1035 4.1.4 and RFC 2782 Target: an uncompressed SRV target is a
prior name occurrence available to a later compressed owner. -/
example : (match decode
    [0, 0, 128, 0, 0, 0, 0, 2, 0, 0, 0, 0,
     0, 0, 33, 0, 1, 0, 0, 0, 60, 0, 9, 0, 0, 0, 0, 0, 80, 1, 120, 0,
     192, 29, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4, 1, 2, 3, 4] with
    | .ok m => m.answer.map RR.name == [[], [[120]]]
    | .error _ => false) = true := by decide +kernel

/-- RFC 1035 4.1.4, RFC 3597 section 7: a lowercase second name may use a
pointer to an earlier uppercase spelling. Canonical meaning and literal
spelling must both agree, so a bare case-insensitive comparison is not used. -/
example : (let wire : Bytes :=
    [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0,
     1, 65, 0, 0, 1, 0, 1, 192, 12, 0, 1, 0, 1]
    match decode wire with
    | .ok actual =>
      let source := { actual with question :=
        [{ qname := [[65]], qtype := 1, qclass := 1 },
         { qname := [[97]], qtype := 1, qclass := 1 }] }
      actual.canon == source.canon && source.literalSpelling wire
    | .error _ => false) = true := by decide +kernel

/-- RFC 3597 section 3: without a pointer, changing literal case is not
justified by compression. -/
example : Name.literalSpelling [1, 65, 0] 0 [[97]] = false := by decide +kernel

end

/-! ## RFC examples

These are the actual offsets and names of RFC 1035 section 4.1.4 and
the reverse-address examples of RFC 1035 section 3.5 and RFC 3596
section 2.5. Padding represents the unrelated fields omitted in the RFC
diagram. The compression table is built by decoding each preceding field.
-/

section RfcExamples
set_option maxRecDepth 8192

private def compressionDiagram : Bytes :=
  List.replicate 20 0 ++ [1, 70, 3, 73, 83, 73, 4, 65, 82, 80, 65, 0] ++
  List.replicate 8 0 ++ [3, 70, 79, 79, 192, 20] ++
  List.replicate 18 0 ++ [192, 26] ++ List.replicate 26 0 ++ [0]

/-- RFC 1035 section 4.1.4: F.ISI.ARPA, FOO.F.ISI.ARPA, ARPA and root. -/
example : (match (do
    let (a, ae, ta) ← decodeName compressionDiagram [] 93 20
    let (b, be, tb) ← decodeName compressionDiagram ta 93 40
    let (c, ce, tc) ← decodeName compressionDiagram tb 93 64
    let (d, de, _) ← decodeName compressionDiagram tc 93 92
    pure (a, ae, b, be, c, ce, d, de) : Except DecodeError _) with
    | .ok result => result ==
      ([asciiLabel "F", asciiLabel "ISI", asciiLabel "ARPA"], 32,
       [asciiLabel "FOO", asciiLabel "F", asciiLabel "ISI", asciiLabel "ARPA"], 46,
       [asciiLabel "ARPA"], 66, [], 93)
    | .error _ => false) = true := by decide +kernel

/-- RFC 1035 section 3.5: the four gateway interfaces in its example. -/
example : ([0x0a020016, 0x1a000067, 0x0a00004d, 0x120a0004] : List (Fin (2^32))).map
    inAddrArpaName =
    ([ ["22", "0", "2", "10"], ["103", "0", "0", "26"],
       ["77", "0", "0", "10"], ["4", "0", "10", "18"] ].map
      fun labels => (labels ++ ["in-addr", "arpa"]).map asciiLabel) := by decide

/-- RFC 1035 section 3.5 explicitly locates address 10.2.0.52 here. -/
example : inAddrArpaName 0x0a020034 =
    (["52", "0", "2", "10", "in-addr", "arpa"].map asciiLabel) := by decide

/-- RFC 3596 section 2.5: 4321:0:1:2:3:4:567:89ab. -/
example : ip6ArpaName 0x432100000001000200030004056789ab =
    (["b", "a", "9", "8", "7", "6", "5", "0", "4", "0", "0", "0",
      "3", "0", "0", "0", "2", "0", "0", "0", "1", "0", "0", "0",
      "0", "0", "0", "0", "1", "2", "3", "4", "ip6", "arpa"].map asciiLabel) := by decide

/-- Rejections: a pointer into padding, a forward pointer and a self pointer
are not previously completed name occurrences (RFC 1035 section 4.1.4). -/
example : ([readLabels [192, 0] [] 2 0,
    readLabels [192, 2, 0] [] 3 0,
    readLabels (compressionDiagram ++ [192, 19]) [] 95 93].all
      fun r => match r with
        | .error .pointerNotPrior => true
        | _ => false) = true := by decide +kernel

/-- Rejections: reserved label tags and missing label bytes
(RFC 1035 section 3.1 and RFC 6891 section 5). -/
example : (match readLabels [64, 0] [] 2 0, readLabels [128, 0] [] 2 0,
    readLabels [3, 65] [] 2 0 with
    | .error .extendedLabelType, .error .reservedLabelType, .error .nameOutOfBounds => true
    | _, _, _ => false) = true := by decide +kernel

/-- A query whose QNAME starts with the extended label octet 0x41
(RFC 6891 section 5). -/
private def binaryLabelQuery : Bytes :=
  [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 65, 0, 0, 1, 0, 1]

/-- Both decoding profiles stop at the extended label. -/
example : ([decodeWith false binaryLabelQuery, decodeWith true binaryLabelQuery].all
      fun r => match r with
        | .error .extendedLabelType => true
        | _ => false) = true := by decide +kernel

/-- A forwarder that passes every octet string passes binary labels
(RFC 6891 section 5). -/
example : ¬ ForwarderNoBinaryLabels (fun _ => True) := by
  intro h
  have places : placesBinaryLabel binaryLabelQuery = true := by decide +kernel
  have passed := h binaryLabelQuery trivial
  rw [places] at passed
  cases passed

/-- An OPT RR in the answer section, then an authority RR whose owner
starts with 0x41. Decoding stops at the OPT RR (RFC 6891 6.1.1), but the
message still places the binary label. -/
private def optThenBinaryLabel : Bytes :=
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0] ++ [0, 0, 41, 16, 0, 0, 0, 0, 0, 0, 0] ++
    [65, 8, 170, 0]

example : ([decodeWith false optThenBinaryLabel, decodeWith true optThenBinaryLabel].all
      fun r => match r with
        | .error .optOutsideAdditional => true
        | _ => false) = true ∧
    placesBinaryLabel optThenBinaryLabel = true := by decide +kernel

/-- A forwarder that passes only that message passes a binary label. -/
example : ¬ ForwarderNoBinaryLabels (fun b => b = optThenBinaryLabel) := by
  intro h
  have places : placesBinaryLabel optThenBinaryLabel = true := by decide +kernel
  have passed := h optThenBinaryLabel rfl
  rw [places] at passed
  cases passed

/-- An SOA RR whose MNAME is a pointer to no prior name and whose RNAME
starts with 0x41. Decoding stops at the pointer (RFC 1035 4.1.4); the
pointer still ends MNAME, so RNAME is a name field with a binary label. -/
private def soaPointerThenBinaryLabel : Bytes :=
  [0, 0, 128, 0, 0, 0, 0, 1, 0, 0, 0, 0] ++
    [0, 0, 6, 0, 1, 0, 0, 0, 0, 0, 4, 192, 100, 65, 0]

example : ([decodeWith false soaPointerThenBinaryLabel,
      decodeWith true soaPointerThenBinaryLabel].all
      fun r => match r with
        | .error .pointerNotPrior => true
        | _ => false) = true ∧
    placesBinaryLabel soaPointerThenBinaryLabel = true := by decide +kernel

/-- The extended label 0x42 is not a binary label: decoding rejects it, and
section 5's MUST does not cover passing it. -/
private def extendedLabelQuery : Bytes :=
  [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 66, 0, 0, 1, 0, 1]

example : (match decodeWith false extendedLabelQuery with
      | .error .extendedLabelType => true
      | _ => false) = true ∧
    placesBinaryLabel extendedLabelQuery = false := by decide +kernel

/-- A forwarder that passes only a valid query for `abc` meets the rule. -/
private def abcQuery : Bytes :=
  [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 97, 98, 99, 0, 0, 1, 0, 1]

example : Valid abcQuery ∧ ForwarderNoBinaryLabels (fun b => b = abcQuery) := by
  constructor
  · have decodes : (match decode abcQuery with
        | .ok _ => true
        | .error _ => false) = true := by decide +kernel
    split at decodes
    · exact ⟨_, by assumption⟩
    · cases decodes
  · intro b passed
    subst passed
    decide +kernel

/-- A forwarder that passes every valid message meets the rule, so it can
also meet `MiddleboxUdpLimit` (RFC 6891 sections 5 and 6.2.6). -/
example : ForwarderNoBinaryLabels Valid := fun _ => placesBinaryLabel_eq_false_of_valid

example : ∃ passes limit, MiddleboxUdpLimit passes limit ∧ ForwarderNoBinaryLabels passes :=
  ⟨Valid, 513, ⟨by decide, fun _ hv _ => hv⟩, fun _ => placesBinaryLabel_eq_false_of_valid⟩

/-- A question name that is a pointer to offset 0, where the header's first
octet is 0x41. Decoding stops at the pointer (no prior name there), but a
receiver that follows it reads a binary label (RFC 1035 4.1.4). -/
private def pointerToHeaderBinaryLabel : Bytes :=
  [65, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 192, 0, 0, 1, 0, 1]

/-- A question name that points into a TXT RDATA, at the octet 0x41. -/
private def pointerToRDataBinaryLabel : Bytes :=
  [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 192, 30, 0, 1, 0, 1] ++
    [0, 0, 16, 0, 1, 0, 0, 0, 0, 0, 3, 2, 65, 8]

example : (match decodeWith false pointerToHeaderBinaryLabel with
      | .error .pointerNotPrior => true
      | _ => false) = true ∧
    placesBinaryLabel pointerToHeaderBinaryLabel = true ∧
    placesBinaryLabel pointerToRDataBinaryLabel = true := by decide +kernel

/-- A pointer loop (a question name pointing to itself) ends the walk
without a binary label. -/
example : placesBinaryLabel [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 192, 12, 0, 1, 0, 1] = false := by
  decide +kernel

/-- Four maximum labels exceed the 255-octet name limit. -/
example : (match decodeName ((List.replicate 4 (63 :: List.replicate 63 97)).flatten ++ [0])
    [] 257 0 with
    | .error .nameTooLong => true
    | _ => false) = true := by decide +kernel

/-- TCP framing retains both split prefixes and incomplete bodies. -/
example : deframe [0] = ([], [0]) ∧
    deframe [0, 3, 1, 2] = ([], [0, 3, 1, 2]) ∧
    deframe [0, 1, 42, 0, 2, 43, 44] = ([[42], [43, 44]], []) := by decide +kernel

/-- RFC 1035 4.1.1: a query sets no RCODE; a response may carry 0-5 and
YXDOMAIN. -/
example : Rcode.baseLimit false = Rcode.noError ∧ Rcode.baseLimit true = Rcode.yxDomain := by
  decide

/-- RFC 8020 section 2's example: a cached name error for `foo.example`. -/
private def fooExample : Name := [asciiLabel "foo", asciiLabel "example"]

private def fooDenied : NegativeEntry :=
  { name := fooExample, rclass := 1, denial := .nameError,
    soa := ⟨[asciiLabel "example"], 6, 1, 3600, .unknown []⟩,
    denialRecords := [], signatures := [], cached := 100, expires := 3700 }

/-- "the first is for 'foo.example' (which results in an NXDOMAIN) and the
second for 'bar.foo.example'": the entry covers both, in its class, for any
type. "If the first request is for 'bar.foo.example' and the second for
'baz.foo.example', then the first NXDOMAIN response won't tell anything
about 'baz.foo.example'": a name beside the denied one is not covered, nor
is the denied name's parent. -/
example :
    fooDenied.Covers ⟨fooExample, 1, 1⟩ ∧
    fooDenied.Covers ⟨asciiLabel "bar" :: fooExample, 28, 1⟩ ∧
    fooDenied.Covers ⟨[asciiLabel "BAR", asciiLabel "Foo", asciiLabel "EXAMPLE"], 1, 1⟩ ∧
    ¬ fooDenied.Covers ⟨asciiLabel "bar" :: fooExample, 1, 3⟩ ∧
    ¬ ({ fooDenied with name := asciiLabel "bar" :: fooExample } : NegativeEntry).Covers
        ⟨asciiLabel "baz" :: fooExample, 1, 1⟩ ∧
    ¬ fooDenied.Covers ⟨[asciiLabel "example"], 1, 1⟩ := by
  simp only [NegativeEntry.Covers, Name.AtOrBelow, fooDenied, fooExample]
  decide +kernel

/-- RFC 2308 5: a NODATA entry answers only its own <QNAME, QTYPE, QCLASS>. -/
example :
    ({ fooDenied with denial := .noData 28 } : NegativeEntry).Covers ⟨fooExample, 28, 1⟩ ∧
    ¬ ({ fooDenied with denial := .noData 28 } : NegativeEntry).Covers ⟨fooExample, 1, 1⟩ ∧
    ¬ ({ fooDenied with denial := .noData 28 } : NegativeEntry).Covers
        ⟨asciiLabel "bar" :: fooExample, 28, 1⟩ := by
  simp only [NegativeEntry.Covers, Name.Equiv, fooDenied, fooExample]
  decide +kernel

/-- RFC 2308 7.1 and 7.2: five minutes is the longest a failure or a dead
server is remembered; a server is not deemed dead before 120 seconds without
a transport indication. -/
example :
    ServerFailureCache [⟨[192, 0, 2, 1], some ⟨fooExample, 1, 1⟩, 10, 310⟩] ∧
    ¬ ServerFailureCache [⟨[192, 0, 2, 1], some ⟨fooExample, 1, 1⟩, 10, 311⟩] ∧
    ¬ ServerFailureCache [⟨[192, 0, 2, 1], none, 10, 310⟩] ∧
    DeadServerIndication 120 false ∧ ¬ DeadServerIndication 119 false ∧
    DeadServerIndication 0 true := by
  simp [ServerFailureCache, DeadServerIndication]

/-- RFC 5452 9.1: a response from the queried address to the querying
address and port, with the query's ID and question, matches. One from
another address, one to another port, and one without the question do not. -/
private def stubQuery : Message :=
  ⟨⟨7, false, 0, false, false, true, false, 0, 0⟩, [⟨fooExample, 1, 1⟩], [], [], []⟩

private def stubReply : Message :=
  ⟨⟨7, true, 0, false, false, true, true, 0, 3⟩,
    [⟨[asciiLabel "FOO", asciiLabel "example"], 1, 1⟩], [], [], []⟩

example :
    ResolverResponseMatches ⟨[192, 0, 2, 9], 40000⟩ ⟨[192, 0, 2, 1], 53⟩
      ⟨[192, 0, 2, 1], 53⟩ ⟨[192, 0, 2, 9], 40000⟩ stubQuery stubReply ∧
    ¬ ResolverResponseMatches ⟨[192, 0, 2, 9], 40000⟩ ⟨[192, 0, 2, 1], 53⟩
      ⟨[192, 0, 2, 2], 53⟩ ⟨[192, 0, 2, 9], 40000⟩ stubQuery stubReply ∧
    ¬ ResolverResponseMatches ⟨[192, 0, 2, 9], 40000⟩ ⟨[192, 0, 2, 1], 53⟩
      ⟨[192, 0, 2, 1], 53⟩ ⟨[192, 0, 2, 9], 40001⟩ stubQuery stubReply ∧
    ¬ ResolverResponseMatches ⟨[192, 0, 2, 9], 40000⟩ ⟨[192, 0, 2, 1], 53⟩
      ⟨[192, 0, 2, 1], 53⟩ ⟨[192, 0, 2, 9], 40000⟩ stubQuery
      { stubReply with question := [] } := by
  simp only [ResolverResponseMatches, Pairwise₂, QuestionMatches, Name.Equiv, stubQuery,
    stubReply, fooExample]
  decide +kernel

/-- RFC 5452 9.2: 53 and 1024 up are query source ports, 54-1023 are not;
two outstanding queries do not share one. -/
example : QueryPortRange 53 ∧ QueryPortRange 1024 ∧ ¬ QueryPortRange 1023 ∧ ¬ QueryPortRange 0 ∧
    OutstandingPortsDiffer [⟨[192, 0, 2, 9], 40000⟩, ⟨[192, 0, 2, 9], 40001⟩] ∧
    ¬ OutstandingPortsDiffer [⟨[192, 0, 2, 9], 40000⟩, ⟨[192, 0, 2, 8], 40000⟩] := by
  unfold QueryPortRange OutstandingPortsDiffer
  decide

end RfcExamples

/-! ## TCP framing, OPT recovery and round trips

RFC 1035 4.2.2 and RFC 7766 8: the two-octet length prefix on a TCP stream.
RFC 6891 6.1.1 and 7: the OPT a responder can recover from a request that
fails to decode. And the round trips of the encoding and truncation rules
above. This section adds no rule: each definition reads a rule above. -/

/- RFC text (verbatim):
RFC 1035 4.2.2:
  Messages sent over TCP connections use server port 53 (decimal).  The
  message is prefixed with a two byte length field which gives the message
  length, excluding the two byte length field.  This length field allows
  the low-level processing to assemble a complete message before beginning
  to parse it.

  Several connection management policies are recommended:

     - The server should not block other activities waiting for TCP
       data.

     - The server should support multiple connections.

     - The server should assume that the client will initiate
       connection closing, and should delay closing its end of the
       connection until all outstanding client requests have been
       satisfied.

     - If the server needs to close a dormant connection to reclaim
       resources, it should wait until the connection has been idle
       for a period on the order of two minutes.  In particular, the
       server should allow the SOA and AXFR request sequence (which
       begins a refresh operation) to be made on a single connection.
       Since the server would be unable to answer queries anyway, a
       unilateral close or reset may be used instead of a graceful
       close.

RFC 7766 8:
  DNS clients and servers SHOULD pass the two-octet length field, and
  the message described by that length field, to the TCP layer at the
  same time (e.g., in a single "write" system call) to make it more
  likely that all the data will be transmitted in a single TCP segment.
  This is for reasons of both efficiency and to avoid problems due to
  some DNS server implementations behaving undesirably when reading
  data from the TCP layer (due to a lack of clarity in previous
  documents).  For example, some DNS server implementations might abort
  a TCP session if the first "read" from the TCP layer does not contain
  both the length field and the entire message.

  To clarify, DNS servers MUST NOT close a connection simply because
  the first "read" from the TCP layer does not contain the entire DNS
  message, and servers SHOULD apply the connection timeouts as
  specified in Section 6.2.3.
-/
/-- Read at most one complete TCP frame (RFC 1035 4.2.2): its body, and the
rest of the stream with every following frame. -/
def readFrame (s : Bytes) : Option (Bytes × Bytes) :=
  if 2 ≤ s.length ∧ 2 + be16 s 0 ≤ s.length then
    some (slice s 2 (be16 s 0), s.drop (2 + be16 s 0))
  else none

/-- A single-frame read is the first step of the protocol deframer
(RFC 1035 section 4.2.2, RFC 7766 section 8). -/
theorem readFrame_deframe (s : Bytes) :
    deframe s = match readFrame s with
      | none => ([], s)
      | some (b, rest) => (b :: (deframe rest).1, (deframe rest).2) := by
  rw [deframe, readFrame]
  split <;> rfl

#print axioms readFrame_deframe

/- RFC text (verbatim):
RFC 1035 4.2.2:
  Messages sent over TCP connections use server port 53 (decimal).  The
  message is prefixed with a two byte length field which gives the message
  length, excluding the two byte length field.  This length field allows
  the low-level processing to assemble a complete message before beginning
  to parse it.

  Several connection management policies are recommended:

     - The server should not block other activities waiting for TCP
       data.

     - The server should support multiple connections.

     - The server should assume that the client will initiate
       connection closing, and should delay closing its end of the
       connection until all outstanding client requests have been
       satisfied.

     - If the server needs to close a dormant connection to reclaim
       resources, it should wait until the connection has been idle
       for a period on the order of two minutes.  In particular, the
       server should allow the SOA and AXFR request sequence (which
       begins a refresh operation) to be made on a single connection.
       Since the server would be unable to answer queries anyway, a
       unilateral close or reset may be used instead of a graceful
       close.

RFC 7766 8:
  DNS clients and servers SHOULD pass the two-octet length field, and
  the message described by that length field, to the TCP layer at the
  same time (e.g., in a single "write" system call) to make it more
  likely that all the data will be transmitted in a single TCP segment.
  This is for reasons of both efficiency and to avoid problems due to
  some DNS server implementations behaving undesirably when reading
  data from the TCP layer (due to a lack of clarity in previous
  documents).  For example, some DNS server implementations might abort
  a TCP session if the first "read" from the TCP layer does not contain
  both the length field and the entire message.

  To clarify, DNS servers MUST NOT close a connection simply because
  the first "read" from the TCP layer does not contain the entire DNS
  message, and servers SHOULD apply the connection timeouts as
  specified in Section 6.2.3.
-/
/-- RFC 1035 4.2.2 and RFC 7766 8: the frame of `b`, when its length fits
the two-octet length field. -/
def frameOf (b : Bytes) : Option Bytes :=
  if b.length < 2 ^ 16 then some (tcpFrame b) else none

/-- `beBytes 2` is read back by `be16` (RFC 1035 2.3.2), whatever follows. -/
theorem be16_beBytes_two {n : Nat} (h : n < 2 ^ 16) (rest : Bytes) :
    be16 (beBytes 2 n ++ rest) 0 = n := by
  simp only [be16, slice, beBytes, beNat, List.drop_zero, List.nil_append,
    List.cons_append, List.take_succ_cons, List.take_zero, List.foldl_cons,
    List.foldl_nil, Nat.toUInt8, UInt8.toNat_ofNat']
  omega

/-- A framed message is read back whole by `deframe`, and the rest of the
stream is split as before (RFC 1035 4.2.2, RFC 7766 6.2.1.1 and 8). -/
theorem deframe_tcpFrame {b : Bytes} (h : b.length < 2 ^ 16) (rest : Bytes) :
    deframe (tcpFrame b ++ rest) = (b :: (deframe rest).1, (deframe rest).2) := by
  have hlen : (beBytes 2 b.length).length = 2 := by simp [beBytes]
  have hbe : be16 (tcpFrame b ++ rest) 0 = b.length := by
    simpa [tcpFrame, List.append_assoc] using be16_beBytes_two h (b ++ rest)
  rw [deframe]
  have hcond : 2 ≤ (tcpFrame b ++ rest).length ∧
      2 + be16 (tcpFrame b ++ rest) 0 ≤ (tcpFrame b ++ rest).length := by
    rw [hbe]; simp [tcpFrame, hlen]
  simp only [hcond, and_self, ↓reduceDIte]
  rw [hbe]
  have hdrop : (tcpFrame b ++ rest).drop (2 + b.length) = rest := by
    simp [tcpFrame, List.append_assoc, List.drop_append, hlen]
  have hslice : slice (tcpFrame b ++ rest) 2 b.length = b := by
    simp [slice, tcpFrame, List.append_assoc, hlen]
  rw [hdrop, hslice]

/-- A stream of framed messages deframes to exactly those messages. -/
theorem deframe_frames : ∀ (bs : List Bytes), (∀ b ∈ bs, b.length < 2 ^ 16) →
    deframe (bs.flatMap tcpFrame) = (bs, [])
  | [], _ => by rw [deframe]; simp
  | b :: bs, h => by
    have hb := h b (by simp)
    have rest := deframe_frames bs (fun x hx => h x (by simp [hx]))
    simp only [List.flatMap_cons]
    rw [deframe_tcpFrame hb, rest]

/-- An encoding is a message the receiver decodes (RFC 1035 4, RFC 6891 5:
an encoded message must decode). -/
theorem encodes_valid {m : Message} {b : Bytes} (h : Encodes m b) : Valid b := by
  obtain ⟨⟨actual, dec, _⟩, _, _⟩ := h
  exact ⟨actual, dec⟩

/-- A UDP response written under `Truncation` at a limit no larger than the
query's fits the query's UDP limit (RFC 1035 4.2.1, RFC 6891 6.2.3-6.2.5). -/
theorem truncation_udpFits {limit : Nat} {q full sent : Message} {fb : Option Bytes} {rb : Bytes}
    (h : Truncation limit q full fb sent rb) (hl : limit ≤ udpResponseLimit q) :
    UdpResponseFits q rb := by
  obtain ⟨_, _, _, _, _, fits, _⟩ := h
  exact Nat.le_trans fits hl

/-- A TCP response written under `Truncation` at the TCP limit and framed
is a `TcpTruncation` (RFC 1035 4.2.2, RFC 7766 8). -/
theorem truncation_tcp {q full sent : Message} {fb : Option Bytes} {rb : Bytes}
    (h : Truncation tcpMessageLimit q full fb sent rb) :
    TcpTruncation q full fb sent (tcpFrame rb) :=
  ⟨rb, h, rfl⟩

/-- RFC 1035 4.2.2: two pipelined frames and a split third prefix. -/
example : deframe (tcpFrame [7] ++ tcpFrame [8, 9] ++ [0]) = ([[7], [8, 9]], [0]) := by
  decide +kernel

/-- The length prefix counts the body only, not its own two octets. -/
example : frameOf [1, 2, 3] = some [0, 3, 1, 2, 3] ∧ frameOf [1, 2, 3] ≠ some [0, 5, 1, 2, 3] := by
  decide

end Dns
