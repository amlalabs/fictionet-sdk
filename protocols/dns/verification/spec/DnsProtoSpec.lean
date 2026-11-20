/-
# DNS wire format: specification from the RFCs

## MUST and MUST NOT coverage

This table covers the scope below, including lowercase requirements in
RFC 1035 and the mandatory clarifications of RFC 2181 section 3. A row
names the rule or its operational boundary obligation. Recommendations retain
their existing status. Engine-owned rules remain here until a move unit.

| RFC section | Requirement | Definition |
|---|---|---|
| 1035 2.3.2 | Transmit octets and multi-octet integers in network order | `beNat`, `beBytes`, `decodeHeader`, `decodeRData` |
| 1035 2.3.3 | Compare ASCII letters without case, preserve literal spelling, compare other octets exactly | `foldCase`, `Name.Equiv`, `Message.literalSpelling`, `Encodes` |
| 1035 2.3.4, 3.1 | Labels at most 63 octets, names at most 255, zero root, ordinary label tag zero | `Label.Valid`, `Name.Valid`, `readLabels`, `decodeName` |
| 1035 3.2.1, 4.1.3 | TTL bounds cache lifetime; zero TTL is transaction-only | `RR.ttl`, `CacheCurrent`, `CacheUpdate`, `CacheServes` |
| 1035 3.2.2-3.2.5 | Keep query-only TYPE and CLASS values out of ordinary RRs | `RRType.isQueryOnly`, `SenderRules` |
| 1035 3.3, 3.4, 4.1.3 | Respect type/class RDATA layouts, character-string lengths, RDLENGTH and octet WKS bitmaps | `rdataFormat`, `decodeRData`, `decodeCharString`, `decodeRecord`, `wksServes`; provisioning boundary `RR.RDataValid`, `RR.WireValid` |
| 1035 4.1.1; 6895 2 | Send the Z bit (header bit 9) zero and defined response codes; RCODE is set in responses, so a query carries 0 | `Header.zBit`, `Rcode.baseLimit`, `SenderRules`, `QuerySenderRules` |
| 1034 6.2.1; 5452 4.2 | The question section of the response matches the question section of the query, with or without OPT | `ResponseQuestions`, `ResponseTo`, `FormErrReply`, `NonEdnsResponse` |
| 3225 3 | The DO bit of the query is copied in the response | `ResponseTo` |
| 1035 7.4; 2181 9 | Cache nothing from a truncated response; recommended: nothing from inverse queries or wildcard-label QNAMEs, nothing in preference to authoritative data | `CacheUpdate`, `CacheSkipRecommended`, `CacheBelowAuthorityRecommended` |
| 2308 5, 8 | A resolver that caches also caches negative answers, with the SOA from the authority section, against <name, class> or <name, type, class>; never used past the SOA TTL | `Denies`, `NegativeEntry`, `NegativeCacheAdmit`, `NegativeCacheUpdate` |
| 2308 6; 3225 3 | A cached negative answer is returned with its SOA, TTL decremented by the time stored, and its NXT for queries with DO set | `NegativeEntry.Covers`, `NegativeCacheServes`, `NegativeCacheServesRecommended` |
| 2308 7.1, 7.2 | A cached server failure or dead server indication lasts at most five minutes and is held against its query tuple and server address | `FailureEntry`, `ServerFailureCache`, `DeadServerIndication`, `DeadServerCache`, `FailureEntry.Applies` |
| 8020 2 | A cached name error covers every name at or below the denied name; its NSEC/NSEC3 records are returned to queries with DO set | `NegativeEntry.Covers`, `NegativeCacheServes`, `NxDomainCutRecommended` |
| 5452 9.1 | Match responses to the query's addresses, source port, ID, name, class and type; a mismatch is invalid | `ResolverResponseMatches`, `ResolverResponseValid` |
| 5452 9.2 | Unpredictable source ports from 53 and 1024 up, unpredictable IDs over 0-65535, different ports for outstanding queries; recommended: unpredictable source addresses | `QueryPortRange`, `UnpredictableQueryIdentity`, `OutstandingPortsDiffer`, `SourceAddressUnpredictableRecommended` |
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
| 1035 4.2.1 | Server port 53; legacy UDP at most 512 octets; truncate longer replies | `serverPort`, `QueryAddressing`, `UdpRequestFits`, `UdpTruncation` |
| 1035 4.2.2 | TCP server port 53, two-octet length excluding the prefix | `QueryAddressing`, `tcpFrame`, `TcpEncodes`, `deframe` |
| 2181 4.1 | UDP reply source equals query destination, with legal group-address exceptions | `UdpReplyAddressing` |
| 2181 4.2 | Reply destination port equals query source port, source port equals query destination port | `UdpReplyAddressing` |
| 2181 5 | Suppress duplicate RRs | `SameRR`, `ResponseRRSetRules`, `CacheUpdate` |
| 2181 5.1 | Answer with the entire selected RRSet; mark incomplete required sets truncated | `AnswerRRSetsComplete`, `Truncation` |
| 2181 5.2 | Send uniform RRSet TTLs; reject mixed non-authoritative TTLs or use the lowest authoritative TTL | `ResponseRRSetRules`, `ZoneTtlsUniform`, `RRSetTtl`, `ReacquireRejectedRRSet` |
| 2181 5.3.1 | Group signatures by covered type; return complete SIG sets for SIG/ANY answers | `RR.covered`, `SameRRSet`, `AnswerRRSetsComplete` |
| 2181 5.3.1 | Authority/additional SIGs cannot become cached SIG answers | `CacheUpdate` |
| 2181 5.3.2 | Do not combine parent and child NXT records into one zone RRSet | `ZoneNxtUnique` |
| 2181 5.4 | Never merge old and received RRs into an RRSet; replace whole sets or ignore them | `CacheUpdate` |
| 2181 5.4.1 | Rank data by trust; prefer authority over glue; do not answer with low-trust additional data | `Trust.rank`, `Message.ranked`, `CacheUpdate`, `CacheServes`, `SelectGlue` |
| 2181 5.4.1 | Diagnose and reject detected erroneous conflicting zone data | `ConflictingZoneLoad` |
| 2181 5.5 | An RRSet appears only once in a response | `ResponseRRSetRules` |
| 2181 6, 6.1 | AA only for served authoritative names; ignore parent-side data below cuts except usable glue | `Zone.Contains`, `AaOnlyForServedZones`, `CutDataUsable`, `ZoneCutDataIgnored` |
| 2181 7.1-7.3 | SOA in authority for negative answers; one apex SOA; MNAME names the primary | `AuthorityRequired`, `ZoneStructure`, `SoaMnameRule` |
| 2181 8 | Send TTLs with sign bit zero; receive high-bit TTL as zero; never extend cache lifetime | `SenderRules`, `RR.ttl`, `RR.TtlReadingAllowed`, `CacheCurrent`, `CacheServes` |
| 2181 9 | TC exactly for omitted required data; omit optional sets whole; discard TC data and retry larger transport | `NeededInResponse`, `Truncation`, `UdpTruncation`, `TcpTruncation`, `TcReplyHandling` |
| 2181 10.1 | One canonical target per alias; no ordinary data alongside CNAME | `CnameExclusive` |
| 2181 10.2, 10.3 | PTR, NS and MX targets are not aliases; NS/MX targets have addresses | `TargetsNotAliases`, `NsMxTargetsHaveAddresses` |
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
| 2782 Target | SRV target is uncompressed; a non-root target is canonical and has addresses | `SenderRules`, `decodeExtension`, `SrvTargetsValid` |
| 2874 3.1.1 | A6 has exactly the suffix octets implied by prefix length and a name only for nonzero prefix; ignore received pad bits | `decodeExtension`, `expectEnd` |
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
| 7766 6.2.2 | Clients minimize concurrent connections to each server | Engine state rule in `DnsEngineSpec`: `ServiceOne.open` opens only when `hasConnection` and `hasOpening` are false |
| 7766 6.2.3 | Clients minimize the idle time of established sessions to each server | Engine state rule in `DnsEngineSpec`: `Transition.tick` ends in `closeIdle`, which closes client sessions where `idleDue` holds; `Establishment` |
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

The DNS a Fictionet stack needs to act as a stub resolver, a recursive
resolver or forwarder (including a middlebox that only passes queries to a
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
  wire interface. Resolver algorithms, caches and transport state live in
  engines/dns/verification/DnsEngineSpec.lean. Its Roles and Boundaries distinguish
  a non-caching stub and primary from recursive resolvers and secondaries
  (RFC 1034 sections 4.3.1, 4.3.5 and 5.3.1). The zone-loading obligations
  of RFC 2181 remain stated here. RFC 2308 section 4 supersedes RFC 1035's
  old SOA MINIMUM floor; section 3 defines the negative SOA TTL instead.
* NOTIFY (OPCODE 4, RFC 1996) and UPDATE (OPCODE 5, RFC 2136), with the
  RCODEs 6-10 that UPDATE defines: zone maintenance between servers,
  separate operations from a stub's lookups and a primary's standard
  QUERY service (RFC 1034 sections 4.3 and 5.3.1; see the engine's Boundaries).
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

abbrev Bytes := List UInt8

/-! ## Octets and integers (RFC 1035 2.3.2)

Octets are sent in order; multi-octet numbers are big-endian, most
significant bit first. -/

/-- The octet at offset `i` (offsets count from the first octet of the
message, RFC 1035 4.1.4). Callers check bounds before reading. -/
def octet (msg : Bytes) (i : Nat) : Nat := (msg.getD i 0).toNat

/-- `n` octets starting at offset `i`. -/
def slice (msg : Bytes) (i n : Nat) : Bytes := (msg.drop i).take n

/-- The big-endian number an octet string denotes (RFC 1035 2.3.2). -/
def beNat (bs : Bytes) : Nat := bs.foldl (fun acc b => acc * 256 + b.toNat) 0

def be16 (msg : Bytes) (i : Nat) : Nat := beNat (slice msg i 2)
def be32 (msg : Bytes) (i : Nat) : Nat := beNat (slice msg i 4)

/-- The `k`-octet big-endian encoding of `v` (RFC 1035 2.3.2). -/
def beBytes : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, v => beBytes k (v / 256) ++ [(v % 256).toUInt8]

/-- A `k`-bit field holding `x` (callers pass values already in range). -/
def bits (k x : Nat) : Fin (2 ^ k) := ⟨x % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

/-! ## Labels and names (RFC 1035 2.3.3, 2.3.4, 3.1; RFC 2181 section 11) -/

/-- A label: any octets at all (RFC 2181 section 11: implementations must not
restrict label content). -/
abbrev Label := Bytes

/-- A domain name as its sequence of labels, root last and implicit. The root
name is the empty list. -/
abbrev Name := List Label

/-- RFC 2181 section 11: a label is 1 to 63 octets. -/
def Label.Valid (l : Label) : Prop := 1 ≤ l.length ∧ l.length ≤ 63

/-- Uncompressed length: label octets plus one length octet per label plus the
root's zero octet (RFC 1035 3.1). -/
def Name.wireLength (n : Name) : Nat := n.foldr (fun l acc => l.length + 1 + acc) 1

/-- RFC 1035 2.3.4, 3.1 and RFC 2181 section 11: labels 1..63 octets, the
whole name at most 255 octets. -/
def Name.Valid (n : Name) : Prop := (∀ l ∈ n, Label.Valid l) ∧ Name.wireLength n ≤ 255

/-- The uncompressed encoding of a name (RFC 1035 3.1). -/
def Name.flat (n : Name) : Bytes :=
  (n.map (fun l => l.length.toUInt8 :: l)).flatten ++ [0]

/-- ASCII case folding (RFC 1035 2.3.3, 3.1): only A-Z map to a-z; every
other octet must match exactly. -/
def foldCase (b : UInt8) : UInt8 := if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b + 32 else b

def Label.canon (l : Label) : Label := l.map foldCase
def Name.canon (n : Name) : Name := n.map Label.canon

/-- Name comparison is case-insensitive (RFC 1035 2.3.3, 3.1). -/
def Name.Equiv (a b : Name) : Prop := Name.canon a = Name.canon b

/-- RFC 6672 sections 2.2 and 2.3. The owner is a strict suffix of
the query, compared without ASCII case. Preserve the spelling of the
unmatched query labels and of the replacement target. -/
def Name.dnameReplacement (query owner target : Name) : Option Name :=
  let prefixLength := query.length - owner.length
  if owner.length < query.length ∧ Name.canon (query.drop prefixLength) = owner.canon then
    some (query.take prefixLength ++ target)
  else
    none

/-- RFC 6672 sections 2.2 and 3.2. Exceeding the total wire length of a
domain name after substitution produces YXDOMAIN (RCODE 6). -/
inductive DnameResult where
  | unmatched
  | redirected (target : Name)
  | yxdomain
  deriving DecidableEq, Repr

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
  must-be-zero Z field" as AD and CD; RFC 4035 3.1.6, 3.2.2, 3.2.3 and 4.6
  and RFC 6840 5.7-5.9 define them now. RFC 6895 2 lists bit 9 alone as Z. -/
  z : Fin (2 ^ 3)
  /-- The low four bits of the response code. -/
  rcode : Fin (2 ^ 4)
deriving DecidableEq, Repr

/-- Header bit 9, the one bit still reserved as Z (RFC 1035 4.1.1, RFC 6895
2). -/
def Header.zBit (h : Header) : Bool := h.z.val / 4 % 2 == 1

/-- Header bit 10, AD (authentic data; RFC 2535 6.1, RFC 4035 3.2.3). -/
def Header.ad (h : Header) : Bool := h.z.val / 2 % 2 == 1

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
/-- RFC 1035 4.1.1. Values 3-15 are reserved. -/
def query : Nat := 0
def iquery : Nat := 1
def status : Nat := 2
end Opcode

namespace Rcode
/-- RFC 1035 4.1.1 (0-5; 6-15 reserved) and RFC 6891 section 9 (BADVERS). -/
def noError : Nat := 0
def formErr : Nat := 1
def servFail : Nat := 2
def nxDomain : Nat := 3
def notImp : Nat := 4
def refused : Nat := 5
/-- RFC 6672 sections 2.2 and 3.2: a DNAME substitution overflows. -/
def yxDomain : Nat := 6
def badVers : Nat := 16

/-- RFC 1035 4.1.1: RCODE "is set as part of responses". A response carries
a defined code (0-5, or YXDOMAIN); a query sets none, so its field is 0. -/
def baseLimit (response : Bool) : Nat := if response then yxDomain else noError
end Rcode

/-! ## TYPE, QTYPE, CLASS, QCLASS (RFC 1035 3.2.2-3.2.5, RFC 3596 2.1, RFC 6891 6.1.1) -/

namespace RRType
def a : Nat := 1
def ns : Nat := 2
def md : Nat := 3
def mf : Nat := 4
def cname : Nat := 5
def soa : Nat := 6
def mb : Nat := 7
def mg : Nat := 8
def mr : Nat := 9
def null : Nat := 10
def wks : Nat := 11
def ptr : Nat := 12
def hinfo : Nat := 13
def minfo : Nat := 14
def mx : Nat := 15
def txt : Nat := 16
def aaaa : Nat := 28
def opt : Nat := 41
/-- QTYPE-only values (RFC 1035 3.2.3): AXFR, MAILB, MAILA, `*`. -/
def axfr : Nat := 252
def mailb : Nat := 253
def maila : Nat := 254
def any : Nat := 255
/-- Codes that are QTYPEs but not TYPEs, so never the TYPE of an RR. -/
def isQueryOnly (t : Nat) : Bool := 252 ≤ t && t ≤ 255
end RRType

namespace RRClass
def inet : Nat := 1
def cs : Nat := 2
def ch : Nat := 3
def hs : Nat := 4
/-- QCLASS-only (RFC 1035 3.2.5): `*`, any class. -/
def any : Nat := 255
end RRClass

/-! ## RDATA (RFC 1035 3.3, 3.4; RFC 3596 2.2) -/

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

/-- Which RDATA format applies to a TYPE in a CLASS. RFC 1035 3.3: the
standard RRs have the same format in all classes. 3.4 and RFC 3596 2.1: A,
WKS and AAAA are specific to class IN. -/
inductive RDataFormat where
  | a | ns | md | mf | cname | soa | mb | mg | mr | null | wks | ptr | hinfo
  | minfo | mx | txt | aaaa | rp | afsdb | rt | sig | px | nxt | naptr | srv
  | kx | dname | a6 | rrsig | nsec | key | ds | caa | svcb | tsig | unknown
deriving DecidableEq, Repr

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
  else if type = 26 then .px
  else if type = RRType.aaaa then (if cls = RRClass.inet then .aaaa else .unknown)
  else if type = 30 then .nxt
  else if type = 33 then .srv
  else if type = 35 then .naptr
  else if type = 36 then (if cls = RRClass.inet then .kx else .unknown)
  else if type = 38 then (if cls = RRClass.inet then .a6 else .unknown)
  else if type = 39 then .dname
  else if type = 43 ∨ type = 59 then .ds
  else if type = 46 then .rrsig
  else if type = 47 then .nsec
  else if type = 64 ∨ type = 65 then .svcb
  else if type = 250 then .tsig
  else if type = 257 then .caa
  else .unknown

/-! ## Records, questions, OPT, messages (RFC 1035 4.1.2, 4.1.3; RFC 6891 6.1) -/

structure Question where
  qname : Name
  qtype : Fin (2 ^ 16)
  qclass : Fin (2 ^ 16)
deriving DecidableEq, Repr

structure RR where
  name : Name
  type : Fin (2 ^ 16)
  rclass : Fin (2 ^ 16)
  /-- The TTL field as sent. Its meaning is `RR.ttl`. -/
  ttlRaw : Fin (2 ^ 32)
  rdata : RData
deriving DecidableEq, Repr

/-- RFC 2181 section 8: "a TTL value is an unsigned number, with a minimum
value of 0, and a maximum value of 2147483647". -/
def maxTtl : Nat := 2 ^ 31 - 1

/-- RFC 2181 section 8, the value of a received TTL: "Implementations should
treat TTL values received with the most significant bit set as if the entire
value received was zero" (a requirement, RFC 2181 3). Otherwise the value. -/
def RR.ttl (r : RR) : Nat := if r.ttlRaw.val < 2 ^ 31 then r.ttlRaw.val else 0

/-- RFC 2181 section 8: the readings a receiver may give the TTL of `r`.
"Implementations are always free to place an upper bound on any TTL
received, and treat any larger values as if they were that upper bound. The
TTL specifies a maximum time to live", so any reading up to `RR.ttl` and
none above it. -/
def RR.TtlReadingAllowed (r : RR) (t : Nat) : Prop := t ≤ r.ttl

/-- RFC 6891 6.1.2: one {attribute, value} pair. -/
structure EdnsOption where
  code : Fin (2 ^ 16)
  data : Bytes
deriving DecidableEq, Repr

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

/-- An entry of the additional section: an RR or the OPT pseudo-RR. -/
inductive AdditionalRecord where
  | rr (r : RR)
  | opt (o : Opt)
deriving DecidableEq, Repr

/-- RFC 1035 4.1: header and four sections. The counts are the section
lengths. -/
structure Message where
  header : Header
  question : List Question
  answer : List RR
  authority : List RR
  additional : List AdditionalRecord
deriving DecidableEq, Repr

def Message.opt? (m : Message) : Option Opt :=
  m.additional.findSome? fun
    | .opt o => some o
    | .rr _ => none

def Message.additionalRRs (m : Message) : List RR :=
  m.additional.filterMap fun
    | .rr r => some r
    | .opt _ => none

/-- Every RR of the message (OPT excluded). -/
def Message.records (m : Message) : List RR := m.answer ++ m.authority ++ m.additionalRRs

/-- RFC 6891 6.1.3: the full 12-bit RCODE. Without OPT, the 4-bit header
RCODE. -/
def Message.rcode (m : Message) : Nat :=
  match m.opt? with
  | some o => o.extendedRcode.val * 16 + m.header.rcode.val
  | none => m.header.rcode.val

/-! ## Decoding -/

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

/-- Errors in processing the OPT record itself (RFC 6891 section 7). -/
def DecodeError.isOptProblem : DecodeError → Bool
  | .optNameNotRoot | .optionPastEnd | .optOutsideAdditional | .multipleOpt => true
  | _ => false

/-- Earlier name occurrences: each entry maps an offset to the name (suffix)
that starts there. Entries come only from completed name fields (every label,
root octet or pointer they wrote in line), never from binary payloads. -/
abbrev Table := List (Nat × Name)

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

/-- The table entries a completed name field adds: one per in-line label,
each mapping to the suffix of the name from that label on. -/
def suffixEntries : List (Nat × Label) → Name → Table
  | [], _ => []
  | (p, l) :: rest, tail => (p, l :: (rest.map Prod.snd ++ tail)) :: suffixEntries rest tail

/-- Decode a domain name field at `pos` whose in-line octets must lie in
`[pos, limit)`. Returns the name, the offset after the field, and the table
extended with this field's occurrences. RFC 1035 3.1, 4.1.4. -/
def decodeName (msg : Bytes) (tbl : Table) (limit pos : Nat) :
    Except DecodeError (Name × Nat × Table) := do
  let (ls, tpos, tail, e) ← readLabels msg tbl limit pos
  let name := ls.map Prod.snd ++ tail
  if Name.wireLength name > 255 then throw .nameTooLong
  pure (name, e, suffixEntries ls tail ++ (tpos, tail) :: tbl)

/-- RFC 1035 4.1.2. -/
def decodeQuestion (msg : Bytes) (tbl : Table) (pos : Nat) :
    Except DecodeError (Question × Nat × Table) := do
  let (n, e, tbl) ← decodeName msg tbl msg.length pos
  if e + 4 > msg.length then throw .questionTruncated
  pure ({ qname := n, qtype := bits 16 (be16 msg e), qclass := bits 16 (be16 msg (e + 2)) },
        e + 4, tbl)

def decodeQuestions (msg : Bytes) : Nat → Table → Nat →
    Except DecodeError (List Question × Nat × Table)
  | 0, tbl, pos => pure ([], pos, tbl)
  | k + 1, tbl, pos => do
    let (q, pos, tbl) ← decodeQuestion msg tbl pos
    let (qs, pos, tbl) ← decodeQuestions msg k tbl pos
    pure (q :: qs, pos, tbl)

/-- One `<character-string>` at `p` inside `[p, limit)`: a length octet and
that many octets (RFC 1035 3.3). -/
def decodeCharString (msg : Bytes) (limit p : Nat) : Except DecodeError (Bytes × Nat) :=
  if p < limit ∧ p + 1 + octet msg p ≤ limit then
    .ok (slice msg (p + 1) (octet msg p), p + 1 + octet msg p)
  else .error .characterStringPastEnd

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

/-- Fail unless the RDATA was consumed exactly. -/
def expectEnd (p e : Nat) : Except DecodeError Unit :=
  if p = e then pure () else throw .rdataLengthMismatch

/-- RFC 3597 section 4: only these extension formats have recommended
legacy decompression. This never authorizes compression by senders. -/
def RDataFormat.legacy : RDataFormat → Bool
  | .rp | .afsdb | .rt | .sig | .px | .nxt | .naptr | .srv => true
  | _ => false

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
    -- The engine's zone-loading predicate checks their creation value.
    if s = e ∨ octet msg s > 128 then throw .rdataLengthMismatch
    pure (1 + (128 - octet msg s + 7) / 8, if octet msg s = 0 then 0 else 1)
  | .naptr => do
    if s + 4 > e then throw .rdataLengthMismatch
    let (_, p) ← decodeCharString msg e (s + 4)
    let (_, p) ← decodeCharString msg e p
    let (_, p) ← decodeCharString msg e p
    pure (p - s, 1)
  | _ => throw .rdataLengthMismatch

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

def decodeRecords (msg : Bytes) (opq : Bool) : Nat → Table → Nat →
    Except DecodeError (List AdditionalRecord × Nat × Table)
  | 0, tbl, pos => pure ([], pos, tbl)
  | k + 1, tbl, pos => do
    let (r, pos, tbl) ← decodeRecord msg opq tbl pos
    let (rs, pos, tbl) ← decodeRecords msg opq k tbl pos
    pure (r :: rs, pos, tbl)

/-- Answer and authority entries must be ordinary RRs. -/
def plainRRs : List AdditionalRecord → Except DecodeError (List RR)
  | [] => pure []
  | .rr r :: rest => do pure (r :: (← plainRRs rest))
  | .opt _ :: _ => throw .optOutsideAdditional

def optCount (rs : List AdditionalRecord) : Nat :=
  (rs.filter fun | .opt _ => true | .rr _ => false).length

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

/-- The DNS message format: pointers target only name occurrences written by
name fields of the formats this scope defines (RFC 1035 4.1.4, RFC 3597 3
and 4). -/
def decode (msg : Bytes) : Except DecodeError Message := decodeWith false msg

/-- RFC 3597 section 4 recommended receiver: accepts legacy compressed
RP, AFSDB, RT, SIG, PX, NXT, NAPTR and SRV, expanding their names.
Pointer targets still come only from actual parsed name fields. -/
def decodeLenient (msg : Bytes) : Except DecodeError Message := decodeWith true msg

/-- Membership in the declared wire grammar (RFC 1035 4.1). This is
decodability, not sender compliance or validation of opaque external RDATA
schemas; see the scope discussion above. -/
def Valid (msg : Bytes) : Prop := ∃ m, decode msg = .ok m

/-- The receiver profile. `opq = true` is the RFC 3597 section 4 recommended
choice; false declines that SHOULD but still decompresses all RFC 1035
well-known types. Neither profile invents names inside unknown data. -/
def ReceiverDecodes (opq : Bool) (msg : Bytes) (res : Except DecodeError Message) : Prop :=
  res = decodeWith opq msg

/-- The recommended legacy receiver profile (RFC 3597 section 4). -/
def ReceiverDecompressionRecommended (opq : Bool) : Prop := opq = true

/-! ## Meaning of fields -/

/-- RFC 6891 6.2.3, 6.2.5: payload sizes below 512 are treated as 512. -/
def Opt.payloadSize (o : Opt) : Nat := max 512 o.udpPayloadSize.val

/-- RFC 6891 6.1.2: option codes not understood MUST be ignored. Given the
codes an agent understands, the options that may affect it. Order carries no
meaning: processing must give the same result for any permutation. -/
def Opt.understood (o : Opt) (known : Nat → Bool) : List EdnsOption :=
  o.options.filter fun op => known op.code.val

/-- RFC 6891 6.1.2: "The order of appearance of option tuples is not
defined": two OPT records that differ only in option order mean the same. -/
def Opt.SameMeaning (o o' : Opt) : Prop :=
  o.payloadSize = o'.payloadSize ∧ o.extendedRcode = o'.extendedRcode ∧
  o.version = o'.version ∧ o.dnssecOk = o'.dnssecOk ∧ o.options.Perm o'.options

/-- RFC 1035 3.4.2: bit `port` of the map (bit 0 is the high bit of the first
octet); bits beyond the map are zero. -/
def wksServes (bitmap : Bytes) (port : Nat) : Bool :=
  (octet bitmap (port / 8) / 2 ^ (7 - port % 8)) % 2 == 1 && decide (port / 8 < bitmap.length)

/-- RFC 1035 3.3.13 (sequence space arithmetic for SERIAL): `s1` is before
`s2`. -/
def serialLt (s1 s2 : Fin (2 ^ 32)) : Prop :=
  (s1.val < s2.val ∧ s2.val - s1.val < 2 ^ 31) ∨ (s1.val > s2.val ∧ s1.val - s2.val > 2 ^ 31)

/-- Decimal digits as octets, leading zeros omitted, zero as "0". -/
def decimalLabel (n : Nat) : Label := (Nat.toDigits 10 n).map fun c => c.toNat.toUInt8

def asciiLabel (s : String) : Label := s.toList.map fun c => c.toNat.toUInt8

/-- RFC 1035 3.5: the IN-ADDR.ARPA name of a host address: its four octets in
reverse order, in decimal, then IN-ADDR.ARPA. Compared case-insensitively. -/
def inAddrArpaName (addr : Fin (2 ^ 32)) : Name :=
  [decimalLabel (addr.val % 256), decimalLabel (addr.val / 2 ^ 8 % 256),
   decimalLabel (addr.val / 2 ^ 16 % 256), decimalLabel (addr.val / 2 ^ 24 % 256),
   asciiLabel "in-addr", asciiLabel "arpa"]

def hexDigit (n : Nat) : UInt8 := (Nat.digitChar n).toNat.toUInt8

/-- RFC 3596 2.5: the IP6.ARPA name: 32 nibbles, low-order first, each a
hexadecimal digit, then IP6.ARPA. Compared case-insensitively. -/
def ip6ArpaName (addr : Fin (2 ^ 128)) : Name :=
  (List.range 32).map (fun i => [hexDigit (addr.val / 16 ^ i % 16)]) ++
    [asciiLabel "ip6", asciiLabel "arpa"]

/-! ## Encoding -/

/-- Exact expanded octets for parsed extension data or unknown binary data.
Only the former has verified name-field boundaries (RFC 3597 sections 3-4). -/
def RData.extensionBytes : RData → Option Bytes
  | .fields fixed names suffix => some (fixed ++ (names.map Name.flat).flatten ++ suffix)
  | .unknown data => some data
  | _ => none

/-- TSIG (TYPE 250, RFC 8945) or SIG(0) (TYPE 24 SIG whose type covered,
the first two RDATA octets, is 0; RFC 2931). Identified by TYPE code and
those two octets only, for the placement rule of RFC 6891 6.1.1. -/
def isTsigOrSig0 : AdditionalRecord → Bool
  | .rr r =>
    r.type.val == 250 ||
      (r.type.val == 24 && (r.rdata.extensionBytes.any fun d => d.take 2 == [0, 0]))
  | .opt _ => false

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
  -- (YXDOMAIN on a response), and RFC 6891 sections 6.1.3 and 9 (BADVERS is
  -- a responder's code and needs an OPT record).
  (m.rcode ≤ Rcode.baseLimit m.header.qr ∨
    (m.header.qr = true ∧ m.rcode = Rcode.badVers ∧ m.opt?.isSome)) ∧
  -- RFC 2181 section 8: TTLs are sent in the low 31 bits, sign bit zero.
  (∀ r ∈ m.records, r.ttlRaw.val < 2 ^ 31) ∧
  -- RFC 1035 3.2.3: AXFR, MAILB, MAILA and `*` are QTYPEs, which "appear in
  -- the question part of a query", not TYPEs of RRs.
  (∀ r ∈ m.records, RRType.isQueryOnly r.type.val = false) ∧
  -- RFC 2782 Target and RFC 3597 section 4: parsed SRV has exactly one
  -- target. Sender decoding independently prohibits compressed emission.
  (∀ r ∈ m.records, r.type.val = 33 →
    ∃ fixed n, r.rdata = .fields fixed [n] [] ∧ fixed.length = 6 ∧ n.Valid) ∧
  -- RFC 1035 3.2.4, 3.2.5: 255 is a QCLASS, not a CLASS. The only RRs sent
  -- with it are the TSIG and SIG(0) meta-RRs that RFC 6891 6.1.1 names.
  (∀ r ∈ m.additional, (∀ x, r = .rr x → x.rclass.val = RRClass.any → isTsigOrSig0 r = true)) ∧
  (∀ r ∈ m.answer ++ m.authority, r.rclass.val ≠ RRClass.any) ∧
  -- RFC 6891 6.1.4: Z set to zero by senders. Section 9: option code 65535 is
  -- reserved.
  (∀ o, m.opt? = some o → o.z.val = 0 ∧ ∀ op ∈ o.options, op.code.val ≠ 65535) ∧
  -- RFC 6891 6.1.1: "the TSIG or SIG(0) RRs [must] be the last in the
  -- additional section whenever they are present".
  (∀ pre x post, m.additional = pre ++ x :: post → isTsigOrSig0 x = true → post = []) ∧
  -- RFC 9619 section 4 applies to responses as well as queries.
  (m.header.opcode.val = 0 → m.question.length ≤ 1)

/-- RFC 1035 4.1.1, a query the stack originates: QR is 0 and OPCODE is one
the RFC defines (3-15 are "reserved for future use"; OPCODE is "set by the
originator of a query"). A response copies the query's OPCODE instead
(`ResponseTo`, `FormErrReply`), whatever its value. -/
def QuerySenderRules (m : Message) : Prop :=
  SenderRules m ∧ m.header.qr = false ∧ m.header.opcode.val ≤ Opcode.status ∧
  -- RFC 6891 6.1.3: VERSION "Indicates the implementation level of the
  -- setter"; section 7: OPT in a request indicates "that the requestor fully
  -- implements the given version of EDNS". This stack implements EDNS(0).
  (∀ o, m.opt? = some o → o.version.val = 0)

/-! ### AD and CD (RFC 2535 6.1, RFC 4035, RFC 6840)

RFC 2535 6.1 took AD and CD from the Z field. `SenderRules` leaves both free:
RFC 6840 5.7 defines AD in a query as "a signal indicating that the
requester understands and is interested in the value of the AD bit in the
response" (RFC 4035 4.6's "MUST clear the AD bit when composing query
messages" is replaced), and RFC 4035 4.6 says a security-aware resolver "MAY
set a query's CD bit". The MUSTs below bind security-aware name servers and
resolvers (RFC 4033 2). Signature validation itself (RFC 4035 5) is outside
this file, so what a server considers authentic is a parameter. The
SHOULDs of RFC 4035 3.1.6 (clear CD in an authoritative response) and 3.2.3,
and of RFC 6840 5.8 (set AD only when the request had DO or AD) and 5.9 (set
CD on every upstream query), are recommendations and are not stated. -/

/-- RFC 6672 2.2 (RFC 4035 3.2.3 cites its predecessor, RFC 2672): CNAME `c`
could have been synthesized from DNAME `d`. Its owner is below the DNAME
owner and its target is the substitution of the DNAME target. -/
def CnameSynthesizable (d c : RR) : Prop :=
  d.type.val = 39 ∧ c.type.val = 5 ∧ c.rclass = d.rclass ∧
  ∃ target n, d.rdata = .fields [] [target] [] ∧ c.rdata = .cname n ∧
    ∃ n', c.name.dnameSubstitute d.name target = .redirected n' ∧ Name.Equiv n n'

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

/-- RFC 4035 3.2.2: "The name server side MUST copy the setting of the CD bit
from a query to the corresponding response." This binds a security-aware
recursive name server, and by 3.1.6 any security-aware name server that
supports recursion, when its response involves data obtained by recursion. -/
def CdCopied (q r : Message) : Prop := r.header.cd = q.header.cd

/-- `m` with AD and CD cleared; the Z bit and every other field kept. -/
def Message.withoutAdCd (m : Message) : Message :=
  { m with header := { m.header with
      z := ⟨m.header.z.val / 4 * 4, by have := m.header.z.isLt; omega⟩ } }

/-- RFC 4035 4.6: "A resolver MUST disregard the meaning of the CD and AD
bits in a response unless the response was obtained by using a secure
channel or the resolver was specifically configured to regard the message
header bits without using a secure channel." `use` is what the resolver
does with a response; `trusted` holds for a secure channel or that
configuration. Without it, AD and CD change nothing. -/
def AdCdDisregarded {α : Type} (trusted : Bool) (use : Message → α) : Prop :=
  trusted = false → ∀ m, use m = use m.withoutAdCd

/-- A response with AD clear meets `AdResponseRule` whatever the server
considers authentic: a server that validates nothing, as this stack, sends
AD clear. -/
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

/-- RFC 1035 4.1 and RFC 3597 section 3: all literal name octets of the
message preserve the value supplied to the encoder. -/
def Message.literalSpelling (m : Message) (msg : Bytes) : Bool :=
  match questionSpellings msg m.question [] 12 with
  | none => false
  | some (p, tbl) =>
    recordSpellings msg (m.answer.map .rr ++ m.authority.map .rr ++ m.additional) tbl p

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

/-- Provisioning checks TYPE/CLASS/RDATA agreement and embedded layouts
with the sender's actual RDATA decoder (RFC 1035 sections 3.3, 3.4 and
4.1.3; RFC 3596 section 2). -/
def RR.RDataValid (r : RR) : Prop :=
  ∃ b tbl s e, (match decodeRData b false tbl (rdataFormat r.type.val r.rclass.val) s e with
    | .ok (d, _) => d == r.rdata
    | .error _ => false) = true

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

/-- SIG (24, RFC 2535 4.1) and RRSIG (46, RFC 4034 3.1) carry the TYPE they
cover in their first two RDATA octets. RFC 2181 5.3: these records "require
special attention when considering the formation of Resource Record Sets";
5.3.1: "it is specifically permitted for the authority section to contain
only those SIG RRs with the "type covered" field equal to the type field of
an answer being returned", and each such SIG accompanies, and takes its TTL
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

/-- Same label, class and type (RFC 2181 section 5), and for SIG and RRSIG the
same type covered (`RR.covered`). -/
def SameRRSet (a b : RR) : Prop :=
  Name.Equiv a.name b.name ∧ a.rclass = b.rclass ∧ a.type = b.type ∧ a.covered = b.covered ∧
  -- RFC 2181 5.3.2 and 6.2: differing NXT records at a cut are separate
  -- singleton sets. ZoneNxtUnique separately forbids conflicting NXT data
  -- within one zone; this distinction must not hide a malformed zone.
  (a.type.val = 30 → a.rdata = b.rdata)

/-- Same label, class and type, with no grouping by type covered: the "SIG
RRSet" of RFC 2181 5.3.1 that a SIG or ANY query returns whole. -/
def SameOwnerType (a b : RR) : Prop :=
  Name.Equiv a.name b.name ∧ a.rclass = b.rclass ∧ a.type = b.type

/-- Same label, class, type and data (RFC 2181 section 5). Names in RDATA of
the RFC 1035 formats compare case-insensitively; unknown-type RDATA compares
octet for octet (RFC 3597 6: "RRs of unknown type ... are equal when their
RDATA is bitwise equal"). -/
def SameRR (a b : RR) : Prop := SameRRSet a b ∧ a.rdata.canon = b.rdata.canon

/-- The rules of RFC 2181 on a sent response (all requirements, RFC 2181 3):
* 5.2: "In no case may a server send an RRSet with TTLs not all equal":
  every two RRs of one RRSet in the message carry the same TTL. SIG and
  RRSIG group by type covered (`SameRRSet`, RFC 2181 5.3), so SIGs covering
  different RRSets may carry those RRSets' different TTLs.
* 5: two records with label, class, type and data all equal: "servers should
  suppress such duplicates if encountered": no two RRs of the message are
  the same RR.
* 5.5: "A Resource Record Set should only be included once in any DNS
  reply ... it should not be repeated in the same, or any other, section,
  except where explicitly required by a specification". The exception's
  only case is zone transfer, left out (see the header), so all RRs of one
  RRSet sit in one section. A SIG in the answer and a SIG covering another
  type in the authority section are different groups (RFC 2181 5.3.1), so
  that is not a repeat.
* 7.1: "SOA records, if added, are to be placed in the authority section",
  so none in the additional section. -/
def ResponseRRSetRules (m : Message) : Prop :=
  (∀ a ∈ m.records, ∀ b ∈ m.records, SameRRSet a b → a.ttlRaw = b.ttlRaw) ∧
  m.records.Pairwise (fun a b => ¬ SameRR a b) ∧
  (∀ a ∈ m.answer, ∀ b ∈ m.authority ++ m.additionalRRs, ¬ SameRRSet a b) ∧
  (∀ a ∈ m.authority, ∀ b ∈ m.additionalRRs, ¬ SameRRSet a b) ∧
  (∀ r ∈ m.additionalRRs, r.type.val ≠ RRType.soa)

/-- The RRs of a list in the RRSet of `a` (RFC 2181 section 5, `SameRRSet`). -/
def rrsetIn (rs : List RR) (a : RR) : List RR :=
  rs.filter fun b =>
    decide (Name.canon a.name = Name.canon b.name) && a.rclass == b.rclass && a.type == b.type &&
      a.covered == b.covered && (a.type.val != 30 || a.rdata == b.rdata)

/-- The RRs of the message in the RRSet of `a`. -/
def Message.rrsetOf (m : Message) (a : RR) : List RR := rrsetIn m.records a

/-- The lowest TTL of the RRSet of `a` (RFC 2181 5.2) under a reading of
each TTL (for received TTLs `RR.ttl`, RFC 2181 section 8). -/
def Message.lowestTtl (read : RR → Nat) (m : Message) (a : RR) : Nat :=
  ((m.rrsetOf a).map read).foldl min (read a)

/-- Whether the RRSet of `a` holds TTLs that differ under a reading. With
the raw field (`fun r => r.ttlRaw.val`) this is whether the TTLs as received
differ. -/
def Message.ttlsDiffer (read : RR → Nat) (m : Message) (a : RR) : Bool :=
  !((m.rrsetOf a).map read).all (· == m.lowestTtl read a)

/-- RFC 1035 4.1.1: the AA bit "corresponds to the name which matches the
query name, or the first owner name in the answer section". So AA marks as
authoritative only answer RRs owned by one of those names; RRs in the
authority and additional sections are not covered by it. -/
def AaCovers (m : Message) (a : RR) : Prop :=
  m.header.aa = true ∧ a ∈ m.answer ∧
  ((∃ q ∈ m.question, Name.Equiv a.name q.qname) ∨
   (∃ f, m.answer.head? = some f ∧ Name.Equiv a.name f.name))

/-- RFC 2181 5.2: whether the data of `a` comes from an authoritative
source. "Clients that are configured to send all queries to one, or more,
particular servers should treat those servers as authoritative for this
purpose": `configured` says the reply came from such a server (a
requirement, RFC 2181 3). -/
def AuthoritativeSource (configured : Bool) (m : Message) (a : RR) : Prop :=
  configured = true ∨ AaCovers m a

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

def isAlias (rs : List RR) (n : Name) (cls : Fin (2 ^ 16)) : Prop :=
  ∃ c ∈ rs, c.type.val = RRType.cname ∧ Name.Equiv c.name n ∧ c.rclass = cls

/-- RFC 2181 10.1: a name with a CNAME has exactly one CNAME and no other
ordinary data. SIG, NXT and KEY are the legacy exceptions; RFC 4035
section 2.5 adds RRSIG and NSEC, independently of signature verification. -/
def CnameExclusive (rs : List RR) : Prop :=
  ∀ a ∈ rs, a.type.val = RRType.cname → ∀ b ∈ rs, Name.Equiv b.name a.name → b.rclass = a.rclass →
    b.type.val = 24 ∨ b.type.val = 25 ∨ b.type.val = 30 ∨ b.type.val = 46 ∨ b.type.val = 47 ∨
    (b.type.val = RRType.cname ∧ b.rdata.canon = a.rdata.canon)

/-- RFC 2181 10.2, 10.3: the value of a PTR, NS or MX must not be an alias. -/
def TargetsNotAliases (rs : List RR) : Prop :=
  ∀ a ∈ rs,
    (∀ n, a.rdata = .ns n → ¬ isAlias rs n a.rclass) ∧
    (∀ n, a.rdata = .ptr n → ¬ isAlias rs n a.rclass) ∧
    (∀ p n, a.rdata = .mx p n → ¬ isAlias rs n a.rclass)

/-- An address record for `n` in class `cls`: A (RFC 1035 3.4.1) or AAAA
(RFC 3596 2.1). RFC 2181 10.3: "Currently those will be A records, however in
the future other record types giving addressing information may be
acceptable"; RFC 3596 is that record type for IPv6. -/
def hasAddress (rs : List RR) (n : Name) (cls : Fin (2 ^ 16)) : Prop :=
  ∃ r ∈ rs, (r.type.val = RRType.a ∨ r.type.val = RRType.aaaa) ∧ Name.Equiv r.name n ∧
    r.rclass = cls

/-- RFC 2181 10.3: the domain name used as the value of an NS record, or as
the exchange of an MX record, "must have as its value one or more address
records". `rs` is the DNS data the rule is checked over: the zone holding
the NS or MX record together with the data of the zones holding the targets. -/
def NsMxTargetsHaveAddresses (rs : List RR) : Prop :=
  ∀ a ∈ rs,
    (∀ n, a.rdata = .ns n → hasAddress rs n a.rclass) ∧
    (∀ p n, a.rdata = .mx p n → hasAddress rs n a.rclass)

/-- RFC 2782 Target: a non-root SRV target is a canonical host with at
least one address. Root instead means that service is unavailable. These
are facts about provisioned DNS data, not extra bytes in the SRV packet. -/
def SrvTargetsValid (rs : List RR) : Prop :=
  ∀ r ∈ rs, r.type.val = 33 → ∀ fixed n, r.rdata = .fields fixed [n] [] → n ≠ [] →
    ¬ isAlias rs n r.rclass ∧ hasAddress rs n r.rclass

/-- RFC 1035 section 3.3 and RFC 3596 2.3: whether an RR of this TYPE in a
response triggers additional section processing. NS (3.3.11), MD (3.3.4),
MF (3.3.5), MB (3.3.3) and MX (3.3.9) do. CNAME, SOA, MG, MR, NULL, PTR,
HINFO, MINFO, TXT, A and WKS "cause no additional section processing"
(3.3.1-3.4.2), and "A type AAAA query does not trigger additional section
processing" (RFC 3596 2.3). RFC 3596 3 adds SRV (33), which "perform[s]
type A additional section processing". What the processing adds is
`AdditionalAddresses`. -/
def triggersAdditional (type : Nat) : Bool :=
  type == RRType.ns || type == RRType.md || type == RRType.mf || type == RRType.mb ||
    type == RRType.mx || type == 33

/-- The name whose addresses additional section processing looks up for an
RR, and whether AAAA records are looked up as well as A.
* RFC 1035 3.3.11 (NS: "the usual additional section processing to locate a
  type A record"), 3.3.9 (MX: "type A additional section processing for the
  host specified by EXCHANGE"), 3.3.3, 3.3.4, 3.3.5 (MB, MD, MF: "looks up an
  A type" record for MADNAME).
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

/-- RFC 1035 3.2.3: the record types selected by an ordinary or meta QTYPE. -/
def QuestionSelectsType (qtype type : Nat) : Prop :=
  qtype = type ∨ qtype = RRType.any ∨
  (qtype = RRType.mailb ∧ (type = RRType.mb ∨ type = RRType.mg ∨ type = RRType.mr)) ∨
  (qtype = RRType.maila ∧ (type = RRType.md ∨ type = RRType.mf))

instance (qtype type : Nat) : Decidable (QuestionSelectsType qtype type) := by
  unfold QuestionSelectsType; infer_instance

/-- RFC 2181 5.1: "A query for a specific (or non-specific) label, class,
and type, will always return all records in the associated RRSet", and
5.3.1: "where SIG records are being returned in the answer section, in
response to a query for SIG records, or a query for all records associated
with a name (type=ANY) the entire SIG RRSet must be included, as for any
other RR type". Stated against `held`, the data the server answers from,
for the response `full` it built before truncation (5.1: "The response must
be marked as "truncated" if the entire RRSet will not fit", `Truncation`).
Every RRSet (`SameRRSet`) that has an RR in the answer section is there
whole; for a SIG or ANY query, every SIG at the owner name of a SIG in the
answer is there (`SameOwnerType`). -/
def AnswerRRSetsComplete (held : List RR) (q full : Message) : Prop :=
  (∀ a ∈ full.answer, ∀ b ∈ held, SameRRSet a b → ∃ x ∈ full.answer, SameRR x b) ∧
  (∀ qn ∈ q.question, (qn.qtype.val = 24 ∨ qn.qtype.val = RRType.any) →
    ∀ a ∈ full.answer, a.type.val = 24 → ∀ b ∈ held, SameOwnerType a b →
      ∃ x ∈ full.answer, SameRR x b)

/-- RFC 2181 5.3.2: one zone has only one NXT record at a given owner and
class. Differing NXT records at a parent/child boundary belong to different
zones. This predicate applies separately to each zone's configured data. -/
def ZoneNxtUnique (rs : List RR) : Prop :=
  ∀ a ∈ rs, a.type.val = 30 → ∀ b ∈ rs, SameOwnerType a b → a.rdata = b.rdata

/-- RFC 2181 5.2 and 5.3.2: uniform TTLs, with the NXT singleton rule
checked within this zone before using the special RRSet identity. -/
def ZoneTtlsUniform (rs : List RR) : Prop :=
  ZoneNxtUnique rs ∧
  ∀ a ∈ rs, ∀ b ∈ rs, SameRRSet a b → a.ttlRaw = b.ttlRaw

/-- `n` is at or below `o` in the DNS tree: the labels of `o` end the labels
of `n`, compared case-insensitively (RFC 1035 2.3.3, 3.1). -/
def Name.AtOrBelow (n o : Name) : Prop := (Name.canon o).IsSuffix (Name.canon n)

/-- RFC 2181 6: a zone, named by its origin, with the origins of its child
zones (its zone cuts, each "indicated in the parent zone by the existence of
NS records specifying the origin of the child zone"). -/
structure Zone where
  origin : Name
  cuts : List Name

/-- RFC 2181 6: "Each zone comprises that subset of the DNS tree that is at
or below the zone's origin, and that is above the cuts that separate the
zone from its children". 6.1: "The NS records that indicate a zone cut are
the property of the child zone created, as are any other records for the
origin of that child zone, or any sub-domains of it", so a cut's own name
is not in the parent zone. -/
def Zone.Contains (z : Zone) (n : Name) : Prop :=
  Name.AtOrBelow n z.origin ∧ ∀ c ∈ z.cuts, ¬ Name.AtOrBelow n c

/-- RFC 2181 6.1: "A server for a zone should not return authoritative
answers for queries related to names in another zone, which includes the NS,
and perhaps A, records at a zone cut, unless it also happens to be a server
for the other zone." 6.2: "in none of these cases should a server for the
parent zone, not also being a server for the subzone, set the AA bit in any
response for a label at a zone cut." Both are requirements (RFC 2181 3).
`served` pairs each zone with its class (RFC 1035 3.3.11); serving a name
in IN does not confer authority in CH. It is empty for a resolver
answering from its cache. The names AA speaks for are the query name and the first
owner name in the answer section (RFC 1035 4.1.1, `AaCovers`); with AA set,
each lies in a zone the server serves. -/
def AaOnlyForServedZones (served : List (Zone × Fin (2 ^ 16))) (r : Message) : Prop :=
  r.header.aa = true →
    (∀ q ∈ r.question, ∃ z ∈ served, z.1.Contains q.qname ∧
      (q.qclass = z.2 ∨ q.qclass.val = RRClass.any)) ∧
    (∀ a ∈ r.answer, AaCovers r a →
      ∃ z ∈ served, z.1.Contains a.name ∧ a.rclass = z.2)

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
    (r.type.val = RRType.ns ∨ r.type.val = 24 ∨ r.type.val = 25 ∨ r.type.val = 30)) ∨
  ((r.type.val = RRType.a ∨ r.type.val = RRType.aaaa) ∧
    ∃ ns ∈ configured, ∃ n, ns.rdata = .ns n ∧ (∃ c ∈ z.cuts, Name.Equiv ns.name c) ∧
      Name.Equiv r.name n ∧ ns.rclass = r.rclass)

/-- RFC 2181 6.1 (a requirement, RFC 2181 3): of the data `configured` in
zone `z`, the server may use as a source exactly
`eligible`: everything not at or below a cut, and at or below a cut only
`CutDataUsable`. -/
def ZoneCutDataIgnored (z : Zone) (configured eligible : List RR) : Prop :=
  (∀ r ∈ eligible, r ∈ configured) ∧
  ∀ r ∈ configured,
    (r ∈ eligible ↔ ((∀ c ∈ z.cuts, ¬ Name.AtOrBelow r.name c) ∨ CutDataUsable z configured r))

/-- RFC 2181 7.3 (requirements, RFC 2181 3): "the MNAME field of the SOA
record should contain the name of the primary (master) server for the zone
identified by the SOA. It should not contain the name of the zone itself."
`primary` is the name of the zone's primary server, and `configured` the
zone's data. -/
def SoaMnameRule (z : Zone) (primary : Name) (configured : List RR) : Prop :=
  ∀ r ∈ configured, Name.Equiv r.name z.origin →
    ∀ mn rn s rf rt ex mi, r.rdata = .soa mn rn s rf rt ex mi →
      Name.Equiv mn primary ∧ ¬ Name.Equiv mn z.origin

/-- RFC 2181 6 and 6.1: a zone has apex NS and one SOA, and each declared
child cut has delegation NS records. A cut is strictly below the origin;
child cuts are not descendants of one another. RFC 2181 5.3.2 supplies
NXT uniqueness separately for this zone. -/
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
  ZoneNxtUnique configured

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

/-- RFC 2181 5.1, 6.1 and RFC 3596 2.3: when answering successfully from
this authoritative zone, every directly selected RR is returned. Unlike
RRSet closure starting from an emitted RR, this forbids an empty AAAA
answer when the zone contains the requested AAAA data. Zone containment
excludes referrals at child cuts; glue is not promoted into answers. -/
def ZoneAnswerComplete (z : Zone) (cls : Fin (2 ^ 16)) (configured : List RR)
    (q full : Message) : Prop :=
  ZoneStructure z cls configured ∧
  -- RFC 1035 4.1.1: an answer obtained from this authoritative zone
  -- reports that authority, rather than merely avoiding false AA claims.
  -- Section 7.1 excludes QCLASS ANY: such an answer cannot be authoritative.
  ((full.rcode = Rcode.noError ∨ full.rcode = Rcode.nxDomain) →
    (∃ qn ∈ q.question, z.Contains qn.qname ∧ qn.qclass = cls) → full.header.aa = true) ∧
  (full.rcode = Rcode.noError → ∀ qn ∈ q.question, z.Contains qn.qname →
    (qn.qclass = cls ∨ qn.qclass.val = RRClass.any) →
    -- RFC 1034 section 4.3.2 step 3a restarts the search at a CNAME
    -- target unless the question selects the CNAME itself. Step 3b's
    -- direct RR selection applies otherwise. SIG/KEY/NXT may coexist
    -- with a CNAME (RFC 2181 section 10.1); their presence must not
    -- turn that restart into a direct answer requirement.
    (qn.qtype.val = RRType.cname ∨ qn.qtype.val = RRType.any ∨
      ¬ ∃ c ∈ configured, c.rclass = cls ∧ Name.Equiv c.name qn.qname ∧
        c.type.val = RRType.cname) →
    ∀ a ∈ configured, a.rclass = cls → Name.Equiv a.name qn.qname →
      QuestionSelectsType qn.qtype.val a.type.val → ∃ x ∈ full.answer, SameRR x a)

/-- RFC 2181 5.4.1: conflicting glue is selected as a complete set from
one zone, preferring a primary source whenever one is present. Each pair
contains whether its source is primary and that source's entire RRSet. -/
def SelectGlue (sources : List (Bool × List RR)) (chosen : List RR) : Prop :=
  ∃ primary, (primary, chosen) ∈ sources ∧
    ((∃ rs, (true, rs) ∈ sources) → primary = true)

/-- RFC 2181 5.4.1: a zone detected to be erroneous because of conflicting
configuration is refused and produces a diagnostic. This concerns the
loading decision, independently of master-file textual syntax. -/
def ConflictingZoneLoad (detectedErroneous loaded diagnosed : Bool) : Prop :=
  detectedErroneous = true → loaded = false ∧ diagnosed = true

/-- RFC 2181 section 11: by default binary label content alone is never
a reason to refuse a zone. Explicit administrator configuration may impose
such a policy; structural name length checks still apply. -/
def BinaryLabelLoadPolicy (explicitRestriction refusedForLabelContent : Bool) : Prop :=
  explicitRestriction = false → refusedForLabelContent = false

/-! ## Responder rules -/

/-- RFC 6891 7: the UDP response size limit for a query: 512 without OPT
(RFC 1035 2.3.4, 4.2.1), else the requestor's payload size. -/
def udpResponseLimit (q : Message) : Nat :=
  match q.opt? with
  | some o => o.payloadSize
  | none => 512

/-- RFC 8906 sections 3.1.4 and 7: an operation the primary/stub does not
implement can have an unfamiliar body layout. An operation or EDNS error
does not require echoing that body's question section. Successful supported
operations retain their question rules. -/
def UnsupportedQuestionError (opcode : Fin 16) (rcode : Nat) : Prop :=
  opcode.val ≠ 0 ∧ (rcode = Rcode.formErr ∨ rcode = Rcode.notImp ∨ rcode = Rcode.badVers)

instance (opcode : Fin 16) (rcode : Nat) : Decidable (UnsupportedQuestionError opcode rcode) :=
  inferInstanceAs (Decidable (opcode.val ≠ 0 ∧
    (rcode = Rcode.formErr ∨ rcode = Rcode.notImp ∨ rcode = Rcode.badVers)))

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

/-- RFC 9619 section 4: a standard query with multiple questions is an
incorrectly formatted DNS message, before its EDNS version is negotiated. -/
def StandardQuestionOverflow (q : Message) : Prop :=
  q.header.opcode.val = 0 ∧ 1 < q.question.length

instance (q : Message) : Decidable (StandardQuestionOverflow q) :=
  inferInstanceAs (Decidable (q.header.opcode.val = 0 ∧ 1 < q.question.length))

/-- RFC 9619 section 4 requires FORMERR for every standard query with
multiple questions, whether or not it carries OPT. -/
def StandardQuestionError (q r : Message) : Prop :=
  StandardQuestionOverflow q → r.rcode = Rcode.formErr

/-- RFC 1035 4.1.1, RFC 1034 6.2.1, RFC 5452 4.2, RFC 6891 6.1.1, 6.1.3,
section 7, and RFC 3225 section 3: a response `r` to a decoded query `q` from
a responder that implements EDNS version 0. -/
def ResponseTo (q r : Message) : Prop :=
  -- 4.1.1: response bit, ID copied, OPCODE copied, RD copied.
  r.header.qr = true ∧ r.header.id = q.header.id ∧
  r.header.opcode = q.header.opcode ∧ r.header.rd = q.header.rd ∧
  -- RFC 1034 6.2.1: "The question section of the response matches the
  -- question section of the query." RFC 5452 4.2: "DNS packets, both
  -- queries and responses, contain a question section", and its 9.1 makes
  -- every resolver discard a response whose question differs. RFC 6891 7
  -- repeats it for EDNS ("the DNS header, question section, and an OPT
  -- record"). So the question is echoed with or without OPT, subject to the
  -- sender prohibition of RFC 9619 section 4 (`ResponseQuestions`).
  ResponseQuestions q.header.opcode r.rcode q.question r.question ∧
  -- RFC 6891 7: no OPT in the request means no OPT in the response.
  (q.opt? = none → r.opt? = none) ∧
  -- RFC 6891 6.1.1: OPT in the request means OPT in the response; 6.1.3:
  -- responses are limited to the request's VERSION level and carry the
  -- responder's highest level (0 here); an unimplemented VERSION gets
  -- BADVERS; 7: the response holds at least the header, the question
  -- section and the OPT record, also when truncated. RFC 3225 section 3
  -- (the DO bit RFC 6891 6.1.4 defines by reference): "The DO bit of the
  -- query MUST be copied in the response."
  (∀ o, q.opt? = some o →
    (∃ o', r.opt? = some o' ∧ o'.version.val = 0 ∧ o'.dnssecOk = o.dnssecOk) ∧
    -- RFC 9619 section 4's format error precedes EDNS version negotiation:
    -- an incorrectly formatted standard query cannot also receive BADVERS.
    (if StandardQuestionOverflow q then r.rcode = Rcode.formErr
      else (o.version.val ≠ 0 ↔ r.rcode = Rcode.badVers))) ∧
  -- RFC 2181 5, 5.2, 5.5 and 7.1.
  ResponseRRSetRules r ∧
  SenderRules r

/-- RFC 1035 4.1.1, RFC 6891 6.1.1, 6.1.3, section 7, and RFC 4035 3.1.6 and
3.2.3: a response `r` to a decoded query `q` from a name server that
considers `authentic` the RRs it may vouch for (`AuthenticByPolicy`). A
server that validates nothing and has no configured policy is checked with
`authentic := fun _ => False` (`authentic_none_of_policy`): it may set AD
only on a response with empty Answer and Authority sections. -/
def ServerResponseRules (authentic : RR → Prop) (q r : Message) : Prop :=
  ResponseTo q r ∧ AdResponseRule authentic r

/-- RFC 1035 4.1.1: RA reports the server's actual recursion capability.
For an accepted standard query with RD set, an available recursive service
pursues resolution recursively, including attempts ending in SERVFAIL.
Unsupported, refused and malformed requests do not require resolution. -/
def RecursionResponseRules (available pursued : Bool) (q r : Message) : Prop :=
  r.header.ra = available ∧
  (q.header.opcode.val = Opcode.query → q.header.rd = true → available = true →
    (r.rcode = Rcode.noError ∨ r.rcode = Rcode.nxDomain ∨ r.rcode = Rcode.servFail) →
    pursued = true)

/-- RFC 1035 4.2.1, RFC 6891 6.2.3-6.2.5 and RFC 7766 4: a UDP response's
octets fit the limit. -/
def UdpResponseFits (q : Message) (rb : Bytes) : Prop := rb.length ≤ udpResponseLimit q

/-- Every entry of `full`'s sections is kept in `sent`, in order: the
question and the RRs that went out are drawn from the response the
responder built. Header fields other than TC are unchanged. -/
def Truncates (full sent : Message) : Prop :=
  sent.header = { full.header with tc := sent.header.tc } ∧
  sent.question.Sublist full.question ∧ sent.answer.Sublist full.answer ∧
  sent.authority.Sublist full.authority ∧ sent.additional.Sublist full.additional

/-- RFC 1035 4.2.2, RFC 7766 8: the largest message a TCP channel carries,
bounded by the two-octet length field. -/
def tcpMessageLimit : Nat := 2 ^ 16 - 1

/-- RFC 1034 section 4.3.2 step 3: names reached by following answer CNAMEs
from the actual question, in its class. Unrelated answers cannot make a
referral or a negative answer look like a completed positive answer.
Every hop compares names as DNS does, without ASCII case (RFC 1035 2.3.3,
RFC 4343 section 3): a CNAME whose RDATA names `Target.example.` leads to
the RRs owned by `target.example.` (`equiv`), not only to the question. -/
inductive AnswerName (q : Question) (answer : List RR) (cls : Fin (2 ^ 16)) : Name → Prop
  | question (n : Name) : Name.Equiv n q.qname → AnswerName q answer cls n
  | cname (r : RR) (n : Name) : r ∈ answer →
      r.rclass = cls →
      r.type.val = RRType.cname → r.rdata = .cname n →
      AnswerName q answer cls r.name → AnswerName q answer cls n
  | equiv (m n : Name) : AnswerName q answer cls m → Name.Equiv m n → AnswerName q answer cls n

/-- RFC 1034 section 4.3.2 and RFC 2308 section 2: a positive terminal
answer has the requested type at a name reached from every question. CNAME-only
answers to another QTYPE may instead precede a referral or a negative SOA. -/
def TerminalAnswer (q full : Message) (cls : Fin (2 ^ 16)) : Prop :=
  ∀ qn ∈ q.question, (qn.qclass = cls ∨ qn.qclass.val = RRClass.any) → ∃ r ∈ full.answer,
    r.rclass = cls ∧
    AnswerName qn full.answer cls r.name ∧ QuestionSelectsType qn.qtype.val r.type.val

/-- Two RRs that differ at most in the ASCII case of their owner names
(RFC 1035 2.3.3, RFC 4343 section 3). Class, type, TTL and RDATA, with its
spelling and non-ASCII octets, are equal. -/
def RR.Recased (a b : RR) : Prop := Name.Equiv a.name b.name ∧ { a with name := b.name } = b

theorem RR.Recased.symm {a b : RR} (h : RR.Recased a b) : RR.Recased b a := by
  obtain ⟨he, hr⟩ := h
  refine ⟨he.symm, ?_⟩
  rw [← hr]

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
  | cname r n hr hc ht hd _ ih =>
    obtain ⟨b, hb, he, heq⟩ := recased_member h r hr
    have hc' : b.rclass = cls := by rw [← heq]; exact hc
    have ht' : b.type.val = RRType.cname := by rw [← heq]; exact ht
    have hd' : b.rdata = .cname n := by rw [← heq]; exact hd
    exact .cname b n hb hc' ht' hd' (.equiv _ _ ih he)
  | equiv m n _ he ih => exact .equiv m n ih he

/-- Terminal classification does not depend on the ASCII case of any
answer owner (RFC 1034 section 4.3.2, RFC 4343 section 3). -/
theorem terminalAnswer_recase {q full full' : Message} (cls : Fin (2 ^ 16))
    (h : Recasing full.answer full'.answer) :
    TerminalAnswer q full cls ↔ TerminalAnswer q full' cls := by
  have forward : ∀ {f g : Message}, Recasing f.answer g.answer →
      TerminalAnswer q f cls → TerminalAnswer q g cls := by
    intro f g hfg ht qn hq hcls
    obtain ⟨r, hr, hc, hn, hs⟩ := ht qn hq hcls
    obtain ⟨b, hb, he, heq⟩ := recased_member hfg r hr
    refine ⟨b, hb, ?_, .equiv _ _ (answerName_recase hfg hn) he, ?_⟩
    · rw [← heq]; exact hc
    · rw [← heq]; exact hs
  exact ⟨forward h, forward h.symm⟩

/-- RFC 1034 section 4.3.2 step 3b, RFC 2181 sections 5.1 and 9, and
RFC 2308 sections 2 and 3: derive authority obligations from the actual
full response. A referral requires its delegation NS RRSets. A negative
answer requires its SOA, including NODATA and negative answers following
a CNAME. Optional NS data accompanying a completed positive answer is not
required. AA is deliberately irrelevant: an authoritative CNAME can precede
a referral. There is no caller-supplied requirement predicate. -/
def AuthorityRequired (q full : Message) (r : RR) : Prop :=
  (r.type.val = RRType.soa ∧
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

/-- RFC 2308 section 3: the authoritative zone's SOA must accompany an
authoritative NXDOMAIN or NODATA response, including after a CNAME chain.
Its transmitted TTL is the minimum of the SOA TTL and SOA.MINIMUM. The
engine chooses the actual terminal zone; no cache or timer is needed to
state this per-message encoder obligation. -/
def NegativeSoaTtl (z : Zone) (configured : List RR) (q full : Message) : Prop :=
  ∀ source ∈ configured, source.type.val = RRType.soa → Name.Equiv source.name z.origin →
    (full.rcode = Rcode.nxDomain ∨
      (full.rcode = Rcode.noError ∧ ¬ TerminalAnswer q full source.rclass)) →
    -- A CNAME-only answer ending outside this zone is not a negative
    -- answer from this zone (RFC 1034 section 4.3.2 step 3a).
    (∃ qn ∈ q.question, (qn.qclass = source.rclass ∨ qn.qclass.val = RRClass.any) ∧
      ∃ n, AnswerName qn full.answer source.rclass n ∧ z.Contains n ∧
        ¬ ∃ c ∈ full.answer, c.type.val = RRType.cname ∧ c.rclass = source.rclass ∧
          Name.Equiv c.name n) →
    ∃ mn rn serial refresh retry expire minimum,
      source.rdata = .soa mn rn serial refresh retry expire minimum ∧
      ∃ sent ∈ full.authority, SameRR source sent ∧ sent.ttlRaw.val = min source.ttl minimum.val

/-- RFC 9471 section 3.1: in-domain glue. In a referral, the delegation NS
RRSets are required (`AuthorityRequired`); an address record (A or AAAA,
RFC 2181 5.4.1, RFC 3596) in the additional section whose owner is the
target of one of them, in its class, and whose target is at or below that
delegation's owner (the delegation point: section 2.1's servers "below the
delegation point"), is in-domain glue. "When a name server generates a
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

/-- Required data cannot be sent whole when either a section count cannot
represent it or a permitted encoding exceeds the channel's byte budget.
Optional section overflow alone cannot justify TC (RFC 2181 section 9). -/
def Exceeds (limit : Nat) (m : Message) : Prop :=
  ¬ CountsFit m ∨ ∃ b, Encodes m b ∧ limit < b.length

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
  ("This MUST also occur when a truncated response ... is returned"), which
  `ResponseTo q sent` states.
* RFC 1035 4.2.1: "Longer messages are truncated": a full response whose
  encoding fits goes out whole; otherwise `sent` keeps a subset of it.
* RFC 2181 9 (requirements, RFC 2181 3): "The TC bit should be set in
  responses only when an RRSet is required as a part of the response, but
  could not be included in its entirety", and 5.1: "The response must be
  marked as "truncated" if the entire RRSet will not fit". So TC is set
  exactly when an RR of a needed RRSet is missing from `sent`. This narrows
  RFC 1035 4.2.1 ("the TC bit is set") and agrees with RFC 1035 4.1.1 (TC:
  "this message was truncated due to length"): a message sent whole has TC
  clear, on every channel.
* RFC 2181 9: "In such cases the entire RRSet that will not fit in the
  response should be omitted, and the reply sent as is, with the TC bit
  clear", and 5.1 makes the RRSet the unit sent: an RRSet of `full` is in
  `sent` whole or not at all. The one choice: "Where TC is set, the partial
  RRSet that would not completely fit may be left in the response", for a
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

/-- A UDP response (RFC 1035 4.2.1, RFC 6891 6.2.3-6.2.5, 7). -/
def UdpTruncation (q full : Message) (fb : Option Bytes) (sent : Message)
    (rb : Bytes) : Prop :=
  Truncation (udpResponseLimit q) q full fb sent rb

/-- RFC 2181 5.1 and 9: for a referral, its delegation NS RRSets are
required authority data. This specialization cannot make them optional by
supplying a constantly false requirement predicate. It applies to the full
referral produced by the engine, before section truncation, including a
referral after an authoritative CNAME. It does not force AA clear. -/
def ReferralTruncation (limit : Nat) (q full : Message) (fb : Option Bytes)
    (sent : Message) (rb : Bytes) : Prop :=
  full.rcode = Rcode.noError ∧
  (∃ ns ∈ full.authority, ns.type.val = RRType.ns ∧ AuthorityRequired q full ns) ∧
  Truncation limit q full fb sent rb

/-- RFC 2308 sections 2 and 3: a negative response's SOA is required,
on UDP and TCP alike. A NOERROR positive answer is not a negative answer. -/
def NegativeTruncation (limit : Nat) (q full : Message) (fb : Option Bytes)
    (sent : Message) (rb : Bytes) : Prop :=
  (∃ soa ∈ full.authority, soa.type.val = RRType.soa ∧ AuthorityRequired q full soa) ∧
  Truncation limit q full fb sent rb

/-- The question section of a received octet string, when it decodes
(RFC 1035 4.1.2). -/
def receivedQuestions (b : Bytes) : Option (List Question) :=
  match decodeQuestions b (be16 b 4) [] 12 with
  | .ok (qs, _, _) => some qs
  | .error _ => none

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

/-- RFC 1035 4.1.1 (FORMERR), RFC 6891 6.1.1 and 7: the reply to a query `b`
that does not decode, read with the receiver's table `opq`. ID, OPCODE and
RD are copied from the received header (RFC 1035 4.1.1: OPCODE "copied into
the response", RD "is copied into the response"); RCODE is FORMERR. OPT
presence follows the received octets, for every error:
* an OPT record was received: "If an OPT record is present in a received
  request, compliant responders MUST include an OPT record in their
  respective responses" (6.1.1), at the responder's VERSION 0 (6.1.3);
  section 7 also says so for a problem in the OPT record itself, and "The
  minimal response MUST be the DNS header, question section, and an OPT
  record": an OPT record is only found after the question section has
  decoded;
* every RR decoded and none was OPT: "Lack of presence of an OPT record in a
  request MUST be taken as an indication that ... the responder MUST NOT
  include an OPT record in its response" (7);
* decoding stopped before the octets show either: both are allowed, since
  the received octets do not say which case holds.
With or without OPT, a question section that decoded is echoed (RFC 1034
6.2.1: "The question section of the response matches the question section of
the query"; RFC 5452 4.2), subject to the sender prohibition in RFC 9619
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
  ((optScan opq b).count = 0 → (optScan opq b).complete = true → r.opt? = none) ∧
  SenderRules r

/-- RFC 6891 6.1.1: "If a query message with more than one OPT RR is
received, a FORMERR (RCODE=1) MUST be returned", and 7: "If there is a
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

/-- The response code for each rejection (RFC 1035 4.1.1: "Format error -
The name server was unable to interpret the query"). -/
def requiredRcode (_err : DecodeError) : Nat := Rcode.formErr

/-- RFC 1035 4.1.1: a responder that "does not support the requested kind of
query" (a reserved or unimplemented OPCODE, 0-15) answers NOTIMP. The
response copies the query's OPCODE, whatever its value (`ResponseTo`); only
queries the stack originates are limited to the defined OPCODEs. -/
def NotImpResponse (q r : Message) : Prop :=
  ResponseTo q r ∧
  -- RFC 6891 6.1.3 requires BADVERS for an unsupported EDNS version.
  ((∃ o, q.opt? = some o ∧ o.version.val ≠ 0) → r.rcode = Rcode.badVers) ∧
  ((¬ ∃ o, q.opt? = some o ∧ o.version.val ≠ 0) → r.rcode = Rcode.notImp)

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

/-- RFC 2181 section 9 (a requirement, RFC 2181 3): "When a DNS client
receives a reply with TC set, it should ignore that response, and query
again, using a mechanism, such as a TCP connection, that will permit larger
replies." `replyLimit` is the size limit of the channel the reply came on,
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

/-- RFC 6891 6.2.3: stored requestor payload advertisements are tied to
currently active transactions, never to an address for later reuse.
`active` pairs each local transaction identity with its received request;
when that transaction completes, its advertisement cannot remain in `saved`.
The responder's separately learned size in section 6.2.4 is not this state. -/
def RequestorPayloadState (active : List (Nat × Message))
    (saved : List (Nat × Nat)) : Prop :=
  active.Pairwise (fun a b => a.1 ≠ b.1) ∧
  ∀ entry ∈ saved, ∃ q o, (entry.1, q) ∈ active ∧ q.opt? = some o ∧ entry.2 = o.payloadSize

/-- RFC 6891 6.2.2: fallback without OPT is permitted after learning that
the peer lacks EDNS. If the transaction requires an EDNS feature, the
recommended behavior is to retain EDNS rather than silently discard it. -/
def EdnsFallbackRecommended (requiresEdns fallbackWithoutOpt : Bool) : Prop :=
  requiresEdns = true → fallbackWithoutOpt = false

/-- RFC 6891 6.2.3: advertise a size the requestor can actually receive.
The limit includes known network and firewall restrictions. -/
def PayloadAdvertisementRecommended (receivable : Nat) (o : Opt) : Prop :=
  o.payloadSize ≤ receivable

/-- RFC 6891 6.1.2 and 6.1.4: processing is insensitive to unknown options,
reserved flags, option order, and sub-512 advertisements normalized to 512.
`known` is the implemented option vocabulary, not an input-validation oracle. -/
def OptProcessing {α : Type} (known : Nat → Bool) (process : Opt → α) : Prop :=
  ∀ a b, a.payloadSize = b.payloadSize → a.extendedRcode = b.extendedRcode →
    a.version = b.version → a.dnssecOk = b.dnssecOk →
    (a.understood known).Perm (b.understood known) → process a = process b

/-! ## Requestor rules -/

/-- Two lists related entry by entry, with equal lengths. -/
def Pairwise₂ {α : Type} (R : α → α → Prop) : List α → List α → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Pairwise₂ R as bs
  | _, _ => False

def QuestionMatches (a b : Question) : Prop :=
  Name.Equiv a.qname b.qname ∧ a.qtype = b.qtype ∧ a.qclass = b.qclass

/-- RFC 1035 4.1.1 and RFC 7766 7: a response belongs to a query when its ID
matches and, if it has a question section, QNAME, QCLASS and QTYPE match. -/
def ResponseMatches (q r : Message) : Prop :=
  r.header.qr = true ∧ r.header.id = q.header.id ∧
  (r.question ≠ [] → Pairwise₂ QuestionMatches q.question r.question)

/-- RFC 7766 6.2.1: on one TCP connection a client MUST NOT reuse the ID of a
query still in flight. -/
def MayIssueOnConnection (inFlight : List Message) (q : Message) : Prop :=
  ∀ p ∈ inFlight, p.header.id ≠ q.header.id

/-- RFC 7766 7: responses may arrive in any order; the client matches each to
an in-flight query on the same connection by ID and question. -/
def MatchOnConnection (inFlight : List Message) (r : Message) (q : Message) : Prop :=
  q ∈ inFlight ∧ ResponseMatches q r

/-- RFC 7766 section 7: processing any matching response removes that
query, regardless of its position in the outstanding list. An unmatched
response cannot complete a query. This is a state transition, not merely
permission to match an out-of-order response. -/
def TcpResponseStep (before : List Message) (r : Message) (matched : Option Message)
    (after : List Message) : Prop :=
  (∃ q, matched = some q ∧ MatchOnConnection before r q ∧ after = before.erase q) ∨
  (matched = none ∧ (∀ q ∈ before, ¬ ResponseMatches q r) ∧ after = before)

/-- RFC 6891 6.1.1: "OPT RRs MUST NOT be cached, forwarded, or stored in or
loaded from master files." Whether an additional entry may be cached, stored
or loaded from a master file: only ordinary RRs. -/
def Storable : AdditionalRecord → Bool
  | .rr _ => true
  | .opt _ => false

/-- A message with its OPT record removed. -/
def Message.withoutOpt (m : Message) : Message :=
  { m with additional := m.additionalRRs.map .rr }

/-- The parts of an OPT record that describe its sender: payload size,
VERSION and options (RFC 6891 6.1.2, 6.1.3). -/
def Opt.senderPart (o : Opt) : Fin (2 ^ 16) × Fin (2 ^ 8) × List EdnsOption :=
  (o.udpPayloadSize, o.version, o.options)

/-- RFC 6891 6.1.1, 6.1.3 and 6.2.6: a participating forwarder generates
OPT for its own hop, advertising its own receive capability and implemented
version. `payload` is the forwarder's configured receive size for this
transaction. Options and OPT presence may depend on the incoming request:
section 6.1.2 explicitly permits option acknowledgements, and section 7
requires response OPT presence to follow request OPT presence. Equality of
two independently generated OPT records is not forbidden. -/
def OptNotForwarded (payload : Fin (2 ^ 16)) (outgoing : Message) : Prop :=
  ∀ o, outgoing.opt? = some o → o.udpPayloadSize = payload ∧ o.version.val = 0

/-- RFC 6891 6.2.6: an intelligent forwarder with changed message
characteristics uses separate transactions. These are local transaction
identities, not the 16-bit wire ID, which may coincide on different hops. -/
def ForwarderTransactions (incoming outgoing : Message) (receivedOn sentOn : Nat) : Prop :=
  incoming ≠ outgoing → receivedOn ≠ sentOn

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

/-- `count` adjacent name fields from `pos` inside `[pos, limit)`. -/
def scanNames (msg : Bytes) (limit : Nat) : Nat → Nat → Except Bool Nat
  | 0, pos => .ok pos
  | k + 1, pos => do scanNames msg limit k (← scanName msg limit pos)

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

/-- One question (RFC 1035 4.1.2). -/
def scanQuestion (msg : Bytes) (pos : Nat) : Except Bool Nat := do
  let e ← scanName msg msg.length pos
  if e + 4 > msg.length then throw false
  pure (e + 4)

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

def scanEntries (step : Nat → Except Bool Nat) : Nat → Nat → Except Bool Nat
  | 0, pos => .ok pos
  | k + 1, pos => do scanEntries step k (← step pos)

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

/-- RFC 6891 section 5: implementations "MUST NOT generate or pass Binary
Labels in their communications." This is the rule for an agent that passes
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

def Trust.rank : Trust → Nat
  | .primaryZone => 6
  | .zoneTransfer => 5
  | .authAnswer => 4
  | .authAuthority => 3
  | .glue => 2
  | .nonAuthAnswer => 1
  | .least => 0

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

/-- The RRs of a cache. -/
def cacheRRs (c : List CacheEntry) : List RR := c.map CacheEntry.rr

/-- Two lists of RRs hold the same data: every RR of each is the same RR
(`SameRR`, TTL aside) as one of the other. -/
def SameData (xs ys : List RR) : Prop :=
  (∀ x ∈ xs, ∃ y ∈ ys, SameRR x y) ∧ (∀ y ∈ ys, ∃ x ∈ xs, SameRR x y)

/-- RFC 1035 3.2.1, 4.1.3 and RFC 2181 8: a cache at time `now` holds no
entry past its lifetime. The TTL is "the time interval (in seconds) that
the resource record may be cached before it should be discarded", "a
maximum time to live, not a mandatory time to live" (RFC 2181 8, a
requirement by RFC 2181 3), and "Zero values are interpreted to mean that
the RR can only be used for the transaction in progress, and should not be
cached" (RFC 1035 3.2.1, 4.1.3). An entry lives while `now < expires`, so an
RR cached with TTL 0 is never in a cache. -/
def CacheCurrent (now : Nat) (c : List CacheEntry) : Prop := ∀ e ∈ c, now < e.expires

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
  RRSet the client must ignore is never cached). 5.4: "if a server receives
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
  (∀ e ∈ new, e.answerable = true → e.rr.type.val = 24 →
    (∃ o ∈ old, o.answerable = true ∧ SameRR o.rr e.rr) ∨ (∃ r ∈ m.answer, SameRR r e.rr))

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

/-- What a negative answer denies (RFC 2308 2.1, 2.2): the name (name error,
NXDOMAIN), or one type at a name (NODATA). -/
inductive Denial where
  | nameError
  | noData (qtype : Fin (2 ^ 16))
deriving DecidableEq, Repr

/-- RFC 2308 section 1: "QNAME" is "the name in the query section of an
answer, or where this resolves to a CNAME, or CNAME chain, the data field of
the last CNAME. The last CNAME in this sense is that which contains a value
which does not resolve to another CNAME." RFC 8020 2 repeats it: "if there
is a chain of CNAME (or DNAME), the name that does not exist is the last of
the chain ([RFC6604]) and not the QNAME. The NXDOMAIN stored in the cache is
for the denied name". `n` is reached from the question through the answer's
CNAMEs (`AnswerName`) and owns no CNAME in the answer. -/
def DeniedName (qn : Question) (answer : List RR) (cls : Fin (2 ^ 16)) (n : Name) : Prop :=
  AnswerName qn answer cls n ∧
  ¬ ∃ c ∈ answer, c.type.val = RRType.cname ∧ c.rclass = cls ∧ Name.Equiv c.name n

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

/-- An NXT (30, RFC 2308 5), NSEC (47) or NSEC3 (50) record (RFC 8020 2). -/
def isDenialRecord (r : RR) : Bool := r.type.val == 30 || r.type.val == 47 || r.type.val == 50

/-- A SIG (24) or RRSIG (46) record (RFC 2308 5; RFC 4034 3). -/
def isSignature (r : RR) : Bool := r.type.val == 24 || r.type.val == 46

/-- RFC 2308 5 and 8: the entry `e` that caching the negative response `m`
to the query `q` at time `now` gives.
* It records what `m` denies (`Denies`), against the tuple of section 8.
* "The SOA record from the authority section MUST be cached": `e.soa` is an
  SOA of that class in `m`'s authority section. "Negative responses without
  SOA records SHOULD NOT be cached as there is no way to prevent the
  negative responses looping forever": an entry is made only with one.
* The lifetime is at most the SOA's TTL as received (`RR.ttl`, RFC 2181 8),
  and may be less: "it is sensible for a resolver to limit for how long it
  will cache a negative response". TTL zero gives no entry (`now < expires`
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

/-- RFC 2308 5 and 8, RFC 2181 9: a negative cache `old` that becomes `new`
at time `now` on receiving the response `m` to the query `q`.
* No entry is held past its lifetime ("MUST NOT be used again").
* Every entry of `new` is an unexpired entry of `old`, unchanged, or the
  entry `m` gives (`NegativeCacheAdmit`). A response with TC set gives none
  (RFC 2181 9: the client "should ignore that response").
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

/-- RFC 3225 section 3: the query says the requestor accepts DNSSEC security
RRs (an OPT record with DO set). -/
def Message.dnssecOk (q : Message) : Bool := q.opt?.any Opt.dnssecOk

/-- RFC 2308 6: a response `r` a server sends at time `now` to the query `q`
from the entry `e` of its negative cache `c`.
* The entry is alive and covers every question (`NegativeEntry.Covers`).
* The RCODE is the denial's: NXDOMAIN for a name error, NOERROR with no
  answer of the type for NODATA (RFC 2308 2.1, 2.2).
* "it MUST add the cached SOA record to the authority section of the
  response with the TTL decremented by the amount of time it was stored in
  the cache."
* "If a NXT record was cached along with SOA record it MUST be added to the
  authority section", and RFC 8020 2: the "resolver MUST return these NSEC or
  NSEC3 records in the response to the triggering query if the query had the
  DNSSEC OK (DO) bit set." RFC 3225 section 3 limits both to such queries:
  with DO clear "those RRs MUST NOT be returned in the response (unless
  DNSSEC security RRs are explicitly queried for)". -/
def NegativeCacheServes (now : Nat) (c : List NegativeEntry) (e : NegativeEntry)
    (q r : Message) : Prop :=
  e ∈ c ∧ now < e.expires ∧ q.question ≠ [] ∧ (∀ qn ∈ q.question, e.Covers qn) ∧
  (match e.denial with
    | .nameError => r.rcode = Rcode.nxDomain
    | .noData _ => r.rcode = Rcode.noError ∧ ¬ TerminalAnswer q r e.rclass) ∧
  (∃ s ∈ r.authority, SameRR s e.soa ∧ s.ttlRaw.val = e.soa.ttl - (now - e.cached)) ∧
  (q.dnssecOk = true → ∀ x ∈ e.denialRecords, ∃ y ∈ r.authority, SameRR y x) ∧
  (q.dnssecOk = false →
    (∀ qn ∈ q.question, ¬ QuestionSelectsType qn.qtype.val 24 ∧
      ¬ QuestionSelectsType qn.qtype.val 30 ∧ ¬ QuestionSelectsType qn.qtype.val 47 ∧
      ¬ QuestionSelectsType qn.qtype.val 50 ∧ ¬ QuestionSelectsType qn.qtype.val 46) →
    ∀ y ∈ r.authority, isDenialRecord y = false ∧ isSignature y = false)

/-- RFC 2308 6, the recommended choices: "If a SIG record was cached along
with a NXT record it SHOULD be added to the authority section" (for the
queries RFC 3225 section 3 lets carry it, DO set), and "As with all answers
coming from the cache, negative answers SHOULD have an implicit referral
built into the answer ... characterised by NS records in the authority
section referring the resolver towards a authoritative source." -/
def NegativeCacheServesRecommended (e : NegativeEntry) (q r : Message) : Prop :=
  (q.dnssecOk = true → ∀ x ∈ e.signatures, ∃ y ∈ r.authority, SameRR y x) ∧
  ∃ ns ∈ r.authority, ns.type.val = RRType.ns ∧ ns.rclass = e.rclass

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

/-- RFC 2308 7.1: "a resolver MAY cache a server failure response. If it
does so it MUST NOT cache it for longer than five (5) minutes, and it MUST
be cached against the specific query tuple <query name, type, class, server
IP address>." -/
def ServerFailureCache (c : List FailureEntry) : Prop :=
  ∀ e ∈ c, e.expires ≤ e.cached + 300 ∧ e.question.isSome

/-- RFC 2308 7.2: "A server may be deemed to be dead or unreachable if it
has not responded to an outstanding query within 120 seconds", or on a
transport layer indication "that the server does not exist or is
unreachable". `waited` is how long the query has been outstanding, in
seconds. -/
def DeadServerIndication (waited : Nat) (transportIndication : Bool) : Prop :=
  transportIndication = true ∨ 120 ≤ waited

/-- RFC 2308 7.2: "A server MAY cache a dead server indication. If it does
so it MUST NOT be deemed dead for longer than five (5) minutes. The
indication MUST be stored against query tuple <query name, type, class,
server IP address> unless there was a transport layer indication that the
server does not exist, in which case it applies to all queries to that
specific IP address." `absent` says which entries rest on such an
indication. -/
def DeadServerCache (absent : FailureEntry → Prop) (c : List FailureEntry) : Prop :=
  ∀ e ∈ c, e.expires ≤ e.cached + 300 ∧ (e.question = none → absent e)

/-- RFC 2308 7.1 and 7.2: the cached indication `e` applies at time `now`
to the question `qn` asked of `server`: the entry is alive, is for that
server address, and is for that query tuple or for every query to the
address. -/
def FailureEntry.Applies (e : FailureEntry) (now : Nat) (qn : Question) (server : Bytes) :
    Prop :=
  now < e.expires ∧ e.server = server ∧ ∀ t, e.question = some t → QuestionMatches t qn

/-! ## Transport -/

structure Endpoint where
  addr : Bytes
  port : Fin (2 ^ 16)
deriving DecidableEq, Repr

/-- RFC 1035 4.2.1: "Messages sent using UDP user server port 53 (decimal)."
4.2.2: "Messages sent over TCP connections use server port 53 (decimal)." -/
def serverPort : Nat := 53

/-- RFC 1035 4.2.1, 4.2.2: a query goes to the server's port 53, over UDP or
TCP. With `UdpReplyAddressing` the UDP reply then comes from port 53. -/
def QueryAddressing (dst : Endpoint) : Prop := dst.port.val = serverPort

/-- RFC 2181 4.1, 4.2 (requirements, RFC 2181 3): a UDP reply goes to the
query's source address and port ("Replies to all queries must be directed
to the port from which they were sent"), from the address the query was
sent to ("must cause the reply to be sent with the source address field
... set to the address that was in the destination address field"), or, if
that address "is not permitted for this purpose", from "any legal IP
address allocated to the server", and from the port the query was sent to
("Replies should always be sent from the port to which they were
directed"). -/
def UdpReplyAddressing (permitted : Bytes → Prop) (serverAddrs : List Bytes)
    (qSrc qDst rSrc rDst : Endpoint) : Prop :=
  rDst = qSrc ∧
  permitted rSrc.addr ∧
  (rSrc.addr = qDst.addr ∨ (¬ permitted qDst.addr ∧ rSrc.addr ∈ serverAddrs)) ∧
  rSrc.port = qDst.port

/-! ### Forgery resilience (RFC 5452 section 9) -/

/-- RFC 5452 9.1: "A resolver implementation MUST match responses to all of
the following attributes of the query: Source address against query
destination address; Destination address against query source address;
Destination port against query source port; Query ID; Query name; Query
class and type". `qSrc` and `qDst` are the endpoints the query `q` went from
and to, `rSrc` and `rDst` those the response `r` came from and to. The query
name, class and type are those of the question section, which every
response carries (RFC 5452 4.2: "DNS packets, both queries and responses,
contain a question section. Incoming responses should be verified to have a
question section that is equivalent to that of the outgoing query"); names
compare without ASCII case (RFC 1035 2.3.3). A response with no question
section therefore matches no query that has one. -/
def ResolverResponseMatches (qSrc qDst rSrc rDst : Endpoint) (q r : Message) : Prop :=
  rSrc.addr = qDst.addr ∧ rDst.addr = qSrc.addr ∧ rDst.port = qSrc.port ∧
  r.header.id = q.header.id ∧
  Pairwise₂ QuestionMatches q.question r.question

/-- RFC 5452 9.1: the match is made "before applying DNS trustworthiness
rules (see Section 5.4.1 of [RFC2181])", and "A mismatch and the response
MUST be considered invalid." `accepted` says whether the resolver takes `r`
as the response to `q`: uses it for the lookup, or lets it into a cache
(`CacheUpdate`, `NegativeCacheUpdate`). 9.2: "In case a cryptographic
verification of response validity is available (TSIG, SIG(0)), resolver
implementations MAY waive above rules, and rely on this guarantee instead":
`verified` says the response passed such a verification. -/
def ResolverResponseValid (verified : Bool) (qSrc qDst rSrc rDst : Endpoint)
    (q r : Message) (accepted : Bool) : Prop :=
  accepted = true → verified = true ∨ ResolverResponseMatches qSrc qDst rSrc rDst q r

/-- RFC 5452 9.2: query source ports come from "the range of available ports
(53, or 1024 and above)". -/
def QueryPortRange (port : Fin (2 ^ 16)) : Prop := port.val = 53 ∨ 1024 ≤ port.val

/-- RFC 5452 9.2: "Resolver implementations MUST: Use an unpredictable
source port for outgoing queries from the range of available ports (53, or
1024 and above) that is as large as possible and practicable; ... Use an
unpredictable query ID for outgoing queries, utilizing the full range
available (0-65535)." `weight history id port` is the relative chance that
the query sent after `history` (everything an observer may have seen: every
earlier query and its ID and port among it) carries `id` from source port
`port`. For every history the chance is one positive count for every ID and
every port of the range the platform can use, and zero for any other port:
no observer predicts either better than a uniform guess over the full ID
range and the whole usable port range. `usable` is the platform's fact
("possible and practicable"); it includes the ports the administrator has
excluded, since "Resolver implementations SHOULD provide means to avoid
usage of certain ports". -/
def UnpredictableQueryIdentity {History : Type} (usable : Fin (2 ^ 16) → Prop)
    (weight : History → Fin (2 ^ 16) → Fin (2 ^ 16) → Nat) : Prop :=
  ∀ history, ∃ count, 0 < count ∧ ∀ id port,
    (QueryPortRange port ∧ usable port → weight history id port = count) ∧
    (¬ (QueryPortRange port ∧ usable port) → weight history id port = 0)

/-- RFC 5452 9.2: "Resolver implementations MUST: ... Use multiple different
source ports simultaneously in case of multiple outstanding queries".
`sources` holds the local endpoint of each query outstanding over UDP at one
time, one entry per query: no two share a source port. -/
def OutstandingPortsDiffer (sources : List Endpoint) : Prop :=
  sources.Pairwise fun a b => a.port ≠ b.port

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

/-- RFC 1035 4.2.1: a UDP message without EDNS is at most 512 octets.
RFC 6891 6.2.4: a requestor may exceed it up to a responder payload size it
has learned. -/
def UdpRequestFits (knownResponderPayload : Option Nat) (b : Bytes) : Prop :=
  b.length ≤ 512 ∨ ∃ n, knownResponderPayload = some n ∧ b.length ≤ n

/-- RFC 1035 4.2.2, RFC 7766 8: on TCP each message is preceded by a two-octet
big-endian length that excludes itself. -/
def tcpFrame (b : Bytes) : Bytes := beBytes 2 b.length ++ b

/-- What a TCP sender may write for `m`: a framed encoding. The message must
fit the 16-bit length. -/
def TcpEncodes (m : Message) (s : Bytes) : Prop :=
  ∃ b, Encodes m b ∧ b.length < 2 ^ 16 ∧ s = tcpFrame b

/-- A TCP response (RFC 1035 4.2.2, RFC 7766 8) to query `q`, stated against
the full response the responder built as `Truncation` is: `s` is what is
written on the connection, the framed encoding of `sent`. A response whose
encoding fits the length field goes out whole, and then TC is clear (RFC
1035 4.1.1: TC means "truncated due to length greater than that permitted on
the transmission channel"). -/
def TcpTruncation (q full : Message) (fb : Option Bytes) (sent : Message)
    (s : Bytes) : Prop :=
  ∃ rb, Truncation tcpMessageLimit q full fb sent rb ∧ s = tcpFrame rb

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

/-- RFC 7766 5: "All general-purpose DNS implementations MUST support both
UDP and TCP transport", and authoritative servers, recursive servers,
forwarders and stub resolvers each "MUST support TCP". -/
structure TransportSupport where
  udp : Bool
  tcp : Bool

def SupportsBothTransports (t : TransportSupport) : Prop := t.udp = true ∧ t.tcp = true

/-- RFC 7766 6.2.1.1: "DNS servers (especially recursive) MUST expect to
receive pipelined queries." `s` is everything the server has received on
one connection and `handled` the messages it has taken up as queries, in
order. Every complete framed message in `s` is taken up, whatever came
before it on the connection and whether or not earlier ones are answered
yet; the incomplete rest is kept for later (`deframe`). -/
def PipelinedQueriesHandled (s : Bytes) (handled : List Bytes) : Prop :=
  handled = (deframe s).1

/-- RFC 7766 6.2.1.1, the recommended choice: "The server SHOULD answer all
pipelined queries, even if they are received in quick succession."
`answered` are the queries among the complete messages of `s` that the
server has answered (or will answer) on the connection. -/
def PipelinedQueriesAnsweredRecommended (s : Bytes) (answered : List Bytes) : Prop :=
  ∃ extra, answered.Perm ((deframe s).1 ++ extra)

/-- Why a server closes its end of a TCP connection. -/
inductive TcpCloseCause where
  /-- The only cause: a read did not hold the length field and the entire
  message. -/
  | incompleteRead
  /-- Any other cause (idle timeout, resource limits, the client closed,
  an error). -/
  | other
deriving DecidableEq, Repr

/-- RFC 7766 8: "DNS servers MUST NOT close a connection simply because the
first "read" from the TCP layer does not contain the entire DNS message";
the incomplete octets stay buffered (`deframe`). -/
def TcpCloseAllowed (cause : TcpCloseCause) : Prop := cause ≠ .incompleteRead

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

/-- RFC 7766 5: responses use the transport, and for TCP the connection, the
query arrived on. RFC 7766 6.2.4: once the client has closed the connection
or the session has otherwise been interrupted, pending responses must not
be sent. -/
inductive Transport where
  | udp
  | tcp (connection : Nat)
deriving DecidableEq, Repr

def ResponseTransportOk (queryOn responseOn : Transport) (sessionUnavailable : Bool) : Prop :=
  responseOn = queryOn ∧ (∀ c, queryOn = .tcp c → sessionUnavailable = false)

/-- RFC 7766 6.2.4: derive unavailability from both closure and interruption
rather than letting an interrupted connection appear available. -/
def SessionUnavailable (clientClosed interrupted : Bool) : Bool := clientClosed || interrupted

/-- RFC 1035 4.2: "Zone refresh activities must use virtual circuits because
of the need for reliable transfer", and 4.2.1: "UDP is not acceptable for
zone transfers". The receiving side: `q` is a query received on `on`, and
`r` the response the server sends for it (`none`: no response). A server
that receives a query whose QTYPE is AXFR (252) over UDP does not transfer
the zone over UDP: its response carries no answer RRs. -/
def AxfrTransportOk (q : Message) (on : Transport) (r : Option Message) : Prop :=
  (∃ qn ∈ q.question, qn.qtype.val = RRType.axfr) → on = .udp →
    (∀ x, r = some x → x.answer = [])

/-- The sending side of RFC 1035 4.2 and 4.2.1: the stack sends no query
whose QTYPE is AXFR over UDP. -/
def AxfrQueryTransportOk (q : Message) (on : Transport) : Prop :=
  (∃ qn ∈ q.question, qn.qtype.val = RRType.axfr) → on ≠ .udp

/-- RFC 7766 5: "If the resolver already has an open TCP connection to the
server, it SHOULD reuse this connection", and 6.2.1: "both clients and
servers SHOULD support connection reuse". The recommended choice:
`openToServer` counts the client's open TCP connections to the server that
can take the query (not being closed by either end), and `opensNew` says
whether the client opens a new connection for the query. -/
def ConnectionReuseRecommended (openToServer : Nat) (opensNew : Bool) : Prop :=
  0 < openToServer → opensNew = false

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

/-- RFC 7766 sections 3 and 6.2.3: a client session is idle only when no
queries await sending and no responses are outstanding. -/
def ClientSessionIdle (queued outstanding : List Message) : Prop :=
  queued = [] ∧ outstanding = []

/-- RFC 7766 6.2.3: the recommended client action closes an idle session
unless an idle timeout was established by a signalling mechanism. This is
a connection-state obligation even though the RFC sets no numeric timeout. -/
def ClientIdleCloseRecommended (queued outstanding : List Message)
    (negotiatedIdleTimeout : Option Nat) (closed : Bool) : Prop :=
  ClientSessionIdle queued outstanding → negotiatedIdleTimeout = none → closed = true

/-- RFC 7766 6.2.3: reset the server idle timer on complete messages, not
individual TCP segments. `buffer` is the previous incomplete frame suffix
and `segment` newly received bytes. -/
def IdleTimerResetRecommended (buffer segment : Bytes) (reset : Bool) : Prop :=
  reset = (!(deframe (buffer ++ segment)).1.isEmpty)

/-- RFC 7766 6.2.1.1: clients should not defer a ready query solely to await
another response; servers should process queries concurrently. The inputs
identify the scheduling cause, independently of unrelated resource limits. -/
def PipeliningRecommended (waitingOnlyForReply serializingOnlyForOrder : Bool) : Prop :=
  waitingOnlyForReply = false ∧ serializingOnlyForOrder = false

/-- RFC 1035 4.2.2: TCP reads should not block other server activities and
the server should support multiple connections. RFC 7766 6.2.2 permits a
server connection limit, so this is a capability, not unlimited acceptance. -/
def TcpServerSchedulingRecommended (blocksOtherWork supportsMultiple : Bool) : Prop :=
  blocksOtherWork = false ∧ supportsMultiple = true

/- RFC 7766 6.2.2 and 6.2.3: "DNS clients MUST take care to minimize the
number of concurrent TCP connections made to any individual server" and
"MUST take care to minimise the idle time of established DNS-over-TCP
sessions made to any individual server". The RFC gives neither a number nor
an optimum, and both rules are about client connection state across
messages, so the engine spec states them as transition rules
(engines/dns/verification/DnsEngineSpec.lean). There, `ServiceOne.open`
opens a connection to a server only when `hasConnection` and `hasOpening`
are both false: no client connection to it and no pending open to it.
Every `Transition.tick` ends in `closeIdle`, which closes each client
session for which `idleDue` holds: no outstanding work and its idle timeout
elapsed. That timeout is zero unless one was negotiated, and
`Establishment` admits sessions only with none negotiated. The concrete
recommended decisions are ConcurrentConnectionsRecommended,
ConnectionReuseRecommended and ClientIdleCloseRecommended. -/

/-- RFC 7766 6.2.4: "DNS clients SHOULD retry unanswered queries if the
connection closes before receiving all outstanding responses." The
recommended choice: `outstanding` are the queries on the connection still
unanswered when it closed, and `retried` the queries the client sends again
afterwards; each unanswered question is asked again. -/
def RetryAfterCloseRecommended (outstanding retried : List Message) : Prop :=
  ∀ q ∈ outstanding, ∃ q' ∈ retried, Pairwise₂ QuestionMatches q.question q'.question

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
    refine ⟨⟨[[97]], 1, 1, 60, .a 1⟩, by simp [sampleFull], rfl, ?_, Or.inl rfl⟩
    exact AnswerName.question _ (by rfl)
  intro required
  rcases required with required | required
  · exact (by decide : sampleNs.type.val ≠ RRType.soa) required.1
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
the negative SOA instead uses min(3600, 90), as the engine does. -/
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
  refine ⟨⟨[[116]], 1, 1, 60, .a 1⟩, by simp [sampleFull], rfl, ?_, by decide⟩
  exact .equiv [[84]] [[116]]
    (.cname ⟨[[97]], 5, 1, 60, .cname [[84]]⟩ [[84]] (by simp [sampleFull]) rfl rfl rfl
      (.question _ rfl))
    (by unfold Name.Equiv; decide)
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

/-! ## Interface

The codec as a DNS endpoint uses it. Below it are octets: a UDP payload, or
the byte stream of a TCP connection. Above it is the endpoint engine, which
reads and writes `Message` values (`DnsEngine` in
engines/dns/verification/DnsEngineSpec.lean).

The Rust codec is `fictionet_proto_dns`: `dns_message::Message::parser` and
`Message::emitter` read and write one message, and
`dns_framing::StreamMessage` reads and writes the two-octet TCP length
prefix. `Codec` is that API as the engine's host calls it, and
`Obligations` is what an implementation of it proves. This section adds no
rule: each obligation names a definition above. -/

namespace Interface

/-- Read at most one complete TCP frame. The rest includes every following
frame, so the driver can recheck capacity before reading again. -/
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

/-- The codec calls a DNS endpoint makes.
* `decode`: read one whole received message (a UDP payload, or one TCP
  frame's body).
* `encode`: write a message the endpoint originates, choosing where to
  compress.
* `respond limit q full`: the responder's packetization. For the query `q`
  and the full response `full` built for it (TC clear), choose what goes out
  on a channel of `limit` octets and write it: the message sent and its
  octets.
* `frame`: put the TCP length prefix on an encoded message.
* `deframe`: split the octets received so far on a TCP connection into the
  complete message bodies and the incomplete rest. -/
structure Codec where
  decode : Bytes → Except DecodeError Message
  encode : Message → Option Bytes
  respond : Nat → Message → Message → Option (Message × Bytes)
  frame : Bytes → Option Bytes
  deframe : Bytes → List Bytes × Bytes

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

/-- What an implementation of the codec proves. `opq` is the receiver profile
the endpoint chose (`ReceiverDecodes`; `true` is the RFC 3597 section 4
recommendation, `ReceiverDecompressionRecommended`).
* `decode`: reads every octet string exactly as `decodeWith opq` does: the
  message, or the error the declared check order selects.
* `encodeSound`, `encodeComplete`: writes only octets that `Encodes` the
  message, and writes something for every message that has an encoding.
* `respondSound`, `respondComplete`: a response it writes is one `Truncation`
  allows for that query, full response and channel limit; and it writes one
  whenever `Truncation` allows any (RFC 1035 4.2.1, RFC 2181 5.1 and 9,
  RFC 6891 7).
* `frame`: frames exactly the messages the length field can carry
  (`frameOf`, `tcpFrame`, RFC 1035 4.2.2).
* `deframe`: splits a TCP stream as `deframe` does (RFC 1035 4.2.2,
  RFC 7766 6.2.1.1 and 8). -/
structure Obligations (opq : Bool) (c : Codec) : Prop where
  decode : ∀ b, ReceiverDecodes opq b (c.decode b)
  encodeSound : ∀ m b, c.encode m = some b → Encodes m b
  encodeComplete : ∀ m, (∃ b, Encodes m b) → (c.encode m).isSome
  respondSound : ∀ limit q full sent rb, c.respond limit q full = some (sent, rb) →
    ∃ fb, Truncation limit q full fb sent rb
  respondComplete : ∀ limit q full, (∃ fb sent rb, Truncation limit q full fb sent rb) →
    (c.respond limit q full).isSome
  frame : ∀ b, c.frame b = frameOf b
  deframe : ∀ s, c.deframe s = deframe s

/-- A codec that meets `Obligations` writes framed queries and responses
that satisfy `TcpEncodes` and `TcpTruncation`. -/
theorem Obligations.frame_tcpEncodes {opq : Bool} {c : Codec} (h : Obligations opq c)
    {m : Message} {b s : Bytes} (he : c.encode m = some b) (hf : c.frame b = some s) :
    TcpEncodes m s := by
  rw [h.frame, frameOf] at hf
  split at hf
  · cases hf
    exact ⟨b, h.encodeSound m b he, by assumption, rfl⟩
  · cases hf

/-- The obligations can be met together: a codec built from the
definitions above meets every field. -/
theorem obligations_satisfiable (opq : Bool) : ∃ c, Obligations opq c := by
  classical
  refine ⟨⟨decodeWith opq,
    fun m => if h : ∃ b, Encodes m b then some h.choose else none,
    fun limit q full => if h : ∃ p : Message × Bytes, ∃ fb, Truncation limit q full fb p.1 p.2
      then some h.choose else none,
    frameOf, deframe⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; rfl
  · intro m b hb
    simp only at hb
    split at hb
    · cases hb; rename_i h; exact h.choose_spec
    · cases hb
  · intro m hm
    simp [hm]
  · intro limit q full sent rb hr
    simp only at hr
    split at hr
    · rename_i h
      have spec := h.choose_spec
      rw [Option.some.inj hr] at spec
      exact spec
    · cases hr
  · intro limit q full ⟨fb, sent, rb, ht⟩
    have : ∃ p : Message × Bytes, ∃ fb, Truncation limit q full fb p.1 p.2 :=
      ⟨(sent, rb), fb, ht⟩
    simp [this]
  · intro b; rfl
  · intro s; rfl

#print axioms obligations_satisfiable

/-- RFC 1035 4.2.2: two pipelined frames and a split third prefix. -/
example : deframe (tcpFrame [7] ++ tcpFrame [8, 9] ++ [0]) = ([[7], [8, 9]], [0]) := by
  decide +kernel

/-- The length prefix counts the body only, not its own two octets. -/
example : frameOf [1, 2, 3] = some [0, 3, 1, 2, 3] ∧ frameOf [1, 2, 3] ≠ some [0, 5, 1, 2, 3] := by
  decide

end Interface

end Dns
