import Std
import DnsProtoSpec
import Admission
import TimersSpec.Dns

/-!
# DNS endpoint engines

## MUST and MUST NOT coverage

The scope is the stub and primary described below. RFC 2181 section 3
makes its clarifications mandatory regardless of wording. Codec and
provisioning obligations name their boundary as well as the protocol rule;
an interface contract is not a proof about an implementation.

| RFC section | Requirement | Definition or boundary |
|---|---|---|
| 1034 3.1; 1035 2.3.3, 3.1 | Compare complete names without ASCII case; other octets match exactly | `Dns.foldCase`, `Dns.Name.canon`, `sameName` |
| 1034 3.6.2, 5.2.2 | Follow CNAMEs except for CNAME queries; detect loops and report errors | `answerIn`, `chase`, `classify` |
| 1034 4.1 | Deploy at least two authoritative servers | `ZoneAvailableOnTwoServers` (external deployment obligation) |
| 1034 4.2, 4.3.2 | Serve only owned zones, use nearest zone and stop authority at cuts | `bestZone`, `Zone.cutFor`, `Zone.authoritative`, `authorityPlan` |
| 1034 4.3.2 | Return matching records, referrals, name errors and negative SOAs | `answerIn`, `authorityPlan`, `answerQuestion` |
| 1034 4.3.3 | Wildcards apply only below the closest existing ancestor, never over an existing name | `Zone.exists`, `ancestors`, `Zone.source`, `answerIn` |
| 1034 5.2.1 | Distinguish absent names, absent data and temporary failures | `Result`, `Failure`, `classify`, `finish` |
| 1035 2.3.4, 3.1; 2181 11 | Enforce name lengths without restricting label content | `Dns.Name.Valid`, `Lookup.Valid`, `Zone.Valid`; codec boundary `Dns.decodeName` |
| 1035 3, 4.1 | Preserve all decoded fields, including unknown RDATA | `Dns.RData`, `Dns.Message`; codec boundary `Dns.ReceiverDecodes` |
| 1035 4.1.1 | Copy query ID, OPCODE and RD; set QR; RA reports actual recursion availability | `queryMessage`, `responseMessage`, `immediateError` |
| 1035 4.1.1 | Unsupported operation returns NOTIMP; invalid standard query returns FORMERR | `immediateError`, `Receive.error`, `Transition.malformed`, `malformedOutput` |
| 1035 4.2.1, 4.2.2 | DNS server port 53: the engine listens on it and sends queries only to servers on it; legacy UDP respects 512-byte limit | `Config.Valid`, `Lookup.Valid`, `listening`, `serverSizeOk`, `responseBudget`, `Dns.udpResponseLimit`, `Dns.QueryAddressing` |
| 1035 4.2.2; 7766 8 | TCP two-octet framing, body and prefix together | `Output.query`, `Output.respond` transport boundary; `Dns.TcpEncodes`, `Dns.deframe`, `Interface.Obligations.read` |
| 1035 7.1 | Multiplex requests and bound work, including CNAME cycles | `Pending`, `State`, `Config.workLimit`, `ServiceOne`, `canonicalState`, `advance` |
| 1035 7.1 | QCLASS ANY cannot produce an authoritative answer | `authorityPlan` |
| 1035 7.2 | Handle addresses without RTT history; identify the sampled transmission | `Config.noHistory`, `RetryDelay` (`TimersSpec.Dns.TimeoutOk`), `Attempt`, `recordRtt` |
| 1035 7.3 | Delayed responses from previous transmissions can satisfy outstanding work | `Pending.attempts`, `ReplyMatches`, `Receive` |
| 1035 3.3, 3.4, 4.1.3; 3596 2 | Provisioned records agree with their TYPE/CLASS and the concrete name and RDATA grammar | `Dns.RR.WireValid`, `Provisioned`, `Host.provision`, `Obligations.provision` |
| 2181 4.1, 4.2 | Reverse UDP endpoint/port pair, except legal unicast source for group destinations | `ServerRoute`, `Matches`, `Config.unicastAddresses`; host boundary `Sends`, `Obligations.reply_route` |
| 2181 5, 5.5 | Suppress duplicate RRs and repeated RRSets in responses | `distinct`, `serverOutput`; encoder boundary `Dns.ResponseRRSetRules` |
| 2181 5.1 | Select complete matching RRSets and mark missing required data with TC | `selected`, `authorityPlan`; encoder boundary `Dns.AnswerRRSetsComplete`, `Dns.Truncation` |
| 2181 5.2 | Uniform sent RRSet TTLs; normalize configured authoritative upstream sets to their minimum | `Zone.Valid`, `normalize`; encoder boundary `Dns.ResponseRRSetRules` |
| 2181 5.3.1 | Signature RRSet grouping includes covered type | `covered`, `sameSet`, `normalize`; encoder boundary `Dns.AnswerRRSetsComplete` |
| 2181 5.4.1, 6 | Prefer authoritative local addresses to glue; do not create authority from glue; refuse erroneous zones and issue a diagnostic | `localAddresses`, `Zone.exists`, `Zone.authoritative`, `ZonesValid`, `Transition.rejectZones`, `Output.zonesRefused` |
| 2181 7.1-7.3 | One apex SOA, primary MNAME, negative SOA in authority | `Zone.Valid`, `negativeSoa`, `answerIn` |
| 2181 8 | High-bit received TTL means zero; no retained alias gains lifetime | `Dns.RR.ttl`, `normalize`, `ageRecords`, `Zone.Valid` |
| 2181 9 | Discard truncated data; retry with greater capacity; never apply UDP limit to TCP | `classify`, `retryTcp`, `responseBudget`; encoder boundary `Dns.UdpTruncation`, `Dns.TcpTruncation` |
| 2181 10.1 | One CNAME and no coexisting ordinary data | `Zone.Valid`, `cnameTarget`, `answerIn` |
| 2181 10.2, 10.3 | PTR/NS/MX target is canonical; NS/MX target has address data | `Zone.Valid`, `ZonesValid` for targets this server is authoritative for; `Refinement.ExternalTargetsValid` is the provisioning obligation for every other target, over the other authorities' actual data; `Refinement.TargetRules` |
| 2181 11 | Binary labels cannot alone cause zone refusal | `Dns.Name.Valid`, `Zone.Valid` |
| 2308 2, 3 | NXDOMAIN and NODATA, including after CNAMEs, carry terminal-zone SOA | `answerIn`, `authorityPlan`, `classify` |
| 2308 3, 4 | Negative SOA TTL is min(SOA TTL, MINIMUM), without an ordinary TTL floor | `negativeSoa`, `answerIn` |
| 3596 2.3, 3 | Return complete AAAA sets; supply local A and AAAA for additional processing | `selected`, `availableAddresses`; encoder boundary `Dns.AdditionalAddresses` |
| 3596 2.5 | Reverse IPv6 nibbles in IP6.ARPA | `reverseName`, `reverseQuestion` |
| 3596 4 | DNS data alone is not authenticated | `Result` boundary; authentication excluded below |
| 3597 3, 4 | Preserve opaque RDATA and use decompressed relocatable known RDATA | `Dns.RData.unknown`, `Dns.RData.fields`; codec boundary `Dns.ReceiverDecodes`, `Dns.RDataTransparent` |
| 2874 3.1.1 | Loaded A6 partial-octet padding is zero | `A6PadsOnLoad`, `Zone.Valid` |
| 5452 4.2, 9.1 | Match addresses, ports, transaction ID and complete question, which the reply must carry on UDP and on TCP; reject mismatches | `Matches`, `ReplyMatches`, `Receive.unrelated` |
| 5452 9.2, 10 | Unpredictable IDs over 0-65535 and unpredictable source ports from the largest practicable range of 53 and 1024 and above | `SendAllowed` requires `Drawn`: each sent ID and UDP source port is the next `Input.entropy` draw, held in `State.draws` and used up by `sentState`; colliding draws are dropped by `ServiceOne.discardDraw`. `IdealEntropy` and `EntropyFrom` make the draws uniform over every ID and every `UsablePort` (53 and 1024-65535 minus `Config.excludedPorts`), independent of all earlier inputs. The range is only as large as the configured exclusions allow; `PortExclusionsUnavailable` states the rule on them: each excluded port is one the platform cannot use |
| 5452 9.2 | Every outstanding UDP query has its own source port, across lookups and within one | `FreshAttempt` (second clause), required by `SendAllowed` |
| 5452 9.2 | A resolver with several addresses uses them unpredictably | `Drawn`: a UDP source address is the draw's; `IdealEntropy` makes the draws uniform over `Config.sourceAddresses` |
| 5452 9; 1035 4.2; 2181 5; 6891 6.1.2 | The protocol rules that bind this engine beyond the wire clauses, stated against the protocol predicates | `Refinement.Refines` |
| 6891 6.1.1 | Every request OPT gets response OPT; OPT is transaction control, never zone data | `responseOpt`, `queryOpt`, `Zone.Valid`, `Pending` |
| 6891 6.1.1, 7 | Duplicate/malformed OPT produces FORMERR and preserves OPT evidence | Codec boundary `Dns.MustReplyFormErr`; `DecodeFailure`, `failureMessage`, `malformedOutput`, `Transition.malformed` |
| 6891 6.1.2, 6.1.4 | Ignore unknown options/flags; send reserved bits zero | `queryOpt`, `responseOpt`, `immediateError` |
| 6891 6.1.3 | Unsupported version yields BADVERS in the base EDNS format | `immediateError`, `responseOpt`, `Dns.Message.rcode` |
| 6891 6.2.1, 6.2.3 | Never cache OPT or requestor size beyond the transaction | `Pending`, `Asked`, `finish`, `answerQuestion`; no cache in `State` |
| 6891 6.2.3, 6.2.5 | UDP advertisements below 512 count as 512 | `Dns.Opt.payloadSize`, `ReplyMatches`, `responseBudget`, `Transition.reduceUdp` |
| 6891 7 | Without request OPT send no OPT; fall back to legacy DNS where allowed | `responseOpt`, `retryClassic`, `classify`, `Receive.ednsFallback` |
| 6891 7; 9619 4 | Header, permitted question section and OPT survive EDNS error/truncation responses; an invalid standard multi-question query gets FORMERR with at most one question | `failureMessage`, `malformedOutput`, `responseMessage`; encoder boundary `Dns.ResponseQuestions`, `Dns.FormErrReply`, `Dns.Truncation` |
| 7766 5 | Stub and authority support UDP, TCP first and TCP fallback | `Route`, `Lookup.tcpFirst`, `ServiceOne`, `retryTcp`, `listening` |
| 7766 5 | Responses use query transport and identical TCP connection | `ServerRoute`, `serverOutput`, `malformedOutput`; host boundary `Sends`, `Obligations.reply_route` |
| 7766 6.2.1 | No in-flight ID reuse on the same TCP connection | `FreshAttempt`, `SendAllowed` |
| 7766 6.2.1.1 | Accept pipelined queries and retain each independently | `Asked`, `keepQuestion`, `Receive.question`, `AnswerAll`, `Interface.StreamDelivers`, `Interface.Obligations.read` |
| 7766 6.2.2 | Clients minimize concurrent connections to one server | `ServiceOne.open` opens only when `hasConnection` and `hasOpening` are false; `ServiceOne.waitingOpen` shares a pending open; `Establishment` needs a pending open |
| 7766 6.2.3 | Clients minimize the idle time of established sessions | `Transition.tick` ends in `closeIdle`, which closes sessions where `idleDue` holds (no `outstanding` work, idle timeout elapsed); a client timeout is zero unless negotiated, and `Establishment` admits none negotiated |
| 7766 6.2.4 | Never send pending replies after connection loss | `loseConnection`, `Output.uses`, `connected`, `Transition.closed` |
| 7766 7 | Accept out-of-order replies; match TCP connection/ID and present question fields | `Matches`, `Dns.QuestionMatches`, `ReplyMatches`, `Receive`, `finish` |
| 7766 8 | Never close merely because a read is incomplete | `Transition.partialRead`, `Interface.Obligations.read` |

The exclusions below remove recursive caches/iteration, secondary zone
maintenance, signed negative answers and transparent forwarding from this
engine's scope. The protocol table retains its broader cache and forwarding
rules. Transport and provisioning rows describe the existing interface;
their implementation obligations are not discharged by these examples.

## INTERFACE

Inputs are general lookup requests, decoded DNS messages with their exact octet
count and UDP endpoint
pair or TCP connection, codec failures with the recovered header, connection
open/close notifications, incomplete TCP reads, primary-zone replacements,
entropy draws, and tick inputs advancing a millisecond clock. Outputs are queues of lookup results,
TCP connect/close requests, queries, and complete response plans.

The message types are the protocol's own: Dns.Name, Dns.Header,
Dns.Question, Dns.RData, Dns.RR, Dns.EdnsOption, Dns.Opt,
Dns.AdditionalRecord, Dns.Message and Dns.Endpoint in
protocols/dns/verification/spec/DnsProtoSpec.lean.
The codec uses ReceiverDecodes true and ReceiverDecompressionRecommended
true, including all RFC 3597 section 4 legacy layouts. It supplies those
decoded messages, or a
DecodeFailure. It checks name bounds, RDATA formats, compression, counts, OPT
placement and multiplicity. No wire parser is defined here.

UDP supplies reassembled datagrams and the actual source and destination.
TCP supplies independent connection identities, endpoint pairs, complete framed
messages and EOF/errors; its DNS framing adapter buffers arbitrary partial
reads, including a split length prefix. One query output is one complete framed
write, prefix and body together (RFC 7766 section 8). A partial read neither
resets the DNS idle timer nor alone permits closing a connection.

A response output is a complete semantic response plus its transport budget
and what it answers (`Origin`: the decoded query, or the codec's failure).
The protocol encoder performs per-message packetization: suppress duplicate RRs,
equalize TTLs within RRSets, include each RRSet in only one section, omit optional
additional RRSets whole before truncating required data, set TC exactly when
required data cannot fit, and permit a partial required RRSet only with TC.
These are RFC 2181 sections 5 and 9 and the protocol spec's
ResponseRRSetRules, AuthorityRequired, UdpTruncation and TcpTruncation.
AuthorityRequired derives its obligations from the full response and original
question: delegation NS for referrals, SOA for negative answers (RFC 2308
sections 2 and 3), also after CNAMEs. No arbitrary predicate supplied to the
encoder may make the selected authority optional. OPT is control data,
never ordinary data. AdditionalAddresses determines the additional address
records from the held local-data pool before packetization.
Compression is the encoder's choice; no invented size estimate restricts it.
TCP has a 65535-octet message budget and is never limited to a UDP budget.
An unrepresentable complete TCP response must yield a truncated response within
that framing limit, never silently disappear.

The driver also supplies local bind addresses, legal reply source selection for
group destinations, entropy draws and the ports it cannot use. Each sent
transaction ID, UDP source port and UDP source address is the next draw, so
it is unpredictable,
independent of incoming traffic and taken from the full available ranges
when the source meets `IdealEntropy` (RFC 5452 sections 9.2 and 10); the
engine drops draws that collide. Zone provisioning supplies the
primary server's name and canonical PTR/NS/MX targets; those are facts about
administration and external DNS data, not guesses made from a packet.

Section `Interface` at the end of this file states this boundary in Lean,
with the obligations an implementation proves (`Interface.Obligations`).

## Roles and requirements

This is a non-caching stub resolver (RFC 1034 section 5.3.1) and a primary
authoritative endpoint with application-provisioned zones. Both support UDP,
TCP first, TCP fallback, EDNS(0), concurrency and TCP pipelining. Requests may
ask any ordinary QTYPE/QCLASS; A, AAAA and PTR are conveniences, not a restriction.
The authority is non-recursive and always clears RA; RD is copied.
Zones, cuts, wildcard synthesis, empty nonterminals, CNAME chains, negative SOAs,
and local additional processing are explicit below.

MUSTs are fixed results or premises; SHOULDs are required. MAYs are alternate
transitions or explicit choices. Time advances only by tick; deadlines are
absolute milliseconds. Queues retain outputs until drained. Local resource
limits end work with a temporary error rather than misreporting absent data.
Configuration chooses timeout magnitudes, which the RFCs leave operational;
the default UDP minimum is 2-5 seconds (RFC 1035 section 4.2.1), and measured
per-address RTTs select timeouts 50-100 percent above predicted RTT where
available (section 7.2).

## Boundaries

Recursive iteration, forwarding and recursive caches belong to a recursive
resolver, not this stub or a non-recursive primary (RFC 1034 sections 4.3.1
and 5.3.1). Thus cache admission/ranking/expiry (RFC 2181 sections 5.4 and
5.4.1, RFC 2308 sections 5-7) do not apply: no received RR, OPT, server failure
or negative answer is retained across lookups. A result exposes TTLs for
callers that implement a cache; the caller then owns those cache rules.

Secondary refresh/expiry and AXFR/IXFR service are separate zone-maintenance
operations, not ordinary queries (RFC 1034 section 4.3.5, RFC 1035 section
4.2). This primary accepts atomic application-managed zone replacements.
Transfer QTYPEs are explicitly refused; they are never answered with NODATA.
NOTIFY, UPDATE, IQUERY and STATUS are outside standard QUERY operation and
receive NOTIMP (RFC 1035 section 4.1.1). DNSSEC validation/signing and TSIG
authentication are separate protocols; this endpoint does not advertise DO or
AD, trusts no unauthenticated additional data as an answer, and preserves
unknown RR data and parsed extension fields (RFC 3597 sections 3 and 4).
Legacy compressed RDATA is expanded by the codec before entering engine
state; neither forwarding an old wire pointer nor guessing name offsets is
an engine operation. Signed zone deployment requires the
DNSSEC companion; it is not made safe by claiming AA. EDNS option extensions
are separate specifications: unknown options and reserved EDNS flags have no
effect here (RFC 6891 sections 6.1.2 and 6.1.4). This endpoint is not a
transparent network middlebox (RFC 6891 section 6.2.6).
-/

namespace DnsEngine

/-! ## Semantic values from the protocol boundary

The wire types, name case folding and name length limits are the protocol's
(RFC 1035 sections 2.3, 3 and 4; RFC 6891 section 6.1). -/

open Dns (Bytes Label Name Header RData Question RR EdnsOption Opt AdditionalRecord
  Message Endpoint)

/-- RFC 1034 section 3.1: compare entire names without ASCII case. -/
def sameName (a b : Name) : Bool := Dns.Name.canon a == Dns.Name.canon b

/-! ## Names and record sets (RFC 1034 sections 3 and 4; RFC 2181 section 5) -/

/-- A suffix of labels, compared without case. Root is an ancestor of all. -/
def below (n parent : Name) : Bool :=
  parent.length ≤ n.length && sameName (n.drop (n.length - parent.length)) parent

/-- SIG/RRSIG RRSet keys include type covered for signature material. The
authority-section exception is applied by the protocol encoder (RFC 2181
section 5.3.1; RFC 4034 section 3). No validation is inferred. -/
def covered (r : RR) : Option Nat :=
  if r.type.val = 24 || r.type.val = 46 then
    match r.rdata with
    | .fields (a :: b :: _) _ _ => some (a.toNat * 256 + b.toNat)
    | .unknown (a :: b :: _) => some (a.toNat * 256 + b.toNat)
    | _ => none
  else none

/-- RFC 2181 sections 5 and 5.3.1: owner, type, class and covered type. -/
def sameSet (a b : RR) : Bool :=
  sameName a.name b.name && a.type == b.type && a.rclass == b.rclass && covered a == covered b

/-- RFC 2181 section 5: duplicate suppression disregards TTL differences. -/
def sameRecord (a b : RR) : Bool :=
  sameSet a b && Dns.RData.canon a.rdata == Dns.RData.canon b.rdata

/-- RFC 2181 sections 5 and 5.5: first copy kept, case preserved. -/
def distinct (rs : List RR) : List RR :=
  rs.foldl (fun out r => if out.any (sameRecord r) then out else out ++ [r]) []

/-- RFC 2181 sections 5.2 and 8: normalize each configured-upstream RRSet
to its minimum effective received TTL (`Dns.RR.ttl`: the high bit means zero)
and optional local TTL cap. Configured upstreams count as authoritative for
mixed TTL correction. The cap is an allowed choice. -/
def normalize (cap : Nat) (rs : List RR) : List RR :=
  (distinct rs).map fun r =>
    let t := rs.foldl (fun v x => if sameSet r x then min v (Dns.RR.ttl x) else v) cap
    { r with ttlRaw := ⟨t % 2^31, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩ }

/-- RFC 1034 section 4.3.2: look up a node within one class. -/
def atName (rs : List RR) (n : Name) (cls : Fin (2^16)) : List RR :=
  rs.filter fun r => sameName r.name n && r.rclass == cls

/-- RFC 1034 section 4.3.2 step 3a: retain all matching types at the node,
including the wildcard and mail QTYPE groups (RFC 1035 section 3.2.3). AXFR
is a separate operation, never an ordinary RR type. -/
def selected (rs : List RR) (n : Name) (qt : Nat) (cls : Fin (2^16)) : List RR :=
  (atName rs n cls).filter fun r => decide (Dns.QuestionSelectsType qt r.type.val)

/-- RFC 2181 section 10.1: the target of the node's sole CNAME. -/
def cnameTarget (rs : List RR) : Option Name :=
  rs.findSome? fun r => match r.rdata with
    | .cname n => if r.type.val = 5 then some n else none
    | _ => none

/-- Administrative data for one primary zone (RFC 1034 section 4.2.1).
Records below cuts may contain glue; they do not confer authority. -/
structure Zone where
  origin : Name
  rclass : Fin (2^16)
  primary : Name
  records : List RR
  deriving DecidableEq, Repr

/-- Non-apex NS data before excluding names below an earlier delegation. -/
def Zone.delegations (z : Zone) : List Name :=
  (z.records.filter fun r => r.type.val == 2 && !sameName r.name z.origin).map (·.name)

/-- RFC 2181 sections 6 and 6.1: retain the outer delegation. Nested NS
data belongs below that cut and cannot establish another parent-zone cut.
Case-equivalent duplicate owners also denote a single cut. -/
def outerCut (cuts : List Name) (candidate : Name) : List Name :=
  if cuts.any (below candidate) then cuts
  else cuts.filter (fun old => !below old candidate) ++ [candidate]

def Zone.cuts (z : Zone) : List Name := z.delegations.foldl outerCut []

/-- First cut encountered from the zone apex; nested stray data cannot
create a second delegation inside the first (RFC 2181 section 6.1). -/
def Zone.cutFor (z : Zone) (n : Name) : Option Name :=
  (z.cuts.filter (below n)).foldl (fun best c =>
    match best with
    | none => some c
    | some b => if c.length < b.length then some c else best) none

/-- RFC 2181 section 6.1: authority ends before the delegated node. -/
def Zone.authoritative (z : Zone) (n : Name) : Bool :=
  below n z.origin && (z.cutFor n).isNone

/-- RFC 2181 section 6.1: data below a delegation is usable only as the
delegation itself, its permitted DNSSEC data, or address glue for one of
its name servers. This is the source pool used by zone answer selection. -/
def Zone.eligible (z : Zone) : List RR :=
  z.records.filter fun r =>
    !(z.cuts.any (below r.name)) ||
    ((z.cuts.any (sameName r.name)) &&
      (r.type.val == 2 || r.type.val == 24 || r.type.val == 25 || r.type.val == 30)) ||
    ((r.type.val == 1 || r.type.val == 28) && z.records.any fun ns =>
      (z.cuts.any (sameName ns.name)) && ns.rclass == r.rclass &&
        match ns.rdata with | .ns n => sameName r.name n | _ => false)

/-- Empty nonterminals exist too. Glue cannot establish names in the parent
zone's authoritative tree (RFC 1034 sections 4.2 and 4.3.3). -/
def Zone.exists (z : Zone) (n : Name) : Bool :=
  sameName n z.origin ||
    z.records.any (fun r => below r.name n &&
      (z.authoritative r.name || z.cuts.any (sameName r.name)))

/-- RFC 1034 section 4.3.3: ancestors, most specific first. -/
def ancestors (n : Name) : List Name := (List.range (n.length + 1)).map n.drop

/-- Only the wildcard at the closest existing ancestor applies. An exact
name (even empty) suppresses synthesis (RFC 1034 section 4.3.3). -/
def Zone.source (z : Zone) (n : Name) : Option Name :=
  if z.exists n then some n else
    match (ancestors n).find? z.exists with
    | none => none
    | some p =>
      let w := [42] :: p
      if z.exists w then some w else none

/-- RFC 2874 section 3.1.1: loaded A6 pad bits are zero. Reception deliberately
does not impose this load-time obligation on received RDATA. -/
def A6PadsOnLoad (r : RR) : Prop :=
  r.type.val = 38 → r.rclass.val = 1 →
    ∀ plen address names tail, r.rdata = .fields (plen :: address) names tail →
      plen.toNat % 8 ≠ 0 → (address.headD 0).toNat < 2 ^ (8 - plen.toNat % 8)

/-- Literal RDATA fields on the provisioning boundary. RFC 1035 sections
3.3, 3.4 and 4.1.3; RFC 3597 sections 3 and 4: known names are expanded,
while unknown data remains opaque. This uses no message-relative pointer. -/
def flatRData : RData → Bytes
  | .a a => Dns.beBytes 4 a.val
  | .ns n | .md n | .mf n | .cname n | .mb n | .mg n | .mr n | .ptr n => n.flat
  | .soa mn rn serial refresh retry expire minimum =>
      mn.flat ++ rn.flat ++
        ([serial, refresh, retry, expire, minimum].flatMap fun n => Dns.beBytes 4 n.val)
  | .null b | .unknown b => b
  | .wks a p bitmap => Dns.beBytes 4 a.val ++ [p.val.toUInt8] ++ bitmap
  | .hinfo cpu os => (cpu.length.toUInt8 :: cpu) ++ (os.length.toUInt8 :: os)
  | .minfo rn en => rn.flat ++ en.flat
  | .mx p n => Dns.beBytes 2 p.val ++ n.flat
  | .txt strings => strings.flatMap fun s => s.length.toUInt8 :: s
  | .aaaa a => Dns.beBytes 16 a.val
  | .fields fixed names suffix => fixed ++ (names.flatMap Name.flat) ++ suffix

/-- Provisioned records have the TYPE/CLASS layout the protocol defines,
including embedded names, character strings and extension envelopes. The
check is the concrete literal representation above, not the existence of
an arbitrary successful message encoding. RFC 1035 section 4.1.3 also
bounds this field by its two-octet RDLENGTH. -/
def RDataOnLoad (r : RR) : Prop :=
  let b := flatRData r.rdata
  b.length < 2 ^ 16 ∧
    match Dns.decodeRData b false [] (Dns.rdataFormat r.type.val r.rclass.val) 0 b.length with
    | .ok (rd, _) => rd = r.rdata
    | .error _ => False

instance (r : RR) : Decidable (RDataOnLoad r) := by
  unfold RDataOnLoad
  dsimp only
  cases Dns.decodeRData (flatRData r.rdata) false [] (Dns.rdataFormat r.type.val r.rclass.val)
    0 (flatRData r.rdata).length with
  | error _ => infer_instance
  | ok p => cases p; infer_instance

/-- RFC 2181 sections 7.1-7.3 and 10: one apex SOA naming the primary,
an apex NS set, canonical NS/MX/PTR values, one CNAME with no other ordinary
data, one TTL per set, no duplicates, and no invented name syntax limits.
The codec checks RDATA/type agreement and all embedded names on provisioning
(`Interface.Provisioned`, `Dns.RR.WireValid`), using the protocol's sender
rules. External target canonicity and NS/MX
addressability are provisioning obligations (they need external DNS facts).
At least two deployed authoritative servers are required by RFC 1034 section
4.1; counting NS names is not a proof that two servers are deployed.
RFC 2874 section 3.1.1 additionally requires A6PadsOnLoad. -/
def Zone.Valid (z : Zone) : Prop :=
  Dns.Name.Valid z.origin ∧ Dns.Name.Valid z.primary ∧ z.rclass.val ≠ 255 ∧
  (∃ r ∈ z.records, sameName r.name z.origin = true ∧ r.type.val = 2) ∧
  (∃ s, z.records.filter (fun r => r.type.val == 6) = [s] ∧
    sameName s.name z.origin = true ∧
    ∃ mn rn serial refresh retry expire minimum,
      s.rdata = .soa mn rn serial refresh retry expire minimum ∧ sameName mn z.primary = true) ∧
  (∀ r ∈ z.records, Dns.Name.Valid r.name ∧ below r.name z.origin = true ∧
    r.rclass = z.rclass ∧ r.ttlRaw.val ≤ 2^31-1 ∧
    r.type.val ≠ 41 ∧ ¬ (251 ≤ r.type.val ∧ r.type.val ≤ 255) ∧ A6PadsOnLoad r ∧ RDataOnLoad r) ∧
  (∀ a ∈ z.records, ∀ b ∈ z.records, sameSet a b = true → a.ttlRaw = b.ttlRaw) ∧
  z.records.Pairwise (fun a b => sameRecord a b = false) ∧
  (∀ r ∈ z.records, r.type.val = 5 →
    ∀ s ∈ atName z.records r.name z.rclass,
      s = r ∨ s.type.val = 24 ∨ s.type.val = 25 ∨ s.type.val = 30 ∨
        s.type.val = 46 ∨ s.type.val = 47) ∧
  Dns.ZoneNxtUnique z.records ∧
  -- RFC 2181 section 7.3: the primary server's name is not the zone origin.
  sameName z.primary z.origin = false

/-- RFC 1034 section 4.1: the zone is available authoritatively on two
distinct deployed servers. `available` is the deployment's actual service
relation, indexed by server identity, zone origin and class. Server identities
are hosts, not NS names or interface addresses; two aliases for one server do
not establish redundancy. Zone.Valid checks zone contents, not this external
availability obligation. -/
def ZoneAvailableOnTwoServers {Server : Type}
    (available : Server → Name → Fin (2^16) → Prop) (z : Zone) : Prop :=
  ∃ first second, first ≠ second ∧
    available first z.origin z.rclass ∧ available second z.origin z.rclass

/-- RFC 1034 section 4.3.2 step 2: nearest enclosing loaded zone. -/
def bestZone (zs : List Zone) (n : Name) (cls : Fin (2^16)) : Option Zone :=
  (zs.filter fun z => z.rclass == cls && below n z.origin).foldl (fun acc z =>
    match acc with
    | none => some z
    | some old => if old.origin.length < z.origin.length then some z else acc) none

/-- Data actually available as a zone source, after authority selection
and RFC 2181 section 6.1's exclusion of irrelevant below-cut data. -/
def sourceRecords (zs : List Zone) : List RR :=
  zs.flatMap fun z => z.eligible.filter fun r => decide (bestZone zs r.name r.rclass = some z)

/-- None denotes external or delegated authority. Some [] denotes an
actual local name with no records. Wildcard owner synthesis is included. -/
def nodeAt (zs : List Zone) (n : Name) (cls : Fin (2^16)) : Option (List RR) :=
  match bestZone zs n cls with
  | none => none
  | some z => if z.authoritative n then
      some (match z.source n with
        | none => []
        | some src => (atName z.eligible src cls).map fun r => { r with name := n })
    else none

/-- RFC 2181 sections 10.2 and 10.3 and RFC 2782 Target: PTR requires a
canonical name; NS, MX and non-root SRV additionally require addresses. -/
def targetRequirements (r : RR) : List (Name × Bool) :=
  match r.rdata with
  | .ns n | .mx _ n => [(n, true)]
  | .ptr n => [(n, false)]
  | .fields _ [n] [] => if r.type.val = 33 ∧ n ≠ [] then [(n, true)] else []
  | _ => []

def isAddress (r : RR) : Bool := r.type.val == 1 || r.type.val == 28

/-- Inspect the actual locally authoritative target. External and
delegated targets obtain their facts from their own authorities. -/
def localTargetOK (zs : List Zone) (n : Name) (cls : Fin (2^16)) (needsAddress : Bool) : Bool :=
  match nodeAt zs n cls with
  | none => true
  | some node => (cnameTarget node).isNone && (!needsAddress || node.any isAddress)

def localTargetsOK (zs : List Zone) : Bool :=
  (sourceRecords zs).all fun r => (targetRequirements r).all fun target =>
    localTargetOK zs target.1 r.rclass target.2

/-- Conflicting primary zones cannot be installed. Glue differences between
different zones are allowed; authoritative ownership is selected per class
(RFC 2181 sections 5.4.1 and 6). -/
def ZonesValid (zs : List Zone) : Prop :=
  (∀ z ∈ zs, z.Valid) ∧
  zs.Pairwise (fun a b => ¬ (sameName a.origin b.origin = true ∧ a.rclass = b.rclass)) ∧
  localTargetsOK zs = true

/-- RFC 2308 section 3 supersedes the old SOA MINIMUM response floor.
Negative SOA TTL is min(SOA TTL, SOA.MINIMUM), in authority, never additional. -/
def negativeSoa (z : Zone) : List RR :=
  (z.records.filter fun r => r.type.val == 6).map fun r =>
    match r.rdata with
    | .soa _ _ _ _ _ _ minimum =>
      { r with ttlRaw := ⟨min r.ttlRaw.val minimum.val, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) r.ttlRaw.isLt⟩ }
    | _ => r

/-- RFC 1034 section 4.3.2 and RFC 2308 sections 2 and 3: required answer
and authority sections before optional additional processing. `answerIn`
selects delegation NS at a cut and negative SOA at the terminal zone;
`authorityPlan` preserves that selection across CNAMEs and classes. The
protocol's AuthorityRequired derives these obligations from the resulting
full response, before either UDP or TCP truncation. -/
structure AnswerPlan where
  aa : Bool
  rcode : Nat
  answer : List RR := []
  authority : List RR := []
  deriving DecidableEq, Repr

/-- RFC 1034 sections 3.6.2 and 4.3.2, RFC 2181 section 6, RFC 2308
sections 2 and 3. Fuel bounds work and yields SERVFAIL, never a false NODATA.
AA concerns the original query/first answer, not every CNAME target.
Wildcards synthesize owners and can contain CNAMEs. Missing targets inside
a served zone yield NXDOMAIN with that zone's SOA; external targets yield
the CNAME chain without claiming their absence. -/
def answerIn (zs : List Zone) (qt : Nat) (cls : Fin (2^16)) :
    Nat → Name → List Name → Option Bool → AnswerPlan
  | 0, _, _, _ => ⟨false, 2, [], []⟩
  | fuel+1, n, seen, first =>
    match bestZone zs n cls with
    | none => ⟨first.getD false, if first.isSome then 0 else 5, [], []⟩
    | some z =>
      match z.cutFor n with
      | some cut =>
        ⟨first.getD false, 0, [], selected z.eligible cut 2 cls⟩
      | none =>
        let aa := first.getD true
        match z.source n with
        | none => ⟨aa, 3, [], negativeSoa z⟩
        | some src =>
          let node := (atName z.eligible src cls).map fun r => { r with name := n }
          match cnameTarget node with
          | some target =>
            if qt = 5 || qt = 255 then
              ⟨aa, 0, node.filter (fun r => decide (Dns.QuestionSelectsType qt r.type.val)), []⟩
            else if (n :: seen).any (sameName target) then ⟨false, 2, [], []⟩
            else
              let rest := answerIn zs qt cls fuel target (n :: seen) (some aa)
              { rest with answer := (node.filter fun r => r.type.val == 5) ++ rest.answer }
          | none =>
            let data := node.filter fun r => decide (Dns.QuestionSelectsType qt r.type.val)
            ⟨aa, 0, data, if data.isEmpty then negativeSoa z else []⟩

/-- RFC 1035 section 7.1: QCLASS ANY cannot obtain an authoritative answer.
All matching classes are considered; they are not mislabeled class IN.
Class-specific negative SOAs remain in authority (RFC 2308 section 3);
the inability to assert authority over every class affects the AA bit.
A class subplan that exhausts work terminates with a temporary error,
rather than turning incomplete processing into NODATA (RFC 1035 7.1). -/
def authorityPlan (zs : List Zone) (fuel : Nat) (q : Question) : AnswerPlan :=
  if q.qclass.val = 255 then
    let classes := (zs.map (·.rclass)).eraseDups
    let plans := classes.map fun cls => answerIn zs q.qtype.val cls fuel q.qname [] none
    ⟨false, if plans.any (fun p => p.rcode == 2) then 2 else if classes.isEmpty then 5 else 0,
      distinct (plans.flatMap (·.answer)),
      distinct (plans.flatMap (·.authority))⟩
  else answerIn zs q.qtype.val q.qclass fuel q.qname [] none

/-- The first applicable DNAME when descending from the zone apex.
Only an authoritative DNAME in the selected class can redirect. Looking
at ancestors from the root also occludes stray data beneath a DNAME. -/
def Zone.dnameFor (z : Zone) (n : Name) (cls : Fin (2^16)) :
    Option (RR × Dns.DnameResult) :=
  let records := z.eligible
  (ancestors n).reverse.findSome? fun owner =>
    (atName records owner cls).findSome? fun r =>
      if r.type.val = 39 then
        match r.rdata with
        | .fields [] [target] [] =>
          match n.dnameSubstitute r.name target with
          | .unmatched => none
          | result => some (r, result)
        | _ => none
      else none

/-- RFC 6672 section 3.1. The synthesized alias has the query's owner
and the source DNAME's class and TTL. -/
def synthesizedCname (owner target : Name) (source : RR) : RR :=
  ⟨owner, 5, source.rclass, source.ttlRaw, .cname target⟩

/-- A nonterminal CNAME from the ordinary authority path. At a cut there
is a referral, and CNAME and ANY queries take the data at the node. -/
def Zone.cnameHop (z : Zone) (n : Name) (qt : Nat) (cls : Fin (2^16)) :
    Option (Name × List RR) := do
  if qt = 5 || qt = 255 || (z.cutFor n).isSome then none else
    let src ← z.source n
    let node := (atName z.eligible src cls).map fun r => { r with name := n }
    let target ← cnameTarget node
    some (target, node.filter fun r => r.type.val == 5)

def AnswerPlan.prepend (p : AnswerPlan) (aliases : List RR) : AnswerPlan :=
  { p with answer := aliases ++ p.answer }

/-- RFC 6672 section 3.2. DNAME and CNAME continuation spend the same
fuel and share the same case-insensitive loop check. An ordinary terminal
lookup uses the existing selection of data, referrals and negative SOAs. -/
def primaryAnswerIn (zs : List Zone) (qt : Nat) (cls : Fin (2^16)) :
    Nat → Name → List Name → Option Bool → AnswerPlan
  | 0, n, seen, first => answerIn zs qt cls 0 n seen first
  | fuel+1, n, seen, first =>
    let ordinary := answerIn zs qt cls (fuel+1) n seen first
    match bestZone zs n cls with
    | none => ordinary
    | some z =>
      let aa := first.getD true
      match z.dnameFor n cls with
      | some (source, .yxdomain) => ⟨aa, Dns.Rcode.yxDomain, [source], []⟩
      | some (source, .redirected target) =>
        let aliases := [source, synthesizedCname n target source]
        if qt = 5 then ⟨aa, 0, aliases, []⟩
        else if (n :: seen).any (sameName target) then ⟨false, 2, aliases, []⟩
        else (primaryAnswerIn zs qt cls fuel target (n :: seen) (some aa)).prepend aliases
      | _ =>
        match z.cnameHop n qt cls with
        | none => ordinary
        | some (target, aliases) =>
          if (n :: seen).any (sameName target) then ordinary
          else (primaryAnswerIn zs qt cls fuel target (n :: seen) (some aa)).prepend aliases

def primaryAuthorityPlan (zs : List Zone) (fuel : Nat) (q : Question) : AnswerPlan :=
  if q.qclass.val = 255 then
    let classes := (zs.map (·.rclass)).eraseDups
    let plans := classes.map fun cls => primaryAnswerIn zs q.qtype.val cls fuel q.qname [] none
    let rcode :=
      if plans.any (fun p => p.rcode == 2) then 2
      else if plans.any (fun p => p.rcode == Dns.Rcode.yxDomain) then Dns.Rcode.yxDomain
      else if classes.isEmpty then 5 else 0
    ⟨false, rcode, distinct (plans.flatMap (·.answer)), distinct (plans.flatMap (·.authority))⟩
  else primaryAnswerIn zs q.qtype.val q.qclass fuel q.qname [] none

/-- Available authoritative addresses take precedence over glue. No remote
lookups and no following aliases are done for additional data (RFC 2181
section 10.3). Each selected set is included whole in the response plan. -/
def localAddresses (zs : List Zone) (n : Name) (cls : Fin (2^16)) : List RR :=
  [1, 28].flatMap fun type =>
    let auth := match bestZone zs n cls with
      | some z => if z.authoritative n then
          match z.source n with
          | none => []
          | some src => (selected z.eligible src type cls).map fun r => { r with name := n }
        else []
      | none => []
    if !auth.isEmpty then distinct auth else
      let glue := zs.map fun z =>
        let necessary := z.eligible.any fun ns =>
          ns.type.val == 2 && (z.cutFor ns.name).isSome &&
            match ns.rdata with | .ns target => sameName target n | _ => false
        if necessary then selected z.eligible n type cls else []
      (glue.find? fun set => !set.isEmpty).getD []

/-- Local data supplied to protocol AdditionalAddresses (RFC 1035 section 3,
RFC 3596 section 3). Its NS, MX, SRV, MD, MF and MB processing adds the
relevant A/AAAA sets and suppresses repeated sets; PTR/A/AAAA trigger none.
This is a pool for the encoder, not an instruction to send every address.
SRV targets are parsed by the protocol before this boundary. -/
def availableAddresses (zs : List Zone) : List RR :=
  let owners := zs.flatMap fun z => z.records.flatMap fun r => localAddresses zs r.name r.rclass
  let targets := zs.flatMap fun z => z.eligible.flatMap fun r =>
      match Dns.additionalTarget r with
      | none => []
      | some (n, _) => localAddresses zs n r.rclass
  distinct (owners ++ targets)

/-! ## Transport and persistent state (RFC 1035 section 4.2; RFC 7766) -/

/-- IP values for reverse lookup conveniences, independent of the transport
used to carry the query (RFC 3596 sections 1 and 2.5). -/
inductive Address where
  | v4 (value : Fin (2^32))
  | v6 (value : Fin (2^128))
  deriving DecidableEq, Repr

/-- RFC 1035 section 3.5 and RFC 3596 section 2.5: reverse low-order
octets/nibbles first, decimal without leading zeroes for IPv4, one hex
digit per IPv6 nibble. Root terminator is implicit in Name. -/
def reverseName : Address → Name
  | .v4 value => Dns.inAddrArpaName value
  | .v6 value => Dns.ip6ArpaName value

/-- RFC 1034 section 5.2.1 and RFC 3596 section 2.5: PTR, class IN. -/
def reverseQuestion (a : Address) : Question := ⟨reverseName a, 12, 1⟩

/-- RFC 1035 section 4.2 and RFC 3596 section 1: actual IP endpoint values.
`Dns.Endpoint` holds IP address octets and a transport port, not DNS RDATA
(RFC 2181 section 4). The IP layer supplies four or sixteen address octets;
the DNS engine does not parse IP packets. -/
def Endpoint.Valid (e : Endpoint) : Prop :=
  (e.addr.length = 4 ∨ e.addr.length = 16) ∧ 0 < e.port.val

/-- RFC 791 section 3.1 and RFC 8200 section 3: one IP header carries the
source and destination addresses, both of its own version, so a query
goes from a local address of the server's family. -/
def SameFamily (l r : Endpoint) : Prop := l.addr.length = r.addr.length

instance (l r : Endpoint) : Decidable (SameFamily l r) :=
  inferInstanceAs (Decidable (l.addr.length = r.addr.length))

/-- RFC 2181 section 4: exact endpoints for UDP, connection identity for TCP.
Connection names are never recycled while an old notification is possible. -/
inductive Route where
  | udp (localEndpoint remote : Endpoint)
  | tcp (connection : Nat)
  deriving DecidableEq, Repr

/-- RFC 7766 section 6: persistent connection identity and idle state. -/
structure Connection where
  key : Nat
  localEndpoint : Endpoint
  remote : Endpoint
  /-- true means this endpoint initiated it for resolver traffic. -/
  client : Bool
  /-- Clock of last complete DNS message, not last TCP segment. -/
  activity : Nat
  /-- No timeout was negotiated unless a companion extension supplies it. -/
  negotiatedIdle : Option Nat := none
  deriving DecidableEq, Repr

/-- RFC 6891 section 6.2.2: EDNS is optional, but fallback must not remove
an extension the application requires. Options unknown to this endpoint are
ignored, not accepted as a guarantee of an extension's operation. -/
inductive EdnsMode where
  | off
  | optional
  | required
  deriving DecidableEq, Repr

/-- RFC 1034 section 5.2.1: a general caller request and its service budget. -/
structure Lookup where
  handle : Nat
  question : Question
  servers : List Endpoint
  deadline : Nat
  /-- TCP first is allowed by RFC 7766 section 5. -/
  tcpFirst : Bool := false
  edns : EdnsMode := .optional
  deriving DecidableEq, Repr

/-- RFC 1034 section 5.2.1: temporary errors, name errors and absent data
are distinct. TC at maximum TCP capacity is a size failure (RFC 2181 9). -/
inductive Failure where
  | badRequest | timeout | exhausted | noServers | aliasLoop | truncated
  | ednsUnavailable | noData | nameError | busy
  deriving DecidableEq, Repr

/-- RFC 1034 section 5.2.1: name error and no data remain distinct for the
general API. No claim of authenticated/canonical DNSSEC data is made. -/
inductive Result where
  | data (records : List RR) (aliases : List RR)
  | failed (why : Failure)
  deriving DecidableEq, Repr

/-- Each outstanding transmission is retained until this stage completes
or a response to it is processed (RFC 7766 section 7), so delayed responses
to earlier transmissions remain usable (RFC 1035 7.3).
The UDP size offer belongs to this transmission, never to a server cache. -/
structure Attempt where
  route : Route
  id : Fin (2^16)
  question : Question
  opt : Option Opt
  sent : Nat
  deriving DecidableEq, Repr

/-- RFC 1035 section 7.1: all memory for one outstanding caller request. -/
structure Pending where
  request : Lookup
  current : Question
  aliases : List RR := []
  aliasesAt : Nat := 0
  seen : List Name := []
  attempts : List Attempt := []
  removed : List Endpoint := []
  round : List Endpoint := []
  sentTo : List (Endpoint × Bool) := []
  next : Nat
  remaining : Nat
  tcp : Bool
  edns : Bool
  udpSize : Fin (2^16)
  /-- RFC 6891 section 6.2.5: set only after sending the intermediate
  fallback size; selecting an offer alone does not count as trying it. -/
  middleSizeTried : Bool := false
  /-- TCP fallback goes to the server that supplied TC, before rotation. -/
  preferred : Option Endpoint := none
  deriving DecidableEq, Repr

/-- Complete pending queries can be processed concurrently in any order
(RFC 7766 sections 6.2.1.1 and 7). A zone snapshot gives each query a
consistent view even if the application replaces a zone meanwhile. -/
structure Asked where
  handle : Nat
  route : Route
  query : Message
  zones : List Zone
  deadline : Nat
  deriving DecidableEq, Repr

/-- RFC 1035 section 4.2.1, section 7.2 and RFC 7766 section 6.2.3:
timer values are policy; positive work and retry limits prevent unbounded
work. A server may choose zero idle time under attack. Client idle is closed
at once unless an extension established an idle timeout. -/
structure Config where
  udpMinimum : Nat := 2000
  udpMinimumRange : 2000 ≤ udpMinimum ∧ udpMinimum ≤ 5000 := by decide
  retryLimit : Nat := 4
  retryLimitPositive : 0 < retryLimit := by decide
  workLimit : Nat := 128
  workPositive : 0 < workLimit := by decide
  serverHold : Nat := 5000
  serverHoldPositive : 0 < serverHold := by decide
  maxPending : Nat := 1024
  maxPendingPositive : 0 < maxPending := by decide
  /-- Outstanding lookups held at once (RFC 1035 section 7.1: the resolver
  bounds the work it takes on). Each holds up to `workLimit` in-flight
  transmissions, and concurrent UDP lookups need different source ports
  (RFC 5452 section 9.2), so the default keeps
  `maxLookups * workLimit` = 32768 within the 64513 usable ports. -/
  maxLookups : Nat := 256
  maxLookupsPositive : 0 < maxLookups := by decide
  /-- Reserved response slots, including questions retained until service.
  TCP bytes stay with the provider until a slot is available (RFC 7766
  section 6.2.1.1). UDP remains in the provider's receive buffer. -/
  maxQueued : Nat := 2048
  maxQueuedPositive : 0 < maxQueued := by decide
  /-- Queued runtime work, connections, opens and reserved future outputs.
  The singleton entropy slot and optional 1024-entry RTT cache have fixed
  storage outside this budget. Trusted configuration is unlimited. -/
  maxRetained : Nat := 65536
  maxRetainedPositive : 0 < maxRetained := by decide
  serverIdle : Nat := 5000
  tcpWait : Nat := 10000
  tcpWaitPositive : 0 < tcpWait := by decide
  udpReceive : Fin (2^16) := 4096
  udpReceiveAtLeast : 512 ≤ udpReceive.val := by decide
  /-- A safe transport send bound from IP/UDP, independent of receive size.
  Default fits the largest IPv4 datagram without IP options. -/
  udpSendLimit : Nat := 65507
  udpSendRange : 512 ≤ udpSendLimit ∧ udpSendLimit ≤ 65535 := by decide
  ttlCap : Nat := 2^31-1
  noHistory : Nat := 5000
  noHistoryRange : 5000 ≤ noHistory ∧ noHistory ≤ 10000 := by decide
  listeners : List Endpoint
  /-- Bound local endpoints. TCP opens use them as they are; a UDP query
  uses one of their addresses with a drawn source port (RFC 5452 9.2). -/
  sources : List Endpoint
  /-- IP's legal local unicast source addresses (RFC 2181 section 4.1). -/
  unicastAddresses : List Bytes
  /-- RFC 5452 section 9.2: ports the platform cannot use for queries
  (bound by other services or reserved by the administrator). The query
  port range is every port of 53 and 1024-65535 not listed here, so it is
  as large as the platform makes practicable. Empty by default. -/
  excludedPorts : List (Fin (2^16)) := []

/-- RFC 5452 section 9.2: query source ports come "from the range of
available ports (53, or 1024 and above) that is as large as possible and
practicable": every legal port the platform has not excluded. -/
def UsablePort (cfg : Config) (port : Fin (2^16)) : Prop :=
  (port.val = 53 ∨ 1024 ≤ port.val) ∧ port ∉ cfg.excludedPorts

instance (cfg : Config) (port : Fin (2^16)) : Decidable (UsablePort cfg port) := by
  unfold UsablePort
  infer_instance

/-- RFC 5452 section 9.2: the range is "as large as possible and
practicable". Which ports are practicable is the platform's fact, not the
engine's: `unavailable port` says the platform cannot use `port` for
queries (another service holds it, or the administrator reserved it). The
configuration excludes only such ports, so `UsablePort` is every legal
port the platform can use. A configuration that excludes a port the
platform could use breaks this rule. -/
def PortExclusionsUnavailable (cfg : Config) (unavailable : Fin (2^16) → Prop) : Prop :=
  ∀ port ∈ cfg.excludedPorts, unavailable port

/-- RFC 1035 section 7.2: timeout 50-100% above predicted RTT, no less than
the recommended minimum. Integer milliseconds round the lower bound up.
The inequality is the shared `TimersSpec.Dns.TimeoutOk`; the prediction is
this engine's own: the endpoint pair's remembered value (`recordRtt`), or
`Config.noHistory` for a pair without history. -/
def RetryDelay (cfg : Config) (history : List (Endpoint × Endpoint × Nat))
    (localEndpoint remote : Endpoint) (delay : Nat) : Prop :=
  let prediction := (history.findSome? fun (l, r, value) =>
    if l.addr = localEndpoint.addr ∧ r = remote then some value else none).getD cfg.noHistory
  TimersSpec.Dns.TimeoutOk cfg.udpMinimum prediction delay

/-- Malformed wire input is owned by the codec. If a header survived, it
provides a safe partial message for FORMERR. optPresent is the codec's
observation, including when the OPT body or multiplicity caused failure;
the engine cannot choose it to evade RFC 6891 section 7. -/
structure DecodeFailure where
  header : Option Header
  question : List Question
  optPresent : Bool
  knownOpt : Option Opt := none
  deriving DecidableEq, Repr

/-- What a response answers: a decoded query, or a received message the
codec could not decode. The encoder's rules are stated against it
(`Dns.Truncation` for a query, `Dns.FormErrReply` for a malformed message). -/
inductive Origin where
  | query (q : Message)
  | malformed (failure : DecodeFailure)
  deriving DecidableEq, Repr

/-- RFC 7766 sections 5 and 8: these are calls to the DNS protocol/transport
adapter. respond applies AdditionalAddresses to held, then protocol RRSet
and truncation rules within budget, against what it answers (`origin`).
Query writes are one complete frame. -/
inductive Output where
  | query (route : Route) (message : Message)
  | respond (route : Route) (origin : Origin) (message : Message) (budget : Nat)
      (held : List RR)
  | connect (localEndpoint remote : Endpoint)
  | close (connection : Nat)
  | result (handle : Nat) (result : Result)
  /-- RFC 2181 section 5.4.1: the diagnostic for a zone set the server
  refused to load, naming the origins and classes of the zones offered. -/
  | zonesRefused (zones : List (Name × Fin (2^16)))
  deriving DecidableEq, Repr

/-- RFC 7766 section 6.2.4: identify writes cancelled by connection loss. -/
def Output.uses (key : Nat) : Output → Bool
  | .query (.tcp c) _ | .respond (.tcp c) _ _ _ _ => c == key
  | _ => false

/-- RFC 1035 section 7.1 and RFC 7766 section 6: multiplexed requests,
connections and retained output queues. Initial gives the starting state. -/
structure State where
  now : Nat := 0
  zones : List Zone := []
  lookups : List Pending := []
  asked : List Asked := []
  connections : List Connection := []
  /-- Smoothed UDP RTT per local address and server endpoint, measured only
  from unambiguous initial transmissions (RFC 1035 sections 7.2 and 7.3).
  The local port is ignored: each query draws a fresh one (RFC 5452 9.2). -/
  rtts : List (Endpoint × Endpoint × Nat) := []
  /-- RFC 5452 section 9.2: entropy draws (ID, source port, source address)
  the driver has
  supplied and no send has used yet, oldest first. -/
  draws : List (Fin (2^16) × Fin (2^16) × Bytes) := []
  /-- Pending opens are shared across lookups to avoid connection storms. -/
  opening : List (Endpoint × Endpoint × Nat) := []
  output : List Output := []
  nextHandle : Nat := 0
  /-- RFC 7766 section 6.2.3 permits dynamic server idle policy, including
  zero under load; absent an override, Config.serverIdle is used. -/
  serverIdleOverride : Option Nat := none
  deriving DecidableEq, Repr

/-- RFC 1035 section 4.2: queue a transport operation or caller result. -/
def enqueue (s : State) (o : Output) : State := { s with output := s.output ++ [o] }

/-- RFC 1035 section 7.1: one terminal result and at most two retained
operations per remaining unit of resolver work. -/
def pendingCredits (p : Pending) : Nat := 2 * p.remaining + 1

def clientCredits (ps : List Pending) : Nat := Admission.charge pendingCredits ps

/-- Retained work queues and connection metadata plus future outputs
reserved by live lookups. The fixed entropy slot and RTT cache are counted
separately. Trusted zone snapshots and configured server lists are shared
configuration, not peer-grown runtime queues. -/
def retainedCredits (s : State) : Nat :=
  s.output.length + s.asked.length + s.connections.length + s.opening.length + clientCredits s.lookups

def CreditRoom (cfg : Config) (s : State) : Prop := retainedCredits s < cfg.maxRetained

instance (cfg : Config) (s : State) : Decidable (CreditRoom cfg s) :=
  inferInstanceAs (Decidable (retainedCredits s < cfg.maxRetained))

/-- The caller reserves all future client operations up front. If these
credits are unavailable, or `maxLookups` lookups are already outstanding,
lookup returns API busy without retaining it. The separate fixed entropy
slot remains usable even at a full work budget. -/
def LookupRoom (cfg : Config) (s : State) : Prop :=
  s.lookups.length < cfg.maxLookups ∧
    retainedCredits s + (2 * cfg.workLimit + 1) ≤ cfg.maxRetained

instance (cfg : Config) (s : State) : Decidable (LookupRoom cfg s) :=
  inferInstanceAs (Decidable (s.lookups.length < cfg.maxLookups ∧
    retainedCredits s + (2 * cfg.workLimit + 1) ≤ cfg.maxRetained))

/-- A response queued for the host consumes the same reservation as the
question held before it. This count covers the server response workload. -/
def Output.isResponse : Output → Bool
  | .respond _ _ _ _ _ => true
  | _ => false

/-- Actual retained server work, counting held questions and queued replies.
Trusted zone configuration is not part of this receive budget. -/
def serverRetained (s : State) : Nat :=
  s.asked.length + (s.output.filter Output.isResponse).length

/-- Reserve before polling the provider for another DNS message. This is
provider flow control; no consumed TCP message is silently discarded. -/
def ServerRoom (cfg : Config) (s : State) : Prop :=
  serverRetained s < cfg.maxQueued ∧ CreditRoom cfg s

instance (cfg : Config) (s : State) : Decidable (ServerRoom cfg s) :=
  inferInstanceAs (Decidable (serverRetained s < cfg.maxQueued ∧ CreditRoom cfg s))

/-- RFC 7766 section 6.2.4: UDP is connectionless; TCP requires a live session. -/
def connected (s : State) (r : Route) : Bool :=
  match r with
  | .udp _ _ => true
  | .tcp c => s.connections.any fun x => x.key == c

/-- RFC 7766 section 6.2.3: complete DNS messages update application activity. -/
def touch (s : State) : Route → State
  | .udp _ _ => s
  | .tcp c => { s with connections := s.connections.map fun x =>
      if x.key = c then { x with activity := s.now } else x }

/-- RFC 7766 section 6.2.4: drop unsent writes and server work on EOF.
Unanswered client work is rescheduled; an old connection's reply cannot
match a new connection. Time/work limits still apply. -/
def loseConnection (s : State) (key : Nat) : State :=
  { s with
    connections := s.connections.filter (fun c => c.key != key)
    asked := s.asked.filter (fun a => a.route != .tcp key)
    output := s.output.filter (fun o => !o.uses key)
    lookups := s.lookups.map fun p =>
      if p.attempts.any (fun a => a.route == .tcp key) then
        { p with attempts := p.attempts.filter (fun a => a.route != .tcp key)
                 next := s.now }
      else p }

/-- RFC 1035 section 7.2: failed servers are removed from this lookup's list. -/
def liveServers (p : Pending) : List Endpoint :=
  p.request.servers.filter (fun e => e ∉ p.removed)

/-- RFC 1035 section 7.1: per-address limits persist across reconnects but
UDP exhaustion does not consume the TCP fallback allowance. -/
def eligibleServers (cfg : Config) (p : Pending) : List Endpoint :=
  (liveServers p).filter fun e =>
    (p.sentTo.filter (fun x => x.1 == e && x.2 == p.tcp)).length < cfg.retryLimit

/-- RFC 1035 sections 4.2.1 and 7.2: try every address before repeating.
The preferred TC server is an intentional transport retry, not another UDP
retransmission. Per-stage per-server retry counts are independently bounded. -/
def NextServer (cfg : Config) (p : Pending) (e : Endpoint) : Prop :=
  e ∈ eligibleServers cfg p ∧
  (p.preferred = some e ∨ (p.preferred = none ∧
    (e ∉ p.round ∨ (eligibleServers cfg p).all (fun r => r ∈ p.round) = true)))

instance (cfg : Config) (p : Pending) (e : Endpoint) : Decidable (NextServer cfg p e) := by
  unfold NextServer
  infer_instance

/-- RFC 1035 sections 4.2.1 and 7.2: a completed round starts again; an
exhausted server cannot prevent use of the remaining eligible addresses.
The server sent to moves to the front of the round: a preferred (TC)
server may already be in it, and the round names each server once. -/
def nextRound (cfg : Config) (p : Pending) (e : Endpoint) : List Endpoint :=
  let live := eligibleServers cfg p
  let old := if live.all (fun r => r ∈ p.round) then [] else p.round
  let tried := e :: old.erase e
  if live.all (fun r => r ∈ tried) then [] else tried

/-- RFC 6891 sections 6.1.1, 6.1.4 and 6.2.3: fresh OPT per transaction,
zero unused flags, no options this base endpoint implements. -/
def queryOpt (size : Fin (2^16)) (enabled : Bool) : Option Opt :=
  if enabled then some ⟨size, 0, 0, false, 0, []⟩ else none

/-- RFC 1035 section 4.1.1 and RFC 1034 section 5.3.1: standard query,
RD set for the configured recursive server; unrelated header bits clear. -/
def queryMessage (a : Attempt) : Message :=
  ⟨⟨a.id, false, 0, false, false, true, false, 0, 0⟩,
    [a.question], [], [], a.opt.toList.map AdditionalRecord.opt⟩

/-- RFC 5452 section 9.2 and RFC 7766 section 6.2.1: no in-flight ID
reuse on a TCP connection, no collision on a UDP endpoint pair. RFC 5452
section 9.2: "Use multiple different source ports simultaneously in case of
multiple outstanding queries": a new UDP query takes a source port that no
outstanding UDP query has, of another lookup or of this one (an earlier
transmission to this or another server still awaiting its reply). `p` is
the lookup that sends. -/
def FreshAttempt (s : State) (_p : Pending) (a : Attempt) : Prop :=
  (∀ other ∈ s.lookups, ∀ old ∈ other.attempts,
    a.route = old.route → a.id ≠ old.id) ∧
  (∀ other ∈ s.lookups,
    ∀ old ∈ other.attempts, ∀ l r l' r',
      a.route = .udp l r → old.route = .udp l' r' → l.port ≠ l'.port)

/-- Every send is determined by an actual pending request, a live server and
an existing connection or bound source address. A UDP source port is a
usable port (RFC 5452 section 9.2). This is the shape of a send before
entropy picks its ID and port. -/
def SendShape (cfg : Config) (s : State) (p : Pending) (e : Endpoint)
    (a : Attempt) (delay : Nat) : Prop :=
  p ∈ s.lookups ∧ s.now < p.request.deadline ∧ p.next ≤ s.now ∧
  0 < p.remaining ∧ NextServer cfg p e ∧ a.sent = s.now ∧
  a.question = p.current ∧ a.opt = queryOpt p.udpSize p.edns ∧ FreshAttempt s p a ∧
  match a.route with
  | .udp l r => p.tcp = false ∧ r = e ∧ (∃ src ∈ cfg.sources, src.addr = l.addr) ∧
      SameFamily l r ∧ UsablePort cfg l.port ∧ RetryDelay cfg s.rtts l r delay
  | .tcp key => p.tcp = true ∧ delay = cfg.tcpWait ∧
      ∃ c ∈ s.connections, c.key = key ∧ c.client = true ∧ c.remote = e

/-- RFC 5452 section 9.2: resolver implementations "MUST use an
unpredictable source port for outgoing queries from the range of available
ports (53, or 1024 and above) that is as large as possible and practicable",
and "MUST use an unpredictable query ID for outgoing queries, utilizing the
full range available (0-65535)". The attempt's ID, and for UDP its source
port, are exactly the oldest unused entropy draw: never a function of state
or incoming traffic. "Resolvers that have multiple IP addresses SHOULD use
them in an unpredictable manner for outgoing queries" (a SHOULD is required
here): a UDP query's source address is the draw's too, so a draw whose
address is of the wrong family for every next server sends nothing and is
used up (`ServiceOne.discardDraw`). `IdealEntropy` states what the draws
must be. -/
def Drawn (s : State) (a : Attempt) : Prop :=
  ∃ port addr rest, s.draws = (a.id, port, addr) :: rest ∧
    match a.route with
    | .udp l _ => l.port = port ∧ l.addr = addr
    | .tcp _ => True

/-- A send has a valid shape and takes its ID and UDP port from the next
draw. Entropy cannot choose the answer or skip matching. -/
def SendAllowed (cfg : Config) (s : State) (p : Pending) (e : Endpoint)
    (a : Attempt) (delay : Nat) : Prop :=
  SendShape cfg s p e a delay ∧ Drawn s a

/-- RFC 1035 sections 7.1-7.3: save the transaction before queuing it,
charge work, rotate the server round and arm its finite timeout. The draw
is used up (RFC 5452 section 9.2). -/
def sentState (cfg : Config) (s : State) (p : Pending) (a : Attempt) (e : Endpoint) (delay : Nat) : State :=
  enqueue (touch { s with draws := s.draws.tail, lookups := s.lookups.map fun x =>
    if x.request.handle = p.request.handle then
      { p with
        attempts := p.attempts ++ [a]
        round := nextRound cfg p e
        sentTo := p.sentTo ++ [(e, p.tcp)]
        middleSizeTried := p.middleSizeTried ||
          (!p.tcp && p.edns && 1280 ≤ p.udpSize.val && p.udpSize.val ≤ 1410)
        preferred := none
        next := s.now + delay
        remaining := p.remaining - 1 }
    else x } a.route) (.query a.route (queryMessage a))

/-! ## Reply classification (RFC 1035 section 7.3; RFC 7766 section 7) -/

/-- RFC 5452 section 9.1: "A resolver implementation MUST match responses to
all of the following attributes of the query: Source address against query
destination address; Destination address against query source address;
Destination port against query source port; Query ID; Query name; Query
class and type ... A mismatch and the response MUST be considered invalid."
Both transports match the specific in-flight transaction: the TCP connection
or the complete UDP endpoint pair, the ID, and the question, which the reply
must carry (RFC 5452 section 4.2) on TCP as on UDP. RFC 7766 section 7's "If
the response contains a question section, the client MUST match" holds with
it. QR=0 and other opcodes are rejected. -/
def Matches (a : Attempt) (route : Route) (m : Message) : Prop :=
  a.route = route ∧ m.header.id = a.id ∧ m.header.qr = true ∧ m.header.opcode.val = 0 ∧
  ∃ q, m.question = [q] ∧ Dns.QuestionMatches a.question q

/-- The count is the codec's actual received message length. Its comparison
uses the saved offer for the matching transmission, not a cached server
size, with values below 512 raised to 512 (RFC 6891 sections 6.2.3 and
6.2.4). It does not silently impose the legacy 512 limit on EDNS traffic. -/
def ReplyMatches (s : State) (route : Route) (m : Message) (p : Pending) (size : Nat) : Prop :=
  p ∈ s.lookups ∧ s.now < p.request.deadline ∧ connected s route = true ∧
  ∃ a ∈ p.attempts, Matches a route m ∧
    (match route with | .udp _ _ => size ≤ (a.opt.map Dns.Opt.payloadSize).getD 512 | .tcp _ => size ≤ 65535)

/-- The key of a row of the RTT prediction cache: the local address and the
remote endpoint (RFC 1035 section 7.2). -/
def rttKey (row : Endpoint × Endpoint × Nat) : Bytes × Endpoint := (row.1.addr, row.2.1)

/-- RFC 1035 sections 7.2 and 7.3: no RTT sample is guessed when a response
could refer to a retransmission. The average weights the previous estimate
and new sample equally; the RFC prescribes no particular smoothing formula.
This optional prediction cache keeps the most recent 1024 endpoint pairs:
the pair's old row is erased by key with core's `Admission.eraseKey`, the new
row goes first, and at most 1023 older rows stay. -/
def recordRtt (s : State) (p : Pending) (route : Route) : State :=
  match route with
  | .tcp _ => s
  | .udp l r =>
    match p.attempts.filter (fun a => a.route == route) with
    | [a] =>
      let sample := s.now - a.sent
      let old := s.rtts.findSome? fun (a, b, v) =>
        if a.addr = l.addr ∧ b = r then some v else none
      let mean := match old with | none => sample | some value => (value + sample) / 2
      { s with rtts := (l, r, mean) :: (Admission.eraseKey rttKey (l.addr, r) s.rtts).take 1023 }
    | _ => s

/-- RFC 1034 section 3.6.2: complete data, a continuation, loop or work limit. -/
inductive ChaseResult where
  | found (records aliases : List RR)
  | missing (name : Name) (seen : List Name) (aliases : List RR)
  | loop
  | exhausted
  deriving DecidableEq, Repr

/-- Chase by owner, not record order. A terminal CNAME query returns the
CNAME itself. Empty tail after aliases is a new question, not NODATA.
Loop history survives messages (RFC 1034 sections 3.6.2 and 5.2.2). -/
def chase (rs : List RR) (qt : Nat) (cls : Fin (2^16)) :
    Nat → Name → List Name → List RR → ChaseResult
  | 0, _, _, _ => .exhausted
  | fuel+1, n, seen, aliases =>
    let node := rs.filter fun r => sameName r.name n && (cls.val == 255 || r.rclass == cls)
    let data := node.filter fun r => decide (Dns.QuestionSelectsType qt r.type.val)
    if !data.isEmpty then .found data aliases
    else match cnameTarget node with
    | none => .missing n seen aliases
    | some target =>
      if (n :: seen).any (sameName target) then .loop
      else chase rs qt cls fuel target (n :: seen)
        (aliases ++ node.filter (fun r => r.type.val == 5))

/-- Referral detection uses NS/SOA content, not RA. RA means availability,
not evidence for either absence of data or that recursion actually occurred
(RFC 1034 section 4.3.1, RFC 2308 section 2.2). -/
def referral (m : Message) : Bool :=
  m.authority.any (fun r => r.type.val == 2) &&
  !m.authority.any (fun r => r.type.val == 6) && !m.header.aa

/-- RFC 1034 section 5.3.3, RFC 2181 section 9 and RFC 6891 section 6.2:
the next stateful action selected from an accepted reply. -/
inductive ReplyAction where
  | finish (result : Result)
  | canonical (name : Name) (seen : List Name) (aliases : List RR)
  | tcp
  | serverFault
  | ednsFailure
  deriving DecidableEq, Repr

/-- RFC 2181 section 8: retained alias TTLs cannot gain lifetime while a
later query is outstanding. Round elapsed seconds up to avoid extending TTLs. -/
def ageRecords (milliseconds : Nat) (rs : List RR) : List RR :=
  rs.map fun r =>
    let remaining := Dns.RR.ttl r - (milliseconds + 999) / 1000
    { r with ttlRaw := ⟨remaining % 2^31, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩ }

/-- RFC 2181 section 9: ignore truncated data and query again "using a
mechanism, such as a TCP connection, that will permit larger replies".
A truncated UDP reply always goes to TCP: the payload size a query offers
is the requestor's own reassembly limit (RFC 6891 section 6.2.3), and the
responder may answer within a smaller UDP limit of its own (RFC 6891
sections 6.2.4 and 6.2.5), so even a 65535-octet offer does not mean TCP
cannot carry the answer. Only a truncated TCP reply leaves nothing larger.
RFC 6891 section 6.2.2: required extensions cannot silently vanish.
RFC 2308 section 2: distinguish absence, referrals and canonical continuations. -/
def classify (cfg : Config) (now : Nat) (p : Pending) (m : Message) : ReplyAction :=
  if m.header.tc then
    if p.tcp then .finish (.failed .truncated) else .tcp
  else if m.rcode = 16 || (p.edns && m.opt?.isNone &&
      (m.rcode = 1 || m.rcode = 4 || p.request.edns == .required)) then .ednsFailure
  else if m.rcode != 0 && m.rcode != 3 then .serverFault
  else
    let rs := (normalize cfg.ttlCap m.records).filter fun r => m.answer.any (sameRecord r)
    let c := chase rs p.current.qtype.val p.current.qclass p.remaining
      p.current.qname p.seen (ageRecords (now - p.aliasesAt) p.aliases)
    match c with
    | .loop => .finish (.failed .aliasLoop)
    | .exhausted => .finish (.failed .exhausted)
    | .found data aliases =>
      if m.rcode = 3 then .finish (.failed .nameError)
      else .finish (.data data aliases)
    | .missing n seen aliases =>
      if m.rcode = 3 then .finish (.failed .nameError)
      else if referral m then .serverFault
      else if !sameName n p.current.qname then .canonical n seen aliases
      else .finish (.failed .noData)

/-- RFC 1035 section 7.1: cancelled/completed work stops unsent retransmissions. -/
def clearQueries (s : State) (p : Pending) : State :=
  { s with output := s.output.filter fun o =>
    match o with
    | .query route m => !p.attempts.any (fun a => a.route == route && a.id == m.header.id)
    | _ => true }

/-- RFC 1034 section 5.2.1: publish one terminal result and release the request. -/
def finish (s : State) (p : Pending) (r : Result) : State :=
  let s := clearQueries s p
  enqueue { s with lookups := s.lookups.filter fun x => x.request.handle != p.request.handle }
    (.result p.request.handle r)

/-- On a new canonical question, old attempts can no longer answer it.
Global deadline and work budget are not reset (RFC 1035 section 7.1). -/
def canonicalState (s : State) (p : Pending) (n : Name) (seen : List Name)
    (aliases : List RR) : State :=
  let s := clearQueries s p
  { s with lookups := s.lookups.map fun x =>
    if x.request.handle = p.request.handle then
      { p with
        current := { p.current with qname := n }
        seen := seen
        aliases := aliases
        aliasesAt := s.now
        attempts := []
        round := []
        sentTo := []
        removed := []
        preferred := none
        next := s.now
        remaining := p.remaining - (aliases.length - p.aliases.length) }
    else x }

/-! ## Server messages (RFC 1035 section 4.1; RFC 6891 sections 6 and 7) -/

/-- OPT is newly constructed, not copied/forwarded; unknown option values
and reserved bits are ignored. RFC 3225 section 3 requires copying DO.
This does not turn this non-validating endpoint into a DNSSEC validator. -/
def responseOpt (cfg : Config) (request : Option Opt) (rcode : Nat) : List AdditionalRecord :=
  request.toList.map fun o => .opt
    ⟨cfg.udpReceive, ⟨rcode / 16 % 256, Nat.mod_lt _ (by decide)⟩,
      0, o.dnssecOk, 0, []⟩

/-- RFC 1035 section 4.1.1: copy ID, OPCODE and RD; set QR and selected AA/
RCODE, clear RA/Z/TC before packetization. RFC 6891 section 7 retains the
question section and OPT. An invalid standard multi-question request gets
an empty question section: RFC 9619 section 4 prohibits sending its
multiple questions even in the mandatory FORMERR response. RFC 8906
sections 3.1.4 and 7 permit omitting an unimplemented operation's unfamiliar
body on operation or EDNS errors; singleton questions are still echoed. -/
def responseMessage (cfg : Config) (q : Message) (p : AnswerPlan) : Message :=
  ⟨{ q.header with
      qr := true
      aa := p.aa
      tc := false
      ra := false
      z := 0
      rcode := ⟨p.rcode % 16, Nat.mod_lt _ (by decide)⟩ },
    (if q.question.length = 1 ∨ (q.header.opcode.val ≠ 0 ∧
        ¬ Dns.UnsupportedQuestionError q.header.opcode p.rcode)
      then q.question else []),
    distinct p.answer, distinct p.authority, responseOpt cfg q.opt? p.rcode⟩

/-- Same transport/connection, same port pair. UDP is normally the reverse
of the query's packet route. A group destination needs a legal local unicast
reply address from IP (RFC 2181 section 4.1 exception); port still matches.
The source list is the driver's actual bound endpoints, not a packet flag. -/
def ServerRoute (cfg : Config) : Route → Route → Prop
  | .tcp c, .tcp d => c = d
  | .udp l r, .udp src dst => dst = r ∧ src.port = l.port ∧
      (src = l ∧ l.addr ∈ cfg.unicastAddresses ∨
        l.addr ∉ cfg.unicastAddresses ∧ src.addr ∈ cfg.unicastAddresses)
  | _, _ => False

/-- RFC 1035 section 4.2 and RFC 7766 section 5: listener demultiplexing. -/
def listening (cfg : Config) (s : State) : Route → Bool
  | .udp l _ => l ∈ cfg.listeners
  | .tcp key => s.connections.any fun c =>
      c.key == key && !c.client && c.localEndpoint ∈ cfg.listeners

/-- RFC 6891 section 6.2.3 and RFC 1035 section 4.2.2: use this request's
UDP offer, the local transport bound, or TCP's full framing capacity. -/
def responseBudget (cfg : Config) (r : Route) (q : Message) : Nat :=
  match r with
  | .tcp _ => 65535
  | .udp _ _ => min cfg.udpSendLimit (Dns.udpResponseLimit q)

/-- RFC 1035 section 4.2 and RFC 6891 section 6.2.4: legacy queries fit
512; EDNS queries may use the responder's actual configured receive size.
Response acceptance separately uses the saved per-attempt offer. -/
def serverSizeOk (cfg : Config) (r : Route) (q : Message) (size : Nat) : Bool :=
  match r with
  | .tcp _ => size ≤ 65535
  | .udp _ _ => size ≤ if q.opt?.isSome then cfg.udpReceive.val else 512

/-- RFC 1034 section 4.3.2 step 6 and RFC 2181 section 9: complete response
and available local addresses, for protocol additional processing/packetization. -/
def serverOutput (cfg : Config) (r : Route) (q : Message) (p : AnswerPlan)
    (zs : List Zone) : Output :=
  .respond r (.query q) (responseMessage cfg q p) (responseBudget cfg r q) (availableAddresses zs)

/-- Mandatory error precedence is determined by parsed content. RFC 9619
section 4's malformed standard question count precedes version negotiation.
EDNS errors are handled even for an unsupported opcode. Normal queries
must contain one question; transfer queries use their own operation, not
ordinary QUERY data. -/
def immediateError (m : Message) : Option Nat :=
  if Dns.optCount m.additional > 1 then some 1
  else if m.header.opcode.val = 0 ∧ 1 < m.question.length then some 1
  else if m.opt?.any (fun o => o.version.val != 0) then some 16
  else if m.header.opcode.val != 0 then some 4
  else if m.question.length != 1 then some 1
  else if m.question.any (fun q => q.qtype.val == 251 || q.qtype.val == 252) then some 5
  else none

/-- RFC 6891 section 7: processing errors retain evidence of OPT presence,
including when the body could not be read. Only safely recovered fields echo. -/
def failureMessage (f : DecodeFailure) (h : Header) : Message :=
  ⟨h, f.question, [], [], if f.optPresent then
    [.opt (f.knownOpt.getD ⟨512, 0, 0, false, 0, []⟩)] else []⟩

/-- RFC 1035 section 4.1.1 and RFC 6891 section 7: the FORMERR reply to a
malformed query, the same as `serverOutput` builds for its partial message,
marked as answering the malformed message. -/
def malformedOutput (cfg : Config) (r : Route) (f : DecodeFailure) (h : Header) : Output :=
  .respond r (.malformed f) (responseMessage cfg (failureMessage f h) ⟨false, 1, [], []⟩)
    (responseBudget cfg r (failureMessage f h)) []

/-- Admission keeps every complete TCP query independently. A server may
return SERVFAIL under pressure; it cannot silently omit pipelined queries.
The provider is polled only after reserving room for the held question or
its refusal (RFC 7766 section 6.2.1.1). -/
def keepQuestion (cfg : Config) (s : State) (r : Route) (m : Message) : State :=
  { s with
    asked := s.asked ++ [⟨s.nextHandle, r, m, s.zones, s.now + cfg.serverHold⟩]
    nextHandle := s.nextHandle + 1 }

/-- Remove a failed upstream. Every affected live server is removed, even
the last; exhausting the list is a temporary failure, never NODATA.
Immediate transmission to another server is an allowed choice (RFC 1035 7.2). -/
def removeServer (s : State) (p : Pending) (e : Endpoint) (immediate : Bool) : State :=
  let remaining := (liveServers p).filter (· != e)
  let tried := p.round.filter (· != e)
  if remaining.isEmpty then finish s p (.failed .noServers)
  else { s with lookups := s.lookups.map fun x =>
    if x.request.handle = p.request.handle then
      { p with
        removed := p.request.servers.filter (fun r => r == e || r ∈ p.removed)
        preferred := none
        round := if remaining.all (fun r => r ∈ tried) then [] else tried
        next := if immediate then s.now else p.next
        remaining := p.remaining - 1 }
    else x }

/-- RFC 7766 section 7: a processed response takes the query it answers
out of the in-flight transmissions, so a repeated copy of it matches
nothing and cannot spend the lookup's work again. -/
def consumeAttempt (s : State) (p : Pending) (route : Route) (m : Message) : State :=
  { s with lookups := s.lookups.map fun x =>
    if x.request.handle = p.request.handle then
      { x with attempts := x.attempts.filter fun a =>
          !(a.route == route && a.id == m.header.id) }
    else x }

/-- RFC 2181 section 4 and RFC 7766 section 7: identify the replying server
from the actual packet or connection, never from DNS record content. -/
def remoteFor (s : State) : Route → Option Endpoint
  | .udp _ r => some r
  | .tcp key => (s.connections.find? fun c => c.key == key).map (·.remote)

/-- RFC 2181 section 9 and RFC 7766 section 5: TCP retries the same question
at the truncating server and preserves the original deadline and work limit. -/
def retryTcp (s : State) (p : Pending) (e : Endpoint) : State :=
  let s := clearQueries s p
  { s with lookups := s.lookups.map fun x =>
    if x.request.handle = p.request.handle then
      { p with
        tcp := true
        preferred := some e
        next := s.now
        attempts := []
        remaining := p.remaining - 1 }
    else x }

/-- EDNS fallback may remove OPT only when optional. No packet-size offer
is stored as server knowledge. Retry without OPT is a distinct transaction,
so its attempts are cleared and its new size budget is 512. -/
def retryClassic (s : State) (p : Pending) : State :=
  let s := clearQueries s p
  { s with lookups := s.lookups.map fun x =>
    if x.request.handle = p.request.handle then
      { p with
        edns := false
        attempts := []
        next := s.now
        remaining := p.remaining - 1
        round := []
        preferred := none }
    else x }

/-- RFC 1035 section 7.3, RFC 6891 sections 6-7 and RFC 7766 section 7:
every accepted message has a constrained next action; mismatches cannot finish
a lookup and an admitted server query cannot bypass ordinary processing. -/
inductive Receive (cfg : Config) (route : Route) (m : Message) (size : Nat) : State → State → Prop
  | unrelated (s : State) : m.header.qr = true →
      (¬ ∃ p, ReplyMatches s route m p size) → Receive cfg route m size s s
  | finish (s : State) (p : Pending) (r : Result) :
      ReplyMatches s route m p size → classify cfg s.now p m = .finish r →
      Receive cfg route m size s (DnsEngine.finish (recordRtt s p route) p r)
  | canonical (s : State) (p : Pending) (n : Name) (seen : List Name) (rs : List RR) :
      ReplyMatches s route m p size → classify cfg s.now p m = .canonical n seen rs →
      Receive cfg route m size s (canonicalState (recordRtt s p route) p n seen rs)
  | truncated (s : State) (p : Pending) (e : Endpoint) :
      ReplyMatches s route m p size → classify cfg s.now p m = .tcp → remoteFor s route = some e →
      Receive cfg route m size s (retryTcp (recordRtt s p route) p e)
  | serverFault (s : State) (p : Pending) (e : Endpoint) (immediate : Bool) :
      ReplyMatches s route m p size → classify cfg s.now p m = .serverFault →
      remoteFor s route = some e →
      Receive cfg route m size s
        (consumeAttempt (removeServer (recordRtt s p route) p e immediate) p route m)
  | ednsFallback (s : State) (p : Pending) :
      ReplyMatches s route m p size → classify cfg s.now p m = .ednsFailure →
      p.request.edns = .optional →
      Receive cfg route m size s (retryClassic (recordRtt s p route) p)
  | ednsFail (s : State) (p : Pending) :
      ReplyMatches s route m p size → classify cfg s.now p m = .ednsFailure →
      Receive cfg route m size s (DnsEngine.finish (recordRtt s p route) p (.failed .ednsUnavailable))
  | notForServer (s : State) : m.header.qr = false → listening cfg s route = false →
      Receive cfg route m size s s
  | serverOversize (s : State) : m.header.qr = false → serverSizeOk cfg route m size = false →
      Receive cfg route m size s s
  | error (s : State) (code : Nat) (reply : Route) :
      m.header.qr = false → listening cfg s route = true → immediateError m = some code →
      serverSizeOk cfg route m size = true →
      ServerRoute cfg route reply →
      Receive cfg route m size s (enqueue s (serverOutput cfg reply m ⟨false, code, [], []⟩ []))
  | question (s : State) (reply : Route) :
      m.header.qr = false → listening cfg s route = true → immediateError m = none →
      serverSizeOk cfg route m size = true →
      s.asked.length < cfg.maxPending →
      ServerRoute cfg route reply →
      Receive cfg route m size s (keepQuestion cfg s reply m)
  | busy (s : State) (reply : Route) :
      m.header.qr = false → listening cfg s route = true → immediateError m = none →
      serverSizeOk cfg route m size = true →
      cfg.maxPending ≤ s.asked.length →
      ServerRoute cfg route reply →
      Receive cfg route m size s (enqueue s (serverOutput cfg reply m ⟨false, 2, [], []⟩ []))
  | busyUdpDrop (s : State) (l r : Endpoint) :
      route = .udp l r → m.header.qr = false → listening cfg s route = true →
      serverSizeOk cfg route m size = true → immediateError m = none →
      cfg.maxPending ≤ s.asked.length → Receive cfg route m size s s

/-! ## Scheduling and expiry (RFC 1035 section 7.1; RFC 7766 section 6) -/

/-- Only an idle connection can be closed by the normal timer. Work already
queued for TCP counts as outstanding, as does a pending server question.
Client idle connections close immediately unless keepalive was negotiated;
server idle timeout is reset only by complete messages/writes. -/
def outstanding (s : State) (c : Connection) : Bool :=
  s.asked.any (fun a => a.route == .tcp c.key) ||
  s.lookups.any (fun p => p.attempts.any fun a => a.route == .tcp c.key) ||
  s.output.any (Output.uses c.key)

/-- RFC 7766 section 6.2.3: only idle sessions reach the idle-close deadline. -/
def idleDue (cfg : Config) (s : State) (c : Connection) : Bool :=
  !outstanding s c &&
    c.activity + (if c.client then c.negotiatedIdle.getD 0
      else s.serverIdleOverride.getD cfg.serverIdle) ≤ s.now

/-- RFC 7766 sections 6.2.3-6.2.4: release idle sessions after serving work. -/
def closeIdle (cfg : Config) (s : State) : State :=
  let due := s.connections.filter (idleDue cfg s)
  due.foldl (fun acc c => enqueue (loseConnection acc c.key) (.close c.key)) s

/-- Application-held queries have finite lifetimes; expiry sends SERVFAIL
over the same still-open transport. It never sends after TCP EOF. -/
def expireAsked (cfg : Config) (s : State) : State :=
  let expired := s.asked.filter fun a => a.deadline ≤ s.now
  { s with
    asked := s.asked.filter (fun a => s.now < a.deadline)
    output := s.output ++ expired.filterMap fun a =>
      if connected s a.route then
        some (serverOutput cfg a.route a.query ⟨false, 2, [], []⟩ [])
      else none }

/-- Expire all requests on every tick, irrespective of incoming traffic.
Failed open attempts are removed so another connection attempt can proceed. -/
def advance (cfg : Config) (s : State) (elapsed : Nat) : State :=
  let timed := { s with now := s.now + elapsed }
  let expired := timed.lookups.filter fun p =>
    p.request.deadline ≤ timed.now || p.remaining == 0
  let timed := expired.foldl (fun acc p =>
    finish acc p (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted))) timed
  expireAsked cfg { timed with
    opening := timed.opening.filter fun (_, _, deadline) => timed.now < deadline }

/-- Whether there is a connection to reuse, or an outstanding open to wait
for. One connection per regular-query server is sufficient, and pipelining
means other outstanding queries are not a reason to open more connections. -/
def hasConnection (s : State) (e : Endpoint) : Bool :=
  s.connections.any fun c => c.client && c.remote == e

/-- RFC 7766 section 6.2.2: share a pending connection attempt to each server. -/
def hasOpening (s : State) (e : Endpoint) : Bool :=
  s.opening.any fun (_, r, _) => r == e

/-- RFC 7766 sections 5-6: request a real TCP connection with a bounded
establishment wait; connection failures consume the global work budget. -/
def startOpen (cfg : Config) (s : State) (p : Pending) (l e : Endpoint) : State :=
  enqueue { s with
    opening := s.opening ++ [(l, e, s.now + cfg.tcpWait)]
    lookups := s.lookups.map fun x =>
      if x.request.handle = p.request.handle then
        { x with remaining := x.remaining - 1 }
      else x } (.connect l e)

/-- A mandatory scheduling pass. A due request either sends, starts/waits
for TCP, or returns a justified resource error. There is no unconstrained
quiet transition for an overdue UDP retransmission. Other requests do not
wait for this one's answer (RFC 7766 section 6.2.1.1). -/
inductive ServiceOne (cfg : Config) (p : Pending) : State → State → Prop
  | absent (s : State) : p ∉ s.lookups → ServiceOne cfg p s s
  | early (s : State) : p ∈ s.lookups → s.now < p.next → ServiceOne cfg p s s
  | send (s : State) (e : Endpoint) (a : Attempt) (delay : Nat) :
      SendAllowed cfg s p e a delay →
      ServiceOne cfg p s (sentState cfg s p a e delay)
  /-- A send is possible but no draw is left: wait for `Input.entropy`. -/
  | awaitEntropy (s : State) :
      s.draws = [] → (∃ e a d, SendShape cfg s p e a d) → ServiceOne cfg p s s
  /-- The next draw collides with an in-flight ID or port (or names an
  unusable port) for every possible send: use it up unsent, so the next
  send takes the following draw (RFC 5452 section 9.2, FreshAttempt). -/
  | discardDraw (s : State) (d : Fin (2^16) × Fin (2^16) × Bytes)
      (rest : List (Fin (2^16) × Fin (2^16) × Bytes)) :
      s.draws = d :: rest → (∃ e a d', SendShape cfg s p e a d') →
      (¬ ∃ e a d', SendAllowed cfg s p e a d') →
      ServiceOne cfg p s { s with draws := rest }
  | open (s : State) (l e : Endpoint) :
      p ∈ s.lookups → p.next ≤ s.now → p.tcp = true → NextServer cfg p e →
      l ∈ cfg.sources → SameFamily l e → hasConnection s e = false →
      hasOpening s e = false → ServiceOne cfg p s (startOpen cfg s p l e)
  | waitingOpen (s : State) (e : Endpoint) :
      p ∈ s.lookups → p.next ≤ s.now → p.tcp = true → NextServer cfg p e →
      hasConnection s e = false → hasOpening s e = true → ServiceOne cfg p s s
  | exhaustedServers (s : State) : p ∈ s.lookups → p.next ≤ s.now →
      (¬ ∃ e, NextServer cfg p e) →
      ServiceOne cfg p s (finish s p (.failed .noServers))
  /-- Nothing can be sent, and for TCP no next server has a source
  address of its family to open from. -/
  | resourceFailure (s : State) : p ∈ s.lookups → p.next ≤ s.now →
      (¬ ∃ e a d, SendShape cfg s p e a d) →
      (p.tcp = false ∨ ¬ ∃ e l, NextServer cfg p e ∧ l ∈ cfg.sources ∧ SameFamily l e) →
      ServiceOne cfg p s (finish s p (.failed .exhausted))
  | busyConnection (s : State) (e : Endpoint) :
      p ∈ s.lookups → p.next ≤ s.now → p.tcp = true → NextServer cfg p e →
      hasConnection s e = true →
      (¬ ∃ a d, SendShape cfg s p e a d) →
      ServiceOne cfg p s (finish s p (.failed .exhausted))

/-- RFC 1035 section 7.1 and RFC 7766 section 6.2.1.1: independently service
every pending lookup on each scheduling pass. -/
inductive Service (cfg : Config) : List Pending → State → State → Prop
  | nil (s : State) : Service cfg [] s s
  | cons (p : Pending) (ps : List Pending) (s mid final : State) :
      ServiceOne cfg p s mid → Service cfg ps mid final → Service cfg (p :: ps) s final

/-- RFC 1034 section 5.3.1: the caller supplies its configured recursive
servers. RFC 1035 sections 4.2.1 and 4.2.2: "Messages sent using UDP user
server port 53 (decimal)" and "Messages sent over TCP connections use server
port 53 (decimal)": every server is on port 53 (`Dns.QueryAddressing`), so
no query goes to another port. No syntactic hostname restriction beyond DNS
label/name lengths.
Transfer operations have a separate API; all ordinary record types work. -/
def Lookup.Valid (s : State) (l : Lookup) : Prop :=
  Dns.Name.Valid l.question.qname ∧ l.servers ≠ [] ∧ l.servers.Nodup ∧
  (∀ e ∈ l.servers, Endpoint.Valid e ∧ Dns.QueryAddressing e) ∧
  l.question.qtype.val ≠ 251 ∧ l.question.qtype.val ≠ 252 ∧
  (∀ p ∈ s.lookups, p.request.handle ≠ l.handle)

/-- RFC 1035 section 7.1: initialize a fresh per-request clock/work context. -/
def beginLookup (cfg : Config) (s : State) (l : Lookup) : State :=
  { s with lookups := s.lookups ++
    [{ request := l, current := l.question, next := s.now, remaining := cfg.workLimit,
       tcp := l.tcpFirst, edns := l.edns != .off, udpSize := cfg.udpReceive }] }

/-- The standard service binds port 53 for both transports, while explicit
additional listener ports remain possible (RFC 1035 section 4.2). Source
endpoints are actual bound unicast endpoints supplied by UDP/TCP. -/
def Config.Valid (cfg : Config) : Prop :=
  (cfg.listeners ≠ [] → ∃ e ∈ cfg.listeners, e.port.val = 53) ∧
  (∀ e ∈ cfg.sources, Endpoint.Valid e ∧ e.addr ∈ cfg.unicastAddresses) ∧
  (∀ e ∈ cfg.listeners, Endpoint.Valid e)

/-- Start with an empty clock, queues and connection table. A primary may
start with no zones and install them through replaceZones. -/
def Initial (cfg : Config) (s : State) : Prop :=
  cfg.Valid ∧ s = ({} : State)

/-- RFC 1034 section 4.3.2: any complete query may be answered next, which
permits out-of-order completion. No application-provided arbitrary response
can bypass zone ownership, CNAME processing, negative SOAs or RRSet rules. -/
def answerQuestion (cfg : Config) (s : State) (a : Asked) : State :=
  let plan := match a.query.question with
    | [q] => primaryAuthorityPlan a.zones cfg.workLimit q
    | _ => ⟨false, 1, [], []⟩
  enqueue { s with asked := s.asked.filter fun x => x.handle != a.handle }
    (serverOutput cfg a.route a.query plan a.zones)

/-- A scheduling pass completes every admitted query using its zone snapshot.
The order is free; refusing to process any hard query is not a permitted
service step (RFC 7766 sections 6.2.1.1 and 7). -/
inductive AnswerAll (cfg : Config) : State → State → Prop
  | done (s : State) : s.asked = [] → AnswerAll cfg s s
  | answer (s final : State) (a : Asked) :
      a ∈ s.asked → connected s a.route = true → s.now < a.deadline →
      AnswerAll cfg (touch (answerQuestion cfg s a) a.route) final → AnswerAll cfg s final

/-- Inputs from driver, codec and application. send/answer are engine service
turns; a due send is also mandatory in the next tick's scheduling pass. -/
inductive Input where
  | lookup (request : Lookup)
  | message (route : Route) (message : Message) (octets : Nat)
  | malformed (route : Route) (failure : DecodeFailure)
  | partialRead (connection : Nat)
  | established (connection : Connection)
  | closed (connection : Nat)
  | connectFailed (localEndpoint remote : Endpoint)
  /-- Administrative abort for unusual conditions (RFC 7766 section 6.2.4),
  as distinct from the normal idle timer. -/
  | abortConnection (connection : Nat)
  | serverIdlePolicy (milliseconds : Nat)
  | answer (handle : Nat)
  | replaceZones (zones : List Zone)
  | reduceUdp (handle : Nat) (size : Fin (2^16))
  /-- RFC 5452 section 9.2: one draw from the driver's entropy source, a
  query ID, a UDP source port and a source address (`IdealEntropy`). -/
  | entropy (id port : Fin (2^16)) (addr : Bytes)
  | tick (elapsed : Nat)
  | drain
  deriving DecidableEq, Repr

/-- The addresses the engine queries from (`Config.sources`). -/
def Config.sourceAddresses (cfg : Config) : List Bytes := cfg.sources.map (·.addr)

/-- RFC 5452 section 9.2: the driver's entropy source is ideal. `weight
history id port addr` is the source's relative chance that its next draw is
`(id, port, addr)`, given every earlier input: lookups, messages, ticks and
all earlier draws. For every history the chance is the same positive count
for every ID in 0-65535, every usable port and every source address, and
zero for any other port or address. So each draw covers the full ID range,
the whole practicable port range (`UsablePort`) and every address the
resolver has, independent of incoming traffic and of earlier draws: no
observer predicts it better than a uniform guess. Conditioning on earlier
draws rules out a counter with a random start. `Drawn` makes every sent ID,
UDP port and UDP source address such a draw. In the protocol's terms this is
`Dns.UnpredictableQueryIdentity` for the IDs and ports and
`Dns.SourceAddressUnpredictableRecommended` for the addresses
(`RefinesForgeryResilience`). -/
def IdealEntropy (cfg : Config)
    (weight : List Input → Fin (2^16) → Fin (2^16) → Bytes → Nat) : Prop :=
  ∀ history, ∃ count, 0 < count ∧ ∀ id port addr,
    weight history id port addr =
      if UsablePort cfg port ∧ addr ∈ cfg.sourceAddresses then count else 0

/-- RFC 5452 section 9.2: every entropy input of the run `inputs` is a draw
the source `weight` can produce after the inputs before it. -/
def EntropyFrom (weight : List Input → Fin (2^16) → Fin (2^16) → Bytes → Nat)
    (inputs : List Input) : Prop :=
  ∀ i id port addr, inputs[i]? = some (.entropy id port addr) →
    0 < weight (inputs.take i) id port addr

/-- RFC 7766 section 6: establishment is confirmed by TCP, never fabricated
by a DNS message. An accepted server connection is independent of all others.
The driver uses fresh monotonically increasing keys across its lifetime. -/
def Establishment (cfg : Config) (s : State) (c : Connection) : Prop :=
  (∀ old ∈ s.connections, old.key ≠ c.key) ∧ c.activity = s.now ∧
  c.negotiatedIdle = none ∧
  (c.client = true ∧ (∃ t, (c.localEndpoint, c.remote, t) ∈ s.opening) ∨
    c.client = false ∧ c.localEndpoint ∈ cfg.listeners) ∧
  Endpoint.Valid c.localEndpoint ∧ Endpoint.Valid c.remote

/-- RFC 7766 section 6: a confirmed connection satisfies its pending open. -/
def established (s : State) (c : Connection) : State :=
  { s with
    connections := s.connections ++ [c]
    opening := s.opening.filter fun (l, r, _) => l != c.localEndpoint || r != c.remote }

/-- RFC 1034 sections 4-5, RFC 1035 section 7, RFC 6891 sections 6-7 and
RFC 7766 sections 5-8: the complete endpoint input/output transition relation.
All time changes run expiry and mandatory scheduling before idle closing. -/
inductive Transition (cfg : Config) : State → Input → Option Output → State → Prop
  | lookup (s : State) (l : Lookup) : l.Valid s → s.now < l.deadline → LookupRoom cfg s →
      Transition cfg s (.lookup l) none (beginLookup cfg s l)
  | expiredLookup (s : State) (l : Lookup) : l.Valid s → l.deadline ≤ s.now → LookupRoom cfg s →
      Transition cfg s (.lookup l) none (enqueue s (.result l.handle (.failed .timeout)))
  | badLookup (s : State) (l : Lookup) : (¬ l.Valid s) →
      (∀ p ∈ s.lookups, p.request.handle ≠ l.handle) → LookupRoom cfg s →
      Transition cfg s (.lookup l) none (enqueue s (.result l.handle (.failed .badRequest)))
  | duplicateHandle (s : State) (l : Lookup) :
      (∃ p ∈ s.lookups, p.request.handle = l.handle) →
      Transition cfg s (.lookup l) none s
  | busyLookup (s : State) (l : Lookup) :
      (∀ p ∈ s.lookups, p.request.handle ≠ l.handle) → (¬ LookupRoom cfg s) →
      Transition cfg s (.lookup l) (some (.result l.handle (.failed .busy))) s
  | receive (s final : State) (r : Route) (m : Message) (size : Nat) :
      connected s r = true → Receive cfg r m size (touch s r) final →
      Transition cfg s (.message r m size) none final
  | staleMessage (s : State) (r : Route) (m : Message) (size : Nat) : connected s r = false →
      Transition cfg s (.message r m size) none s
  | malformed (s : State) (r reply : Route) (f : DecodeFailure) (h : Header) :
      listening cfg s r = true → connected s r = true →
      f.header = some h → h.qr = false → ServerRoute cfg r reply →
      Transition cfg s (.malformed r f) none
        (enqueue (touch s r) (malformedOutput cfg reply f h))
  | malformedIgnored (s : State) (r : Route) (f : DecodeFailure) :
      (listening cfg s r = false ∨ connected s r = false ∨ f.header = none ∨
        ∃ h, f.header = some h ∧ h.qr = true) →
      Transition cfg s (.malformed r f) none s
  | malformedClassicIgnored (s : State) (r : Route) (f : DecodeFailure) :
      f.optPresent = false → Transition cfg s (.malformed r f) none s
  | partialRead (s : State) (key : Nat) : Transition cfg s (.partialRead key) none s
  | established (s : State) (c : Connection) : Establishment cfg s c →
      Transition cfg s (.established c) none (DnsEngine.established s c)
  | closed (s : State) (key : Nat) :
      Transition cfg s (.closed key) none (loseConnection s key)
  | connectFailed (s : State) (l r : Endpoint) :
      Transition cfg s (.connectFailed l r) none
        { s with opening := s.opening.filter fun (a, b, _) => a != l || b != r }
  | abortConnection (s : State) (key : Nat) :
      Transition cfg s (.abortConnection key) none
        (if s.connections.any (fun c => c.key == key) then
          enqueue (loseConnection s key) (.close key) else s)
  | serverIdlePolicy (s : State) (milliseconds : Nat) :
      Transition cfg s (.serverIdlePolicy milliseconds) none
        { s with serverIdleOverride := some milliseconds }
  | answer (s : State) (a : Asked) : a ∈ s.asked → connected s a.route = true →
      s.now < a.deadline →
      Transition cfg s (.answer a.handle) none (touch (answerQuestion cfg s a) a.route)
  | staleAnswer (s : State) (handle : Nat) :
      (¬ ∃ a ∈ s.asked, a.handle = handle ∧ connected s a.route = true ∧ s.now < a.deadline) →
      Transition cfg s (.answer handle) none s
  | replaceZones (s : State) (zs : List Zone) : ZonesValid zs →
      Transition cfg s (.replaceZones zs) none { s with zones := zs }
  /-- RFC 2181 section 5.4.1: "it should refuse to load the zones determined
  to be erroneous, and issue suitable diagnostics" (a requirement, RFC 2181
  section 3). The zones stay as they were and the diagnostic is the output
  (`Dns.ConflictingZoneLoad`). -/
  | rejectZones (s : State) (zs : List Zone) : (¬ ZonesValid zs) →
      Transition cfg s (.replaceZones zs)
        (some (.zonesRefused (zs.map fun z => (z.origin, z.rclass)))) s
  | reduceUdp (s : State) (p : Pending) (size : Fin (2^16)) :
      p ∈ s.lookups → p.edns = true → p.attempts ≠ [] → p.next ≤ s.now →
      512 ≤ size.val → size.val < p.udpSize.val →
      (size.val < 1280 → cfg.udpReceive.val < 1280 ∨ p.middleSizeTried = true) →
      Transition cfg s (.reduceUdp p.request.handle size) none
        { s with lookups := s.lookups.map fun x =>
          if x.request.handle = p.request.handle then
            { p with udpSize := size, remaining := p.remaining - 1 }
          else x }
  | entropy (s : State) (id port : Fin (2^16)) (addr : Bytes) :
      Transition cfg s (.entropy id port addr) none
        { s with draws := s.draws ++ [(id, port, addr)] }
  | tick (s mid final : State) (elapsed : Nat) :
      Service cfg (advance cfg s elapsed).lookups (advance cfg s elapsed) mid →
      AnswerAll cfg mid final →
      Transition cfg s (.tick elapsed) none (closeIdle cfg final)
  | drain (s : State) (o : Output) (rest : List Output) : s.output = o :: rest →
      Transition cfg s .drain (some o) { s with output := rest }
  | drainEmpty (s : State) : s.output = [] → Transition cfg s .drain none s

/-- Earliest mandatory driver wake. Waiting for TCP establishment uses the
open deadline rather than a busy loop. A nonempty output queue is ready now.
The driver must service wakes and drain outputs to obtain wire liveness. -/
def wake (cfg : Config) (s : State) : Option Nat :=
  let lookupTimes := s.lookups.map fun p =>
    let openTimes := s.opening.filterMap fun (_, r, t) =>
      if NextServer cfg p r then some t else none
    let due := if p.tcp && !openTimes.isEmpty then openTimes.foldl min p.request.deadline
      else p.next
    min p.request.deadline due
  let questionTimes := s.asked.map (fun _ => s.now)
  let idleTimes := (s.connections.filter fun c => !outstanding s c).map fun c =>
    c.activity + (if c.client then c.negotiatedIdle.getD 0
      else s.serverIdleOverride.getD cfg.serverIdle)
  let all := lookupTimes ++ questionTimes ++ idleTimes
  if !s.output.isEmpty then some s.now else
    match all with
    | [] => none
    | t :: rest => some (rest.foldl min t)

/-! ## Executable boundary cases

These examples exercise RFC 1034 sections 3.6.2 and 4.3.2-4.3.3,
RFC 2181 sections 4-10, RFC 2308 section 3, RFC 6891 section 6 and
RFC 7766 sections 6-8. They are checked by the standalone lake build.
-/

section Examples

private def apex : Name := [[101]]
private def host : Name := [[104], [101]]
private def aliasName : Name := [[97], [101]]
private def middle : Name := [[109], [101]]
private def child : Name := [[99], [101]]
private def addr (n : Name) : RR := ⟨n, 1, 1, 120, .a 1⟩
private def aliasRecord (a b : Name) : RR := ⟨a, 5, 1, 60, .cname b⟩
private def exampleSoa : RR := ⟨apex, 6, 1, 3600, .soa host host 1 60 30 3600 90⟩
private def exampleZone : Zone :=
  ⟨apex, 1, host, [exampleSoa, ⟨apex, 2, 1, 60, .ns host⟩, addr host,
    aliasRecord aliasName middle, aliasRecord middle host]⟩

/-- RFC 2874 section 3.1.1: a partially filled A6 suffix is accepted at
load only when its leading pad bits are zero. -/
example : A6PadsOnLoad ⟨[], 38, 1, 60, .fields [127, 1] [[]] []⟩ ∧
    ¬ A6PadsOnLoad ⟨[], 38, 1, 60, .fields [127, 255] [[]] []⟩ := by
  constructor
  · intro _ _ plen address names tail eq _
    have fields := RData.fields.inj eq
    have parts := List.cons.inj fields.1
    rcases parts with ⟨hplen, haddress⟩
    subst plen
    subst address
    decide
  · intro h
    have impossible := h rfl rfl 127 [255] [[]] [] rfl (by decide)
    exact (by decide : ¬ ((255 : UInt8).toNat < 2)) impossible

/-- Two aliases, rather than an artificial single-alias limit. -/
example : (authorityPlan [exampleZone] 16 ⟨aliasName, 1, 1⟩).answer =
    [aliasRecord aliasName middle, aliasRecord middle host, addr host] := by decide

/-- Asking for CNAME returns that record without looking up its target. -/
example : (authorityPlan [exampleZone] 16 ⟨aliasName, 5, 1⟩).answer =
    [aliasRecord aliasName middle] := by decide

/-- Authoritative NODATA carries the zone's SOA and the negative TTL cap. -/
example : let p := authorityPlan [exampleZone] 16 ⟨host, 28, 1⟩
    p.aa = true ∧ p.rcode = 0 ∧ p.answer = [] ∧
    p.authority.map (fun r => r.ttlRaw.val) = [90] := by decide

/-- A name below a cut gets a referral; glue is not authoritative data. -/
example : let z := { exampleZone with records := exampleZone.records ++
      [⟨child, 2, 1, 60, .ns child⟩, addr child] }
    let p := authorityPlan [z] 16 ⟨child, 1, 1⟩
    p.aa = false ∧ p.answer = [] ∧ p.authority.map (fun r => r.type.val) = [2] := by decide

/-- Explicitly loaded child authority wins over the parent delegation. -/
example : let parent := { exampleZone with records := exampleZone.records ++
      [⟨child, 2, 1, 60, .ns child⟩] }
    let subzone : Zone := ⟨child, 1, child, [addr child]⟩
    let p := authorityPlan [parent, subzone] 16 ⟨child, 1, 1⟩
    p.aa = true ∧ p.answer = [addr child] := by decide

/-- A CNAME may lead into a delegation. AA still covers that original
authoritative alias, while the selected delegation NS remains required. -/
example : let z := { exampleZone with records := exampleZone.records ++
      [⟨child, 2, 1, 60, .ns child⟩, aliasRecord [[100], [101]] child] }
    let p := authorityPlan [z] 16 ⟨[[100], [101]], 1, 1⟩
    p.aa = true ∧ p.rcode = 0 ∧ p.answer = [aliasRecord [[100], [101]] child] ∧
    p.authority = [⟨child, 2, 1, 60, .ns child⟩] := by decide

/-- A CNAME ending at a name without the requested type needs the terminal
zone's negative SOA with its capped TTL, rather than optional authority. -/
example : let p := authorityPlan [exampleZone] 16 ⟨aliasName, 28, 1⟩
    p.aa = true ∧ p.rcode = 0 ∧
    p.answer = [aliasRecord aliasName middle, aliasRecord middle host] ∧
    p.authority = [{ exampleSoa with ttlRaw := 90 }] := by decide

/-- Empty nonterminals suppress a higher wildcard and mean NODATA, not NXDOMAIN. -/
example : let z := { exampleZone with records := exampleZone.records ++
      [addr ([42] :: apex), addr ([[120]] ++ child)] }
    let p := authorityPlan [z] 16 ⟨child, 1, 1⟩
    p.rcode = 0 ∧ p.answer = [] ∧ p.authority.length = 1 := by decide

/-- An existing intermediate node blocks wildcard synthesis farther below. -/
example : let z := { exampleZone with records := exampleZone.records ++
      [addr ([42] :: apex), addr child] }
    (authorityPlan [z] 16 ⟨[[120]] ++ child, 1, 1⟩).rcode = 3 := by decide

/-- Synthesized data uses the query's owner name, preserving the question. -/
example : let z := { exampleZone with records := exampleZone.records ++ [addr ([42] :: apex)] }
    (authorityPlan [z] 16 ⟨child, 1, 1⟩).answer = [addr child] := by decide

/-- A target outside served zones is not falsely declared nonexistent. -/
example : let z := { exampleZone with records := exampleZone.records ++
      [aliasRecord child [[111]]] }
    let p := authorityPlan [z] 16 ⟨child, 1, 1⟩
    p.rcode = 0 ∧ p.answer = [aliasRecord child [[111]]] ∧ p.authority = [] := by decide

/-- DNS labels are octets; ASCII folding does not modify high-bit bytes. -/
example : sameName [[65, 255]] [[97, 255]] = true ∧
    sameName [[65, 255]] [[97, 254]] = false := by decide

/-- The high bit means TTL zero, and a mixed authoritative set uses its minimum. -/
example : let high := { addr host with ttlRaw := 2^31 }
    high.ttl = 0 ∧
    (normalize (2^31-1) [addr host, { addr host with rdata := .a 2, ttlRaw := 30 }]).map
      (fun r => r.ttlRaw.val) = [30, 30] := by decide

/-- Loop history from an earlier packet still detects a returning alias. -/
example : chase [aliasRecord middle aliasName] 1 1 8 middle [aliasName] [] = .loop := by decide

/-- Alias-only answers return a new canonical question rather than NODATA. -/
example : chase [aliasRecord aliasName middle] 1 1 8 aliasName [] [] =
    .missing middle [aliasName] [aliasRecord aliasName middle] := by decide

/-- Both reverse namespaces are built from the least significant part first. -/
example : reverseName (.v4 16909060) =
    [[52], [51], [50], [49], [105,110,45,97,100,100,114], [97,114,112,97]] ∧
    (reverseName (.v6 1)).take 2 = [[49], [48]] := by decide

private def client : Endpoint := ⟨[0,0,0,1], 53000⟩
private def server : Endpoint := ⟨[0,0,0,2], 53⟩
private def exampleConfig : Config :=
  { listeners := [server], sources := [client], unicastAddresses := [client.addr, server.addr] }
private def question : Question := ⟨host, 1, 1⟩
private def attempt : Attempt := ⟨.tcp 7, 42, question, queryOpt 4096 true, 0⟩
private def request : Lookup := ⟨1, question, [server], 100, true, .optional⟩
private def pending : Pending :=
  { request := request, current := question, attempts := [attempt], next := 50,
    remaining := 8, tcp := true, edns := true, udpSize := 4096 }
private def reply : Message :=
  ⟨⟨42, true, 0, false, false, true, true, 0, 0⟩, [question], [addr host], [],
    [.opt ⟨4096, 0, 0, false, 0, []⟩]⟩

/-- Responses are completed by transaction rather than outstanding-list order. -/
example : let earlier := { pending with
      request := { request with handle := 2 }
      attempts := [{ attempt with id := 41 }] }
    let s : State := { lookups := [earlier, pending] }
    (finish s pending (.data [addr host] [])).lookups = [earlier] ∧
    (finish s pending (.data [addr host] [])).output = [.result 1 (.data [addr host] [])] := by decide

/-- Reusing a still-in-flight ID on the same TCP connection is impossible. -/
example : ¬ FreshAttempt { lookups := [pending] } pending attempt := by
  intro h
  exact h.1 pending (by simp) attempt (by simp [pending]) rfl rfl

/-- RFC 5452 section 9.2: usable query ports are 53 and 1024-65535, less
the ports the platform excludes. -/
example : UsablePort exampleConfig 53 ∧ UsablePort exampleConfig 65535 ∧
    ¬ UsablePort exampleConfig 1023 ∧ ¬ UsablePort exampleConfig 0 ∧
    ¬ UsablePort { exampleConfig with excludedPorts := [5353] } 5353 := by decide

/-- Excluding every port above 1023 leaves only port 53, which breaks the
rule on a platform where port 2000 is free; excluding a port another
service holds keeps it. -/
example (cfg : Config)
    (above : cfg.excludedPorts = (List.range 64512).map fun n => Fin.ofNat (2^16) (n + 1024)) :
    ¬ PortExclusionsUnavailable cfg (fun port => port.val ≠ 2000) ∧
    PortExclusionsUnavailable { exampleConfig with excludedPorts := [5353] }
      (fun port => port.val = 5353) := by
  constructor
  · intro h
    have mem : (⟨2000, by omega⟩ : Fin (2^16)) ∈ cfg.excludedPorts := by
      rw [above]
      exact List.mem_map.mpr ⟨976, List.mem_range.mpr (by omega), Fin.ext (by decide)⟩
    exact h _ mem rfl
  · intro port mem
    simp at mem
    subst mem
    rfl

/-- A uniform source over every ID, usable port and source address is ideal. -/
example : IdealEntropy exampleConfig
    (fun _ _ port addr =>
      if UsablePort exampleConfig port ∧ addr ∈ exampleConfig.sourceAddresses then 1 else 0) :=
  fun _ => ⟨1, by decide, fun _ _ _ => rfl⟩

/-- A source that always draws ID 0 and port 53 is not ideal. -/
example : ¬ IdealEntropy exampleConfig
    (fun _ id port _ => if id = 0 ∧ port = 53 then 1 else 0) := by
  intro h
  obtain ⟨count, positive, equal⟩ := h []
  have other := equal 1 53 client.addr
  dsimp only at other
  rw [ite_eq_right (by decide), ite_eq_left (by decide)] at other
  omega

/-- A counter with a random start is not ideal: given the earlier draw
`(7, 1024)`, it puts all its weight on ID 8. -/
example : ¬ IdealEntropy exampleConfig
    (fun history id port _ =>
      if history = [.entropy 7 1024 client.addr] then (if id = 8 ∧ port = 1024 then 1 else 0)
      else 1) := by
  intro h
  obtain ⟨count, positive, equal⟩ := h [.entropy 7 1024 client.addr]
  have other := equal 9 1024 client.addr
  dsimp only at other
  rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left (by decide)] at other
  omega

/-- RFC 5452 section 9.2: a source that always draws the first of two source
addresses is not ideal. -/
example : ¬ IdealEntropy { exampleConfig with sources := [client, ⟨[0,0,0,9], 53000⟩] }
    (fun _ _ port addr =>
      if UsablePort exampleConfig port ∧ addr = client.addr then 1 else 0) := by
  intro h
  obtain ⟨count, positive, equal⟩ := h []
  have other := equal 1 53 [0,0,0,9]
  dsimp only at other
  rw [ite_eq_right (by decide), ite_eq_left (by decide)] at other
  omega

/-- With no draw left, nothing may be sent. -/
example (e : Endpoint) (a : Attempt) (d : Nat) :
    ¬ SendAllowed exampleConfig { lookups := [pending] } pending e a d := by
  rintro ⟨_, port, addr, rest, h, _⟩
  simp at h

/-- The sent ID is the draw's ID; a UDP source port and address are the
draw's. -/
example : Drawn { draws := [(42, 9, client.addr)] } attempt ∧
    Drawn { draws := [(42, 40000, client.addr)] }
      { attempt with route := .udp ⟨client.addr, 40000⟩ server } :=
  ⟨⟨9, client.addr, [], rfl, trivial⟩, ⟨40000, client.addr, [], rfl, rfl, rfl⟩⟩

/-- An ID other than the draw's cannot be sent, nor a UDP port or source
address other than the draw's. -/
example : ¬ Drawn { draws := [(7, 9, client.addr)] } attempt ∧
    ¬ Drawn { draws := [(42, 40000, client.addr)] }
      { attempt with route := .udp ⟨client.addr, 40001⟩ server } ∧
    ¬ Drawn { draws := [(42, 40000, [0,0,0,9])] }
      { attempt with route := .udp ⟨client.addr, 40000⟩ server } := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨port, addr, rest, h, _⟩
    simp only [List.cons.injEq, Prod.mk.injEq] at h
    exact absurd h.1.1 (by decide)
  · rintro ⟨port, addr, rest, h, same⟩
    simp only [List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨_, drawn, _⟩, _⟩ := h
    subst drawn
    have ports : (40001 : Fin (2^16)) = 40000 := same.1
    exact absurd ports (by decide)
  · rintro ⟨port, addr, rest, h, same⟩
    simp only [List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨_, _, drawn⟩, _⟩ := h
    subst drawn
    have addrs : client.addr = [0,0,0,9] := same.2
    exact absurd addrs (by decide)

/-- RFC 5452 section 9.2: a second transmission of one lookup cannot leave
from the source port its first transmission still holds. -/
example : let first : Attempt := { attempt with route := .udp ⟨client.addr, 40000⟩ server }
    let p := { pending with tcp := false, attempts := [first] }
    ¬ FreshAttempt { lookups := [p] } p
      { first with id := 43, route := .udp ⟨client.addr, 40000⟩ ⟨[0,0,0,3], 53⟩ } := by
  intro first p h
  exact h.2 p (by simp) first (by simp [p]) _ _ _ _ rfl rfl rfl

/-- Exhausting UDP's allowance leaves the independent TCP fallback allowance. -/
example : let used := List.replicate exampleConfig.retryLimit (server, false)
    eligibleServers exampleConfig { pending with tcp := false, sentTo := used } = [] ∧
    eligibleServers exampleConfig { pending with tcp := true, sentTo := used } = [server] := by decide

/-- Reconnecting cannot reset a server's retry count. -/
example : let p := { pending with sentTo := [(server, true)] }
    let s : State := { lookups := [p] }
    (loseConnection s 7).lookups.map (·.sentTo) = [[(server, true)]] := by decide

/-- A server removed by retry limits cannot trap a new round indefinitely. -/
example : let other : Endpoint := ⟨[0,0,0,3], 53⟩
    let p := { pending with
      request := { request with servers := [server, other] }
      sentTo := List.replicate exampleConfig.retryLimit (other, true)
      round := [server] }
    NextServer exampleConfig p server := by
  unfold NextServer
  decide

/-- RFC 5452 sections 4.2 and 9.1: a TCP response with no question matches no
query; with the question it matches by connection, ID and question. -/
example : ¬ Matches attempt (.tcp 7) { reply with question := [] } ∧
    Matches attempt (.tcp 7) reply := by
  refine ⟨fun h => ?_, rfl, rfl, rfl, rfl, question, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, _, q, hq, _⟩ := h
  cases hq

/-- An otherwise identical response on another connection cannot match. -/
example : ¬ Matches attempt (.tcp 8) reply := by
  simp [Matches, attempt]

/-- TC at the full TCP framing limit is a terminal size failure, not an
unbounded loop retrying the same inadequate capacity. -/
example : classify exampleConfig 0 pending { reply with header := { reply.header with tc := true } } =
    .finish (.failed .truncated) := by decide

/-- Legacy UDP TC initiates TCP; no partial answer reaches the caller. -/
example : classify exampleConfig 0 { pending with tcp := false }
    { reply with header := { reply.header with tc := true } } = .tcp := by decide

/-- EDNS extended RCODE is not mistaken for NOERROR by looking only at the header. -/
example : immediateError { queryMessage attempt with
      additional := [.opt ⟨4096, 0, 1, false, 0, []⟩] } = some 16 ∧
    (responseMessage exampleConfig (queryMessage attempt) ⟨false, 16, [], []⟩).rcode = 16 := by decide

/-- Unknown flags and options do not change the base response; an OPT is
never added to a legacy query. Sub-512 payload offers read as 512. -/
example : responseOpt exampleConfig (some ⟨128, 0, 0, false, 7, [⟨100, [255]⟩]⟩) 0 =
      responseOpt exampleConfig (some ⟨512, 0, 0, false, 0, []⟩) 0 ∧
    responseOpt exampleConfig none 0 = [] ∧
    Dns.Opt.payloadSize ⟨128, 0, 0, false, 0, []⟩ = 512 := by decide

/-- EOF cancels queued replies and held queries on exactly that connection. -/
example : let asked : Asked := ⟨0, .tcp 7, queryMessage attempt, [], 100⟩
    let o : Output := .respond (.tcp 7) (.query (queryMessage attempt)) reply 65535 []
    let s : State := { asked := [asked], output := [o] }
    (loseConnection s 7).asked = [] ∧ (loseConnection s 7).output = [] := by decide

/-- Expiry removes queued transmissions instead of sending after timeout. -/
example : let s : State := { lookups := [pending], output := [.query (.tcp 7) (queryMessage attempt)] }
    (advance exampleConfig s 100).lookups = [] ∧
    (advance exampleConfig s 100).output = [.result 1 (.failed .timeout)] := by decide

/-- A legal unicast listener cannot arbitrarily switch its reply address. -/
example : ¬ ServerRoute exampleConfig (.udp server client)
    (.udp ⟨client.addr, 53⟩ client) := by
  unfold ServerRoute
  decide

end Examples

/-! ## RFC examples

RFC 1034 section 6.1 supplies these owner RRSets and zone cuts. The
checks below exercise every standard-query example in sections 6.2.1-6.2.8
against the authoritative planner. Cache-only variants and the iterative
resolver walkthrough of section 6.3 are outside this non-caching stub.
RFC 2308 section 3 supersedes the empty negative authority in the older
NODATA example: the current answer must include the SOA.
-/

section RfcExamples
set_option maxRecDepth 8192

private def domain (labels : List String) : Name := labels.map Dns.asciiLabel
private def nic := domain ["SRI-NIC", "ARPA"]
private def cisi := domain ["C", "ISI", "EDU"]
private def aisi := domain ["A", "ISI", "EDU"]
private def usc := domain ["USC-ISIC", "ARPA"]
private def isi := domain ["ISI", "EDU"]
private def mil := domain ["MIL"]
private def rfcAddress (owner : Name) (value : Fin (2^32)) (ttl : Fin (2^32) := 86400) : RR :=
  ⟨owner, 1, 1, ttl, .a value⟩
private def rfcNs (owner target : Name) (ttl : Fin (2^32) := 86400) : RR :=
  ⟨owner, 2, 1, ttl, .ns target⟩
private def nicAddresses : List RR :=
  [rfcAddress nic 0x1a000049, rfcAddress nic 0x0a000033]
private def nicMail : RR := ⟨nic, 15, 1, 86400, .mx 0 nic⟩
private def nicInfo : RR :=
  ⟨nic, 13, 1, 86400, .hinfo (Dns.asciiLabel "DEC-2060") (Dns.asciiLabel "TOPS20")⟩
private def uscAlias : RR := ⟨usc, 5, 1, 86400, .cname cisi⟩
private def rootSoa : RR :=
  ⟨[], 6, 1, 86400, .soa nic (domain ["HOSTMASTER", "SRI-NIC", "ARPA"])
    870611 1800 300 604800 86400⟩
private def milServers : List RR := [rfcNs mil nic, rfcNs mil aisi]
private def rfcRoot : Zone := ⟨[], 1, nic,
  [rootSoa, rfcNs [] aisi, rfcNs [] cisi, rfcNs [] nic] ++ milServers ++
  [rfcNs (domain ["EDU"]) nic, rfcNs (domain ["EDU"]) cisi] ++ nicAddresses ++
  [nicMail, nicInfo, uscAlias, rfcAddress aisi 0x1a030067, rfcAddress cisi 0x0a000034]⟩

example : ZoneAvailableOnTwoServers
    (fun (server : Nat) origin cls => server ∈ [0, 1] ∧ origin = rfcRoot.origin ∧ cls = 1)
    rfcRoot := ⟨0, 1, by decide, by decide, by decide⟩

example : ¬ ZoneAvailableOnTwoServers (fun (server : Nat) _ _ => server = 0) rfcRoot := by
  rintro ⟨first, second, distinct, rfl, rfl⟩
  exact distinct rfl

/-- RFC 1034 section 6.2.1: both authoritative SRI-NIC addresses. -/
example : authorityPlan [rfcRoot] 128 ⟨nic, 1, 1⟩ =
    ⟨true, 0, nicAddresses, []⟩ := by decide

/-- RFC 1034 section 6.2.2: ANY returns A, MX and HINFO together. -/
example : authorityPlan [rfcRoot] 128 ⟨nic, 255, 1⟩ =
    ⟨true, 0, nicAddresses ++ [nicMail, nicInfo], []⟩ := by decide

/-- RFC 1034 section 6.2.3: MX answer and both locally available addresses. -/
example : authorityPlan [rfcRoot] 128 ⟨nic, 15, 1⟩ = ⟨true, 0, [nicMail], []⟩ ∧
    localAddresses [rfcRoot] nic 1 = nicAddresses := by decide

/-- RFC 1034 section 6.2.4, updated by RFC 2308 section 3: NODATA, not NXDOMAIN. -/
example : authorityPlan [rfcRoot] 128 ⟨nic, 2, 1⟩ =
    ⟨true, 0, [], [rootSoa]⟩ := by decide

/-- RFC 1034 section 6.2.5: the misspelling SIR-NIC is NXDOMAIN with root SOA. -/
example : authorityPlan [rfcRoot] 128 ⟨domain ["SIR-NIC", "ARPA"], 1, 1⟩ =
    ⟨true, 3, [], [rootSoa]⟩ := by decide

/-- RFC 1034 section 6.2.6: BRL.MIL is a referral with both MIL servers. -/
example : authorityPlan [rfcRoot] 128 ⟨domain ["BRL", "MIL"], 1, 1⟩ =
    ⟨false, 0, [], milServers⟩ ∧
    localAddresses [rfcRoot] aisi 1 = [rfcAddress aisi 0x1a030067] := by decide

private def isiAddress : RR := rfcAddress cisi 0x0a000034
private def isiZone : Zone := ⟨isi, 1, aisi,
  [⟨isi, 6, 1, 86400, .soa aisi aisi 1 1800 300 604800 86400⟩,
   rfcNs isi aisi, isiAddress]⟩
private def isiServers : List RR :=
  [rfcNs isi (domain ["VAXA", "ISI", "EDU"]) 172800,
   rfcNs isi aisi 172800, rfcNs isi (domain ["VENERA", "ISI", "EDU"]) 172800]
private def isiGlueData : List (Name × Fin (2^32)) :=
  [(domain ["VAXA", "ISI", "EDU"], 0x0a02001b),
   (domain ["VAXA", "ISI", "EDU"], 0x80090021),
   (domain ["VENERA", "ISI", "EDU"], 0x0a010034),
   (domain ["VENERA", "ISI", "EDU"], 0x80090020),
   (aisi, 0x1a030067)]
private def isiGlue : List RR :=
  isiGlueData.map fun (name, address) => rfcAddress name address 172800
private def eduZone : Zone := ⟨domain ["EDU"], 1, nic,
  [⟨domain ["EDU"], 6, 1, 86400, .soa nic nic 870729 1800 300 604800 86400⟩,
   rfcNs (domain ["EDU"]) nic, rfcNs (domain ["EDU"]) cisi] ++ isiServers ++ isiGlue⟩

/-- RFC 1034 section 6.2.7: complete alias answer with local target authority,
or an authoritative alias followed by the ISI delegation when only EDU is held. -/
example : authorityPlan [rfcRoot, isiZone] 128 ⟨usc, 1, 1⟩ =
    ⟨true, 0, [uscAlias, isiAddress], []⟩ ∧
    authorityPlan [rfcRoot, eduZone] 128 ⟨usc, 1, 1⟩ =
    ⟨true, 0, [uscAlias], isiServers⟩ := by decide

/-- RFC 1034 sections 6.1 and 6.2.7: the response output supplies all five
EDU glue addresses to additional processing, with their exact 172800 TTLs.
Both primary zones hold A.ISI.EDU glue. The engine chooses the first source,
so this fixture puts EDU first to select the copy used in the RFC reply. -/
example :
    let cfg : Config := { listeners := [], sources := [], unicastAddresses := [] }
    let query : Message :=
      ⟨⟨42, false, 0, false, false, false, false, 0, 0⟩, [⟨usc, 1, 1⟩], [], [], []⟩
    let plan := authorityPlan [eduZone, rfcRoot] 128 ⟨usc, 1, 1⟩
    serverOutput cfg (.tcp 7) query plan [eduZone, rfcRoot] =
      .respond (.tcp 7) (.query query)
        ⟨⟨42, true, 0, true, false, false, false, 0, 0⟩,
          query.question, [uscAlias], isiServers, []⟩ 65535
        ([rfcAddress (domain ["VAXA", "ISI", "EDU"]) 0x0a02001b 172800,
          rfcAddress (domain ["VAXA", "ISI", "EDU"]) 0x80090021 172800,
          rfcAddress (domain ["VENERA", "ISI", "EDU"]) 0x0a010034 172800,
          rfcAddress (domain ["VENERA", "ISI", "EDU"]) 0x80090020 172800,
          rfcAddress aisi 0x1a030067 172800] ++
          nicAddresses ++ [rfcAddress cisi 0x0a000034]) := by decide

private def protocolIsiGlue : List Dns.RR :=
  isiGlueData.map fun (name, address) => ⟨name, 1, 1, 172800, .a address⟩
private def protocolReferral : Dns.Message :=
  ⟨⟨42, true, 0, true, false, false, false, 0, 0⟩, [⟨usc, 1, 1⟩],
    [⟨usc, 5, 1, 86400, .cname cisi⟩],
    [⟨isi, 2, 1, 172800, .ns (domain ["VAXA", "ISI", "EDU"])⟩,
     ⟨isi, 2, 1, 172800, .ns aisi⟩,
     ⟨isi, 2, 1, 172800, .ns (domain ["VENERA", "ISI", "EDU"])⟩],
    protocolIsiGlue.map Dns.AdditionalRecord.rr⟩

/-- RFC 3596 section 3: all five relevant local A records appear in the
additional section of the untruncated CNAME-referral reply. No AAAA records
are held in this RFC 1034 fixture. -/
example : protocolReferral.additionalRRs = protocolIsiGlue ∧
    Dns.AdditionalAddresses protocolIsiGlue protocolReferral := by
  constructor
  · decide
  · intro r hr n six target a ha names cls address
    simp only [protocolIsiGlue, isiGlueData, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at ha
    refine ⟨a, ?_, ?_⟩
    · rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
    · simp [Dns.SameRR, Dns.SameRRSet, Dns.Name.Equiv]

/-- RFC 1034 section 6.2.8: the section's CNAME query does not chase its target. -/
example : authorityPlan [rfcRoot, isiZone] 128 ⟨usc, 5, 1⟩ =
    ⟨true, 0, [uscAlias], []⟩ := by decide

/-- RFC 3596 section 2.5: the published IPv6 reverse lookup example. -/
example : reverseQuestion (.v6 0x432100000001000200030004056789ab) =
    ⟨domain ["b", "a", "9", "8", "7", "6", "5", "0", "4", "0", "0", "0",
      "3", "0", "0", "0", "2", "0", "0", "0", "1", "0", "0", "0",
      "0", "0", "0", "0", "1", "2", "3", "4", "ip6", "arpa"], 12, 1⟩ := by decide

private def rfcConfig : Config := { listeners := [], sources := [], unicastAddresses := [] }
private def xx := domain ["XX"]
private def ns1 := domain ["NS1", "XX"]
private def ns2 := domain ["NS2", "XX"]
private def negativeQuestion : Question := ⟨domain ["AN", "EXAMPLE"], 1, 1⟩
private def negativePending : Pending :=
  { request := ⟨1, negativeQuestion, [], 10000, false, .off⟩,
    current := negativeQuestion, next := 0, remaining := 128,
    tcp := false, edns := false, udpSize := 512 }
private def negativeAlias : RR :=
  ⟨negativeQuestion.qname, 5, 1, 60, .cname (domain ["TRIPPLE", "XX"])⟩
private def xxSoa : RR :=
  ⟨xx, 6, 1, 60, .soa ns1 (domain ["HOSTMASTER", "NS1", "XX"]) 1 1 1 1 60⟩
private def xxServers := [rfcNs xx ns1 60, rfcNs xx ns2 60]
private def negativeAdditional : List AdditionalRecord :=
  [.rr (rfcAddress ns1 0x7f000002 60), .rr (rfcAddress ns2 0x7f000003 60)]
private def negativeReply (code : Fin 16) (answers authority : List RR)
    (additional : List AdditionalRecord) : Message :=
  ⟨⟨0, true, 0, false, false, false, false, 0, code⟩,
    [negativeQuestion], answers, authority, additional⟩

/-- RFC 2308 section 2.1: all four NXDOMAIN layouts remain name errors,
including NS authority and a CNAME that names an existing alias. -/
example : ([negativeReply 3 [negativeAlias] ([xxSoa] ++ xxServers) negativeAdditional,
      negativeReply 3 [negativeAlias] [xxSoa] [],
      negativeReply 3 [negativeAlias] [] [],
      negativeReply 3 [negativeAlias] xxServers negativeAdditional].map
      (classify rfcConfig 0 negativePending)) =
    List.replicate 4 (.finish (.failed .nameError)) := by decide

/-- RFC 2308 section 2.1: the comparison referral is not a name error.
A stub cannot iterate it and treats the configured server as failing. -/
example : classify rfcConfig 0 negativePending
    (negativeReply 0 [negativeAlias] xxServers negativeAdditional) = .serverFault := by decide

/-- RFC 2308 section 2.2: all three NODATA layouts and the comparison referral.
The example leaves SOA timing fields unspecified; those fields are fixed above. -/
example : let q : Question := ⟨domain ["ANOTHER", "EXAMPLE"], 1, 1⟩
    let p := { negativePending with current := q, request := { negativePending.request with question := q } }
    let soa := { xxSoa with name := domain ["EXAMPLE"] }
    let servers := xxServers.map fun r => { r with name := domain ["EXAMPLE"] }
    ([negativeReply 0 [] ([soa] ++ servers) negativeAdditional,
      negativeReply 0 [] [soa] [], negativeReply 0 [] [] [],
      negativeReply 0 [] servers negativeAdditional].map
      fun m => classify rfcConfig 0 p { m with question := [q] }) =
    [.finish (.failed .noData), .finish (.failed .noData),
     .finish (.failed .noData), .serverFault] := by decide

private def namedQuery : Message :=
  ⟨⟨42, false, 0, false, false, false, false, 0, 0⟩, [⟨nic, 1, 1⟩], [], [], []⟩
private def namedRoute : Route := .udp ⟨[127, 0, 0, 1], 53⟩ ⟨[127, 0, 0, 2], 53000⟩
private def namedAsked : Asked := ⟨0, namedRoute, namedQuery, [rfcRoot], 1000⟩
private def namedBefore : State := { asked := [namedAsked] }
private def namedAfter : State := answerQuestion rfcConfig namedBefore namedAsked

/-- A named RFC 1034 section 6.2.1 answer step satisfies the relation and
queues the expected authoritative response with both addresses. -/
example : Transition rfcConfig namedBefore (.answer 0) none namedAfter ∧
    namedAfter.output = [.respond namedRoute (.query namedQuery)
      ⟨⟨42, true, 0, true, false, false, false, 0, 0⟩,
        namedQuery.question, nicAddresses, [], []⟩ 512 (availableAddresses [rfcRoot])] := by
  constructor
  · exact Transition.answer namedBefore namedAsked (by decide) (by decide) (by decide)
  · decide

/-- A bad run cannot drain a name-error result after answering that query. -/
example (final : State) : ¬ Transition rfcConfig namedAfter .drain
    (some (.result 0 (.failed .nameError))) final := by
  intro h
  cases h with
  | drain _ _ eq =>
    have head := congrArg List.head? eq
    exact (by decide : namedAfter.output.head? ≠ some (.result 0 (.failed .nameError))) head

end RfcExamples


/-! ## Interface

The engine as a Rust implementation presents it, and the host that joins it
to the wire. This section adds no rule: it states in Lean the boundary the
INTERFACE prose above describes, using the definitions above and the
protocol's.

* The engine: `Engine.start` is `Engine::new(config)` with a `Config`;
  `Engine.step` is one call with one `Input`, returning at most one `Output`
  (`Input.drain` returns the next queued one); `Engine.view` reads the
  `State` the spec talks about.
* Below: the codec (`Dns.Interface.Codec`), UDP (a payload and its endpoint
  pair), TCP (connection identities and the byte stream) and the driver's
  entropy and clock. `Delivers`, `StreamDelivers`, `UdpBelow`,
  `ReplySources` and `InputBelow` state what they supply. The host validates
  configured records with `Host.provision` before delivering `replaceZones`;
  zone-content validation remains the engine's job.
* Above: lookup results (`Output.result`) for the application, and wire
  writes. `Writes` states what the host may put on the wire for a query or a
  response output; `connect` and `close` are calls to TCP.
* `Obligations`, last, is what an implementation of the engine and its host
  proves. -/

namespace Interface

/-- The receiver profile the engine assumes of its codec: the RFC 3597
section 4 recommendation (`Dns.ReceiverDecompressionRecommended`). -/
abbrev receiverProfile : Bool := true

/-- What the codec recovers from a received octet string `b` it could not
decode, as a `DecodeFailure` (RFC 1035 section 4.1.1; RFC 6891 sections
6.1.1 and 7):
* the header, when the 12 header octets arrived;
* the question section as received when it decoded (`Dns.receivedQuestions`),
  and no question otherwise, so the FORMERR echoes only questions the
  requestor sent and cannot be matched to another outstanding query
  (RFC 1035 sections 4.1.1 and 4.1.2; RFC 7766 section 7);
* when the octets show an OPT record (`Dns.optScan` counts one or more):
  `optPresent`;
* when every entry decoded and none was OPT: not `optPresent`;
* the OPT record itself when recoverable (`Dns.Interface.recoveredOpt`),
  so the FORMERR copies its DO bit (RFC 3225 section 3) and follows its
  payload size (RFC 6891 section 6.2.3), and neither is made up.
Otherwise the octets do not show whether OPT was sent, and either value of
`optPresent` is allowed, as `Dns.FormErrReply` allows either reply. -/
def Recovers (b : Bytes) (f : DecodeFailure) : Prop :=
  f.header = (if 12 ≤ b.length then some (Dns.decodeHeader b) else none) ∧
  f.question = (Dns.receivedQuestions b).getD [] ∧
  (1 ≤ (Dns.optScan receiverProfile b).count → f.optPresent = true) ∧
  ((Dns.optScan receiverProfile b).count = 0 →
    (Dns.optScan receiverProfile b).complete = true → f.optPresent = false) ∧
  f.knownOpt = Dns.Interface.recoveredOpt receiverProfile b

/-- What the host hands the engine for one received message `b` on `route`
(a UDP payload, or the body of one TCP frame): the decoded message with its
octet count (`Dns.ReceiverDecodes`), or what the codec recovered. -/
def Delivers (route : Route) (b : Bytes) : Input → Prop
  | .message r m n => r = route ∧ Dns.decodeWith receiverProfile b = .ok m ∧ n = b.length
  | .malformed r f =>
    r = route ∧ (∃ e, Dns.decodeWith receiverProfile b = .error e) ∧ Recovers b f
  | _ => False

/-- The suffix remains with the provider, including complete pipelined
frames that DNS has not yet reserved space to consume. -/
def streamRest (s : Bytes) : Bytes :=
  match Dns.Interface.readFrame s with | some (_, rest) => rest | none => s

/-- RFC 1035 section 4.2.2 and RFC 7766 sections 6.2.1.1, 8 and 10: reserve
room before reading one frame in order. With no slots all bytes remain
with TCP. An incomplete read reports only `partialRead` and consumes no
bytes. Recheck reservations after every frame. -/
def StreamDelivers (key slots : Nat) (s : Bytes) (inputs : List Input) (rest : Bytes) : Prop :=
  if slots = 0 then inputs = [] ∧ rest = s else
  match Dns.Interface.readFrame s with
  | some (b, tail) => (∃ i, Delivers (.tcp key) b i ∧ inputs = [i]) ∧ rest = tail
  | none => inputs = (if s = [] then [] else [.partialRead key]) ∧ rest = s

/-- A bounded reader built from a one-message reader. Complete frames
after the first and incomplete suffixes remain with the TCP provider. -/
def streamRead (deliver : Route → Bytes → Input) (key slots : Nat) (s : Bytes) :
    List Input × Bytes :=
  if slots = 0 then ([], s) else
  match Dns.Interface.readFrame s with
  | some (b, rest) => ([deliver (.tcp key) b], rest)
  | none => (if s = [] then [] else [.partialRead key], s)

theorem streamRead_sound {deliver : Route → Bytes → Input}
    (hd : ∀ r b, Delivers r b (deliver r b)) (key slots : Nat) (s : Bytes) :
    StreamDelivers key slots s (streamRead deliver key slots s).1
      (streamRead deliver key slots s).2 := by
  unfold StreamDelivers streamRead
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨⟨_, hd _ _, rfl⟩, rfl⟩
    · exact ⟨rfl, rfl⟩

#print axioms streamRead_sound

/-- RFC 1035 section 4.2.1 and RFC 2181 section 4: what UDP and IP supply with a
datagram. Both endpoints are actual IP endpoints (`Endpoint.Valid`), and the
local one is a listener or has the address of a source the engine queries
from. -/
def UdpBelow (cfg : Config) (l r : Endpoint) : Prop :=
  Endpoint.Valid l ∧ Endpoint.Valid r ∧
    (l ∈ cfg.listeners ∨ ∃ src ∈ cfg.sources, src.addr = l.addr)

/-- RFC 2181 section 4.1: IP has a legal unicast reply source for every
listener: its own address, or, for a group address, some unicast address of
the host. -/
def ReplySources (cfg : Config) : Prop :=
  ∀ l ∈ cfg.listeners, l.addr ∈ cfg.unicastAddresses ∨ cfg.unicastAddresses ≠ []

/-- The settings an engine is started with: `Config.Valid`, and IP's reply
sources. -/
def Admitted (cfg : Config) : Prop := cfg.Valid ∧ ReplySources cfg

/-- The codec has validated every provisioned record against its concrete
sender grammar. Zone.Valid supplies the separate zone-content rules. A zone
has no wire section count limit: each record needs an encoding context,
and responses are packetized and truncated after selection. -/
def Provisioned (zs : List Zone) : Prop :=
  ∀ z ∈ zs, ∀ r ∈ z.records, Dns.RR.WireValid r

/-- RFC 6891 section 6.2.5: the driver's EDNS size fallback asks for a smaller
offer only where `Transition.reduceUdp` allows it. -/
def ReduceAllowed (cfg : Config) (s : State) (handle : Nat) (size : Fin (2^16)) : Prop :=
  ∃ p ∈ s.lookups, p.request.handle = handle ∧ p.edns = true ∧ p.attempts ≠ [] ∧
    p.next ≤ s.now ∧ 512 ≤ size.val ∧ size.val < p.udpSize.val ∧
    (size.val < 1280 → cfg.udpReceive.val < 1280 ∨ p.middleSizeTried = true)

/-- RFC 1035 sections 3.1 and 4.1: a decoded message comes from actual
received octets, with their actual length. This is the reader boundary,
not sender compliance: received flags, opcodes and question counts are
unrestricted whenever the decoder accepts their wire representation. -/
def MessageBelow (m : Message) (size : Nat) : Prop :=
  ∃ b, b.length = size ∧ size ≤ 65535 ∧ Dns.decodeWith receiverProfile b = .ok m

/-- RFC 1035 section 4.1.1 and RFC 6891 sections 6.1.1 and 7: a recovered
failure comes from a received message that failed decoding. -/
def MalformedBelow (f : DecodeFailure) : Prop :=
  ∃ b, b.length ≤ 65535 ∧ (∃ e, Dns.decodeWith receiverProfile b = .error e) ∧ Recovers b f

/-- What the layers below supply with each input in state `s`: datagrams
meet `UdpBelow`, TCP confirms connections as `Establishment` says (fresh
keys, a pending open or a listener), and size fallbacks meet
`ReduceAllowed`. Before polling for a DNS message the driver reserves a
server-work slot. Unread TCP bytes stay with TCP; unread UDP datagrams stay
in the provider's finite receive buffer, which may drop them. This applies
before delivery: every consumed message still gets its required reply.
Provider connection acceptance also reserves retained credit. Entropy is
polled only after the preceding draw has been consumed; its one fixed slot
remains available when runtime work has filled the allocation budget.
The host delivers `replaceZones` only for records it has provisioned
(`Provisioned`). Every other input may arrive at any time. -/
def InputBelow (cfg : Config) (s : State) : Input → Prop
  | .replaceZones zs => Provisioned zs
  | .message (.udp l r) m size => UdpBelow cfg l r ∧ ServerRoom cfg s ∧ MessageBelow m size
  | .malformed (.udp l r) f => UdpBelow cfg l r ∧ ServerRoom cfg s ∧ MalformedBelow f
  | .message (.tcp _) m size => ServerRoom cfg s ∧ MessageBelow m size
  | .malformed (.tcp _) f => ServerRoom cfg s ∧ MalformedBelow f
  | .established c => Establishment cfg s c ∧ CreditRoom cfg s
  | .entropy _ _ _ => s.draws = []
  | .reduceUdp handle size => ReduceAllowed cfg s handle size
  | _ => True

/-- RFC 1035 sections 4.1.1, 4.2.1 and 4.2.2, RFC 6891 section 6.2.4 and
RFC 7766 section 8: what the host writes for a query: the stack's own query
(`Dns.QuerySenderRules`), as a UDP payload that encodes it and fits 512
octets (the engine keeps no responder payload size), or as one TCP frame,
prefix and body together. -/
def QueryWire (route : Route) (m : Message) (out : Bytes) : Prop :=
  Dns.QuerySenderRules m ∧
  match route with
  | .udp _ _ => Dns.Encodes m out ∧ Dns.UdpRequestFits none out
  | .tcp _ => Dns.TcpEncodes m out

/-- RFC 2181 section 5.2: an RR the encoder sends from the RRs `src` carries
the lowest TTL of its RRSet in `src`. When the RRSet's TTLs agree, that is
the TTL the engine computed (a zone's TTL, the negative SOA TTL
min(SOA TTL, MINIMUM) of RFC 2308 section 3, a remaining TTL of RFC 1035
section 3.2.1 and RFC 2181 section 8); otherwise the RRSet is sent "as if
all TTLs in the RRSet had been set to the value of the lowest TTL". -/
def LowestTtlFrom (src : List RR) (x : RR) : Prop :=
  ∃ r ∈ src, Dns.SameRRSet r x ∧ x.ttlRaw = r.ttlRaw ∧
    ∀ y ∈ src, Dns.SameRRSet y x → r.ttlRaw.val ≤ y.ttlRaw.val

/-- Packetization preserves literal owners and RDATA, permitting TTL
normalization. Compression and spelling checks belong to `Dns.Encodes`
(RFC 1035 sections 2.3.3 and 4.1.4). -/
def SameSpelling (a b : RR) : Prop :=
  a.name = b.name ∧ a.type = b.type ∧ a.rclass = b.rclass ∧ a.rdata = b.rdata

/-- The encoder's packetization of the engine's response `m` into the full
response it truncates (RFC 2181 sections 5 and 9, RFC 1035 section 3.3,
RFC 3596 section 3): the header and question of `m`; the answer and
authority RRs of `m`, each kept (`Dns.SameRR` ignores TTL, and duplicates
may be dropped); the OPT record of `m`; additional RRs drawn from `held`
that include every address `Dns.AdditionalAddresses` requires; and every
sent RR with the lowest TTL of its RRSet in the section of `m`, or in
`held`, it comes from (`LowestTtlFrom`), so TTLs are made equal within an
RRSet and are otherwise the engine's. -/
def Packetized (held : List RR) (m full : Message) : Prop :=
  full.header = m.header ∧ full.question = m.question ∧
  (∀ r ∈ m.answer, ∃ x ∈ full.answer, Dns.SameRR x r) ∧
  (∀ x ∈ full.answer, ∃ r ∈ m.answer, SameSpelling x r) ∧
  (∀ r ∈ m.authority, ∃ x ∈ full.authority, Dns.SameRR x r) ∧
  (∀ x ∈ full.authority, ∃ r ∈ m.authority, SameSpelling x r) ∧
  full.opt? = m.opt? ∧
  (∀ x ∈ full.additionalRRs, ∃ a ∈ held, SameSpelling x a) ∧
  Dns.AdditionalAddresses held full ∧
  (∀ x ∈ full.answer, LowestTtlFrom m.answer x) ∧
  (∀ x ∈ full.authority, LowestTtlFrom m.authority x) ∧
  (∀ x ∈ full.additionalRRs, LowestTtlFrom held x)

/-- What the host writes for a response `m` with transport budget `budget`
and local address pool `held`, by what it answers:
* a decoded query `q`: a packetization of `m` sent as `Dns.Truncation`
  allows at the budget (RFC 1035 section 4.2.1, RFC 2181 sections 5.1 and 9,
  RFC 6891 section 7). A logical section with an overflowing count is
  truncated before count encoding (`Dns.FullEncoding`);
* a malformed message: `m` itself, encoded within the budget, and a
  `Dns.FormErrReply` to every octet string that fails to decode and recovers
  to that failure (RFC 1035 section 4.1.1, RFC 6891 sections 6.1.1 and 7). -/
def ResponseWire (origin : Origin) (m : Message) (budget : Nat) (held : List RR)
    (out : Bytes) : Prop :=
  match origin with
  | .query q => ∃ full fb sent, Packetized held m full ∧ Dns.Truncation budget q full fb sent out
  | .malformed f => Dns.Encodes m out ∧ out.length ≤ budget ∧
      ∀ b, (∃ e, Dns.decodeWith receiverProfile b = .error e) → Recovers b f →
        Dns.FormErrReply receiverProfile b m

/-- The octets the host may write for an output: a query or a response on
UDP as a payload, on TCP as one frame. Other outputs are not wire writes. -/
def Writes : Output → Bytes → Prop
  | .query route m, out => QueryWire route m out
  | .respond (.udp _ _) origin m budget held, out => ResponseWire origin m budget held out
  | .respond (.tcp _) origin m budget held, out =>
    ∃ rb, ResponseWire origin m budget held rb ∧ out = Dns.tcpFrame rb
  | _, _ => False

/-- The route a wire output goes out on: a UDP route `.udp l r` is a
datagram from local endpoint `l` to remote endpoint `r`, a TCP route `.tcp c`
is connection `c`. For a response this is the reply route the engine chose
(`ServerRoute`: RFC 2181 section 4.1, RFC 7766 section 5). Other outputs
are not wire writes. -/
def _root_.DnsEngine.Output.wire? : Output → Option Route
  | .query r _ | .respond r _ _ _ _ => some r
  | _ => none

/-- What the host may send for an output: octets `Writes` allows, on the
output's own route (`Output.wire?`), so a UDP reply leaves from the
endpoint the engine chose to the requestor (RFC 2181 section 4.1) and a TCP
reply goes on the query's connection (RFC 7766 section 5). -/
def Sends (o : Output) (w : Route × Bytes) : Prop := o.wire? = some w.1 ∧ Writes o w.2

theorem writes_wire {o : Output} {out : Bytes} (h : Writes o out) : ∃ r, o.wire? = some r := by
  cases o with
  | query r _ => exact ⟨r, rfl⟩
  | respond r _ _ _ _ => exact ⟨r, rfl⟩
  | connect _ _ => cases h
  | close _ => cases h
  | result _ _ => cases h
  | zonesRefused _ => cases h

/-- The engine as Rust presents it. -/
structure Engine (σ : Type) where
  start : Config → σ
  step : σ → Input → Option Output × σ
  view : σ → State

/-- The states an engine reaches from its start through inputs the layers
below can supply. -/
inductive Engine.Reachable {σ : Type} (impl : Engine σ) (cfg : Config) : σ → Prop
  | start : Engine.Reachable impl cfg (impl.start cfg)
  | step (st : σ) (i : Input) : Engine.Reachable impl cfg st →
      InputBelow cfg (impl.view st) i → Engine.Reachable impl cfg (impl.step st i).2

/-- Feed inputs one at a time, collecting the outputs. -/
def Engine.run {σ : Type} (impl : Engine σ) : σ → List Input → List (Option Output) × σ
  | st, [] => ([], st)
  | st, i :: is =>
    let (o, st') := impl.step st i
    let (os, final) := impl.run st' is
    (o :: os, final)

/-- Every input of the list is one the layers below can supply at the state
it reaches. -/
def Engine.AllBelow {σ : Type} (impl : Engine σ) (cfg : Config) : σ → List Input → Prop
  | _, [] => True
  | st, i :: is => InputBelow cfg (impl.view st) i ∧ impl.AllBelow cfg (impl.step st i).2 is

/-- A spec run: one `Transition` per input. -/
abbrev Run (cfg : Config) : State → List Input → List (Option Output) → State → Prop :=
  Admission.Run (Transition cfg)

/-- The host: the codec; the reader that turns one received message (a UDP
payload, or the body of one TCP frame) into an input; the TCP stream reader
that turns the octets waiting on a connection into its inputs and the
octets it keeps for the next read; and the writer that turns an output
into the route it sends on and the octets it sends (`Sends`). -/
structure Host where
  codec : Dns.Interface.Codec
  /-- Validate configured records before delivering replaceZones. -/
  provision : List Zone → Bool
  deliver : Route → Bytes → Input
  /-- Connection key, available reservation slots, waiting bytes. -/
  read : Nat → Nat → Bytes → List Input × Bytes
  write : Output → Option (Route × Bytes)

/-- Both server response space and aggregate runtime credit are reserved
before asking TCP for another DNS message. -/
def readSlots (cfg : Config) (s : State) : Nat :=
  min (cfg.maxQueued - serverRetained s) (cfg.maxRetained - retainedCredits s)

theorem readSlots_positive (cfg : Config) (s : State) :
    0 < readSlots cfg s ↔ ServerRoom cfg s := by
  unfold readSlots ServerRoom CreditRoom
  omega

#print axioms readSlots_positive

/-- The driver rechecks room after each frame. A full reservation budget
leaves even a complete frame untouched with TCP. -/
def Host.readAvailable (host : Host) (cfg : Config) (s : State) (key : Nat) (b : Bytes) :
    List Input × Bytes := host.read key (readSlots cfg s) b

/-- `responseBudget` is the query's UDP limit or less on UDP
(RFC 6891 section 6.2.3), and the TCP limit on TCP (RFC 1035 section 4.2.2). -/
theorem responseBudget_udp_le (cfg : Config) (l r : Endpoint) (q : Message) :
    responseBudget cfg (.udp l r) q ≤ Dns.udpResponseLimit q :=
  Nat.min_le_right _ _

theorem responseBudget_tcp (cfg : Config) (c : Nat) (q : Message) :
    responseBudget cfg (.tcp c) q = Dns.tcpMessageLimit := rfl

/-- A UDP response the host writes for a query's response output fits the
query's UDP limit (RFC 1035 section 4.2.1, RFC 6891 section 6.2.3). -/
theorem writes_udp_fits {cfg : Config} {l r l' r' : Endpoint} {q m : Message}
    {held : List RR} {out : Bytes}
    (h : Writes (.respond (.udp l' r') (.query q) m (responseBudget cfg (.udp l r) q) held) out) :
    Dns.UdpResponseFits q out := by
  obtain ⟨_, _, _, _, ht⟩ := h
  exact Dns.Interface.truncation_udpFits ht (responseBudget_udp_le cfg l r q)

/-- A TCP response the host writes for a query's response output is a
`Dns.TcpTruncation` (RFC 1035 section 4.2.2, RFC 7766 section 8). -/
theorem writes_tcp_truncation {cfg : Config} {c c' : Nat} {q m : Message}
    {held : List RR} {out : Bytes}
    (h : Writes (.respond (.tcp c') (.query q) m (responseBudget cfg (.tcp c) q) held) out) :
    ∃ full fb sent, Packetized held m full ∧ Dns.TcpTruncation q full fb sent out := by
  obtain ⟨rb, ⟨full, fb, sent, hp, ht⟩, rfl⟩ := h
  exact ⟨full, fb, sent, hp, Dns.Interface.truncation_tcp ht⟩

/-! ### Bounds on retained questions

RFC 6891 section 7 keeps the question section of an otherwise valid
standard EDNS query. The malformed standard-query exception in RFC 9619
section 4 and the unimplemented-operation errors in RFC 8906 sections
3.1.4 and 7 do not require copying an invalid or unfamiliar body. The
retained questions and every UDP response still obey the channel budget
(RFC 1035 section 4.2.1 and RFC 6891 section 6.2.3). -/

/-- Two names that share no suffix other than the root. -/
def NoSharedSuffix (a b : Name) : Prop := ∀ s : Name, s ≠ [] → s <:+ a → ¬ s <:+ b

/-- No two questions share a name suffix other than the root, compared
case-insensitively (RFC 1035 section 2.3.3). A compression pointer can then
stand only for the root (RFC 1035 section 4.1.4), so every name goes out at
its full length. -/
def QuestionsApart (qs : List Question) : Prop :=
  (qs.map fun q => q.qname.canon).Pairwise NoSharedSuffix

/-- The uncompressed length of a question section: each name, then QTYPE
and QCLASS (RFC 1035 sections 3.1 and 4.1.2). -/
def questionOctets (qs : List Question) : Nat :=
  ((qs.map fun q => q.qname.canon).map fun n => n.wireLength + 4).sum

theorem lookup_mem_snd {tbl : Dns.Table} {k : Nat} {t : Name} (h : List.lookup k tbl = some t) :
    t ∈ tbl.map Prod.snd := by
  induction tbl with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨a, n⟩ := x
    simp only [List.lookup] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem wireLength_cons (l : Label) (n : Name) :
    Dns.Name.wireLength (l :: n) = l.length + 1 + Dns.Name.wireLength n := rfl

theorem wireLength_canon (n : Name) : Dns.Name.wireLength n.canon = Dns.Name.wireLength n := by
  induction n with
  | nil => rfl
  | cons l n ih =>
    simp only [Dns.Name.canon, List.map_cons] at ih ⊢
    rw [wireLength_cons, wireLength_cons, ih, Dns.Label.canon, List.length_map]

/-- The in-line labels of a name field take their octets and a length octet
each, plus at least one octet for the terminator; the terminator stands for
the root or for a name already in the table (RFC 1035 sections 3.1 and
4.1.4). -/
theorem readLabels_bound {msg : Bytes} {tbl : Dns.Table} {limit pos : Nat} (hl : limit ≤ msg.length)
    {ls : List (Nat × Label)} {tpos : Nat} {tail : Name} {e : Nat}
    (h : Dns.readLabels msg tbl limit pos = .ok (ls, tpos, tail, e)) :
    pos + Dns.Name.wireLength (ls.map Prod.snd) ≤ e ∧ (tail = [] ∨ tail ∈ tbl.map Prod.snd) := by
  fun_induction Dns.readLabels msg tbl limit pos generalizing ls tpos tail e
  all_goals first
    | (cases h; done)
    | skip
  · cases h
    exact ⟨by simp [Dns.Name.wireLength], Or.inl rfl⟩
  · rename_i p _ b _ _ hb ls' tpos' tail' e' hr ih
    cases h
    obtain ⟨h1, h2⟩ := ih hr
    refine ⟨?_, h2⟩
    have hs : (Dns.slice msg (p + 1) b).length = b := by
      simp only [Dns.slice, List.length_take, List.length_drop]
      omega
    simp only [List.map_cons, wireLength_cons, hs]
    omega
  · rename_i p _ _ _ _ _ _ t hlook
    cases h
    exact ⟨by simp [Dns.Name.wireLength], Or.inr (lookup_mem_snd hlook)⟩

theorem suffixEntries_suffix : ∀ (ls : List (Nat × Label)) (tail : Name),
    ∀ x ∈ Dns.suffixEntries ls tail, x.2 <:+ (ls.map Prod.snd ++ tail)
  | [], _, x, hx => by simp [Dns.suffixEntries] at hx
  | (p, l) :: rest, tail, x, hx => by
    simp only [Dns.suffixEntries, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · exact (suffixEntries_suffix rest tail x hx).trans (List.suffix_cons _ _)

/-- A decoded name is its in-line labels followed by the root or a name from
the table, its field takes at least the in-line labels' uncompressed length,
and every table entry it adds is a suffix of the name. -/
theorem decodeName_bound {msg : Bytes} {tbl : Dns.Table} {limit pos : Nat} (hl : limit ≤ msg.length)
    {n : Name} {e : Nat} {tbl' : Dns.Table}
    (h : Dns.decodeName msg tbl limit pos = .ok (n, e, tbl')) :
    ∃ ls tail, n = ls ++ tail ∧ (tail = [] ∨ tail ∈ tbl.map Prod.snd) ∧
      pos + Dns.Name.wireLength ls ≤ e ∧ ∀ x ∈ tbl', x ∈ tbl ∨ x.2 <:+ n := by
  simp only [Dns.decodeName, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨ls, tpos, tail, e'⟩ := r
    simp only at h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := readLabels_bound hl hr
      refine ⟨ls.map Prod.snd, tail, rfl, h2, h1, ?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact Or.inr (suffixEntries_suffix ls tail x hx)
      · exact Or.inr (List.suffix_append _ _)
      · exact Or.inl hx

theorem decodeQuestions_le_length {msg : Bytes} : ∀ (k : Nat) {tbl : Dns.Table} {pos : Nat}
    {qs : List Question} {p : Nat} {tbl' : Dns.Table},
    Dns.decodeQuestions msg k tbl pos = .ok (qs, p, tbl') → pos ≤ msg.length → p ≤ msg.length
  | 0, _, _, _, _, _, h, hp => by
    simp only [Dns.decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    omega
  | k + 1, tbl, pos, qs, p, tbl', h, _ => by
    simp only [Dns.decodeQuestions, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hq
      obtain ⟨q, pos1, tbl1⟩ := r
      simp only at h
      split at h
      · cases h
      · rename_i r hrest
        obtain ⟨qs', p', tbl''⟩ := r
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, _⟩ := h
        simp only [Dns.decodeQuestion, bind, Except.bind] at hq
        split at hq
        · cases hq
        · split at hq
          · cases hq
          · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hq
            obtain ⟨_, rfl, _⟩ := hq
            exact decodeQuestions_le_length k hrest (by omega)

/-- Questions whose names share no suffix with each other or with the names
the table was built from take at least their uncompressed length. -/
theorem decodeQuestions_bound {msg : Bytes} : ∀ (k : Nat) {tbl : Dns.Table} {pos : Nat}
    {prev : List Name} {qs : List Question} {p : Nat} {tbl' : Dns.Table},
    Dns.decodeQuestions msg k tbl pos = .ok (qs, p, tbl') →
    (∀ x ∈ tbl, x.2 = [] ∨ ∃ n ∈ prev, x.2 <:+ n) →
    (∀ n ∈ prev, ∀ q ∈ qs, NoSharedSuffix n.canon q.qname.canon) →
    QuestionsApart qs →
    pos + questionOctets qs ≤ p
  | 0, _, _, _, _, _, _, h, _, _, _ => by
    simp only [Dns.decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _⟩ := h
    simp [questionOctets]
  | k + 1, tbl, pos, prev, qs, p, tbl', h, hT, hX, hA => by
    simp only [Dns.decodeQuestions, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r hq
      obtain ⟨q, pos1, tbl1⟩ := r
      simp only at h
      split at h
      · cases h
      · rename_i r hrest
        obtain ⟨qs', p', tbl''⟩ := r
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Dns.decodeQuestion, bind, Except.bind] at hq
        split at hq
        · cases hq
        · rename_i r hn
          obtain ⟨n, e, tbl2⟩ := r
          simp only at hq
          split at hq
          · cases hq
          · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hq
            obtain ⟨rfl, rfl, rfl⟩ := hq
            obtain ⟨ls, tail, rfl, htail, hlen, hnew⟩ := decodeName_bound (Nat.le_refl _) hn
            have hA' := hA
            simp only [QuestionsApart, List.map_cons, List.pairwise_cons] at hA'
            obtain ⟨hhead, hrestA⟩ := hA'
            -- the name has no suffix from an earlier question
            have tail_nil : tail = [] := by
              rcases htail with h0 | hm
              · exact h0
              · refine Classical.byContradiction fun hne => ?_
                obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
                rcases hT x hx with h0 | ⟨n', hn', hsuf⟩
                · exact hne (hxe ▸ h0)
                · rw [hxe] at hsuf
                  have := hX n' hn' _ List.mem_cons_self
                  apply this (Dns.Name.canon tail)
                  · simpa [Dns.Name.canon] using hne
                  · exact hsuf.map _
                  · exact (List.suffix_append ls tail).map _
            subst tail_nil
            have ih := decodeQuestions_bound k (prev := (ls ++ []) :: prev) hrest
              (by
                intro x hx
                rcases hnew x hx with hx | hx
                · rcases hT x hx with h0 | ⟨n', hn', hs⟩
                  · exact Or.inl h0
                  · exact Or.inr ⟨n', List.mem_cons_of_mem _ hn', hs⟩
                · exact Or.inr ⟨_, List.mem_cons_self, hx⟩)
              (by
                intro n' hn' q' hq'
                rcases List.mem_cons.mp hn' with rfl | hn'
                · exact hhead _ (List.mem_map_of_mem hq')
                · exact hX n' hn' q' (List.mem_cons_of_mem _ hq'))
              hrestA
            simp only [questionOctets, List.map_cons, List.sum_cons, wireLength_canon,
              List.append_nil] at ih ⊢
            omega

/-- A decoded message's questions are read from offset 12 with an empty
table (RFC 1035 section 4.1). -/
theorem decodeWith_questions {opq : Bool} {b : Bytes} {m : Message}
    (h : Dns.decodeWith opq b = .ok m) :
    12 ≤ b.length ∧ ∃ p tbl, Dns.decodeQuestions b (Dns.be16 b 4) [] 12 = .ok (m.question, p, tbl) := by
  simp only [Dns.decodeWith, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i hl
    refine ⟨by omega, ?_⟩
    split at h
    · cases h
    · rename_i r hq
      obtain ⟨qs, p, tbl⟩ := r
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact ⟨p, tbl, hq⟩)

/-- Every encoding of a message whose questions are apart is at least the
header and the uncompressed questions long. -/
theorem encodes_questionOctets {m : Message} {out : Bytes} (h : Dns.Encodes m out)
    (hA : QuestionsApart m.question) : 12 + questionOctets m.question ≤ out.length := by
  obtain ⟨⟨actual, hd, hc⟩, _, _⟩ := h
  have hn : actual.question.map (fun q => q.qname.canon) = m.question.map (fun q => q.qname.canon) := by
    have := congrArg (fun x : Message => x.question.map (·.qname)) hc
    simpa [Dns.Message.canon, List.map_map, Function.comp_def] using this
  obtain ⟨h12, p, tbl, hq⟩ := decodeWith_questions hd
  have hb := decodeQuestions_bound _ (prev := []) hq (by simp) (by simp)
    (by simpa [QuestionsApart, hn] using hA)
  have hp := decodeQuestions_le_length _ hq h12
  simp only [questionOctets, hn] at hb
  simp only [questionOctets]
  omega

/-- `writes_questions` for the response octets themselves. -/
theorem responseWire_questions {origin : Origin} {m : Message} {budget : Nat} {held : List RR}
    {out : Bytes} (h : ResponseWire origin m budget held out) :
    (∀ f, origin = .malformed f → QuestionsApart m.question →
      12 + questionOctets m.question ≤ budget) ∧
    (∀ q o, origin = .query q → q.opt? = some o →
      (q.header.opcode.val = 0 ∧ q.question.length ≤ 1) → QuestionsApart q.question →
      12 + questionOctets q.question ≤ budget) := by
  cases origin with
  | malformed f =>
    obtain ⟨he, hl, _⟩ := h
    refine ⟨fun _ _ hA => Nat.le_trans (encodes_questionOctets he hA) hl, fun _ _ h => (by cases h)⟩
  | query q =>
    refine ⟨fun _ h => (by cases h), ?_⟩
    rintro q' o hq ho hvalid hA
    cases hq
    obtain ⟨full, fb, sent, _, _, _, _, hrt, he, hl, _⟩ := h
    have hqs : sent.question = q.question := by
      rcases hrt.2.2.2.2.1 with hsame | ⟨hop, hlen, _⟩ | ⟨herr, _⟩
      · exact hsame
      · omega
      · exact (herr.1 hvalid.1).elim
    have := encodes_questionOctets he (hqs ▸ hA)
    rw [hqs] at this
    exact Nat.le_trans this hl

/-- Every write fits its retained questions within the budget. For an
otherwise valid standard EDNS query, RFC 6891 section 7 retains its
question section. -/
theorem writes_questions {route : Route} {origin : Origin} {m : Message} {budget : Nat}
    {held : List RR} {out : Bytes} (h : Writes (.respond route origin m budget held) out) :
    (∀ f, origin = .malformed f → QuestionsApart m.question →
      12 + questionOctets m.question ≤ budget) ∧
    (∀ q o, origin = .query q → q.opt? = some o →
      (q.header.opcode.val = 0 ∧ q.question.length ≤ 1) → QuestionsApart q.question →
      12 + questionOctets q.question ≤ budget) := by
  cases route with
  | udp l r => exact responseWire_questions h
  | tcp c =>
    obtain ⟨rb, hr, _⟩ := h
    exact responseWire_questions hr

/-- A checkable case of `QuestionsApart`: no root name, and the last labels
differ case-insensitively. -/
def LastLabelsDistinct (qs : List Question) : Prop :=
  (∀ q ∈ qs, q.qname ≠ []) ∧ (qs.map fun q => q.qname.canon.getLast?).Pairwise (· ≠ ·)

instance (qs : List Question) : Decidable (LastLabelsDistinct qs) := by
  unfold LastLabelsDistinct; infer_instance

theorem getLast?_of_suffix {s a : Name} (hs : s ≠ []) (h : s <:+ a) : a.getLast? = s.getLast? := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getLast?_append]
  cases hl : s.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hs
  | some x => rfl

theorem lastLabels_apart {qs : List Question} (h : LastLabelsDistinct qs) : QuestionsApart qs := by
  obtain ⟨hne, hp⟩ := h
  unfold QuestionsApart
  rw [List.pairwise_map] at hp ⊢
  refine List.Pairwise.imp_of_mem ?_ hp
  intro a b _ _ hab s hs hsa hsb
  exact hab ((getLast?_of_suffix hs hsa).trans (getLast?_of_suffix hs hsb).symm)

/-- RFC 2181 sections 4.1 and 4.2: an engine reply route is the protocol's
reply addressing, with the host's unicast addresses as the permitted
sources. -/
theorem serverRoute_replyAddressing {cfg : Config} {l r src dst : Endpoint}
    (h : ServerRoute cfg (.udp l r) (.udp src dst)) :
    Dns.UdpReplyAddressing (· ∈ cfg.unicastAddresses) cfg.unicastAddresses r l src dst := by
  obtain ⟨hdst, hport, hsrc⟩ := h
  refine ⟨hdst, ?_, ?_, hport⟩
  · rcases hsrc with ⟨rfl, hl⟩ | ⟨_, hs⟩
    · exact hl
    · exact hs
  · rcases hsrc with ⟨rfl, _⟩ | ⟨hl, hs⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hl, hs⟩

/-- With `ReplySources`, every UDP query to a listener has a reply route
(RFC 2181 section 4.1). -/
theorem replySources_route {cfg : Config} (h : ReplySources cfg) {l : Endpoint}
    (hl : l ∈ cfg.listeners) (r : Endpoint) : ∃ reply, ServerRoute cfg (.udp l r) reply := by
  by_cases mem : l.addr ∈ cfg.unicastAddresses
  · exact ⟨.udp l r, rfl, rfl, Or.inl ⟨rfl, mem⟩⟩
  · rcases h l hl with own | some
    · exact absurd own mem
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ some
      exact ⟨.udp ⟨a, l.port⟩ r, rfl, rfl, Or.inr ⟨mem, ha⟩⟩

/-- Every received message has an input the host may deliver: the reader
can always be written. -/
theorem delivers_exists (route : Route) (b : Bytes) : ∃ i, Delivers route b i := by
  cases hd : Dns.decodeWith receiverProfile b with
  | ok m => exact ⟨.message route m b.length, rfl, hd, rfl⟩
  | error e =>
    refine ⟨.malformed route ⟨if 12 ≤ b.length then some (Dns.decodeHeader b) else none,
      (Dns.receivedQuestions b).getD [], decide (1 ≤ (Dns.optScan receiverProfile b).count),
      Dns.Interface.recoveredOpt receiverProfile b⟩, rfl, ⟨e, hd⟩, rfl, rfl, ?_, ?_, rfl⟩
    · intro hc
      simp [hc]
    · intro hc _
      simp [hc]

/-- The stack's queries meet the sender rules for queries it originates
(RFC 1035 section 4.1.1; RFC 6891 sections 6.1.3 and 6.1.4). -/
theorem queryMessage_querySenderRules (a : Attempt)
    (hopt : a.opt = none ∨ ∃ size, a.opt = queryOpt size true) :
    Dns.QuerySenderRules (queryMessage a) := by
  rcases hopt with h | ⟨size, h⟩
  · simp [Dns.QuerySenderRules, Dns.SenderRules, queryMessage, h,
      Dns.Message.rcode, Dns.Message.opt?, Dns.Message.records, Dns.Message.additionalRRs,
      Dns.Opcode.status]
  · simp [Dns.QuerySenderRules, Dns.SenderRules, queryMessage, queryOpt, h,
      Dns.Message.rcode, Dns.Message.opt?, Dns.Message.records, Dns.Message.additionalRRs,
      Dns.Opcode.status]
    intro pre x post hx
    cases pre <;> simp_all

/-! ### The relation steps on every input the layers below supply

From every state reachable from `Initial`, `Transition` admits a step for
every `InputBelow` input (`transition_total`), so `Obligations.refines` can
be met and the obligations can be met together (`obligations_satisfiable`).
The one invariant this needs is that every held server question is on a
connected route (`AskedConnected`): a tick's `AnswerAll` answers every held
question, which needs its route connected and its deadline ahead, and
`advance` first drops the expired ones. -/

/-- Every held server question is on a route that is still connected. -/
def AskedConnected (s : State) : Prop := ∀ a ∈ s.asked, connected s a.route = true

/-- Two states agree on the held questions, the clock and which routes are
connected. -/
def SameHeld (s t : State) : Prop :=
  t.asked = s.asked ∧ t.now = s.now ∧ ∀ r, connected t r = connected s r

theorem SameHeld.trans {s t u : State} (h1 : SameHeld s t) (h2 : SameHeld t u) :
    SameHeld s u :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun r => (h2.2.2 r).trans (h1.2.2 r)⟩

theorem SameHeld.askedConnected {s t : State} (h : SameHeld s t) (hs : AskedConnected s) :
    AskedConnected t := by
  intro a ha
  rw [h.2.2]
  exact hs a (by rw [← h.1]; exact ha)

theorem connected_congr {s t : State} (h : t.connections = s.connections) (r : Route) :
    connected t r = connected s r := by
  cases r <;> simp [connected, h]

theorem sameHeld_of {s t : State} (ha : t.asked = s.asked) (hn : t.now = s.now)
    (hc : t.connections = s.connections) : SameHeld s t :=
  ⟨ha, hn, connected_congr hc⟩

theorem connected_touch (s : State) (r r' : Route) : connected (touch s r) r' = connected s r' := by
  cases r with
  | udp _ _ => rfl
  | tcp c =>
    cases r' with
    | udp _ _ => rfl
    | tcp d =>
      simp only [touch, connected, List.any_map]
      congr 1
      funext x
      simp only [Function.comp_apply]
      split <;> rfl

theorem touch_asked (s : State) (r : Route) : (touch s r).asked = s.asked := by
  cases r <;> rfl

theorem touch_now (s : State) (r : Route) : (touch s r).now = s.now := by
  cases r <;> rfl

theorem sameHeld_touch (s : State) (r : Route) : SameHeld s (touch s r) :=
  ⟨touch_asked s r, touch_now s r, connected_touch s r⟩

theorem sameHeld_finish (s : State) (p : Pending) (r : Result) : SameHeld s (finish s p r) :=
  sameHeld_of rfl rfl rfl

theorem sameHeld_recordRtt (s : State) (p : Pending) (route : Route) :
    SameHeld s (recordRtt s p route) := by
  cases route with
  | tcp _ => exact sameHeld_of rfl rfl rfl
  | udp l r =>
    simp only [recordRtt]
    split
    · exact sameHeld_of rfl rfl rfl
    · exact sameHeld_of rfl rfl rfl

theorem sameHeld_removeServer (s : State) (p : Pending) (e : Endpoint) (immediate : Bool) :
    SameHeld s (removeServer s p e immediate) := by
  simp only [removeServer]
  split
  · exact sameHeld_finish s p _
  · exact sameHeld_of rfl rfl rfl

theorem sameHeld_consumeAttempt (s : State) (p : Pending) (route : Route) (m : Message) :
    SameHeld s (consumeAttempt s p route m) :=
  sameHeld_of rfl rfl rfl

/-- Every lookup after `consumeAttempt` is a lookup from before, with some
of its attempts taken out. -/
theorem consumeAttempt_mem {s : State} {p : Pending} {route : Route} {m : Message} {q : Pending}
    (h : q ∈ (consumeAttempt s p route m).lookups) :
    ∃ x ∈ s.lookups, q = x ∨ ∃ f : Attempt → Bool,
      q = { x with attempts := x.attempts.filter f } := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  refine ⟨x, hx, ?_⟩
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem sameHeld_serviceOne {cfg : Config} {p : Pending} {s t : State}
    (h : ServiceOne cfg p s t) : SameHeld s t := by
  cases h with
  | send e a delay _ =>
    exact (sameHeld_of rfl rfl rfl).trans (sameHeld_touch _ a.route)
  | «open» => exact sameHeld_of rfl rfl rfl
  | exhaustedServers => exact sameHeld_finish s p _
  | resourceFailure => exact sameHeld_finish s p _
  | busyConnection => exact sameHeld_finish s p _
  | _ => exact sameHeld_of rfl rfl rfl

theorem sameHeld_service {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) : SameHeld s t := by
  induction h with
  | nil s => exact sameHeld_of rfl rfl rfl
  | cons _ _ _ _ _ h1 _ ih => exact (sameHeld_serviceOne h1).trans ih

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β)
    (h : ∀ b a, P b → P (f b a)) : ∀ (l : List α) (b : β), P b → P (l.foldl f b)
  | [], _, hb => hb
  | x :: xs, b, hb => foldl_inv P f h xs (f b x) (h b x hb)

/-- `advance` keeps the connections, moves the clock, and keeps only held
questions whose deadline is still ahead. -/
theorem advance_held (cfg : Config) (s : State) (elapsed : Nat) :
    (advance cfg s elapsed).connections = s.connections ∧
    (advance cfg s elapsed).now = s.now + elapsed ∧
    ∀ a ∈ (advance cfg s elapsed).asked, a ∈ s.asked ∧ s.now + elapsed < a.deadline := by
  have hf := foldl_inv (fun t : State => t.asked = s.asked ∧ t.connections = s.connections ∧
      t.now = s.now + elapsed)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (fun _ _ hb => hb)
  obtain ⟨ha, hc, hn⟩ := hf
    ({ s with now := s.now + elapsed }.lookups.filter fun p =>
      p.request.deadline ≤ s.now + elapsed || p.remaining == 0)
    { s with now := s.now + elapsed } ⟨rfl, rfl, rfl⟩
  refine ⟨hc, hn, ?_⟩
  intro a hmem
  simp only [advance, expireAsked, List.mem_filter] at hmem
  obtain ⟨hmem, hd⟩ := hmem
  rw [ha] at hmem
  rw [hn] at hd
  exact ⟨hmem, of_decide_eq_true hd⟩

theorem serviceOne_total (cfg : Config) (p : Pending) (s : State) :
    ∃ t, ServiceOne cfg p s t := by
  classical
  by_cases hp : p ∉ s.lookups
  · exact ⟨_, .absent s hp⟩
  have hp : p ∈ s.lookups := Classical.not_not.mp hp
  by_cases hn : s.now < p.next
  · exact ⟨_, .early s hp hn⟩
  have hn' : p.next ≤ s.now := Nat.le_of_not_lt hn
  by_cases hsend : ∃ e a d, SendAllowed cfg s p e a d
  · obtain ⟨e, a, d, h⟩ := hsend
    exact ⟨_, .send s e a d h⟩
  by_cases hshape : ∃ e a d, SendShape cfg s p e a d
  · cases hd : s.draws with
    | nil => exact ⟨_, .awaitEntropy s hd hshape⟩
    | cons d rest => exact ⟨_, .discardDraw s d rest hd hshape hsend⟩
  by_cases hnext : ¬ ∃ e, NextServer cfg p e
  · exact ⟨_, .exhaustedServers s hp hn' hnext⟩
  by_cases hres : p.tcp = false ∨
      ¬ ∃ e l, NextServer cfg p e ∧ l ∈ cfg.sources ∧ SameFamily l e
  · exact ⟨_, .resourceFailure s hp hn' hshape hres⟩
  have htcp : p.tcp = true := by
    cases h : p.tcp
    · exact absurd (Or.inl h) hres
    · rfl
  obtain ⟨e, l, he, hl, hfam⟩ : ∃ e l, NextServer cfg p e ∧ l ∈ cfg.sources ∧ SameFamily l e :=
    Classical.not_not.mp (fun h => hres (Or.inr h))
  cases hc : hasConnection s e
  · cases ho : hasOpening s e
    · exact ⟨_, ServiceOne.«open» s l e hp hn' htcp he hl hfam hc ho⟩
    · exact ⟨_, .waitingOpen s e hp hn' htcp he hc ho⟩
  · exact ⟨_, .busyConnection s e hp hn' htcp he hc (fun ⟨a, d, h⟩ => hshape ⟨e, a, d, h⟩)⟩

theorem service_total (cfg : Config) : ∀ (ps : List Pending) (s : State), ∃ t, Service cfg ps s t
  | [], s => ⟨s, .nil s⟩
  | p :: ps, s => by
    obtain ⟨mid, hmid⟩ := serviceOne_total cfg p s
    obtain ⟨t, ht⟩ := service_total cfg ps mid
    exact ⟨t, .cons p ps s mid t hmid ht⟩

/-- `AnswerAll` can answer every held question when each is connected and
before its deadline. -/
theorem answerAll_total (cfg : Config) (n : Nat) : ∀ s : State, s.asked.length ≤ n →
    (∀ a ∈ s.asked, connected s a.route = true ∧ s.now < a.deadline) →
    ∃ t, AnswerAll cfg s t := by
  induction n with
  | zero =>
    intro s hlen _
    exact ⟨s, .done s (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen))⟩
  | succ n ih =>
    intro s hlen hs
    cases hq : s.asked with
    | nil => exact ⟨s, .done s hq⟩
    | cons a rest =>
      have ha : a ∈ s.asked := by rw [hq]; exact List.mem_cons_self
      obtain ⟨hc, hd⟩ := hs a ha
      have hlt : (s.asked.filter fun x => x.handle != a.handle).length < s.asked.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨a, ha, by simp⟩
      have hasked : (touch (answerQuestion cfg s a) a.route).asked =
          s.asked.filter fun x => x.handle != a.handle := by
        rw [touch_asked]; rfl
      obtain ⟨t, ht⟩ := ih (touch (answerQuestion cfg s a) a.route) (by rw [hasked]; omega) (by
        intro x hx
        rw [hasked] at hx
        have hx' := hs x (List.mem_filter.mp hx).1
        rw [connected_touch, touch_now]
        exact ⟨(connected_congr rfl x.route).trans hx'.1, hx'.2⟩)
      exact ⟨t, .answer s t a ha hc hd ht⟩

theorem tick_total (cfg : Config) (s : State) (hs : AskedConnected s) (elapsed : Nat) :
    ∃ t, Transition cfg s (.tick elapsed) none t := by
  obtain ⟨mid, hmid⟩ := service_total cfg (advance cfg s elapsed).lookups (advance cfg s elapsed)
  have hsame := sameHeld_service hmid
  obtain ⟨hc, hn, ha⟩ := advance_held cfg s elapsed
  obtain ⟨final, hfinal⟩ := answerAll_total cfg mid.asked.length mid (Nat.le_refl _) (by
    intro a ham
    rw [hsame.1] at ham
    obtain ⟨has, hdl⟩ := ha a ham
    refine ⟨?_, ?_⟩
    · rw [hsame.2.2, connected_congr hc]
      exact hs a has
    · rw [hsame.2.1, hn]
      exact hdl)
  exact ⟨_, .tick s mid final elapsed hmid hfinal⟩

theorem remoteFor_some {s : State} {r : Route} (h : connected s r = true) :
    ∃ e, remoteFor s r = some e := by
  cases r with
  | udp _ r => exact ⟨r, rfl⟩
  | tcp key =>
    simp only [remoteFor]
    cases hf : s.connections.find? (fun c => c.key == key) with
    | some c => exact ⟨c.remote, rfl⟩
    | none =>
      rw [List.find?_eq_none] at hf
      obtain ⟨x, hx, hk⟩ := List.any_eq_true.mp h
      exact absurd hk (hf x hx)

/-- A query the engine listens for has a reply route (RFC 2181 section 4.1,
RFC 7766 section 5). -/
theorem serverRoute_exists {cfg : Config} (hrs : ReplySources cfg) {s : State} {r : Route}
    (hl : listening cfg s r = true) : ∃ reply, ServerRoute cfg r reply := by
  cases r with
  | udp l r => exact replySources_route hrs (of_decide_eq_true hl) r
  | tcp c => exact ⟨.tcp c, rfl⟩

theorem receive_total (cfg : Config) (hrs : ReplySources cfg) (route : Route) (m : Message)
    (size : Nat) (t : State) (hc : connected t route = true) :
    ∃ u, Receive cfg route m size t u := by
  classical
  cases hqr : m.header.qr
  · cases hl : listening cfg t route
    · exact ⟨_, .notForServer t hqr hl⟩
    cases hz : serverSizeOk cfg route m size
    · exact ⟨_, .serverOversize t hqr hz⟩
    obtain ⟨reply, hreply⟩ := serverRoute_exists hrs hl
    cases he : immediateError m with
    | some code => exact ⟨_, .error t code reply hqr hl he hz hreply⟩
    | none =>
      by_cases hp : t.asked.length < cfg.maxPending
      · exact ⟨_, .question t reply hqr hl he hz hp hreply⟩
      · exact ⟨_, .busy t reply hqr hl he hz (Nat.le_of_not_lt hp) hreply⟩
  · by_cases hm : ∃ p, ReplyMatches t route m p size
    · obtain ⟨p, hp⟩ := hm
      cases hk : classify cfg t.now p m with
      | finish r => exact ⟨_, .finish t p r hp hk⟩
      | canonical n seen rs => exact ⟨_, .canonical t p n seen rs hp hk⟩
      | tcp =>
        obtain ⟨e, he⟩ := remoteFor_some hc
        exact ⟨_, .truncated t p e hp hk he⟩
      | serverFault =>
        obtain ⟨e, he⟩ := remoteFor_some hc
        exact ⟨_, .serverFault t p e false hp hk he⟩
      | ednsFailure => exact ⟨_, .ednsFail t p hp hk⟩
    · exact ⟨_, .unrelated t hqr hm⟩

theorem serverRoute_connected {cfg : Config} {s : State} {r reply : Route}
    (hr : ServerRoute cfg r reply) (hc : connected s r = true) : connected s reply = true := by
  cases r <;> cases reply <;> simp only [ServerRoute] at hr
  · rfl
  · subst hr
    exact hc

theorem receive_askedConnected {cfg : Config} {route : Route} {m : Message} {size : Nat}
    {t u : State} (h : Receive cfg route m size t u) (hc : connected t route = true)
    (ht : AskedConnected t) : AskedConnected u := by
  cases h with
  | unrelated => exact ht
  | notForServer => exact ht
  | serverOversize => exact ht
  | busyUdpDrop => exact ht
  | finish p r => exact ((sameHeld_recordRtt t p route).trans (sameHeld_finish _ p r)).askedConnected ht
  | canonical p => exact ((sameHeld_recordRtt t p route).trans (sameHeld_of rfl rfl rfl)).askedConnected ht
  | truncated p => exact ((sameHeld_recordRtt t p route).trans (sameHeld_of rfl rfl rfl)).askedConnected ht
  | serverFault p e imm =>
    exact ((sameHeld_recordRtt t p route).trans (sameHeld_removeServer _ p e imm)).askedConnected ht
  | ednsFallback p =>
    exact ((sameHeld_recordRtt t p route).trans (sameHeld_of rfl rfl rfl)).askedConnected ht
  | ednsFail p =>
    exact ((sameHeld_recordRtt t p route).trans (sameHeld_finish _ p _)).askedConnected ht
  | error => exact (sameHeld_of rfl rfl rfl).askedConnected ht
  | busy => exact (sameHeld_of rfl rfl rfl).askedConnected ht
  | question reply _ _ _ _ _ hr =>
    intro a ha
    simp only [keepQuestion, List.mem_append, List.mem_singleton] at ha
    rw [connected_congr rfl]
    rcases ha with ha | rfl
    · exact ht a ha
    · exact serverRoute_connected hr hc

theorem loseConnection_askedConnected {s : State} (key : Nat) (hs : AskedConnected s) :
    AskedConnected (loseConnection s key) := by
  intro a ha
  simp only [loseConnection, List.mem_filter] at ha
  obtain ⟨ha, hne⟩ := ha
  have hc := hs a ha
  revert hne hc
  generalize a.route = r
  intro hne hc
  cases r with
  | udp _ _ => rfl
  | tcp c =>
    simp only [connected, loseConnection, List.any_filter, List.any_eq_true, Bool.and_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq] at hc hne ⊢
    obtain ⟨x, hx, rfl⟩ := hc
    refine ⟨x, hx, ?_, rfl⟩
    intro hk
    exact hne (by rw [hk])

theorem answerAll_done {cfg : Config} {s t : State} (h : AnswerAll cfg s t) : t.asked = [] := by
  induction h with
  | done _ hq => exact hq
  | answer _ _ _ _ _ _ _ ih => exact ih

/-- Every step keeps every held question on a connected route. -/
theorem transition_askedConnected {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) (hs : AskedConnected s) : AskedConnected t := by
  cases h with
  | receive _ r _ _ hc hr =>
    exact receive_askedConnected hr (by rw [connected_touch]; exact hc)
      ((sameHeld_touch s r).askedConnected hs)
  | staleMessage => exact hs
  | duplicateHandle => exact hs
  | malformed r => exact ((sameHeld_touch s r).trans (sameHeld_of rfl rfl rfl)).askedConnected hs
  | malformedIgnored => exact hs
  | malformedClassicIgnored => exact hs
  | partialRead => exact hs
  | staleAnswer => exact hs
  | rejectZones => exact hs
  | drainEmpty => exact hs
  | established c _ =>
    intro a ha
    have hc := hs a ha
    revert hc
    generalize a.route = r
    intro hc
    cases r with
    | udp _ _ => rfl
    | tcp k =>
      simp only [connected, DnsEngine.established, List.any_append, Bool.or_eq_true] at hc ⊢
      exact Or.inl hc
  | closed key => exact loseConnection_askedConnected key hs
  | abortConnection key =>
    split
    · exact (sameHeld_of rfl rfl rfl).askedConnected (loseConnection_askedConnected key hs)
    · exact hs
  | answer a =>
    intro x hx
    rw [touch_asked] at hx
    rw [connected_touch]
    exact (connected_congr rfl x.route).trans (hs x (List.mem_filter.mp hx).1)
  | tick mid final _ _ hfinal =>
    have hnil := foldl_inv (fun t : State => t.asked = [])
      (fun acc c => enqueue (loseConnection acc c.key) (.close c.key))
      (fun b _ hb => by
        show (b.asked.filter _) = []
        rw [hb]
        rfl)
      (final.connections.filter (idleDue cfg final)) final (answerAll_done hfinal)
    intro a ha
    have ha' : a ∈ (closeIdle cfg final).asked := ha
    simp only [closeIdle] at ha'
    rw [hnil] at ha'
    cases ha'
  | _ => exact (sameHeld_of rfl rfl rfl).askedConnected hs

/-- From a state whose held questions are all connected, every input the
layers below can supply has a step. -/
theorem transition_total {cfg : Config} (hc : Admitted cfg) {s : State} (hs : AskedConnected s)
    {i : Input} (hi : InputBelow cfg s i) : ∃ o t, Transition cfg s i o t := by
  classical
  cases i with
  | lookup l =>
    by_cases hd : ∃ p ∈ s.lookups, p.request.handle = l.handle
    · exact ⟨_, _, .duplicateHandle s l hd⟩
    · by_cases hroom : LookupRoom cfg s
      · by_cases hv : l.Valid s
        · by_cases hdl : s.now < l.deadline
          · exact ⟨_, _, .lookup s l hv hdl hroom⟩
          · exact ⟨_, _, .expiredLookup s l hv (Nat.le_of_not_lt hdl) hroom⟩
        · exact ⟨_, _, .badLookup s l hv (fun p hp he => hd ⟨p, hp, he⟩) hroom⟩
      · exact ⟨_, _, .busyLookup s l (fun p hp he => hd ⟨p, hp, he⟩) hroom⟩
  | message r m size =>
    cases hcon : connected s r
    · exact ⟨_, _, .staleMessage s r m size hcon⟩
    · obtain ⟨u, hu⟩ := receive_total cfg hc.2 r m size (touch s r)
        (by rw [connected_touch]; exact hcon)
      exact ⟨_, _, .receive s u r m size hcon hu⟩
  | malformed r f =>
    by_cases hig : listening cfg s r = false ∨ connected s r = false ∨ f.header = none ∨
        ∃ h, f.header = some h ∧ h.qr = true
    · exact ⟨_, _, .malformedIgnored s r f hig⟩
    · have hl : listening cfg s r = true := by
        cases h : listening cfg s r
        · exact absurd (Or.inl h) hig
        · rfl
      have hcn : connected s r = true := by
        cases h : connected s r
        · exact absurd (Or.inr (Or.inl h)) hig
        · rfl
      obtain ⟨h, hh⟩ : ∃ h, f.header = some h := by
        cases h : f.header
        · exact absurd (Or.inr (Or.inr (Or.inl h))) hig
        · exact ⟨_, rfl⟩
      have hqr : h.qr = false := by
        cases hq : h.qr
        · rfl
        · exact absurd (Or.inr (Or.inr (Or.inr ⟨h, hh, hq⟩))) hig
      obtain ⟨reply, hreply⟩ := serverRoute_exists hc.2 hl
      exact ⟨_, _, .malformed s r reply f h hl hcn hh hqr hreply⟩
  | partialRead key => exact ⟨_, _, .partialRead s key⟩
  | established c => exact ⟨_, _, .established s c hi.1⟩
  | closed key => exact ⟨_, _, .closed s key⟩
  | connectFailed l r => exact ⟨_, _, .connectFailed s l r⟩
  | abortConnection key => exact ⟨_, _, .abortConnection s key⟩
  | serverIdlePolicy ms => exact ⟨_, _, .serverIdlePolicy s ms⟩
  | answer handle =>
    by_cases ha : ∃ a ∈ s.asked, a.handle = handle ∧ connected s a.route = true ∧ s.now < a.deadline
    · obtain ⟨a, ha, rfl, hcn, hd⟩ := ha
      exact ⟨_, _, .answer s a ha hcn hd⟩
    · exact ⟨_, _, .staleAnswer s handle ha⟩
  | replaceZones zs =>
    by_cases hz : ZonesValid zs
    · exact ⟨_, _, .replaceZones s zs hz⟩
    · exact ⟨_, _, .rejectZones s zs hz⟩
  | reduceUdp handle size =>
    obtain ⟨p, hp, rfl, he, hat, hn, h1, h2, h3⟩ := hi
    exact ⟨_, _, .reduceUdp s p size hp he hat hn h1 h2 h3⟩
  | entropy id port addr => exact ⟨_, _, .entropy s id port addr⟩
  | tick elapsed =>
    obtain ⟨t, ht⟩ := tick_total cfg s hs elapsed
    exact ⟨_, _, ht⟩
  | drain =>
    cases ho : s.output with
    | nil => exact ⟨_, _, .drainEmpty s ho⟩
    | cons o rest => exact ⟨_, _, .drain s o rest ho⟩

/-- Every state reached by the spec keeps held questions connected. -/
theorem Run.askedConnected {cfg : Config} {s t : State} {is : List Input}
    {os : List (Option Output)} (h : Run cfg s is os t) (hs : AskedConnected s) :
    AskedConnected t :=
  Admission.Run.invariant AskedConnected (fun _ _ _ _ hs step => transition_askedConnected step hs)
    h hs

/-- Totality from every state reachable from the initial state, without
assuming the held-question invariant of the caller. -/
theorem transition_total_from_run {cfg : Config} (hc : Admitted cfg) {s : State}
    {is : List Input} {os : List (Option Output)} (hr : Run cfg {} is os s)
    {i : Input} (hi : InputBelow cfg s i) : ∃ o t, Transition cfg s i o t :=
  transition_total hc (hr.askedConnected (by intro a ha; cases ha)) hi

private noncomputable def witnessStep (cfg : Config) (s : State) (i : Input) :
    Option Output × State := by
  classical
  exact if h : ∃ p : Option Output × State, Transition cfg s i p.1 p.2 then h.choose else (none, s)

private theorem witnessStep_refines {cfg : Config} (hc : Admitted cfg) {s : State}
    (hs : AskedConnected s) {i : Input} (hi : InputBelow cfg s i) :
    Transition cfg s i (witnessStep cfg s i).1 (witnessStep cfg s i).2 := by
  obtain ⟨o, t, ht⟩ := transition_total hc hs hi
  have hex : ∃ p : Option Output × State, Transition cfg s i p.1 p.2 := ⟨(o, t), ht⟩
  simp only [witnessStep, dite_eq_left hex]
  exact hex.choose_spec

private noncomputable def witnessEngine : Engine (Config × State) where
  start cfg := (cfg, {})
  step st i := let p := witnessStep st.1 st.2 i; (p.1, st.1, p.2)
  view := Prod.snd

private theorem witnessEngine_reachable {cfg : Config} (hc : Admitted cfg)
    {st : Config × State} (hr : witnessEngine.Reachable cfg st) :
    st.1 = cfg ∧ AskedConnected st.2 := by
  induction hr with
  | start => exact ⟨rfl, by intro a ha; cases ha⟩
  | step st i _ hi ih =>
    obtain ⟨heq, hinv⟩ := ih
    refine ⟨heq, ?_⟩
    change AskedConnected (witnessStep st.1 st.2 i).2
    change InputBelow cfg st.2 i at hi
    rw [← heq] at hi
    exact transition_askedConnected (witnessStep_refines (heq ▸ hc) hinv hi) hinv

/-- What an implementation of the engine and its host proves, for every
admitted configuration:
* `codec`: the codec meets the protocol's obligations with the receiver
  profile the engine assumes;
* `provision`: the host validates zone records against the concrete sender
  grammar before delivering `replaceZones` (`Provisioned`). Zone-content
  validation remains the engine's `ZonesValid` check;
* `start`: the engine starts in the spec's initial state;
* `refines`: from every reachable state, each step on an input the layers
  below can supply is a spec `Transition` with the same output;
* `deliver`: the reader hands over each received message as `Delivers`
  says;
* `read`: the TCP reader receives the available reservation slots computed
  by `readSlots`. With no slots it consumes no bytes. Otherwise one poll
  hands over one complete frame and leaves every following octet with TCP.
  An incomplete poll consumes nothing and reports `partialRead`.
  (RFC 1035 section 4.2.2, RFC 7766 sections 6.2.1.1 and 8);
* `writeSound`, `writeComplete`: the writer sends only what `Sends` allows
  for the output (octets `Writes` allows, on the output's own route), and
  sends whenever `Writes` allows any octets. This conditional codec contract
  does not establish that every reachable wire output has an encoding;
  that existence must be proved separately for mandatory delivery. -/
structure Obligations {σ : Type} (impl : Engine σ) (host : Host) : Prop where
  codec : Dns.Interface.Obligations receiverProfile host.codec
  provision : ∀ zs, host.provision zs = true ↔ Provisioned zs
  start : ∀ cfg, Admitted cfg → Initial cfg (impl.view (impl.start cfg))
  refines : ∀ cfg, Admitted cfg → ∀ st i, impl.Reachable cfg st →
    InputBelow cfg (impl.view st) i →
    Transition cfg (impl.view st) i (impl.step st i).1 (impl.view (impl.step st i).2)
  deliver : ∀ r b, Delivers r b (host.deliver r b)
  read : ∀ key slots s, StreamDelivers key slots s
    (host.read key slots s).1 (host.read key slots s).2
  writeSound : ∀ o w, host.write o = some w → Sends o w
  writeComplete : ∀ o, (∃ out, Writes o out) → (host.write o).isSome

/-- Every record accepted by the provisioning API has a checked RDATA
layout and an actual sender encoding context, including its owner and
embedded names. Invalid zone contents are separately refused by the engine. -/
theorem Obligations.provision_record {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {zs : List Zone} (hp : host.provision zs = true)
    {z : Zone} (hz : z ∈ zs) {r : RR} (hr : r ∈ z.records) : Dns.RR.WireValid r :=
  (h.provision zs).mp hp z hz r hr

/-- Every run of an implementation that meets the obligations is a spec
run, from every reachable state. -/
theorem Obligations.run_refines {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) :
    ∀ (is : List Input) (st : σ), impl.Reachable cfg st → impl.AllBelow cfg st is →
      Run cfg (impl.view st) is (impl.run st is).1 (impl.view (impl.run st is).2)
  | [], st, _, _ => Admission.Run.nil _
  | i :: is, st, hr, ⟨hb, hrest⟩ => by
    have step := h.refines cfg hc st i hr hb
    have rest := Obligations.run_refines h hc is (impl.step st i).2
      (Engine.Reachable.step st i hr hb) hrest
    exact Admission.Run.cons step rest

/-- From the start, every run is a spec run from the initial state. -/
theorem Obligations.start_run {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) (is : List Input)
    (hb : impl.AllBelow cfg (impl.start cfg) is) :
    Run cfg ({} : State) is (impl.run (impl.start cfg) is).1
      (impl.view (impl.run (impl.start cfg) is).2) := by
  have hs := (h.start cfg hc).2
  rw [← hs]
  exact h.run_refines hc is _ Engine.Reachable.start hb

/-- The writer's UDP queries decode at the receiver (RFC 1035 section 4,
RFC 6891 section 5). -/
theorem Obligations.query_decodes {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {l r : Endpoint} {m : Message} {out : Bytes}
    {route : Route} (hw : host.write (.query (.udp l r) m) = some (route, out)) : Dns.Valid out :=
  Dns.Interface.encodes_valid (h.writeSound _ _ hw).2.2.1

/-- A host that meets the obligations sends a UDP reply on the engine's
reply route, so from a permitted source to the requestor's endpoint
(RFC 2181 sections 4.1 and 4.2), and a TCP reply on the connection the
query came in on (RFC 7766 section 5). -/
theorem Obligations.reply_route {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} {query reply route : Route} {origin : Origin}
    {m : Message} {budget : Nat} {held : List RR} {out : Bytes}
    (hr : ServerRoute cfg query reply)
    (hw : host.write (.respond reply origin m budget held) = some (route, out)) :
    route = reply ∧
    match query, route with
    | .udp l r, .udp src dst =>
      Dns.UdpReplyAddressing (· ∈ cfg.unicastAddresses) cfg.unicastAddresses r l src dst
    | .tcp c, .tcp d => c = d
    | _, _ => False := by
  have hs := (h.writeSound _ _ hw).1
  simp only [Output.wire?, Option.some.injEq] at hs
  subst hs
  refine ⟨rfl, ?_⟩
  cases query with
  | udp l r =>
    cases reply with
    | udp src dst => exact serverRoute_replyAddressing hr
    | tcp _ => exact hr.elim
  | tcp c =>
    cases reply with
    | udp _ _ => exact hr.elim
    | tcp d => exact hr

/-- The engine and host obligations can be met together. The witness
selects permitted transitions and wire encodings; it establishes consistency
of the interface, without claiming a Rust implementation or wire liveness. -/
theorem obligations_satisfiable : ∃ impl : Engine (Config × State), ∃ host, Obligations impl host := by
  classical
  obtain ⟨codec, hcodec⟩ := Dns.Interface.obligations_satisfiable receiverProfile
  let deliver := fun r b => (delivers_exists r b).choose
  have hd : ∀ r b, Delivers r b (deliver r b) := fun r b => (delivers_exists r b).choose_spec
  let read := streamRead deliver
  let write := fun (o : Output) => match o.wire? with
    | some r => if h : ∃ out, Writes o out then some (r, h.choose) else none
    | none => none
  let provision := fun zs => decide (Provisioned zs)
  refine ⟨witnessEngine, ⟨codec, provision, deliver, read, write⟩, hcodec,
    (by intro zs; simp only [provision, decide_eq_true_eq]), ?_, ?_, hd, ?_, ?_, ?_⟩
  · intro cfg hc
    exact ⟨hc.1, rfl⟩
  · intro cfg hc st i hr hi
    obtain ⟨heq, hinv⟩ := witnessEngine_reachable hc hr
    change Transition cfg st.2 i (witnessStep st.1 st.2 i).1 (witnessStep st.1 st.2 i).2
    rw [heq]
    exact witnessStep_refines hc hinv hi
  · exact streamRead_sound hd
  · intro o w hw
    change write o = some w at hw
    dsimp only [write] at hw
    split at hw
    · rename_i r hr
      split at hw
      · cases hw
        rename_i h
        exact ⟨hr, h.choose_spec⟩
      · cases hw
    · cases hw
  · intro o ho
    change (write o).isSome
    obtain ⟨r, hr⟩ := writes_wire ho.choose_spec
    simp [write, hr, ho]

section InterfaceExamples

private def exampleQueryBytes : Bytes :=
  [0, 42, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 97, 0, 0, 1, 0, 1]
private def exampleQuery : Message :=
  ⟨⟨42, false, 0, false, false, false, false, 0, 0⟩, [⟨[[97]], 1, 1⟩], [], [], []⟩
private def exampleUdp : Route := .udp ⟨[127, 0, 0, 1], 53⟩ ⟨[127, 0, 0, 2], 53000⟩
private def exampleHost : Bytes := [127, 0, 0, 1]
private def exampleListener : Endpoint := ⟨exampleHost, 53⟩
private def exampleOpt : Opt := ⟨1232, 0, 0, true, 0, []⟩
private def exampleBadEdns : Bytes :=
  [0, 42, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1] ++ exampleQueryBytes.drop 12 ++
    [0, 0, 41, 4, 208, 0, 0, 128, 0, 0, 0, 255]

private theorem decodes_to {b : Bytes} {m : Message}
    (h : (match Dns.decodeWith receiverProfile b with
      | .ok x => decide (x = m)
      | .error _ => false) = true) :
    Dns.decodeWith receiverProfile b = .ok m := by
  split at h
  · rename_i x hx
    rw [hx, of_decide_eq_true h]
  · cases h

private theorem decode_fails {b : Bytes}
    (h : (match Dns.decodeWith receiverProfile b with
      | .ok _ => false
      | .error _ => true) = true) :
    ∃ e, Dns.decodeWith receiverProfile b = .error e := by
  split at h
  · cases h
  · rename_i e he
    exact ⟨e, he⟩

/-- RFC 1035 section 4.1: a 19-octet query for `a` A IN is delivered as that
message with its octet count; a wrong count is not a delivery. -/
example : Delivers exampleUdp exampleQueryBytes (.message exampleUdp exampleQuery 19) ∧
    ¬ Delivers exampleUdp exampleQueryBytes (.message exampleUdp exampleQuery 18) := by
  refine ⟨⟨rfl, decodes_to (by decide +kernel), rfl⟩, ?_⟩
  rintro ⟨_, _, h⟩
  exact absurd h (by decide)

/-- RFC 1035 section 4.1.1: cut after its header, the same query does not
decode, and the header survives for a FORMERR. -/
example : Delivers exampleUdp (exampleQueryBytes.take 12)
    (.malformed exampleUdp
      ⟨some (Dns.decodeHeader (exampleQueryBytes.take 12)), [], false, none⟩) := by
  refine ⟨rfl, decode_fails (by decide +kernel), ?_, ?_, ?_, fun _ _ => rfl, by decide +kernel⟩
  · decide +kernel
  · decide +kernel
  · intro hc
    exact absurd hc (by decide +kernel)

/-- RFC 1035 sections 4.1.1 and 4.1.2, RFC 7766 section 7: with the question
section cut off and no OPT seen, the host cannot hand the engine a question
for the FORMERR to echo. -/
example : ∀ f, Recovers (exampleQueryBytes.take 12) f → f.question = [] := by
  intro f hf
  exact hf.2.1.trans (by decide +kernel)

/-- RFC 3225 section 3 and RFC 6891 section 6.2.3: a trailing octet makes
decoding fail, but cannot change the decoded OPT's DO bit or payload size. -/
example : (∃ e, Dns.decodeWith receiverProfile exampleBadEdns = .error e) ∧
    ∀ f, Recovers exampleBadEdns f → f.knownOpt = some exampleOpt := by
  refine ⟨decode_fails (by decide +kernel), ?_⟩
  intro f hf
  exact hf.2.2.2.2.trans (by decide +kernel)

private def optThenCutTxt : Bytes :=
  [0, 42, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2] ++ exampleQueryBytes.drop 12 ++
    [0, 0, 41, 4, 208, 0, 0, 128, 0, 0, 0,
     0, 0, 16, 0, 1, 0, 0, 0, 0, 0, 1]

/-- A later malformed record cannot erase a safely decoded OPT's DO bit
or payload size (RFC 3225 section 3 and RFC 6891 section 6.2.3). -/
theorem recovered_opt_before_cut_record :
    (∃ e, Dns.decodeWith receiverProfile optThenCutTxt = .error e) ∧
    (Dns.optScan receiverProfile optThenCutTxt).count = 1 ∧
    ∀ f, Recovers optThenCutTxt f → f.knownOpt = some exampleOpt := by
  refine ⟨decode_fails (by decide +kernel), by decide +kernel, ?_⟩
  intro f hf
  exact hf.2.2.2.2.trans (by decide +kernel)

/-- Packetization preserves literal RDATA case before compression
(RFC 1035 sections 2.3.3 and 4.1.4). -/
theorem packetized_literal_rdata (hd : Header) (qs : List Question) :
    let r : RR := ⟨[], 2, 1, 60, .ns [[65]]⟩
    let x : RR := { r with rdata := .ns [[97]] }
    ¬ Packetized [] ⟨hd, qs, [r], [], []⟩ ⟨hd, qs, [x], [], []⟩ := by
  dsimp only
  intro h
  obtain ⟨x, hx, hs⟩ := h.2.2.2.1 _ (List.mem_singleton.mpr rfl)
  simp only [List.mem_singleton] at hx
  subst x
  exact (by decide : (RData.ns [[97]]) ≠ .ns [[65]]) hs.2.2.2

#print axioms recovered_opt_before_cut_record
#print axioms packetized_literal_rdata

/-- RFC 2181 section 5.2: the host cannot replace a singleton RRSet's TTL,
including a computed negative SOA TTL or a decremented remaining TTL. -/
example (r x : RR) : LowestTtlFrom [r] x ↔
    Dns.SameRRSet r x ∧ x.ttlRaw = r.ttlRaw := by
  simp [LowestTtlFrom]

/-- RFC 2181 section 5.2: an unequal RRSet uses its minimum; zero and an
arbitrarily large TTL do not meet the packetization contract. -/
example : let r : RR := ⟨[], 1, 1, 60, .a 1⟩
    let src := [r, { r with ttlRaw := 90, rdata := .a 2 }]
    LowestTtlFrom src r ∧
      ¬ LowestTtlFrom src { r with ttlRaw := 0 } ∧
      ¬ LowestTtlFrom src { r with ttlRaw := 2147483647 } := by
  simp +decide [LowestTtlFrom, Dns.SameRRSet, Dns.Name.Equiv]

/-- RFC 7766 section 8: a split length prefix emits exactly a partial
read; an empty stream emits none. -/
example (key : Nat) : StreamDelivers key 1 [0] [.partialRead key] [0] ∧
    ¬ StreamDelivers key 1 [0] [] [0] ∧ ¬ StreamDelivers key 1 [] [.partialRead key] [] := by
  simp [StreamDelivers, Dns.Interface.readFrame]

/-- RFC 2181 section 4.1: a listener on a unicast address replies from it.
A listener with no unicast address on the host has no legal reply source. -/
example : ReplySources
      { listeners := [exampleListener], sources := [], unicastAddresses := [exampleHost] } ∧
    ¬ ReplySources { listeners := [exampleListener], sources := [], unicastAddresses := [] } := by
  constructor
  · intro l hl
    simp at hl
    subst hl
    exact Or.inl (List.mem_singleton.mpr rfl)
  · intro h
    rcases h exampleListener (List.mem_singleton.mpr rfl) with own | some
    · cases own
    · exact some rfl

/-- A standard query for `a` A IN and `b` A IN with an OPT record
advertising 1232 octets: QDCOUNT 2, ARCOUNT 1. -/
private def twoQuestionBytes : Bytes :=
  [0, 42, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1,
   1, 97, 0, 0, 1, 0, 1,
   1, 98, 0, 0, 1, 0, 1,
   0, 0, 41, 4, 208, 0, 0, 0, 0, 0, 0]
private def twoQuestionQuery : Message :=
  ⟨⟨42, false, 0, false, false, false, false, 0, 0⟩, [⟨[[97]], 1, 1⟩, ⟨[[98]], 1, 1⟩], [], [],
    [.opt ⟨1232, 0, 0, false, 0, []⟩]⟩
private def twoQuestionConfig : Config :=
  { listeners := [exampleListener], sources := [], unicastAddresses := [exampleHost] }
/-- The engine's FORMERR for `twoQuestionQuery` (`Receive.error`). -/
private def twoQuestionFormErr : Message :=
  responseMessage twoQuestionConfig twoQuestionQuery ⟨false, 1, [], []⟩
/-- Its encoding: QR and RCODE 1, an empty question section, and an OPT advertising
the configured 4096 octets. -/
private def twoQuestionFormErrBytes : Bytes :=
  [0, 42, 128, 1, 0, 0, 0, 0, 0, 0, 0, 1,
   0, 0, 41, 16, 0, 0, 0, 0, 0, 0, 0]

private theorem senderDecodes_to {b : Bytes} {m : Message}
    (h : (match Dns.decode b with
      | .ok x => decide (x = m)
      | .error _ => false) = true) :
    Dns.decode b = .ok m := by
  split at h
  · rename_i x hx
    rw [hx, of_decide_eq_true h]
  · cases h

/-- RFC 1035 section 4.1 and RFC 9619 section 4: the two-question query
decodes, and the engine answers it with FORMERR. -/
example : Delivers exampleUdp twoQuestionBytes (.message exampleUdp twoQuestionQuery 37) ∧
    immediateError twoQuestionQuery = some Dns.Rcode.formErr :=
  ⟨⟨rfl, decodes_to (by decide +kernel), rfl⟩, by decide⟩

/-- RFC 9619 section 4 limits the FORMERR to at most one question.
The empty question section and OPT fit RFC 6891 section 7. -/
theorem twoQuestion_formErr_writes : Writes (serverOutput twoQuestionConfig exampleUdp twoQuestionQuery ⟨false, 1, [], []⟩ [])
    twoQuestionFormErrBytes := by
  have literal : twoQuestionFormErr =
      ⟨⟨42, true, 0, false, false, false, false, 0, 1⟩, [], [], [],
        [.opt ⟨4096, 0, 0, false, 0, []⟩]⟩ := by decide
  have records : twoQuestionFormErr.records = [] := by decide
  have sender : Dns.SenderRules twoQuestionFormErr := by
    refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
    any_goals intro r hr; rw [records] at hr; cases hr
    · intro r hr x hx
      rw [literal] at hr
      simp at hr
      subst hr
      cases hx
    · intro r hr
      rw [literal] at hr
      simp at hr
    · intro o ho
      rw [literal] at ho
      simp [Dns.Message.opt?] at ho
      subst ho
      decide
    · intro pre x post h _
      rw [literal] at h
      rcases pre with _ | ⟨p, pre⟩ <;> simp_all
  have encodes : Dns.Encodes twoQuestionFormErr twoQuestionFormErrBytes :=
    ⟨⟨twoQuestionFormErr, senderDecodes_to (by decide +kernel), rfl⟩, by decide +kernel, sender⟩
  have responds : Dns.ResponseTo twoQuestionQuery twoQuestionFormErr := by
    refine ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, by decide, List.nil_sublist _⟩),
      (fun h => absurd h (by decide)), ?_, ?_, sender⟩
    · intro o ho
      cases ho
      exact ⟨⟨_, rfl, rfl, rfl⟩, by decide⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro a ha
        rw [records] at ha
        cases ha
      · rw [records]
        exact List.Pairwise.nil
      all_goals rw [literal]; simp [Dns.Message.additionalRRs]
  show ResponseWire (.query twoQuestionQuery) twoQuestionFormErr
    (responseBudget twoQuestionConfig exampleUdp twoQuestionQuery) [] twoQuestionFormErrBytes
  refine ⟨twoQuestionFormErr, some twoQuestionFormErrBytes, twoQuestionFormErr, ?_, ?_⟩
  · rw [literal]
    simp [Packetized, Dns.AdditionalAddresses, Dns.Message.additionalRRs]
  · refine ⟨responds, rfl, encodes, responds, encodes, by decide, fun _ _ _ => rfl,
      fun h => absurd h (by decide), ⟨rfl, List.Sublist.refl _, List.Sublist.refl _,
        List.Sublist.refl _, List.Sublist.refl _⟩, ?_, ?_⟩
    · rw [records]
      simp only [List.not_mem_nil, false_and, exists_false, iff_false]
      decide
    · intro r hr
      rw [records] at hr
      cases hr

/-- The old response copied both questions. RFC 9619 section 4 rejects it,
including when its bytes would fit the transport budget. -/
theorem copied_multiple_questions_rejected : ¬ ∃ out, Writes (.respond exampleUdp (.query twoQuestionQuery)
    { twoQuestionFormErr with question := twoQuestionQuery.question }
    (responseBudget twoQuestionConfig exampleUdp twoQuestionQuery) []) out := by
  rintro ⟨out, full, fb, sent, packetized, truncation⟩
  have sender := truncation.1.2.2.2.2.2.2.2.2
  have bound := sender.2.2.2.2.2.2.2.2.2
  have hh := packetized.1
  have hq := packetized.2.1
  have hop : full.header.opcode.val = 0 := by rw [hh]; rfl
  have := bound hop
  rw [hq] at this
  exact absurd this (by decide)

#print axioms twoQuestion_formErr_writes
#print axioms copied_multiple_questions_rejected

/-- A name of four 61-octet labels, 249 octets uncompressed, ending in a
label of the letter `c`. Three such names ending in `x`, `y` and `z` share
no suffix, so their questions take 759 octets in every encoding. -/
private def longName (c : UInt8) : Name :=
  [List.replicate 61 97, List.replicate 61 97, List.replicate 61 97, List.replicate 61 c]
private def longQuestions : List Question :=
  [⟨longName 120, 1, 1⟩, ⟨longName 121, 1, 1⟩, ⟨longName 122, 1, 1⟩]
private def longQuestionBytes : Bytes :=
  (longQuestions.map fun q => q.qname.flat ++ [0, 1, 0, 1]).flatten
private def optBytes512 : Bytes := [0, 0, 41, 2, 0, 0, 0, 0, 0, 0, 0]
private def overflowQueryBytes : Bytes :=
  [0, 42, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1] ++ longQuestionBytes ++ optBytes512
private def overflowQuery : Message :=
  ⟨⟨42, false, 0, false, false, false, false, 0, 0⟩, longQuestions, [], [],
    [.opt ⟨512, 0, 0, false, 0, []⟩]⟩
private def twoOptBytes : Bytes :=
  [0, 42, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2] ++ longQuestionBytes ++ optBytes512 ++ optBytes512
private def twoOptFailure : DecodeFailure :=
  ⟨some (Dns.decodeHeader twoOptBytes), longQuestions, true, none⟩

example : LastLabelsDistinct longQuestions ∧ 12 + questionOctets longQuestions = 771 := by
  decide +kernel

/-- RFC 9619 section 4 against RFC 6891 sections 6.2.3 and 7 on UDP: a
782-octet query with the three long questions and an OPT record offering
512 octets is delivered and accepted (`serverSizeOk`: the responder's
receive size), and the engine answers it with FORMERR (`Receive.error`).
The response has an empty question section instead of copying forbidden
questions, and still carries the OPT. -/
example : Delivers exampleUdp overflowQueryBytes (.message exampleUdp overflowQuery 782) ∧
    immediateError overflowQuery = some Dns.Rcode.formErr ∧
    serverSizeOk twoQuestionConfig exampleUdp overflowQuery 782 = true ∧
    (responseMessage twoQuestionConfig overflowQuery ⟨false, 1, [], []⟩).question = [] := by
  refine ⟨⟨rfl, decodes_to (by decide +kernel), by decide +kernel⟩, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- RFC 6891 section 6.1.1 against RFC 1035 section 4.2.1 on UDP: the same
three questions with two OPT records do not decode, and a FORMERR MUST be
returned (`Dns.MustReplyFormErr`). The engine queues one
(`Transition.malformed`). Its question section is empty as RFC 9619
section 4 requires for the old response with three questions to be avoided. -/
example : Delivers exampleUdp twoOptBytes (.malformed exampleUdp twoOptFailure) ∧
    Dns.MustReplyFormErr receiverProfile twoOptBytes ∧
    Transition twoQuestionConfig {} (.malformed exampleUdp twoOptFailure) none
      (enqueue (touch {} exampleUdp)
        (malformedOutput twoQuestionConfig exampleUdp twoOptFailure
          (Dns.decodeHeader twoOptBytes))) ∧
    (responseMessage twoQuestionConfig
      (failureMessage twoOptFailure (Dns.decodeHeader twoOptBytes)) ⟨false, 1, [], []⟩).question = [] := by
  refine ⟨⟨rfl, decode_fails (by decide +kernel), by decide +kernel, by decide +kernel,
      fun _ => rfl, fun h => absurd h (by decide +kernel), by decide +kernel⟩,
    (by unfold Dns.MustReplyFormErr; decide +kernel), ?_, ?_⟩
  · exact Transition.malformed _ _ _ _ _ (by decide +kernel) rfl rfl (by decide +kernel)
      ⟨rfl, rfl, Or.inl ⟨rfl, List.mem_singleton.mpr rfl⟩⟩
  · decide +kernel

end InterfaceExamples


/-! ## The engine refines the protocol spec: rules stated, proofs to follow

`DnsRefinesProtocol` proves the wire clauses (queries, replies, responses,
transport). `Refines` below states, against the protocol's own predicates,
the further protocol rules that bind this engine. It is a statement: each
field is a proposition a proof file discharges, and none is assumed by
anything here. -/

namespace Refinement

/-- A state the spec reaches from its start on inputs the layers below can
supply. -/
inductive Reached (cfg : Config) : State → Prop
  | start (s : State) : Initial cfg s → Reached cfg s
  | step (s t : State) (i : Input) (o : Option Output) : Reached cfg s →
      InputBelow cfg s i → Transition cfg s i o t → Reached cfg t

/-- The local endpoint of every UDP query outstanding in `s`, one entry per
query. -/
def udpSources (s : State) : List Endpoint :=
  (s.lookups.flatMap (·.attempts)).filterMap fun a =>
    match a.route with
    | .udp l _ => some l
    | .tcp _ => none

/-- RFC 2181 sections 10.2 and 10.3 and RFC 2782 Target, for the targets
this server holds no authoritative data for. "The domain name used as the
value of a NS resource record, or part of the value of a MX resource record
must not be an alias", it "must have as its value one or more address
records", and "the value of a PTR record must not be an alias". The server
checks the targets it is authoritative for (`localTargetsOK`). For every
other target the facts are the other authorities': `external` is the data
they hold. It holds nothing for a name this server is authoritative for,
and for each such target of a served record it holds no alias and, where an
address is required, an address. This is the zone administrator's
obligation when provisioning; the engine cannot see `external`, and no
proof may choose it. -/
def ExternalTargetsValid (zs : List Zone) (external : List RR) : Prop :=
  (∀ x ∈ external, nodeAt zs x.name x.rclass = none) ∧
  ∀ r ∈ sourceRecords zs, ∀ target ∈ targetRequirements r,
    nodeAt zs target.1 r.rclass = none →
      ¬ Dns.isAlias external target.1 r.rclass ∧
      (target.2 = true → Dns.hasAddress external target.1 r.rclass)

/-- RFC 2181 sections 10.2 and 10.3 and RFC 2782 Target over the whole
data: no target of a served PTR, NS, MX or SRV record is an alias, and each
NS, MX and SRV target has an address, in this server's data together with
the other authorities'. -/
def TargetRules (zs : List Zone) (external : List RR) : Prop :=
  ∀ r ∈ sourceRecords zs, ∀ target ∈ targetRequirements r,
    ¬ Dns.isAlias (sourceRecords zs ++ external) target.1 r.rclass ∧
    (target.2 = true → Dns.hasAddress (sourceRecords zs ++ external) target.1 r.rclass)

/-- What the engine spec owes the protocol spec beyond the wire clauses of
`DnsRefinesProtocol`. -/
structure Refines (cfg : Config) : Prop where
  /-- RFC 5452 section 9.1 (`Dns.ResolverResponseMatches`): a UDP reply the
  engine matches to a transmission came from the address the query went to,
  to the address and port it left from, with its ID and question. -/
  matchesUdp : ∀ (a : Attempt) (l r : Endpoint) (m : Message),
    Matches a (.udp l r) m → Dns.ResolverResponseMatches l r r l (queryMessage a) m
  /-- The same on TCP, with the connection's endpoints. -/
  matchesTcp : ∀ (s : State) (a : Attempt) (c : Connection) (m : Message),
    Reached cfg s → c ∈ s.connections → Matches a (.tcp c.key) m →
    Dns.ResolverResponseMatches c.localEndpoint c.remote c.remote c.localEndpoint
      (queryMessage a) m
  /-- RFC 5452 section 9.1, "A mismatch and the response MUST be considered
  invalid" (`Dns.ResolverResponseValid`): a received message changes a
  lookup only when it matches one of its transmissions. -/
  mismatchInvalid : ∀ (s t : State) (route : Route) (m : Message) (size : Nat)
    (o : Option Output), Reached cfg s → Transition cfg s (.message route m size) o t →
    t.lookups ≠ s.lookups → ∃ p, ReplyMatches s route m p size
  /-- RFC 5452 section 9.2 (`Dns.UnpredictableQueryIdentity`,
  `Dns.SourceAddressUnpredictableRecommended`): an ideal source gives, from
  each source address, unpredictable IDs and ports over the full ranges,
  and, for each ID and usable port, an unpredictable source address. -/
  unpredictable : ∀ weight, IdealEntropy cfg weight →
    (∀ addr ∈ cfg.sourceAddresses,
      Dns.UnpredictableQueryIdentity (fun port => port ∉ cfg.excludedPorts)
        (fun history id port => weight history id port addr)) ∧
    (∀ id port, UsablePort cfg port →
      Dns.SourceAddressUnpredictableRecommended cfg.sourceAddresses
        (fun history addr => weight history id port addr))
  /-- RFC 5452 section 9.2 (`Dns.OutstandingPortsDiffer`): no two outstanding
  UDP queries share a source port. -/
  portsDiffer : ∀ s, Reached cfg s → Dns.OutstandingPortsDiffer (udpSources s)
  /-- RFC 1035 sections 4.2.1 and 4.2.2 (`Dns.QueryAddressing`): every query
  goes to port 53, with no condition on the caller's servers. -/
  queriesToPort53 : ∀ (s t : State) (i : Input) (route : Route) (m : Message),
    Reached cfg s → Transition cfg s i (some (.query route m)) t →
    match route with
    | .udp _ r => Dns.QueryAddressing r
    | .tcp key => ∀ c ∈ s.connections, c.key = key → Dns.QueryAddressing c.remote
  /-- RFC 2181 section 5.4.1 (`Dns.ConflictingZoneLoad`): a zone set found
  erroneous is not loaded and is diagnosed; a valid one is loaded. -/
  zoneLoad : ∀ (s t : State) (zs : List Zone) (o : Option Output),
    Transition cfg s (.replaceZones zs) o t →
    (¬ ZonesValid zs → t = s ∧ ∃ d, o = some (.zonesRefused d)) ∧
    (ZonesValid zs → t.zones = zs ∧ o = none)
  /-- RFC 2181 sections 5.2 and 5.3.2 (`Dns.ZoneTtlsUniform`): a loaded zone
  has one TTL per RRSet. -/
  zoneTtls : ∀ zs, ZonesValid zs → ∀ z ∈ zs, Dns.ZoneTtlsUniform z.records
  /-- RFC 2181 sections 5.1 and 5.3.1 (`Dns.AnswerRRSetsComplete`): the
  answer holds every record of each RRSet it draws from the held addresses. -/
  answerSets : ∀ zs, ZonesValid zs → ∀ (q : Message) (qn : Question), q.question = [qn] →
    Dns.AnswerRRSetsComplete (availableAddresses zs) q
      (responseMessage cfg q (authorityPlan zs cfg.workLimit qn))
  /-- RFC 2181 sections 10.2 and 10.3 and RFC 2782 (`Dns.TargetsNotAliases`,
  `Dns.NsMxTargetsHaveAddresses`, `Dns.SrvTargetsValid`): the loaded zones
  meet the target rules whenever the other authorities' data does. -/
  targets : ∀ zs external, ZonesValid zs → ExternalTargetsValid zs external →
    TargetRules zs external
  /-- RFC 1035 sections 4.2 and 4.2.1 (`Dns.AxfrTransportOk`,
  `Dns.AxfrQueryTransportOk`): a standard query for AXFR is answered with an
  error and no zone data, on UDP as on TCP, and the engine sends no AXFR
  query. -/
  axfr : (∀ q : Message, q.header.opcode.val = 0 →
      (∃ qn ∈ q.question, qn.qtype.val = Dns.RRType.axfr) → (immediateError q).isSome) ∧
    (∀ (s t : State) (i : Input) (route : Route) (m : Message),
      Reached cfg s → Transition cfg s i (some (.query route m)) t →
      ∀ on, Dns.AxfrQueryTransportOk m on)
  /-- RFC 6891 sections 6.1.2 and 6.1.4 (`Dns.OptProcessing`): unknown
  options, reserved flags and option order change neither the response OPT
  nor the error a query gets. -/
  optIgnored : ∀ rcode,
    Dns.OptProcessing (fun _ => false) (fun o => responseOpt cfg (some o) rcode)

end Refinement

end Interface

end DnsEngine
