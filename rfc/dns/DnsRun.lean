import DnsResolver

/-!
# What DNS endpoints must do over a run

`DnsProtoSpec` and `DnsResolver` state what each message must be: a reply
"MUST" carry this, a query "MUST NOT" carry that. Some RFC sentences instead
require an endpoint to act: to return a reply, to take up a pipelined query,
to query again, to give up and return a soft error, to cache a negative
answer. Stated only over a message the endpoint chose to send, those
obligations hold for an endpoint that never sends anything. This file states
them over runs: what a responder received and sent back, and what a
requestor sent, received and returned for one lookup.

Every rule that constrains a message enters as the `DnsProtoSpec` or
`DnsResolver` definition that states it; the new rules are the ones that
require an act, each with its RFC sentence above it.
-/

namespace Dns.Run

open TimersSpec

open Dns.Resolver

/-! ## Responders -/

/-- The size of the channel a response to the query `q` goes out on (RFC
1035 4.2.1 and 4.2.2, RFC 6891 6.2.3-6.2.5): the query's UDP limit, or the
largest message a TCP frame carries. -/
def channelLimit (on : Transport) (q : Message) : Nat :=
  match on with
  | .udp => udpResponseLimit q
  | .tcp _ => tcpMessageLimit

/-- One DNS message a responder received and the reply it sent for it, if
any. `query` is the octets received: a UDP datagram's payload, or one
complete frame's body on the TCP connection `on` names (RFC 1035 4.2.2,
`deframe`). `src` and `dst` are the endpoints the query came from and went
to. `reply` is the reply's source and destination and its octets (on TCP,
the body of the frame written back on the same connection).
`sessionUnavailable` records whether a TCP session was closed by the client
or otherwise interrupted before the reply could be sent (RFC 7766 6.2.4). -/
structure Served where
  on : Transport
  src : Endpoint
  dst : Endpoint
  query : Bytes
  reply : Option (Endpoint × Endpoint × Bytes)
  sessionUnavailable : Bool := false

/-- What a responder is: the receiver profile it decodes with
(`ReceiverDecodes`), the RRs it vouches for (`AuthenticByPolicy`;
`fun _ => False` for a server that validates nothing), the source addresses
it may reply from and its own addresses (`UdpReplyAddressing`), the
authoritative zones it serves `(zone, class, configured RRs)`, all RRs it
holds (`held`), whether recursion is available (`recursionAvailable`), and
which OPCODEs it supports (`supportedOpcode`, default only QUERY = 0), and
the largest UDP payload it sends (`udpPayload`, `responderLimit`; by default
what one datagram carries). -/
structure Responder where
  opq : Bool
  authentic : RR → Prop
  permitted : Bytes → Prop
  addresses : List Bytes
  zones : List (Zone × Fin (2 ^ 16) × List RR) := []
  held : List RR := []
  recursionAvailable : Bool := false
  supportedOpcode : Fin 16 → Bool := fun op => op.val == Opcode.query
  udpPayload : Nat := udpMaxPayload

/- RFC text (verbatim):
RFC 1035 4.1.1:
  TC              TrunCation - specifies that this message was truncated
                  due to length greater than that permitted on the
                  transmission channel.

RFC 6891 6.2.3:
  The requestor's UDP payload size (encoded in the RR CLASS field) is
  the number of octets of the largest UDP payload that can be
  reassembled and delivered in the requestor's network stack.  Note
  that path MTU, with or without fragmentation, could be smaller than
  this.

RFC 6891 6.2.4:
  The responder's maximum payload size can change over time but can
  reasonably be expected to remain constant between two closely spaced
  sequential transactions
-/
/-- The size of the channel a response from responder `p` to the query `q`
goes out on: over TCP the largest message a frame carries; over UDP the
query's limit (`udpResponseLimit`), and no more than the responder's own
maximum payload `p.udpPayload` (RFC 6891 6.2.4: "The responder's maximum
payload size"), at least 512 (RFC 1035 4.2.1). The requestor's size may be
more than the path carries (RFC 6891 6.2.3: "Note that path MTU, with or
without fragmentation, could be smaller than this"); a longer response is
truncated (RFC 1035 4.1.1: TC "specifies that this message was truncated due
to length greater than that permitted on the transmission channel"). -/
def responderLimit (p : Responder) (on : Transport) (q : Message) : Nat :=
  match on with
  | .udp => min (udpResponseLimit q) (max 512 p.udpPayload)
  | .tcp _ => tcpMessageLimit

/- RFC text (verbatim):
RFC 8906 3.1.4:
  The use of previously undefined opcodes is to be expected.  Since the
  DNS was first defined, two new opcodes have been added, UPDATE and
  NOTIFY.

  NOTIMP is the expected rcode to an unknown or unimplemented opcode.

      |  NOTE: while new opcodes will most probably use the current
      |  layout structure for the rest of the message, there is no
      |  requirement that anything other than the DNS header match.
-/
/-- The OPCODE of the received octets `b` (RFC 1035 4.1.1: bits 1 to 4 of
the third octet). -/
def receivedOpcode (b : Bytes) : Fin 16 := ⟨octet b 2 / 8 % 16, Nat.mod_lt _ (by decide)⟩

/-- The reply to octets `b` that do not decode, whose OPCODE the responder
does not implement: "NOTIMP is the expected rcode to an unknown or
unimplemented opcode" (RFC 8906 3.1.4), and only the header need match the
layout of a query (the note of RFC 8906 3.1.4). The
header fields are copied and OPT follows the received octets as for
`FormErrReply`; the question section may be left empty
(`ResponseQuestions`, `UnsupportedQuestionError`). -/
def NotImpOctetsReply (opq : Bool) (b : Bytes) (r : Message) : Prop :=
  12 ≤ b.length ∧ octet b 2 / 128 = 0 ∧
  (∃ err, decodeWith opq b = .error err) ∧
  r.header.qr = true ∧ r.header.id.val = be16 b 0 ∧ r.header.opcode.val = octet b 2 / 8 % 16 ∧
  r.header.rd = (octet b 2 % 2 == 1) ∧
  r.rcode = Rcode.notImp ∧
  (∀ qs, receivedQuestions b = some qs →
    ResponseQuestions r.header.opcode r.rcode qs r.question) ∧
  (1 ≤ (optScan opq b).count → ∃ o, r.opt? = some o ∧ o.version.val = 0) ∧
  (∀ qo, recoveredOpt opq b = some qo → ∃ ro, r.opt? = some ro ∧ ro.dnssecOk = qo.dnssecOk) ∧
  ((optScan opq b).count = 0 → (optScan opq b).complete = true → r.opt? = none) ∧
  SenderRules r

/-- The reply responder `p` owes to octets `b` that do not decode: FORMERR
(`FormErrReply`) when it implements their OPCODE, NOTIMP
(`NotImpOctetsReply`, RFC 8906 3.1.4) when it does not. -/
def UndecodedReply (p : Responder) (b : Bytes) (r : Message) : Prop :=
  (p.supportedOpcode (receivedOpcode b) = true → FormErrReply p.opq b r) ∧
  (p.supportedOpcode (receivedOpcode b) = false → NotImpOctetsReply p.opq b r)

/- RFC text (verbatim):
RFC 1034 4.3.5:
  When the poll shows that the zone has changed, then the secondary server
  must request a zone transfer via an AXFR request for the zone.  The AXFR
  may cause an error, such as refused, but normally is answered by a
  sequence of response messages.  The first and last messages must contain
  the data for the top authoritative node of the zone.
-/
/-- RFC 1034 4.3.5: the response to an AXFR query is an error ("The AXFR may
cause an error, such as refused") or the start of the transfer, whose first
message holds "the data for the top authoritative node of the zone": an
SOA first in its answer. NOERROR with no zone data is neither. -/
def AxfrAnswerOk (q full : Message) : Prop :=
  (∃ qn ∈ q.question, qn.qtype.val = RRType.axfr) →
    full.rcode ≠ Rcode.noError ∨ ∃ rr, full.answer.head? = some rr ∧ rr.type.val = RRType.soa

/-- A query that asks for no AXFR meets `AxfrAnswerOk`, whatever the
response. -/
theorem axfrAnswerOk_of_not {q full : Message}
    (h : ∀ qn ∈ q.question, qn.qtype.val ≠ RRType.axfr) : AxfrAnswerOk q full :=
  fun ⟨qn, hm, hq⟩ => absurd hq (h qn hm)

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

RFC 8906 1:
  The DNS has response codes that cover almost any conceivable query
  response.  A nameserver should be able to respond to any conceivable
  query using them.  There should be no need to drop queries because a
  nameserver does not understand them.

  Unless a nameserver is under attack, it should respond to all DNS
  requests directed to it.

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

RFC 2181 4:
  Most, if not all, DNS clients, expect the address from which a reply
  is received to be the same address as that to which the query
  eliciting the reply was sent.  This is true for servers acting as
  clients for the purposes of recursive query resolution, as well as
  simple resolver clients.  The address, along with the identifier (ID)
  in the reply is used for disambiguating replies, and filtering
  spurious responses.  This may, or may not, have been intended when
  the DNS was designed, but is now a fact of life.

RFC 9619 4:
  A DNS message with OPCODE = 0 and QDCOUNT > 1 MUST be treated as an
  incorrectly formatted message.  The value of the RCODE parameter in
  the response message MUST be set to 1 (FORMERR).

RFC 1035 4.2.1:
  Messages carried by UDP are restricted to 512 bytes (not counting the IP
  or UDP headers).  Longer messages are truncated and the TC bit is set in
  the header.

RFC 6891 6.2.3:
  Values lower than 512 MUST be treated as equal to 512.

RFC 4035 3.1.6:
  A security-aware name server MUST NOT set the AD bit in a response
  unless the name server considers all RRsets in the Answer and
  Authority sections of the response to be authentic.

RFC 7766 5:
  In addition, it is noted that all recursive and authoritative servers
  MUST send responses using the same transport as the query arrived on.
  In the case of TCP, this MUST also be the same connection.
-/
/- RFC text (verbatim):
RFC 1034 4.3.5:
  When the poll shows that the zone has changed, then the secondary server
  must request a zone transfer via an AXFR request for the zone.  The AXFR
  may cause an error, such as refused, but normally is answered by a
  sequence of response messages.

RFC 6895 3.1:
  There are currently three Meta-TYPEs assigned: OPT [RFC6891], TSIG
  [RFC2845], and TKEY [RFC2930].  There are currently five QTYPEs
  assigned: * (ALL/ANY), MAILA, MAILB, AXFR, and IXFR.
-/
/-- A zone transfer query (QTYPE AXFR or IXFR, RFC 6895 3.1) refused, with AA
clear: RFC 1034 4.3.5, "The AXFR may cause an error, such as refused". A
transfer copies a zone in bulk and is not the answer to a standard query
(the scope note of `DnsProtoSpec`), so the per-zone answer rules do not apply
to its refusal. -/
def TransferRefusal (q full : Message) : Prop :=
  (∃ qn ∈ q.question, qn.qtype.val = RRType.axfr ∨ qn.qtype.val = 251) ∧
  full.rcode = Rcode.refused ∧ full.header.aa = false

/- RFC text (verbatim):
RFC 1035 4.1.1:
                  2               Server failure - The name server was
                                  unable to process this query due to a
                                  problem with the name server.
-/
/-- RFC 1035 4.1.1, RCODE 2: "Server failure - The name server was unable to
process this query due to a problem with the name server". A server failure
carries no answer from the zones: AA clear, no answer and no authority RR. -/
def ServerFailure (full : Message) : Prop :=
  full.rcode = Rcode.servFail ∧ full.header.aa = false ∧ full.answer = [] ∧ full.authority = []

/- RFC text (verbatim):
RFC 4035 3.1.4.1:
   The DS resource record type is unusual in that it appears only on the
   parent zone's side of a zone cut.  For example, the DS RRset for the
   delegation of "foo.example" is stored in the "example" zone rather
   than in the "foo.example" zone.  This requires special processing
   rules for both name servers and resolvers, as the name server for the
   child zone is authoritative for the name at the zone cut by the
   normal DNS rules but the child zone does not contain the DS RRset.

   If all the above conditions are met, however, the name server is
   authoritative for SNAME but cannot supply the requested RRset.  In
   this case, the name server MUST return an authoritative "no data"
   response showing that the DS RRset does not exist in the child zone's
   apex.  See Appendix B.8 for an example of such a response.
-/
/-- RFC 4035 3.1.4.1: the query `q` asks, in the class of the served zone
`z`, for a DS RRset, and another served zone `p` of that class has `z`'s
origin among its cuts. The DS RRset of that delegation "is stored in the
"example" zone rather than in the "foo.example" zone": at `z`'s origin the
zone above the cut answers the query (`DsAtCutRules`), not `z`. The zone
rules of `z` skip its origin then (their `parentDs` argument); every other
name the answer reaches in `z` keeps `z`'s rules. -/
def ParentDsAt (zones : List (Zone × Fin (2 ^ 16) × List RR)) (q : Message)
    (z : Zone × Fin (2 ^ 16) × List RR) : Prop :=
  (∃ qn ∈ q.question, qn.qtype.val = 43 ∧ qn.qclass = z.2.1) ∧
    ∃ p ∈ zones, p.2.1 = z.2.1 ∧ ∃ c ∈ p.1.cuts, Name.Equiv c z.1.origin

/-- RFC 4035 3.1.4.1 and RFC 2308 3: a DS query in class `cls` whose answer
reaches a cut `c` of the zone `z` (configured RRs `configured`), from the
question or along the answer's CNAME chain, is answered there from `z`, which
holds the DS RRset of the delegation: NOERROR, AA set when `c` is the
question's own name, every DS RR of `z` at `c` in the answer; when `z` holds
none, `z`'s SOA in the authority section with the negative TTL of
`NegativeSoaTtl` (the minimum of the SOA TTL and `ttlClamp` MINIMUM). -/
def DsAtCutRules (z : Zone) (cls : Fin (2 ^ 16)) (configured : List RR) (q full : Message) : Prop :=
  ∀ qn ∈ q.question, qn.qtype.val = 43 → qn.qclass = cls → ∀ n, AnswerName qn full.answer cls n →
    ∀ c ∈ z.cuts, Name.Equiv n c →
    full.rcode = Rcode.noError ∧ (Name.Equiv qn.qname c → full.header.aa = true) ∧
    (∀ a ∈ configured, a.rclass = cls → a.type.val = 43 → Name.Equiv a.name c →
      ∃ x ∈ full.answer, SameRR x a) ∧
    ((¬ ∃ a ∈ configured, a.rclass = cls ∧ a.type.val = 43 ∧ Name.Equiv a.name c) →
      ∀ s ∈ configured, s.type.val = RRType.soa → s.rclass = cls → Name.Equiv s.name z.origin →
        ∃ mn rn ser rf rt ex mi, s.rdata = .soa mn rn ser rf rt ex mi ∧
          ∃ sent ∈ full.authority, SameRR s sent ∧ sent.ttlRaw.val = min s.ttl (ttlClamp mi.val))

/-- The rules each served zone `z` of the responder's `zones` sets for the
response `full` to `q`: `ZoneAnswerComplete`, `ZoneWildcardRules` and
`NegativeSoaTtl`, skipping `z`'s origin for a DS query whose RRset a served
zone above the cut holds (`ParentDsAt`); and a DS query reaching one of `z`'s
cuts is answered from `z` (`DsAtCutRules`). The child keeps its authority for
every other QTYPE, for every other name, and for a DS query at its origin when
no served zone of its class has that cut (RFC 4035 3.1.4.1: an authoritative
"no data" response). -/
def ServedZoneRules (zones : List (Zone × Fin (2 ^ 16) × List RR)) (q full : Message)
    (z : Zone × Fin (2 ^ 16) × List RR) : Prop :=
  ZoneAnswerComplete z.1 z.2.1 z.2.2 q full (ParentDsAt zones q z) ∧
  ZoneWildcardRules z.1 z.2.1 z.2.2 q full (ParentDsAt zones q z) ∧
  NegativeSoaTtl z.1 z.2.2 q full (ParentDsAt zones q z) ∧
  DsAtCutRules z.1 z.2.1 z.2.2 q full

/-- `DsAtCutRules` binds only a DS query in the zone's class. -/
theorem dsAtCutRules_of_class {z : Zone} {cls : Fin (2 ^ 16)} {configured : List RR} {q full : Message}
    (h : ∀ qn ∈ q.question, qn.qtype.val = 43 → qn.qclass ≠ cls) :
    DsAtCutRules z cls configured q full :=
  fun qn hqn ht hc => absurd hc (h qn hqn ht)

/-- `DsAtCutRules` binds only a DS query. -/
theorem dsAtCutRules_of_type {z : Zone} {cls : Fin (2 ^ 16)} {configured : List RR} {q full : Message}
    (h : ∀ qn ∈ q.question, qn.qtype.val ≠ 43) : DsAtCutRules z cls configured q full :=
  fun qn hqn ht => absurd ht (h qn hqn)

/-- `DsAtCutRules` binds only at a cut: a zone without cuts meets it. -/
theorem dsAtCutRules_of_no_cuts {z : Zone} {cls : Fin (2 ^ 16)} {configured : List RR} {q full : Message}
    (h : z.cuts = []) : DsAtCutRules z cls configured q full := by
  intro _ _ _ _ _ _ c hc
  rw [h] at hc
  cases hc

/-- No DS question, no `ParentDsAt`. -/
theorem not_parentDsAt_of_type {zones : List (Zone × Fin (2 ^ 16) × List RR)} {q : Message}
    {z : Zone × Fin (2 ^ 16) × List RR} (h : ∀ qn ∈ q.question, qn.qtype.val ≠ 43) :
    ¬ ParentDsAt zones q z :=
  fun ⟨⟨qn, hqn, ht, _⟩, _⟩ => h qn hqn ht

/-- The zone rules without the skip (`parentDs` `False`) give them with any. -/
theorem zoneAnswerComplete_skip {z : Zone} {cls : Fin (2 ^ 16)} {configured : List RR} {q full : Message}
    (P : Prop) (h : ZoneAnswerComplete z cls configured q full) :
    ZoneAnswerComplete z cls configured q full P := by
  obtain ⟨hs, ha, h1, h2, h3, h4⟩ := h
  exact ⟨hs, ha, fun qn hqn hc n han hz => h1 qn hqn hc n han ⟨hz.1, fun h => h.1⟩,
    fun hr qn hqn hc h4 h5 n han hz => h2 hr qn hqn hc h4 h5 n han ⟨hz.1, fun h => h.1⟩,
    fun hr qn hqn hc n han hz => h3 hr qn hqn hc n han ⟨hz.1, fun h => h.1⟩,
    fun hr qn hqn hc n han hz => h4 hr qn hqn hc n han ⟨hz.1, fun h => h.1⟩⟩

theorem zoneWildcardRules_skip {z : Zone} {cls : Fin (2 ^ 16)} {configured : List RR} {q full : Message}
    (P : Prop) (h : ZoneWildcardRules z cls configured q full) :
    ZoneWildcardRules z cls configured q full P :=
  fun qn hqn hc n han hz => h qn hqn hc n han ⟨hz.1, fun h => h.1⟩

theorem negativeSoaTtl_skip {z : Zone} {configured : List RR} {q full : Message}
    (P : Prop) (h : NegativeSoaTtl z configured q full) : NegativeSoaTtl z configured q full P :=
  fun s hs ht he hn ⟨qn, hqn, hc, n, han, hz, hcn⟩ =>
    h s hs ht he hn ⟨qn, hqn, hc, n, han, ⟨hz.1, fun h => h.1⟩, hcn⟩

/-- `ServedZoneRules` from the zone's three answer rules (without the skip)
and `DsAtCutRules`. -/
theorem servedZoneRules_of {zones : List (Zone × Fin (2 ^ 16) × List RR)} {q full : Message}
    {z : Zone × Fin (2 ^ 16) × List RR}
    (h : ZoneAnswerComplete z.1 z.2.1 z.2.2 q full ∧ ZoneWildcardRules z.1 z.2.1 z.2.2 q full ∧
      NegativeSoaTtl z.1 z.2.2 q full)
    (hds : DsAtCutRules z.1 z.2.1 z.2.2 q full) : ServedZoneRules zones q full z :=
  ⟨zoneAnswerComplete_skip _ h.1, zoneWildcardRules_skip _ h.2.1, negativeSoaTtl_skip _ h.2.2, hds⟩

/-- Per-message answer obligations for a decoded query `q` answered with full
response `full` by responder `p` (RFC 1034, 1035, 2181, 2308, 3596, 4035, 6672):
* CD copied (`CdCopied`) and RA matches `p.recursionAvailable` (`RecursionResponseRules`);
* AA only for served zones (`AaOnlyForServedZones`);
* complete RRSets from `p.held` (`AnswerRRSetsComplete`), and an AXFR
  answered with an error or the zone's SOA first (`AxfrAnswerOk`, RFC 1034
  4.3.5), and required additional addresses (`AdditionalAddresses`);
* unsupported OPCODE answered with `NotImpResponse` (except FORMERR overflow);
* for normal standard queries (OPCODE 0, no QDCOUNT overflow, EDNS v0 or none),
  every served zone obeys `ServedZoneRules` (`ZoneAnswerComplete`,
  `ZoneWildcardRules` and `NegativeSoaTtl`, but at its origin for a DS query
  that a served zone above the cut answers, and `DsAtCutRules`, RFC 4035
  3.1.4.1), unless the response refuses a zone transfer (`TransferRefusal`,
  RFC 1034 4.3.5) or reports a server failure (`ServerFailure`, RFC 1035
  4.1.1);
* a CNAME loop the answer follows is signalled as an error, not NOERROR
  (`CnameLoopSignalledRecommended`, RFC 1034 3.6.2: "CNAME chains should be
  followed and CNAME loops signalled as an error"). -/
def ResponderFullOk (p : Responder) (q full : Message) : Prop :=
  CdCopied q full ∧
  (∃ pursued, RecursionResponseRules p.recursionAvailable pursued q full) ∧
  AaOnlyForServedZones (p.zones.map fun z => (z.1, z.2.1)) full ∧
  (AnswerRRSetsComplete p.held q full ∧ AxfrAnswerOk q full) ∧
  AdditionalAddresses p.held full ∧
  (p.supportedOpcode q.header.opcode = false → ¬ StandardQuestionOverflow q →
    NotImpResponse q full) ∧
  (q.header.opcode.val = Opcode.query → ¬ StandardQuestionOverflow q →
    (∀ o, q.opt? = some o → o.version.val = 0) →
    ¬ TransferRefusal q full → ¬ ServerFailure full →
    ∀ z ∈ p.zones, ServedZoneRules p.zones q full z) ∧
  CnameLoopSignalledRecommended q full

/-- Every RR of a CNAME chain is a CNAME. -/
theorem cnameChainFrom_cname {cls : Fin (2 ^ 16)} :
    ∀ {start : Name} {l : List RR}, CnameChainFrom cls start l → ∀ r ∈ l, r.type.val = RRType.cname
  | _, [], _, _, hr => by cases hr
  | _, _ :: _, ⟨ht, _, _, _, _, hrest⟩, r, hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ht
      · exact cnameChainFrom_cname hrest r hr

/-- `CnameLoopSignalledRecommended` holds when no CNAME of the answer points
at the owner of a CNAME of the answer: the answer holds no CNAME loop. -/
theorem cnameLoopSignalled_of_targets {q full : Message}
    (h : ∀ a ∈ full.answer, ∀ b ∈ full.answer, a.type.val = RRType.cname →
      b.type.val = RRType.cname → ∀ t, a.rdata = .cname t → ¬ Name.Equiv b.name t) :
    CnameLoopSignalledRecommended q full := by
  intro qn _ _ _ ⟨chain, last, t, hmem, hch, hlt, r, hr, hrt⟩ _
  have hl : last ∈ chain ++ [last] := List.mem_append_right _ (List.mem_singleton_self _)
  exact h last (hmem last hl) r (hmem r hr) (cnameChainFrom_cname hch last hl)
    (cnameChainFrom_cname hch r hr) t hlt hrt

/-- `CnameLoopSignalledRecommended` holds when the answer's one CNAME `c`
does not point at its own owner. -/
theorem cnameLoopSignalled_of_one {q full : Message} {c : RR} {t0 : Name}
    (hc : ∀ r ∈ full.answer, r.type.val = RRType.cname → r = c) (hrd : c.rdata = .cname t0)
    (hne : ¬ Name.Equiv c.name t0) : CnameLoopSignalledRecommended q full :=
  cnameLoopSignalled_of_targets fun a ha b hb hat hbt t ht => by
    rw [hc a ha hat, hrd] at ht
    cases ht
    rw [hc b hb hbt]
    exact hne

/-- `CnameLoopSignalledRecommended` holds when the answer holds no CNAME. -/
theorem cnameLoopSignalled_of_no_cname {q full : Message}
    (h : ∀ r ∈ full.answer, r.type.val ≠ RRType.cname) : CnameLoopSignalledRecommended q full :=
  cnameLoopSignalled_of_targets fun a ha _ _ hat _ _ _ => absurd hat (h a ha)

/-- The obligations on one served query, for a responder that implements
EDNS version 0 (RFC 6891 6.1.3: version 0 is full conformance).
* RFC 8906 1: every query (a header's octets at least, QR clear) gets a
  reply: "it should respond to all DNS requests directed to it", "There
  should be no need to drop queries because a nameserver does not
  understand them". So do, in particular, the queries the next three items
  name.
* RFC 6891 6.1.1 and 7: when the received octets carry more than one OPT
  record, or an OPT record with a problem in itself (`MustReplyFormErr`), "a
  FORMERR MUST be returned" (RFC 6891 7): a reply is sent.
* RFC 6891 6.1.3: a decoded query whose OPT asks for a VERSION this
  responder does not implement (anything but 0) gets a reply: "it MUST
  respond with RCODE=BADVERS". Which RCODE that reply carries is
  `ResponseTo` (BADVERS, or FORMERR first for RFC 9619 section 4).
* RFC 9619 4: a decoded standard query with `QDCOUNT > 1` (`StandardQuestionOverflow`)
  gets a reply ("The value of the RCODE parameter in the response message
  MUST be set to 1 (FORMERR)").
* Every reply sent is one the per-message rules allow: to octets that do
  not decode, an `UndecodedReply` (FORMERR, or NOTIMP for an OPCODE the
  responder does not implement, RFC 8906 3.1.4) obeying `ResponseRRSetRules`,
  `AdResponseRule`, and the channel size limit (UDP bounded by `recoveredOpt`
  payload size or 512, and by the responder's `udpPayload`; TCP bounded by
  `tcpMessageLimit`); to a decoded query, a `Truncation` on the channel the
  query came on at `responderLimit` (which includes `ResponseTo`, `Encodes`
  and the size limit), `AdResponseRule` (RFC 4035 3.1.6, 3.2.3), and
  `ResponderFullOk`.
* Addressing: a UDP reply follows `UdpReplyAddressing` (RFC 2181 4.1,
  4.2); a TCP reply goes back on the query's connection, between the same
  two endpoints (RFC 7766 5 and 6.2.4, `ResponseTransportOk`: a `Served`
  carries one transport for the query and its reply). -/
def ServedOk (p : Responder) (s : Served) : Prop :=
  ((∀ c, s.on = .tcp c → s.sessionUnavailable = false) →
    (MustReplyFormErr p.opq s.query ∨ (12 ≤ s.query.length ∧ octet s.query 2 / 128 = 0)) →
      s.reply.isSome) ∧
  ((∀ c, s.on = .tcp c → s.sessionUnavailable = false) →
    ∀ q, decodeWith p.opq s.query = .ok q → q.header.qr = false →
      (∃ o, q.opt? = some o ∧ o.version.val ≠ 0) → s.reply.isSome) ∧
  ((∀ c, s.on = .tcp c → s.sessionUnavailable = false) →
    ∀ q, decodeWith p.opq s.query = .ok q → q.header.qr = false →
      StandardQuestionOverflow q → s.reply.isSome) ∧
  ∀ rs rd rb, s.reply = some (rs, rd, rb) →
    ResponseTransportOk s.on s.on s.sessionUnavailable ∧
    (s.on = .udp → UdpReplyAddressing p.permitted p.addresses s.src s.dst rs rd) ∧
    (∀ c, s.on = .tcp c → rs = s.dst ∧ rd = s.src) ∧
    (∀ err, decodeWith p.opq s.query = .error err →
      ∃ r, Encodes r rb ∧ UndecodedReply p s.query r ∧
        ResponseRRSetRules r ∧ AdResponseRule p.authentic r ∧
        (match s.on with
         | .udp => rb.length ≤ match recoveredOpt p.opq s.query with
             | some o => max 512 o.udpPayloadSize.val
             | none => 512
         | .tcp _ => rb.length ≤ tcpMessageLimit) ∧
        (s.on = .udp → rb.length ≤ max 512 p.udpPayload)) ∧
    (∀ q, decodeWith p.opq s.query = .ok q →
      ∃ full fb r, Truncation (responderLimit p s.on q) q full fb r rb ∧
        AdResponseRule p.authentic r ∧ ResponderFullOk p q full)

/-- A responder's run: the queries it served, in order, and everything it
received on each TCP connection (connection number and octets). -/
structure ResponderRun where
  served : List Served
  streams : List (Nat × Bytes)

/-- The queries served on the TCP connection `c`, in order. -/
def ResponderRun.onConnection (run : ResponderRun) (c : Nat) : List Bytes :=
  (run.served.filter fun s => s.on == .tcp c).map Served.query

/- RFC text (verbatim):
RFC 7766 6.2.1.1:
  DNS servers (especially recursive) MUST expect to receive pipelined
  queries.  The server SHOULD process TCP queries concurrently, just as
  it would for UDP.  The server SHOULD answer all pipelined queries,
  even if they are received in quick succession.  The handling of
  responses to pipelined queries is covered in Section 7.

RFC 1035 4.2.2:
  The
  message is prefixed with a two byte length field which gives the message
  length, excluding the two byte length field.  This length field allows
  the low-level processing to assemble a complete message before beginning
  to parse it.
-/
/-- What a responder's run must do with its TCP connections, whichever kind of
responder it is:
* RFC 7766 6.2.1.1, "MUST expect to receive pipelined queries": the queries
  served on a TCP connection are exactly the complete frames received on it,
  in order (`PipelinedQueriesHandled`), so none is left untaken because an
  earlier one came first;
* each connection appears once, and every TCP query was received on one. -/
abbrev ResponderRun.StreamsHandled (run : ResponderRun) : Prop :=
  (∀ c s, (c, s) ∈ run.streams → PipelinedQueriesHandled s (run.onConnection c)) ∧
  (run.streams.map Prod.fst).Nodup ∧
  (∀ s ∈ run.served, ∀ c, s.on = .tcp c → c ∈ run.streams.map Prod.fst)

/-- A responder's run meets the rules: every served query meets `ServedOk`,
and its TCP connections are handled (`ResponderRun.StreamsHandled`). -/
def ResponderRunOk (p : Responder) (run : ResponderRun) : Prop :=
  (∀ s ∈ run.served, ServedOk p s) ∧ run.StreamsHandled

/-! ## Responders that do not implement EDNS -/

/- RFC text (verbatim):
RFC 6891 7:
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

RFC 1035 4.1.1:
  ID              A 16 bit identifier assigned by the program that
                  generates any kind of query.  This identifier is copied
                  the corresponding reply and can be used by the requester
                  to match up replies to outstanding queries.

RFC 2181 4:
  Most, if not all, DNS clients, expect the address from which a reply
  is received to be the same address as that to which the query
  eliciting the reply was sent.
-/
/-- The obligations on one served query, for a responder that does not
implement EDNS (RFC 6891 7: "Responders that choose not to implement the
protocol extensions defined in this document MUST respond with a return code
(RCODE) of FORMERR to messages containing an OPT record ... and MUST NOT
include an OPT record in the response").
* Every query (12 header octets, QR 0) gets a reply (RFC 8906 1, as in
  `ServedOk`), in particular one whose octets carry an OPT record
  (`optScan`, as `MustReplyFormErr` reads them): "MUST respond".
* That reply is FORMERR without an OPT record: for a query that decoded, a
  `NonEdnsResponse` to it; for octets that did not, the header fields RFC
  1035 4.1.1 copies (ID, OPCODE, RD), QR set, RCODE FORMERR, no OPT, the
  question section echoed where it decoded (RFC 1034 6.2.1,
  `ResponseQuestions`, as `FormErrReply` reads it), and what it sends is an
  encoding the sender rules allow (`Encodes`).
* A decoded query without OPT is answered as any responder answers it (a
  `Truncation` on its channel, which includes `ResponseTo`, and the AD rule),
  as in `ServedOk`; with no OPT in the query, `ResponseTo` keeps OPT out of
  the reply.
* Addressing as in `ServedOk` (RFC 2181 4.1, 4.2; RFC 7766 5, 6.2.4). -/
def NonEdnsServedOk (p : Responder) (s : Served) : Prop :=
  ((∀ c, s.on = .tcp c → s.sessionUnavailable = false) →
    12 ≤ s.query.length → octet s.query 2 / 128 = 0 →
      s.reply.isSome) ∧
  ((∀ c, s.on = .tcp c → s.sessionUnavailable = false) →
    ∀ q, decodeWith p.opq s.query = .ok q → q.header.qr = false →
      StandardQuestionOverflow q → s.reply.isSome) ∧
  ∀ rs rd rb, s.reply = some (rs, rd, rb) →
    ResponseTransportOk s.on s.on s.sessionUnavailable ∧
    (s.on = .udp → UdpReplyAddressing p.permitted p.addresses s.src s.dst rs rd) ∧
    (∀ c, s.on = .tcp c → rs = s.dst ∧ rd = s.src) ∧
    (1 ≤ (optScan p.opq s.query).count → ∃ r, Encodes r rb ∧
      ResponseRRSetRules r ∧ AdResponseRule p.authentic r ∧
      (match s.on with
       | .udp => rb.length ≤ 512
       | .tcp _ => rb.length ≤ tcpMessageLimit) ∧
      (∀ q, decodeWith p.opq s.query = .ok q → NonEdnsResponse q r) ∧
      ((∃ err, decodeWith p.opq s.query = .error err) →
        r.header.qr = true ∧ r.header.id.val = be16 s.query 0 ∧
        r.header.opcode.val = octet s.query 2 / 8 % 16 ∧
        r.header.rd = (octet s.query 2 % 2 == 1) ∧ r.rcode = Rcode.formErr ∧ r.opt? = none ∧
        ∀ qs, receivedQuestions s.query = some qs →
          ResponseQuestions r.header.opcode r.rcode qs r.question)) ∧
    (∀ q, decodeWith p.opq s.query = .ok q → q.opt? = none →
      ∃ full fb r, Truncation (responderLimit p s.on q) q full fb r rb ∧
        AdResponseRule p.authentic r ∧ ResponderFullOk p q full)

/-- The run of a responder that does not implement EDNS meets the rules:
every served query meets `NonEdnsServedOk`, and its TCP connections are
handled (`ResponderRun.StreamsHandled`). -/
def NonEdnsResponderRunOk (p : Responder) (run : ResponderRun) : Prop :=
  (∀ s ∈ run.served, NonEdnsServedOk p s) ∧ run.StreamsHandled

/-! ## Requestors -/

/-- What a requestor's log of one lookup records: a message it sent or
received, with its timestamp (`ts`), transport and the endpoints it went
from and to. -/
inductive Event where
  | sent (ts : Nat) (on : Transport) (src dst : Endpoint) (b : Bytes)
  | received (ts : Nat) (on : Transport) (src dst : Endpoint) (b : Bytes)

/-- The timestamp of a log event. -/
def Event.time : Event → Nat
  | .sent t .. => t
  | .received t .. => t

/-- Whether an event is a transmission. -/
def Event.isSent : Event → Bool
  | .sent .. => true
  | .received .. => false

/-- One lookup of the question `question`, from first transmission to the
result: the whole log of what the requestor sent and received for it, in
order; which received reply it used (`used`, an index into `log`); what it
returned to its client; and its positive and negative caches before and
after (RFC 2181 5.4, RFC 2308 5), at the time `now` it used the reply. The
last fields say what a soft error may rest on (`Lookup.SoftErrorAllowed`);
their defaults are a lookup that spent work only on transmissions and had no
deadline, no server list and no EDNS requirement. -/
structure Lookup where
  question : Question
  log : List Event
  used : Option Nat
  result : Option Result
  now : Nat
  cache : List CacheEntry × List CacheEntry
  negative : List NegativeEntry × List NegativeEntry
  /-- Units of the request's work counter (RFC 1035 7.1) the lookup spent on
  actions other than transmissions: retransmission timeouts, TCP opens, a
  server's removal, a retry without OPT or over TCP, a smaller EDNS offer. -/
  otherWork : Nat := 0
  /-- The servers the client gave the lookup (its SLIST, RFC 1034 5.3.3). -/
  servers : List Endpoint := []
  /-- The client's deadline for the lookup, if it set one. -/
  deadline : Option Nat := none
  /-- When the lookup ended. -/
  ended : Nat := 0
  /-- Whether the client required EDNS, so the lookup may not go on without
  it (RFC 6891 6.2.2). -/
  ednsRequired : Bool := false

/-- What a requestor is: its receiver profile, its request limits
(`RequestLimits`), whether it treats its servers as configured sources
(`AuthoritativeSource`), the responder payload size it has learned, if any
(`UdpRequestFits`), whether it caches at all, its retransmission timing
parameters (`MinIntervalOk`, `TimeoutOk`, `BackoffOk`), and its source-port
unavailability and randomization model (`PortExclusionsUnavailable`,
`UnpredictableQueryIdentity`). -/
structure Requestor where
  opq : Bool
  limits : RequestLimits
  configured : Bool
  learnedPayload : Option Nat
  caching : Bool
  rate : TickRate := .millisecond
  minInterval : Nat := 2000
  noHistoryRtt : Nat := 5000
  maxInterval : Nat := 250000
  backoff : Nat → Nat := fun k => min (7500 * 2 ^ k) 250000
  excludedPorts : List (Fin (2 ^ 16)) := []
  unavailablePort : Fin (2 ^ 16) → Prop := fun _ => False
  idPortWeight : List Event → Fin (2 ^ 16) → Fin (2 ^ 16) → Nat :=
    fun _ _ port => if port.val = 53 ∨ 1024 ≤ port.val then 1 else 0
  /-- The host's source addresses, when the requestor names them (RFC 1122
  3.3.4.3): a server of a family none of them has cannot be reached from this
  host. -/
  sources : Option (List Endpoint) := none

/-- The query sent at index `i` of the log, decoded, with its transport and
endpoints. -/
def Lookup.queryAt (l : Lookup) (i : Nat) : Option (Transport × Endpoint × Endpoint × Message) :=
  match l.log[i]? with
  | some (.sent _ on src dst b) =>
    match decode b with
    | .ok q => some (on, src, dst, q)
    | .error _ => none
  | _ => none

/-- The reply received at index `i` of the log, decoded by the requestor's
profile, with its transport and endpoints. -/
def Lookup.replyAt (opq : Bool) (l : Lookup) (i : Nat) :
    Option (Transport × Endpoint × Endpoint × Message) :=
  match l.log[i]? with
  | some (.received _ on src dst b) =>
    match decodeWith opq b with
    | .ok r => some (on, src, dst, r)
    | .error _ => none
  | _ => none

/-- The reply at index `i` answers the query sent at index `j`: it came
earlier, on the same transport, and matches it as RFC 5452 9.1 requires
(`ResolverResponseMatches`). -/
def Lookup.Answers (opq : Bool) (l : Lookup) (i j : Nat) (q r : Message) : Prop :=
  j < i ∧ ∃ on qs qd rs rd, l.queryAt j = some (on, qs, qd, q) ∧
    l.replyAt opq i = some (on, rs, rd, r) ∧ ResolverResponseMatches qs qd rs rd q r

/-- The channel limit of the first query sent after index `i`, if any: where
the requestor asked again (RFC 2181 9). -/
def Lookup.requeryLimit (l : Lookup) (i : Nat) : Option Nat :=
  ((List.range l.log.length).filter (i < ·)).findSome? fun k =>
    (l.queryAt k).map fun (on, _, _, q) => channelLimit on q

/-- The reply the lookup used, decoded. -/
def Lookup.usedReply (opq : Bool) (l : Lookup) : Option Message :=
  l.used.bind fun i => (l.replyAt opq i).map fun (_, _, _, r) => r

/-- The number of transmissions in the log. -/
def Lookup.transmissions (l : Lookup) : Nat := (l.log.filter Event.isSent).length

/-- How many times the log sends a query for question `qn` (matched up to ASCII
case on QNAME, RFC 1035 2.3.3) to `dst` on `on`: counts retransmissions to one
server address even when each transmission uses a fresh query ID or 0x20 case
(RFC 1035 7.1, RFC 5452 9.2). -/
def Lookup.sendsTo (l : Lookup) (on : Transport) (dst : Endpoint) (qn : Question) : Nat :=
  (l.log.filter fun
    | .sent _ on' _ dst' b' =>
      on' == on && dst' == dst &&
        match decode b' with
        | .ok q =>
          match q.question with
          | [x] => decide (Name.canon x.qname = Name.canon qn.qname ∧
              x.qtype = qn.qtype ∧ x.qclass = qn.qclass)
          | _ => false
        | .error _ => false
    | .received .. => false).length

/-- How many times the log sends a query for `qn` to `dst` over TCP, on any
connection (matched as `sendsTo` matches). -/
def Lookup.sendsTcp (l : Lookup) (dst : Endpoint) (qn : Question) : Nat :=
  (l.log.filter fun
    | .sent _ (.tcp _) _ dst' b' =>
      dst' == dst &&
        match decode b' with
        | .ok q =>
          match q.question with
          | [x] => decide (Name.canon x.qname = Name.canon qn.qname ∧
              x.qtype = qn.qtype ∧ x.qclass = qn.qclass)
          | _ => false
        | .error _ => false
    | _ => false).length

/-- Timestamps of UDP transmissions to `dst` in log order. -/
def Lookup.udpSendTimes (l : Lookup) (dst : Endpoint) : List Nat :=
  l.log.filterMap fun
    | .sent t .udp _ dst' _ => if dst' == dst then some t else none
    | _ => none

/-- Positions in the log of the UDP transmissions to `dst`, in log order: the
events whose times `udpSendTimes` lists. -/
def Lookup.udpSendsAt (l : Lookup) (dst : Endpoint) : List Nat :=
  (List.range l.log.length).filter fun i =>
    match l.log[i]? with
    | some (.sent _ .udp _ dst' _) => dst' == dst
    | _ => false

/-- Between log positions `i1` and `i2` the requestor received from `dst` a
reply that answers a query of the lookup (`Lookup.Answers`). -/
def Lookup.RepliedBetween (opq : Bool) (l : Lookup) (dst : Endpoint) (i1 i2 : Nat) : Prop :=
  ∃ i, i1 < i ∧ i < i2 ∧ (∃ t on rd b, l.log[i]? = some (.received t on dst rd b)) ∧
    ∃ j q r, l.Answers opq i j q r

/- RFC text (verbatim):
RFC 1035 7.1:
  The counter should
  be set to some initial value and decremented whenever the
  resolver performs any action (retransmission timeout,
  retransmission, etc.)  If the counter passes zero, the request
  is terminated with a temporary error.

RFC 1123 6.1.3.3:
  (2)  After a query has been retransmitted several times
       without a response, an implementation MUST give up and
       return a soft error to the application.

RFC 6891 6.2.2:
  If a requestor detects that the remote end does not support EDNS(0),
  it MAY issue queries without an OPT record.

RFC 2181 9:
  When a DNS client receives a reply with TC set, it should
  ignore that response, and query again, using a mechanism, such as a TCP
  connection, that will permit larger replies.
-/
/-- What may end a lookup that used no reply with a temporary failure (RFC
1035 7.1, RFC 1123 6.1.3.3 (2), RFC 6891 6.2.2, RFC 2181 9), and nothing
else: its work counter reached the limit; a query went to one server the most
times allowed over UDP or over TCP; the client's deadline passed before it
ended; every server the client gave it answered with an error RCODE; the
client required EDNS and a server answered an OPT query with BADVERS or
without OPT; a reply with TC set came over TCP, where no larger channel is
left; every server the client gave is removed (it answered with an error
RCODE), at its retry limit, or unreachable from this host (no source address
of its family, `Requestor.sources`). -/
def Lookup.SoftErrorAllowed (p : Requestor) (l : Lookup) : Prop :=
  l.transmissions + l.otherWork = p.limits.work ∨
  (∃ dst, l.sendsTo .udp dst l.question = 1 + p.limits.retries ∨
    l.sendsTcp dst l.question = 1 + p.limits.retries) ∨
  (∃ t, l.deadline = some t ∧ t ≤ l.ended ∧ ∀ e ∈ l.log, e.time ≤ l.ended) ∨
  (l.servers ≠ [] ∧ ∀ dst ∈ l.servers, ∃ i j q r on rd, l.Answers p.opq i j q r ∧
    l.replyAt p.opq i = some (on, dst, rd, r) ∧ r.rcode ≠ 0 ∧ r.rcode ≠ 3) ∨
  (l.ednsRequired = true ∧ ∃ i j q r, l.Answers p.opq i j q r ∧ q.opt?.isSome ∧
    (r.rcode = 16 ∨ r.opt? = none)) ∨
  (∃ i j q r c qs qd, l.Answers p.opq i j q r ∧ r.header.tc = true ∧
    l.queryAt j = some (.tcp c, qs, qd, q)) ∨
  (l.servers ≠ [] ∧ ∀ dst ∈ l.servers,
    (∃ i j q r on rd, l.Answers p.opq i j q r ∧ l.replyAt p.opq i = some (on, dst, rd, r) ∧
      r.rcode ≠ 0 ∧ r.rcode ≠ 3) ∨
    l.sendsTo .udp dst l.question = 1 + p.limits.retries ∨
    l.sendsTcp dst l.question = 1 + p.limits.retries ∨
    (∃ srcs, p.sources = some srcs ∧ ∀ src ∈ srcs, ¬ Endpoint.SameFamily src dst))

/- RFC text (verbatim):
RFC 2181 9:
  Where TC is set, the partial RRSet that would not completely fit may
  be left in the response.  When a DNS client receives a reply with TC
  set, it should ignore that response, and query again, using a
  mechanism, such as a TCP connection, that will permit larger replies.

RFC 2181 3:
  Anywhere that this memo suggests that some action should be carried
  out, or must be carried out, or that some behaviour is acceptable, or
  not, that is to be considered as a fundamental aspect of this
  specification, regardless of the specific words used.  If some
  behaviour or action is truly optional, that will be clearly specified
  by the text.

RFC 1035 7.1:
  The amount of work which a resolver will do in response to a
  client request must be limited to guard against errors in the
  database, such as circular CNAME references, and operational
  problems, such as network partition which prevents the
  resolver from accessing the name servers it needs.  While
  local limits on the number of times a resolver will retransmit
  a particular query to a particular name server address are
  essential, the resolver should have a global per-request
  counter to limit work on a single request.  The counter should
  be set to some initial value and decremented whenever the
  resolver performs any action (retransmission timeout,
  retransmission, etc.)  If the counter passes zero, the request
  is terminated with a temporary error.

RFC 1123 6.1.3.3:
  (1)  The resolver MUST implement retransmission controls to
       insure that it does not waste communication bandwidth,
       and MUST impose finite bounds on the resources consumed
       to respond to a single request.  See [DNS:2] pages 43-
       44 for specific recommendations.

  (2)  After a query has been retransmitted several times
       without a response, an implementation MUST give up and
       return a soft error to the application.

RFC 1034 5.2.3:
  In a less than perfect world, all resolvers will occasionally be unable
  to resolve a particular request.  This condition can be caused by a
  resolver which becomes separated from the rest of the network due to a
  link failure or gateway problem, or less often by coincident failure or
  unavailability of all servers for a particular domain.

  It is essential that this sort of condition should not be signalled as a
  name or data not present error to applications.  This sort of behavior
  is annoying to humans, and can wreak havoc when mail systems use the
  DNS.

  While in some cases it is possible to deal with such a temporary problem
  by blocking the request indefinitely, this is usually not a good choice,
  particularly when the client is a server process that could move on to
  other tasks.  The recommended solution is to always have temporary
  failure as one of the possible results of a resolver function, even
  though this may make emulation of existing HOSTS.TXT functions more
  difficult.

RFC 1034 5.2.1:
  When the resolver performs the indicated function, it usually has one of
  the following results to pass back to the client:

     - One or more RRs giving the requested data.

       In this case the resolver returns the answer in the
       appropriate format.

     - A name error (NE).

       This happens when the referenced name does not exist.  For
       example, a user may have mistyped a host name.

     - A data not found error.

       This happens when the referenced name exists, but data of the
       appropriate type does not.  For example, a host address
       function applied to a mailbox name would return this error
       since the name exists, but no address RR is present.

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

RFC 1123 6.1.3.3:
  (5)  When a DNS server or resolver retries a UDP query, the
       retry interval SHOULD be constrained by an exponential
       backoff algorithm, and SHOULD also have upper and lower
       bounds.

RFC 6891 6.2.2:
  If a requestor detects that the remote end does not support EDNS(0),
  it MAY issue queries without an OPT record.

RFC 2308 8:
  Negative caching in resolvers is no-longer optional, if a resolver
  caches anything it must also cache negative answers.

  Non-authoritative negative answers MAY be cached.

  The SOA record from the authority section MUST be cached.  Name error
  indications must be cached against the tuple <query name, QCLASS>.
  No data indications must be cached against <query name, QTYPE,
  QCLASS> tuple.
-/
/-- The obligations on one complete lookup.
* Every query sent is one the stack may send: `Encodes` with
  `QuerySenderRules`, for this lookup's question, to the port configured
  for its server, 53 by default (`QueryAddressing`), from a port of
  `QueryPortRange`, never AXFR over UDP
  (`AxfrQueryTransportOk`), within the UDP request size
  (`UdpRequestFits`).
* RFC 1035 4.2.1 and 7.2, RFC 1123 6.1.3.3 (5): retransmission timing within
  the bounds of `MinIntervalOk`, `TimeoutOk` and `BackoffOk`; two
  consecutive UDP transmissions to one server with no reply from that
  server between them are a retransmission, at least `backoff k` apart. A
  query sent after the server replied (RFC 6891 6.2.2: again without OPT
  after the server showed it lacks EDNS) retries no unanswered query.
* RFC 5452 9.1: the reply used answers an earlier query of the lookup
  (`Lookup.Answers`); a mismatch is never used.
* RFC 2181 9 (a requirement, RFC 2181 3): a reply with TC set that answers a
  query of the lookup is not used, and the requestor queries again on a
  channel that permits larger replies (`TcReplyHandling`, with the limit of
  the next query in the log), or ends with a temporary error for a reason
  `Lookup.SoftErrorAllowed` gives (its work used up, the client's deadline,
  a truncated reply over TCP, ...).
* RFC 1035 7.1 and RFC 1123 6.1.3.3 (1): every transmission is an action
  that uses work, as is every other action (`Lookup.otherWork`), and the work
  is bounded (`RequestLimits.work`); "local
  limits on the number of times a resolver will retransmit a particular
  query to a particular name server address" (RFC 1035 7.1): each query goes to each
  address at most the original time and the retries of `RequestLimits`
  (RFC 1123 6.1.3.3 (2): "retransmitted several times").
* RFC 1123 6.1.3.3 (2) and RFC 1035 7.1: a lookup that sent a query and used
  no reply ends with a soft error (`Result.temporaryFailure`), and only for a
  reason `Lookup.SoftErrorAllowed` gives; RFC 1034 5.2.3: what it returns
  never presents that failure as absent data (`TemporaryFailureNotAbsence`).
* RFC 2181 5.4, RFC 2308 5 and 8: the used reply updates the caches
  (`CacheUpdate`, `NegativeCacheUpdate`, with `caches` true for a requestor
  that caches at all); an unused reply changes neither. A requestor that
  does not cache holds nothing. -/
def LookupOk (p : Requestor) (l : Lookup) : Prop :=
  (∀ (i : Nat) t on src dst b, l.log[i]? = some (Event.sent t on src dst b) →
    ∃ q, Encodes q b ∧ QuerySenderRules q ∧ q.question = [l.question] ∧
      QueryAddressing l.servers dst ∧ QueryPortRange src.port ∧ ¬ p.unavailablePort src.port ∧
      AxfrQueryTransportOk q on ∧
      (on = .udp → UdpRequestFits p.learnedPayload b)) ∧
  l.log.Pairwise (fun a b => a.time ≤ b.time) ∧
  MinIntervalOk p.rate p.minInterval ∧
  TimeoutOk p.minInterval p.noHistoryRtt (p.backoff 0) ∧
  BackoffOk p.minInterval p.maxInterval p.backoff ∧
  (∀ dst k t1 t2, (l.udpSendTimes dst)[k]? = some t1 →
    (l.udpSendTimes dst)[k + 1]? = some t2 →
    (∀ i1 i2, (l.udpSendsAt dst)[k]? = some i1 → (l.udpSendsAt dst)[k + 1]? = some i2 →
      ¬ l.RepliedBetween p.opq dst i1 i2) →
    p.backoff k ≤ t2 - t1) ∧
  PortExclusionsUnavailable p.excludedPorts p.unavailablePort ∧
  UnpredictableQueryIdentity p.unavailablePort p.idPortWeight ∧
  (∀ i, l.used = some i → ∃ j q r, l.Answers p.opq i j q r) ∧
  (∀ i j q r, l.Answers p.opq i j q r → r.header.tc = true →
    ∃ on, (∃ qs qd, l.queryAt j = some (on, qs, qd, q)) ∧
      (TcReplyHandling r (channelLimit on q) (l.used == some i) (l.requeryLimit i) ∨
        (l.used ≠ some i ∧ l.result = some .temporaryFailure ∧ l.SoftErrorAllowed p))) ∧
  l.transmissions + l.otherWork ≤ p.limits.work ∧
  (∀ on dst qn, l.sendsTo on dst qn ≤ 1 + p.limits.retries) ∧
  (0 < l.transmissions ∨ l.result.isSome) ∧
  (0 < l.transmissions → l.used = none →
    l.result = some .temporaryFailure ∧ l.SoftErrorAllowed p) ∧
  (∀ i j q r, l.used = some i → l.Answers p.opq i j q r →
    ∃ res, l.result = some res ∧ GeneralLookupResultRecommended l.question r res) ∧
  (∀ res, l.result = some res → TemporaryFailureNotAbsence (l.usedReply p.opq) res) ∧
  (∀ i, l.used = some i → ∀ j q r, l.Answers p.opq i j q r →
    CacheUpdate p.configured l.now l.cache.1 r l.cache.2 ∧
    NegativeCacheUpdate p.caching l.now l.negative.1 q r l.negative.2) ∧
  (l.used = none → l.cache.2 = l.cache.1 ∧ l.negative.2 = l.negative.1) ∧
  (p.caching = false → l.cache.2 = [] ∧ l.negative.2 = [])

end Dns.Run
