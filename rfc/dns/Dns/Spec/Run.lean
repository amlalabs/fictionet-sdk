import Dns.Spec.LastName
import Dns.Spec.Referral
import Dns.Spec.RequestorRun
import Dns.Spec.ZoneCutData

section

/-!
# What DNS endpoints must do over a run

`DnsProtoSpec` and `DnsResolver` state what each message must be: a reply
"MUST" carry this, a query "MUST NOT" carry that. Some RFC sentences instead
require an endpoint to act: to return a reply, to take up a pipelined query,
to query again, to give up and return a soft error, to cache a negative
answer. Stated only over a message the endpoint chose to send, those
obligations hold for an endpoint that never sends anything. This file states
them over runs: what a responder received and sent back, and what a
requestor sent, received and returned for one lookup
([RequestorRun.lean](RequestorRun.lean)).

Every rule that constrains a message enters as the `DnsProtoSpec` or
`DnsResolver` definition that states it; the new rules are the ones that
require an act, each with its RFC sentence above it.
-/

namespace Dns.Run

/-! ## Responders -/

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
what one datagram carries), and the names it blocks (`blocked`). -/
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
  /-- Whether QTYPE ANY queries over UDP are answered with one complete RRset
  rather than every RRset at the owner name (RFC 8482 section 4.1). Over TCP
  the responder still returns every RRset (RFC 8482 section 4.4). -/
  minimalAnyOnUdp : Bool := false
  /-- The names that the operator told the server to block, each with every name below it. -/
  blocked : List Name := []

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
query's limit (`udpResponseLimit`), and no more than the longest response
that the responder sends, `p.udpPayload`, at least 512 (RFC 1035 4.2.1).
That one is the responder's own choice. The payload size in its OPT record
does not bound it: it says what the responder takes (RFC 6891 6.2.4). The
requestor's size may be more than the path carries (RFC 6891 6.2.3: "Note
that path MTU, with or without fragmentation, could be smaller than this"); a
longer response is truncated (RFC 1035 4.1.1: TC "specifies that this message
was truncated due to length greater than that permitted on the transmission
channel"). -/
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
zone above the cut holds (`ParentDsAt`); a DS query reaching one of `z`'s
cuts is answered from `z` (`DsAtCutRules`); and a name below one of them gets
the NS records of the cut (`ReferralRules`). The child keeps its authority for
every other QTYPE, for every other name, and for a DS query at its origin when
no served zone of its class has that cut (RFC 4035 3.1.4.1: an authoritative
"no data" response). -/
def ServedZoneRules (zones : List (Zone × Fin (2 ^ 16) × List RR)) (q full : Message)
    (z : Zone × Fin (2 ^ 16) × List RR) (minimalAny : Bool := false) : Prop :=
  ZoneAnswerComplete z.1 z.2.1 z.2.2 q full (ParentDsAt zones q z) minimalAny ∧
  ZoneWildcardRules z.1 z.2.1 z.2.2 q full (ParentDsAt zones q z) minimalAny ∧
  NegativeSoaTtl z.1 z.2.2 q full (ParentDsAt zones q z) ∧
  DsAtCutRules z.1 z.2.1 z.2.2 q full ∧
  ReferralRules zones q full z

/-- Per-message answer obligations for a decoded query `q` answered with full
response `full` by responder `p` (RFC 1034, 1035, 2181, 2308, 3596, 4035, 6672):
* CD copied (`CdCopied`) and RA matches `p.recursionAvailable` (`RecursionResponseRules`);
* AA only for served zones (`AaOnlyForServedZones`);
* complete RRSets from `p.held` (`AnswerRRSetsComplete`), and an AXFR
  answered with an error or the zone's SOA first (`AxfrAnswerOk`, RFC 1034
  4.3.5);
* the additional section holds the required addresses (`AdditionalAddresses`)
  and only data the server may use (`AdditionalLocal`, `UsableData`: RFC 2181
  6.1);
* unsupported OPCODE answered with `NotImpResponse` (except FORMERR overflow);
* for normal standard queries (OPCODE 0, no QDCOUNT overflow, EDNS v0 or none),
  every served zone obeys `ServedZoneRules` (`ZoneAnswerComplete`,
  `ZoneWildcardRules` and `NegativeSoaTtl`, but at its origin for a DS query
  that a served zone above the cut answers, `DsAtCutRules`, RFC 4035
  3.1.4.1, and `ReferralRules`, RFC 1034 4.3.2 step 3b), unless the response refuses a zone transfer (`TransferRefusal`,
  RFC 1034 4.3.5) or reports a server failure (`ServerFailure`, RFC 1035
  4.1.1);
* a CNAME loop the answer follows is signalled as an error, not NOERROR
  (`CnameLoopSignalledRecommended`, RFC 1034 3.6.2: "CNAME chains should be
  followed and CNAME loops signalled as an error");
* NXDOMAIN and YXDOMAIN speak of the last name (`RcodeOfLastName`, RFC 6604 3). -/
def ResponderFullOk (p : Responder) (q full : Message) (on : Transport := .tcp 0) : Prop :=
  CdCopied q full ∧
  (∃ pursued, RecursionResponseRules p.recursionAvailable pursued q full) ∧
  AaOnlyForServedZones (p.zones.map fun z => (z.1, z.2.1)) full ∧
  (AnswerRRSetsComplete p.held q full ∧ AxfrAnswerOk q full) ∧
  (AdditionalAddresses (UsableData p.zones p.held) full ∧
    AdditionalLocal (UsableData p.zones p.held) full) ∧
  (p.supportedOpcode q.header.opcode = false → ¬ StandardQuestionOverflow q →
    NotImpResponse q full) ∧
  (q.header.opcode.val = Opcode.query → ¬ StandardQuestionOverflow q →
    (∀ o, q.opt? = some o → o.version.val = 0) →
    ¬ TransferRefusal q full → ¬ ServerFailure full →
    ∀ z ∈ p.zones, ServedZoneRules p.zones q full z ((on == .udp) && p.minimalAnyOnUdp)) ∧
  CnameLoopSignalledRecommended q full ∧ RcodeOfLastName p.zones p.blocked q full

/-- Whether an IPv4 (4 octets) or IPv6 (16 octets) address is a group address:
IPv4 multicast (`224.0.0.0/4`, RFC 5771), IPv4 limited broadcast
(`255.255.255.255`, RFC 919), or IPv6 multicast (`ff00::/8`, RFC 4291 2.7). -/
def isGroupAddress (addr : Bytes) : Bool :=
  match addr with
  | [a0, a1, a2, a3] =>
    (a0.toNat / 16 == 14) || (a0 == 255 && a1 == 255 && a2 == 255 && a3 == 255)
  | a0 :: _ => addr.length == 16 && a0 == 255
  | [] => false

/-- Whether a query is directed to responder `p` on its transport: over TCP
the session is available (RFC 7766 6.2.4); over UDP the destination is one
of `p.addresses` (RFC 8906 1) and the source is not a group address
(RFC 1122 3.2.1.3, 3.2.2). -/
def DirectedToResponder (p : Responder) (s : Served) : Prop :=
  (∀ c, s.on = .tcp c → s.sessionUnavailable = false) ∧
  (s.on = .udp → s.dst.addr ∈ p.addresses ∧ isGroupAddress s.src.addr = false)

/-- The obligations on one served query, for a responder that implements
EDNS version 0 (RFC 6891 6.1.3: version 0 is full conformance).
* RFC 8906 1: every query directed to the responder (`DirectedToResponder`)
  with at least a header's octets and QR clear gets a reply: "it should
  respond to all DNS requests directed to it", "There should be no need to
  drop queries because a nameserver does not understand them". So do, in
  particular, the queries the next three items name.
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
  (DirectedToResponder p s →
    (MustReplyFormErr p.opq s.query ∨ (12 ≤ s.query.length ∧ octet s.query 2 / 128 = 0)) →
      s.reply.isSome) ∧
  (DirectedToResponder p s →
    ∀ q, decodeWith p.opq s.query = .ok q → q.header.qr = false →
      (∃ o, q.opt? = some o ∧ o.version.val ≠ 0) → s.reply.isSome) ∧
  (DirectedToResponder p s →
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
        AdResponseRule p.authentic r ∧ ResponderFullOk p q full s.on)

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
        AdResponseRule p.authentic r ∧ ResponderFullOk p q full s.on)

/-- The run of a responder that does not implement EDNS meets the rules:
every served query meets `NonEdnsServedOk`, and its TCP connections are
handled (`ResponderRun.StreamsHandled`). -/
def NonEdnsResponderRunOk (p : Responder) (run : ResponderRun) : Prop :=
  (∀ s ∈ run.served, NonEdnsServedOk p s) ∧ run.StreamsHandled

end Dns.Run

end
