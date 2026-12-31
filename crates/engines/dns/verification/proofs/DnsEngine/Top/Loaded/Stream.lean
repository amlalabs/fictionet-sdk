import DnsEngine.Top.Loaded.Given

/-! # A query on a TCP connection is answered or kept

`serve` returns, and answers the queries at the front of the octets that a connection has delivered. The program takes from the stream what
`serve` says it consumed and calls again with the rest. So a query is lost if it is consumed and no reply is written, whatever the reason,
and it waits for ever if `serve` leaves it without need (`KeepsEveryQuery`).

Here the two buffers may have any length, none too. That is what the statement is about: a buffer that is too short leaves the query in the
stream, and `serve` says how long it must be. A server failure needs 282 octets at most. So with 282 octets of `buffer` and 65,537 of `out`
no whole message is left, unless the program asked to be told of missing names.

That the calls which load the server return is a statement of its own, `ReturnsFromEveryLoad`.

What the replies say, and when a server failure stands in the place of an answer, is said in `ServesWhatItAnswers`.

Not said, and so open:
* that no wildcard stands for a name reported missing;
* that the alias which leads to a missing name is one the question leads to: once any CNAME or DNAME is loaded, a name at or below its target
  for which nothing was loaded may be reported for any message with a question of that class. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- A message that wants a reply: it has a whole header, and QR says that it is a query (RFC 1035 4.1.1). -/
def IsQuery (message : Dns.Bytes) : Prop := 12 ≤ message.length ∧ Dns.octet message 2 < 128

/-- `reply` is a reply to `query`: QR is set, and it has the ID of the query, by which the client knows it (RFC 1035 4.1.1). -/
structure Answers (query reply : Dns.Bytes) : Prop where
  whole : 12 ≤ reply.length
  response : 128 ≤ Dns.octet reply 2
  id : Dns.be16 reply 0 = Dns.be16 query 0

/-- What becomes of a message that was consumed: a query has a reply, and no other message has one. -/
def Settled (message : Dns.Bytes) : Option Dns.Bytes → Prop
  | some reply => IsQuery message ∧ Answers message reply
  | none => ¬ IsQuery message

/-- The longest server failure: a header of 12 octets, a question of 259 and an OPT record of 11. -/
def longestFailure : Nat := 282

/-- The longest message on a TCP connection: its length has two octets (RFC 1035 4.2.2). -/
def longestMessage : Nat := 65535

/-- The name that a CNAME or a DNAME record, which has the TYPE 39, leads to (RFC 1034 3.6.2, RFC 6672 2.1). -/
def aliasTarget : records.Data → Option Dns.Name
  | .Cname target => some (nameOf target)
  | .Other kind octets =>
    if kind.val = Dns.RRType.cname ∨ kind.val = 39 then nameAt (wireOf octets.val) 0 octets.length else none
  | _ => none

/-- `missing` is a name in a zone of the class of `question`, and no zone and no record of the class was loaded at it or below it. The answer to
`question` needs it: it is the name in the question, or an alias that was loaded leads to it. -/
structure IsMissing (loads : Loads) (question : Dns.Question) (missing : Dns.Name) : Prop where
  inZone : ∃ zone ∈ loads.zones, fin16 zone.2.class = question.qclass ∧ Dns.Name.AtOrBelow missing (nameOf zone.2.origin)
  noZone : ∀ zone ∈ loads.zones, fin16 zone.2.class = question.qclass → ¬ Dns.Name.AtOrBelow (nameOf zone.2.origin) missing
  noRecord : ∀ record ∈ loads.records, fin16 record.1.class = question.qclass → ¬ Dns.Name.AtOrBelow (nameOf record.2.owner) missing
  asked : Dns.Name.Equiv missing question.qname ∨ ∃ record ∈ loads.records, fin16 record.1.class = question.qclass ∧
    ∃ target, aliasTarget record.2.data = some target ∧ Dns.Name.AtOrBelow missing target

/-- `missing` is missing for the question of `message`. -/
def Lacks (loads : Loads) (message : Dns.Bytes) (missing : Dns.Name) : Prop :=
  ∃ q, Dns.decodeLenient message = .ok q ∧ ∃ question ∈ q.question, IsMissing loads question missing

/-- Why `serve` left the octets `rest` in the stream. There is no whole message in them, or the reply to the first one has no room in the
`room` octets that `out` has left or in `buffer`, or its answer lacks a name and the program asked to be told of such names. -/
def Left (loads : Loads) (rest : Dns.Bytes) (room buffer : Nat) (ask : responder.Ask) :
    responder.stream.Stop → Prop
  | .Incomplete => (Dns.deframe rest).1 = []
  | .OutFull length => (Dns.deframe rest).1 ≠ [] ∧ room < length.val ∧ length.val ≤ min buffer longestMessage + 2
  | .BufferFull length => (Dns.deframe rest).1 ≠ [] ∧ buffer < length.val ∧ length.val ≤ longestFailure
  | .Missing «name» => ask = .Missing ∧ ∃ message ∈ (Dns.deframe rest).1.head?, Lacks loads message (nameOf «name»)

/-- Whatever was loaded, the call returns. What was consumed of `stream` are whole messages. Those that are queries have their replies in `out`,
one after the other, and nothing else was written. What was left is there for one of the reasons in `Left`. -/
def KeepsEveryQuery {S : Type} (server : Calls S) : Prop :=
  ∀ {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S}, Given server limits udp loads s →
  ∀ {stream out buffer : Slice U8} {ask : responder.Ask}, RustSlice stream → RustSlice out → RustSlice buffer →
  ∃ (served : responder.stream.Served) (s' : S) (out' buffer' : Slice U8),
    server.serve s stream out buffer ask = ok (served, s', out', buffer') ∧
    let taken := Dns.deframe (wireOf (stream.val.take served.consumed.val))
    taken.2 = [] ∧
    (∃ replies, List.Forall₂ Settled taken.1 replies ∧
      wireOf (out'.val.take served.written.val) = ((replies.filterMap id).map Dns.tcpFrame).flatten) ∧
    Left loads (wireOf (stream.val.drop served.consumed.val)) (out.length - served.written.val) buffer.length ask served.stop

end DnsLoaded
