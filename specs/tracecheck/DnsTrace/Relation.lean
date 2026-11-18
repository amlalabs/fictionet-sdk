import DnsTrace.Decide

/-!
# What a captured DNS exchange must satisfy

A capture gives octets only: the query a requestor wrote and the reply a
responder wrote (for TCP, the two byte streams of one connection). These
relations say, with the spec's own definitions, when those octets conform:

* the requestor's query is an encoding (`Encodes`) of the message it decodes
  to, under the rules for queries a stack originates (`QuerySenderRules`);
* the responder's reply is an encoding of the message it decodes to, is a
  response to the query (`ResponseTo`, which includes `SenderRules` and the
  RRSet rules of RFC 2181), and fits the UDP limit the query set
  (`UdpResponseFits`); on TCP, each reply matches a query still in flight on
  the connection (`ResponseMatches`, RFC 7766 7) and is a response to it.

The message each side meant is read from its octets with the spec's decoder
(`decode`), so the relations name no message the capture does not show. The
theorems at the end connect them to the spec's existential statements.
-/

namespace DnsTrace
open Dns

/-- `∃ a, x = .ok a ∧ P a`, decided by looking at `x`. -/
instance decExistsOk {ε α : Type} (x : Except ε α) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ a, x = .ok a ∧ P a) :=
  match x with
  | .error _ => isFalse (fun ⟨_, h, _⟩ => by cases h)
  | .ok a =>
    if h : P a then isTrue ⟨a, rfl, h⟩
    else isFalse (fun ⟨b, hb, hp⟩ => by cases hb; exact h hp)

/-! ## UDP -/

/-- The requestor's query `qb`: it decodes to a message `q`, and `qb` is an
encoding of `q` that a stack may originate (RFC 1035 4.1, `Encodes`;
`QuerySenderRules`). -/
def QueryConforms (qb : Bytes) : Prop :=
  ∃ q, decode qb = .ok q ∧ Encodes q qb ∧ QuerySenderRules q

instance (qb : Bytes) : Decidable (QueryConforms qb) :=
  inferInstanceAs (Decidable (∃ q, decode qb = .ok q ∧ Encodes q qb ∧ QuerySenderRules q))

/-- The responder's UDP reply `rb` to the query `qb`: the reply decodes to a
message `r`, `rb` is an encoding of `r` (`Encodes`, which includes
`SenderRules`), `r` is a response to the query (`ResponseTo`), and the
octets fit the query's UDP limit (`UdpResponseFits`). -/
def UdpAnswerConforms (qb rb : Bytes) : Prop :=
  ∃ q, decode qb = .ok q ∧
    ∃ r, decode rb = .ok r ∧ Encodes r rb ∧ ResponseTo q r ∧ UdpResponseFits q rb

instance (qb rb : Bytes) : Decidable (UdpAnswerConforms qb rb) :=
  have : ∀ q, Decidable (∃ r, decode rb = .ok r ∧ Encodes r rb ∧ ResponseTo q r ∧
      UdpResponseFits q rb) := fun q =>
    have : Decidable (UdpResponseFits q rb) :=
      inferInstanceAs (Decidable (rb.length ≤ udpResponseLimit q))
    inferInstance
  inferInstanceAs (Decidable (∃ q, decode qb = .ok q ∧
    ∃ r, decode rb = .ok r ∧ Encodes r rb ∧ ResponseTo q r ∧ UdpResponseFits q rb))

/-! ## TCP -/

/-- The client's byte stream on one connection: complete framed messages
only (RFC 1035 4.2.2, `deframe`), each a conforming query. -/
def TcpQueriesConform (cs : Bytes) : Prop :=
  (deframe cs).2 = [] ∧ ∀ b ∈ (deframe cs).1, QueryConforms b

instance (cs : Bytes) : Decidable (TcpQueriesConform cs) :=
  inferInstanceAs (Decidable ((deframe cs).2 = [] ∧ ∀ b ∈ (deframe cs).1, QueryConforms b))

/-- Decode every message, or fail. -/
def decodeAll : List Bytes → Option (List Message)
  | [] => some []
  | b :: bs =>
    match decode b with
    | .ok m => (decodeAll bs).map (m :: ·)
    | .error _ => none

/-- The server's replies `rbs`, in order, against the queries still in flight
(RFC 7766 7, `TcpResponseStep`): each reply is an encoding of the message it
decodes to, matches an in-flight query (`ResponseMatches`) that it is a
response to (`ResponseTo`), and that query is then no longer in flight. -/
def AnswersConform : List Message → List Bytes → Prop
  | _, [] => True
  | inflight, rb :: rest =>
    ∃ r, decode rb = .ok r ∧ Encodes r rb ∧
      ∃ q ∈ inflight, ResponseMatches q r ∧ ResponseTo q r ∧
        AnswersConform (inflight.erase q) rest

instance decAnswersConform : (inflight : List Message) → (rbs : List Bytes) →
    Decidable (AnswersConform inflight rbs)
  | _, [] => isTrue trivial
  | inflight, rb :: rest =>
    have : ∀ q, Decidable (AnswersConform (inflight.erase q) rest) :=
      fun q => decAnswersConform (inflight.erase q) rest
    inferInstanceAs (Decidable (∃ r, decode rb = .ok r ∧ Encodes r rb ∧
      ∃ q ∈ inflight, ResponseMatches q r ∧ ResponseTo q r ∧
        AnswersConform (inflight.erase q) rest))

/-- The server's byte stream on the connection whose client stream is `cs`:
complete framed messages only, each a conforming reply to a query of `cs`. -/
def TcpAnswersConform (cs ss : Bytes) : Prop :=
  (deframe ss).2 = [] ∧
    ∃ qs, decodeAll (deframe cs).1 = some qs ∧ AnswersConform qs (deframe ss).1

instance (cs ss : Bytes) : Decidable (TcpAnswersConform cs ss) :=
  have : Decidable (∃ qs, decodeAll (deframe cs).1 = some qs ∧
      AnswersConform qs (deframe ss).1) :=
    match decodeAll (deframe cs).1 with
    | none => isFalse (fun ⟨_, h, _⟩ => by cases h)
    | some qs =>
      if h : AnswersConform qs (deframe ss).1 then isTrue ⟨qs, rfl, h⟩
      else isFalse (fun ⟨qs', hq, ha⟩ => by cases hq; exact h ha)
  inferInstanceAs (Decidable ((deframe ss).2 = [] ∧
    ∃ qs, decodeAll (deframe cs).1 = some qs ∧ AnswersConform qs (deframe ss).1))

/-! ## Agreement with the spec's existential statements -/

/-- A conforming query is an encoding of some message under the query
rules, as the spec states what a requestor may send. -/
theorem QueryConforms.sound {qb : Bytes} (h : QueryConforms qb) :
    ∃ q, Encodes q qb ∧ QuerySenderRules q := by
  obtain ⟨q, _, he, hs⟩ := h
  exact ⟨q, he, hs⟩

/-- A conforming UDP reply is an encoding of a response to the decoded
query, within the UDP limit. -/
theorem UdpAnswerConforms.sound {qb rb : Bytes} (h : UdpAnswerConforms qb rb) :
    ∃ q, decode qb = .ok q ∧ ∃ r, Encodes r rb ∧ ResponseTo q r ∧ UdpResponseFits q rb := by
  obtain ⟨q, hq, r, _, he, hr, hf⟩ := h
  exact ⟨q, hq, r, he, hr, hf⟩

end DnsTrace
