import DnsTrace.Decide

/-!
# What a captured DNS exchange must satisfy

A capture gives octets only: the query a requestor wrote and the reply a
responder wrote, with the UDP endpoints (for TCP, the reads of one connection
in either direction, in order). These
relations say, with the spec's own definitions, when those octets conform:

* the requestor's query is an encoding (`Encodes`) of the message it decodes
  to, under the rules for queries a stack originates (`QuerySenderRules`);
* the responder's reply is an encoding of the message it decodes to, is a
  response to the query (`ResponseTo`, which includes `SenderRules` and the
  RRSet rules of RFC 2181), and fits the UDP limit the query set
  (`UdpResponseFits`); the reply matches the query and comes back along its
  path (`UdpReplyMatches`); on TCP, each reply matches a query still in flight on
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

/-! ## UDP transaction matching

`ResponseTo` says the reply echoes the question (RFC 1034 6.2.1, RFC 5452
4.2). The requestor's side says which query a reply answers: RFC 7766 7 and
RFC 1035 4.1.1 match by ID and, when present, the question
(`ResponseMatches`); RFC 5452 9.1 requires the question, the addresses and
the port to match (`ResolverResponseMatches`, engine `Matches`); and the
reply's addressing is RFC 2181 4.1, 4.2 (`UdpReplyAddressing`), with every
address permitted as a reply source. -/

/-- RFC 2181 4.1 and 4.2 for one exchange, every address permitted as a
source (so the reply must come from the address and port the query went
to, and go to the address and port it came from). -/
def ReplyAddressed (qSrc qDst rSrc rDst : Endpoint) : Prop :=
  UdpReplyAddressing (fun _ => True) [] qSrc qDst rSrc rDst

theorem replyAddressed_iff (qSrc qDst rSrc rDst : Endpoint) :
    ReplyAddressed qSrc qDst rSrc rDst ↔
      rDst = qSrc ∧ rSrc.addr = qDst.addr ∧ rSrc.port = qDst.port := by
  simp [ReplyAddressed, UdpReplyAddressing]

instance (qSrc qDst rSrc rDst : Endpoint) : Decidable (ReplyAddressed qSrc qDst rSrc rDst) :=
  decidable_of_iff _ (replyAddressed_iff qSrc qDst rSrc rDst).symm

/-- The reply `rb` belongs to the query `qb` on UDP: it matches by ID and
question (`ResponseMatches`), carries the question, and is addressed back
along the query's path (`ReplyAddressed`). -/
def UdpReplyMatches (qb rb : Bytes) (qSrc qDst rSrc rDst : Endpoint) : Prop :=
  ∃ q, decode qb = .ok q ∧ ∃ r, decode rb = .ok r ∧
    ResponseMatches q r ∧ r.question ≠ [] ∧ ReplyAddressed qSrc qDst rSrc rDst

instance (qb rb : Bytes) (qSrc qDst rSrc rDst : Endpoint) :
    Decidable (UdpReplyMatches qb rb qSrc qDst rSrc rDst) :=
  inferInstanceAs (Decidable (∃ q, decode qb = .ok q ∧ ∃ r, decode rb = .ok r ∧
    ResponseMatches q r ∧ r.question ≠ [] ∧ ReplyAddressed qSrc qDst rSrc rDst))

/-- A reply that belongs to its query here matches it as RFC 5452 9.1
requires of a resolver (`ResolverResponseMatches`). -/
theorem UdpReplyMatches.resolver {qb rb : Bytes} {qSrc qDst rSrc rDst : Endpoint}
    (h : UdpReplyMatches qb rb qSrc qDst rSrc rDst) :
    ∃ q, decode qb = .ok q ∧ ∃ r, decode rb = .ok r ∧
      ResolverResponseMatches qSrc qDst rSrc rDst q r := by
  obtain ⟨q, hq, r, hr, hm, hne, ha⟩ := h
  obtain ⟨hdst, haddr, _⟩ := (replyAddressed_iff qSrc qDst rSrc rDst).mp ha
  exact ⟨q, hq, r, hr, haddr, by rw [hdst], by rw [hdst], hm.2.1, hm.2.2 hne⟩

/-! ## TCP: one connection, in order

A TCP capture is the octets of each read, in either direction, in the order
the relay forwarded them. `messagesOf` reassembles them with the spec's
deframer (`deframe`, RFC 1035 4.2.2): a message is issued (or answered) at
the read that completes its frame. The client's side then follows RFC 7766
6.2.1 (`MayIssueOnConnection`: no ID reused while in flight) and 7
(`TcpResponseStep`: each reply removes the in-flight query it matches); the
server's side answers queries in flight, in any order. -/

inductive Dir where
  | c2s
  | s2c
deriving DecidableEq, Repr

/-- One message on the connection, at the point its frame completed. -/
inductive TcpMsg where
  | query (octets : Bytes)
  | reply (octets : Bytes)
deriving DecidableEq, Repr

/-- The messages of a capture in order, and the incomplete rest of each
direction. -/
def messagesOf : Bytes → Bytes → List (Dir × Bytes) → List TcpMsg × Bytes × Bytes
  | cb, sb, [] => ([], cb, sb)
  | cb, sb, (.c2s, d) :: rest =>
    let (ms, r) := deframe (cb ++ d)
    let (out, c', s') := messagesOf r sb rest
    (ms.map .query ++ out, c', s')
  | cb, sb, (.s2c, d) :: rest =>
    let (ms, r) := deframe (sb ++ d)
    let (out, c', s') := messagesOf cb r rest
    (ms.map .reply ++ out, c', s')

/-- RFC 7766 7 as a step: the reply removes some in-flight query it
matches, or matches none and removes nothing. -/
theorem responseStep_iff (before : List Message) (r : Message) (P : List Message → Prop) :
    (∃ matched after, TcpResponseStep before r matched after ∧ P after) ↔
      (∃ q ∈ before, ResponseMatches q r ∧ P (before.erase q)) ∨
        ((∀ q ∈ before, ¬ ResponseMatches q r) ∧ P before) := by
  constructor
  · rintro ⟨matched, after, hs, hp⟩
    rcases hs with ⟨q, rfl, ⟨hq, hm⟩, rfl⟩ | ⟨rfl, hn, rfl⟩
    · exact Or.inl ⟨q, hq, hm, hp⟩
    · exact Or.inr ⟨hn, hp⟩
  · rintro (⟨q, hq, hm, hp⟩ | ⟨hn, hp⟩)
    · exact ⟨some q, before.erase q, Or.inl ⟨q, rfl, ⟨hq, hm⟩, rfl⟩, hp⟩
    · exact ⟨none, before, Or.inr ⟨rfl, hn, rfl⟩, hp⟩

/-- The client's side: each query decodes, is an encoding a stack may
originate, and reuses no ID in flight; each reply moves the in-flight list
by `TcpResponseStep`. A reply that does not decode is no evidence about the
client and leaves the list as it was. -/
def ClientRun : List Message → List TcpMsg → Prop
  | _, [] => True
  | inflight, .query b :: rest =>
    ∃ q, decode b = .ok q ∧ Encodes q b ∧ QuerySenderRules q ∧
      MayIssueOnConnection inflight q ∧ ClientRun (inflight ++ [q]) rest
  | inflight, .reply b :: rest =>
    match decode b with
    | .ok r => ∃ matched after, TcpResponseStep inflight r matched after ∧ ClientRun after rest
    | .error _ => ClientRun inflight rest

instance decClientRun : (inflight : List Message) → (ms : List TcpMsg) →
    Decidable (ClientRun inflight ms)
  | _, [] => isTrue trivial
  | inflight, .query b :: rest =>
    have : ∀ q, Decidable (ClientRun (inflight ++ [q]) rest) :=
      fun q => decClientRun (inflight ++ [q]) rest
    have : ∀ q, Decidable (MayIssueOnConnection inflight q) := fun q =>
      inferInstanceAs (Decidable (∀ p ∈ inflight, p.header.id ≠ q.header.id))
    inferInstanceAs (Decidable (∃ q, decode b = .ok q ∧ Encodes q b ∧ QuerySenderRules q ∧
      MayIssueOnConnection inflight q ∧ ClientRun (inflight ++ [q]) rest))
  | inflight, .reply b :: rest =>
    match h : decode b with
    | .ok r =>
      have : ∀ q, Decidable (ClientRun (inflight.erase q) rest) :=
        fun q => decClientRun (inflight.erase q) rest
      have := decClientRun inflight rest
      have : Decidable ((∃ q ∈ inflight, ResponseMatches q r ∧
          ClientRun (inflight.erase q) rest) ∨
          ((∀ q ∈ inflight, ¬ ResponseMatches q r) ∧ ClientRun inflight rest)) :=
        inferInstance
      decidable_of_iff _ (by
        simp only [ClientRun, h]
        exact (responseStep_iff inflight r (ClientRun · rest)).symm)
    | .error _ =>
      have := decClientRun inflight rest
      decidable_of_iff (ClientRun inflight rest) (by simp [ClientRun, h])

/-- The server's side: each reply decodes, is an encoding of its message,
matches a query in flight and is a response to it (`ResponseTo`), which
is then answered. A query that does not decode puts nothing in flight. -/
def ServerRun : List Message → List TcpMsg → Prop
  | _, [] => True
  | inflight, .query b :: rest =>
    match decode b with
    | .ok q => ServerRun (inflight ++ [q]) rest
    | .error _ => ServerRun inflight rest
  | inflight, .reply b :: rest =>
    ∃ r, decode b = .ok r ∧ Encodes r b ∧
      ∃ q ∈ inflight, ResponseMatches q r ∧ ResponseTo q r ∧
        ServerRun (inflight.erase q) rest

instance decServerRun : (inflight : List Message) → (ms : List TcpMsg) →
    Decidable (ServerRun inflight ms)
  | _, [] => isTrue trivial
  | inflight, .query b :: rest =>
    match h : decode b with
    | .ok q =>
      have := decServerRun (inflight ++ [q]) rest
      decidable_of_iff (ServerRun (inflight ++ [q]) rest) (by simp [ServerRun, h])
    | .error _ =>
      have := decServerRun inflight rest
      decidable_of_iff (ServerRun inflight rest) (by simp [ServerRun, h])
  | inflight, .reply b :: rest =>
    have : ∀ q, Decidable (ServerRun (inflight.erase q) rest) :=
      fun q => decServerRun (inflight.erase q) rest
    inferInstanceAs (Decidable (∃ r, decode b = .ok r ∧ Encodes r b ∧
      ∃ q ∈ inflight, ResponseMatches q r ∧ ResponseTo q r ∧
        ServerRun (inflight.erase q) rest))

/-- The client's side of a captured connection: its octets are complete
frames (`deframe`) and its run conforms. -/
def TcpClientConforms (chunks : List (Dir × Bytes)) : Prop :=
  (messagesOf [] [] chunks).2.1 = [] ∧ ClientRun [] (messagesOf [] [] chunks).1

/-- The server's side of a captured connection: its octets are complete
frames, and every reply answers a query in flight. -/
def TcpServerConforms (chunks : List (Dir × Bytes)) : Prop :=
  (messagesOf [] [] chunks).2.2 = [] ∧ ServerRun [] (messagesOf [] [] chunks).1

instance (chunks : List (Dir × Bytes)) : Decidable (TcpClientConforms chunks) :=
  inferInstanceAs (Decidable ((messagesOf [] [] chunks).2.1 = [] ∧
    ClientRun [] (messagesOf [] [] chunks).1))

instance (chunks : List (Dir × Bytes)) : Decidable (TcpServerConforms chunks) :=
  inferInstanceAs (Decidable ((messagesOf [] [] chunks).2.2 = [] ∧
    ServerRun [] (messagesOf [] [] chunks).1))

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
