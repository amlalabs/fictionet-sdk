import DnsProtoSpec

/-!
# Deciding the DNS spec's predicates

The DNS wire spec (`DnsProtoSpec`) states its rules as propositions. Most of
them are already decidable by the standard instances once their definitions
are unfolded; this file supplies those instances, and for the few clauses
whose shape has no standard instance (an existential over RDATA fields, a
universal over list decompositions) it gives an equivalent decidable
statement and proves the equivalence. Every instance here decides the spec's
own proposition: the kernel evaluates it, so a verdict proved with
`decide +kernel` is a proof of the spec's statement or of its negation.
-/

namespace DnsTrace
open Dns

/-! ## Instances by unfolding -/

instance (l : Label) : Decidable l.Valid :=
  inferInstanceAs (Decidable (1 ≤ l.length ∧ l.length ≤ 63))

instance (n : Name) : Decidable n.Valid :=
  inferInstanceAs (Decidable ((∀ l ∈ n, Label.Valid l) ∧ Name.wireLength n ≤ 255))

instance (a b : Name) : Decidable (Name.Equiv a b) :=
  inferInstanceAs (Decidable (Name.canon a = Name.canon b))

instance (a b : RR) : Decidable (SameRRSet a b) :=
  inferInstanceAs (Decidable (Name.Equiv a.name b.name ∧ a.rclass = b.rclass ∧ a.type = b.type ∧
    a.covered = b.covered ∧ (a.type.val = 30 → a.rdata = b.rdata)))

instance (a b : RR) : Decidable (SameRR a b) :=
  inferInstanceAs (Decidable (SameRRSet a b ∧ a.rdata.canon = b.rdata.canon))

instance (a b : Question) : Decidable (QuestionMatches a b) :=
  inferInstanceAs (Decidable (Name.Equiv a.qname b.qname ∧ a.qtype = b.qtype ∧ a.qclass = b.qclass))

instance (opcode : Fin 16) (rcode : Nat) (received sent : List Question) :
    Decidable (ResponseQuestions opcode rcode received sent) :=
  inferInstanceAs (Decidable (sent = received ∨
    (opcode.val = 0 ∧ 1 < received.length ∧ sent.Sublist received) ∨
    (UnsupportedQuestionError opcode rcode ∧ sent = [])))

instance (m : Message) : Decidable (ResponseRRSetRules m) :=
  inferInstanceAs (Decidable (
    (∀ a ∈ m.records, ∀ b ∈ m.records, SameRRSet a b → a.ttlRaw = b.ttlRaw) ∧
    m.records.Pairwise (fun a b => ¬ SameRR a b) ∧
    (∀ a ∈ m.answer, ∀ b ∈ m.authority ++ m.additionalRRs, ¬ SameRRSet a b) ∧
    (∀ a ∈ m.authority, ∀ b ∈ m.additionalRRs, ¬ SameRRSet a b) ∧
    (∀ r ∈ m.additionalRRs, r.type.val ≠ RRType.soa)))

/-! ## Options -/

/-- `∀ o, x = some o → P o`, decided by looking at `x`. -/
instance decForallSome {α : Type} (x : Option α) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ o, x = some o → P o) :=
  match x with
  | none => isTrue (fun _ h => by cases h)
  | some a =>
    if h : P a then isTrue (fun o ho => by cases ho; exact h)
    else isFalse (fun H => h (H a rfl))

/-- `∃ o, x = some o ∧ P o`, decided by looking at `x`. -/
instance decExistsSome {α : Type} (x : Option α) (P : α → Prop) [DecidablePred P] :
    Decidable (∃ o, x = some o ∧ P o) :=
  match x with
  | none => isFalse (fun ⟨_, h, _⟩ => by cases h)
  | some a =>
    if h : P a then isTrue ⟨a, rfl, h⟩
    else isFalse (fun ⟨o, ho, hp⟩ => by cases ho; exact h hp)

/-! ## The three clauses of `SenderRules` without a standard instance -/

/-- The SRV clause of `SenderRules` for one RDATA value. -/
def srvShape : RData → Bool
  | .fields fixed [n] [] => fixed.length == 6 && decide n.Valid
  | _ => false

theorem srvShape_iff (d : RData) :
    (∃ fixed n, d = .fields fixed [n] [] ∧ fixed.length = 6 ∧ n.Valid) ↔ srvShape d = true := by
  constructor
  · rintro ⟨fixed, n, rfl, h1, h2⟩
    simp [srvShape, h1, h2]
  · intro h
    match d, h with
    | .fields fixed [n] [], h =>
      simp only [srvShape, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨fixed, n, rfl, h⟩

/-- The CLASS 255 clause of `SenderRules` for one additional entry. -/
def anyClassOk : AdditionalRecord → Bool
  | .rr x => x.rclass.val != RRClass.any || isTsigOrSig0 (.rr x)
  | .opt _ => true

theorem anyClassOk_iff (a : AdditionalRecord) :
    (∀ x, a = .rr x → x.rclass.val = RRClass.any → isTsigOrSig0 a = true) ↔
      anyClassOk a = true := by
  cases a with
  | rr x =>
    simp only [anyClassOk, Bool.or_eq_true, bne_iff_ne, ne_eq]
    constructor
    · intro h
      by_cases hc : x.rclass.val = RRClass.any
      · exact Or.inr (h x rfl hc)
      · exact Or.inl hc
    · rintro h y hy hc
      cases hy
      cases h with
      | inl h' => exact absurd hc h'
      | inr h' => exact h'
  | opt o =>
    simp only [anyClassOk, iff_true]
    intro y hy; cases hy

/-- Every entry with property `p` is the last one. -/
def lastOnly {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: rest => (!p x || rest.isEmpty) && lastOnly p rest

theorem lastOnly_iff {α : Type} (p : α → Bool) : ∀ l : List α,
    lastOnly p l = true ↔ ∀ pre x post, l = pre ++ x :: post → p x = true → post = []
  | [] => by
    simp only [lastOnly, true_iff]
    intro pre x post h
    cases pre <;> simp at h
  | x :: rest => by
    have ih := lastOnly_iff p rest
    simp only [lastOnly, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_iff]
    constructor
    · rintro ⟨hx, hrest⟩ pre y post h hy
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases hx with
        | inl h' => rw [h'] at hy; cases hy
        | inr h' => exact h'
      | cons z pre =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ih.mp hrest pre y post h.2 hy
    · intro H
      refine ⟨?_, ih.mpr (fun pre y post h hy => H (x :: pre) y post (by simp [h]) hy)⟩
      cases hpx : p x
      · exact Or.inl rfl
      · exact Or.inr (H [] x rest rfl hpx)

/-! ## `SenderRules`, `QuerySenderRules`, `Encodes`, `ResponseTo` -/

/-- `SenderRules` with its three awkward clauses in decidable form. -/
def SenderClauses (m : Message) : Prop :=
  m.header.z.val < 4 ∧
  (m.rcode ≤ Rcode.baseLimit m.header.qr ∨
      (m.header.qr = true ∧ m.rcode = Rcode.badVers ∧ m.opt?.isSome)) ∧
  (∀ r ∈ m.records, r.ttlRaw.val < 2 ^ 31) ∧
  (∀ r ∈ m.records, RRType.isQueryOnly r.type.val = false) ∧
  (∀ r ∈ m.records, r.type.val = 33 → srvShape r.rdata = true) ∧
  (∀ r ∈ m.additional, anyClassOk r = true) ∧
  (∀ r ∈ m.answer ++ m.authority, r.rclass.val ≠ RRClass.any) ∧
  (∀ o, m.opt? = some o → o.z.val = 0 ∧ ∀ op ∈ o.options, op.code.val ≠ 65535) ∧
  lastOnly isTsigOrSig0 m.additional = true ∧
  (m.header.opcode.val = 0 → m.question.length ≤ 1)

instance (m : Message) : Decidable (SenderClauses m) :=
  inferInstanceAs (Decidable (
    m.header.z.val < 4 ∧
    (m.rcode ≤ Rcode.baseLimit m.header.qr ∨
      (m.header.qr = true ∧ m.rcode = Rcode.badVers ∧ m.opt?.isSome)) ∧
    (∀ r ∈ m.records, r.ttlRaw.val < 2 ^ 31) ∧
    (∀ r ∈ m.records, RRType.isQueryOnly r.type.val = false) ∧
    (∀ r ∈ m.records, r.type.val = 33 → srvShape r.rdata = true) ∧
    (∀ r ∈ m.additional, anyClassOk r = true) ∧
    (∀ r ∈ m.answer ++ m.authority, r.rclass.val ≠ RRClass.any) ∧
    (∀ o, m.opt? = some o → o.z.val = 0 ∧ ∀ op ∈ o.options, op.code.val ≠ 65535) ∧
    lastOnly isTsigOrSig0 m.additional = true ∧
    (m.header.opcode.val = 0 → m.question.length ≤ 1)))

theorem senderRules_iff (m : Message) : SenderRules m ↔ SenderClauses m := by
  unfold SenderRules SenderClauses
  have srv : (∀ r ∈ m.records, r.type.val = 33 →
      ∃ fixed n, r.rdata = .fields fixed [n] [] ∧ fixed.length = 6 ∧ n.Valid) ↔
      (∀ r ∈ m.records, r.type.val = 33 → srvShape r.rdata = true) := by
    simp only [srvShape_iff]
  have cls : (∀ r ∈ m.additional,
      (∀ x, r = .rr x → x.rclass.val = RRClass.any → isTsigOrSig0 r = true)) ↔
      (∀ r ∈ m.additional, anyClassOk r = true) := by
    simp only [anyClassOk_iff]
  rw [srv, cls, ← lastOnly_iff]

instance (m : Message) : Decidable (SenderRules m) :=
  decidable_of_iff _ (senderRules_iff m).symm

instance (m : Message) : Decidable (QuerySenderRules m) :=
  inferInstanceAs (Decidable (SenderRules m ∧ m.header.qr = false ∧
    m.header.opcode.val ≤ Opcode.status ∧ (∀ o, m.opt? = some o → o.version.val = 0)))

/-- The existential of `Encodes`, decided through the decoder. -/
def decodesTo (m : Message) (b : Bytes) : Bool :=
  match decode b with
  | .ok actual => decide (actual.canon = m.canon)
  | .error _ => false

theorem encodesDecodes_iff (m : Message) (b : Bytes) :
    (∃ actual, decode b = .ok actual ∧ actual.canon = m.canon) ↔ decodesTo m b = true := by
  unfold decodesTo
  cases decode b with
  | ok a => simp
  | error e => simp

instance (m : Message) (b : Bytes) :
    Decidable (∃ actual, decode b = .ok actual ∧ actual.canon = m.canon) :=
  decidable_of_iff _ (encodesDecodes_iff m b).symm

/-- `Pairwise₂` is decided entry by entry. -/
instance decPairwise₂ {α : Type} (R : α → α → Prop) [∀ a b, Decidable (R a b)] :
    (as bs : List α) → Decidable (Pairwise₂ R as bs)
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id
  | a :: as, b :: bs =>
    have := decPairwise₂ R as bs
    inferInstanceAs (Decidable (R a b ∧ Pairwise₂ R as bs))

instance (m : Message) (b : Bytes) : Decidable (Encodes m b) :=
  inferInstanceAs (Decidable ((∃ actual, decode b = .ok actual ∧ actual.canon = m.canon) ∧
    m.literalSpelling b = true ∧ SenderRules m))

instance (q r : Message) : Decidable (ResponseTo q r) :=
  inferInstanceAs (Decidable (
    r.header.qr = true ∧ r.header.id = q.header.id ∧
    r.header.opcode = q.header.opcode ∧ r.header.rd = q.header.rd ∧
    ResponseQuestions q.header.opcode r.rcode q.question r.question ∧
    (q.opt? = none → r.opt? = none) ∧
    (∀ o, q.opt? = some o →
      (∃ o', r.opt? = some o' ∧ o'.version.val = 0 ∧ o'.dnssecOk = o.dnssecOk) ∧
      (if StandardQuestionOverflow q then r.rcode = Rcode.formErr
        else (o.version.val ≠ 0 ↔ r.rcode = Rcode.badVers))) ∧
    ResponseRRSetRules r ∧
    SenderRules r))

instance (q r : Message) : Decidable (ResponseMatches q r) :=
  inferInstanceAs (Decidable (r.header.qr = true ∧ r.header.id = q.header.id ∧
    (r.question ≠ [] → Pairwise₂ QuestionMatches q.question r.question)))

instance (inflight : List Message) (q : Message) : Decidable (MayIssueOnConnection inflight q) :=
  inferInstanceAs (Decidable (∀ p ∈ inflight, p.header.id ≠ q.header.id))

end DnsTrace
