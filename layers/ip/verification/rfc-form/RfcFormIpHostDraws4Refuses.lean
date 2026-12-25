import RfcFormIpHostDraws4Prefix

/-! `wholeExceptIds4` refuses a host that repeats an IPv4 Identification while
the first datagram may be alive before its counter went once around: one that
sends the same ID twice in a row, and one whose counter starts anew too early
(`counted_refuses_repeat`, `counted_refuses_back_to_back`). -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

/-- The rule of `wholeExceptIds4` over a state and its draws. -/
abbrev CountedIds4 (counter : BitVec 32 → BitVec 32 → Nat → Nat) : State → Draws4 → Prop :=
  fun _ a => Ipv4IdentificationCounted counter a.drawn a.sent

theorem draws4_runs_prefix {keeps : State → Draws4 → Prop} {H : Hosts} {ch : Choices}
    {p₀ p : State × Draws4} {log : List Ev}
    (h : Rfc.Runs (· = p₀) (StepDraws4 keeps H ch) log p) :
    p₀.2.drawn <+: p.2.drawn ∧ p₀.2.sent <+: p.2.sent := by
  induction h with
  | nil start => subst start; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | @snoc log p p' e _ step ih =>
      obtain ⟨q, a⟩ := p
      obtain ⟨q', a'⟩ := p'
      obtain ⟨-, rfl, -⟩ := step
      have := draws4_next_prefix H ch q e q' a
      exact ⟨ih.1.trans this.1, ih.2.trans this.2⟩

/-- A datagram sent (`send4`) draws its ID as it leaves, and leaves at its
time with the lifetime of the configuration in force. -/
theorem draws4_send4 {keeps : State → Draws4 → Prop} {H : Hosts} {ch : Choices}
    {q q' : State} {a a' : Draws4} {now clockMs : Nat} {req : Send} {x : List UInt8}
    {d : Ipv4Datagram} {rest : List Ipv4Datagram} {frames : List StackBoundary.Frame}
    {u : StackBoundary.SendResult}
    (s : StepDraws4 keeps H ch (q, a) (.send4 now clockMs req (.sent x (d :: rest)) frames u) (q', a')) :
    a' = { a with drawn := a.drawn ++ [d],
                  sent := a.sent ++ [(now, (H.now q).mdl, a.drawn.length)] } ∧ keeps q' a' := by
  obtain ⟨⟨q₁, step, rfl⟩, rfl, holds⟩ := s
  refine ⟨?_, holds rfl⟩
  simp only [HostStep, Step] at step
  obtain ⟨-, paths, -, -, -, -, rfl⟩ := step
  simp [Draws4.next, Draws4.send, Hosts.now]

/-- A host that lets two non-atomic IPv4 datagrams with one identity leave, the
second while the first may be alive (`t₁ ≤ t₂ < t₁ + l₁`), with fewer than
65,535 IDs drawn between their draws, is refused, however each left: a datagram
sent (`send4`) or an owed ICMP message (`out`), each with the place it drew at.
`p₁` is any state of a run after the first left; the second leaves at the step
`s₂`, after whatever ran between (`mid`). A host whose counter starts anew
before it went once around is one such host. -/
theorem counted_refuses_left (counter : BitVec 32 → BitVec 32 → Nat → Nat) {H : Hosts}
    {ch : Choices} {p₁ p₂ : State × Draws4} {q₃ : State} {a₃ : Draws4} {mid : List Ev} {e : Ev}
    {i j t₁ t₂ l₁ l₂ w₁ w₂ : Nat} {d₁ d₂ : Ipv4Datagram}
    (old : p₁.2.sent[i]? = some (t₁, l₁, w₁)) (drawn₁ : p₁.2.drawn[w₁]? = some d₁)
    (between : Rfc.Runs (· = p₁) (StepDraws4 (CountedIds4 counter) H ch) mid p₂)
    (s₂ : StepDraws4 (CountedIds4 counter) H ch p₂ e (q₃, a₃)) (reads : e.readsIds4 = true)
    (new : a₃.sent[j]? = some (t₂, l₂, w₂)) (fresh : p₁.2.sent.length ≤ j)
    (drawn₂ : a₃.drawn[w₂]? = some d₂)
    (same : SameIpv4Datagram d₁ d₂) (n₁ : ¬ Ipv4Atomic d₁) (n₂ : ¬ Ipv4Atomic d₂)
    (later : t₁ ≤ t₂) (alive : t₂ < t₁ + l₁)
    (few : max w₁ w₂ < min w₁ w₂ + 65536) : False := by
  obtain ⟨q₂, a₂⟩ := p₂
  obtain ⟨-, rfl, counted⟩ := s₂
  have pre₂ := draws4_runs_prefix between
  have pre₃ := draws4_next_prefix H ch q₂ e q₃ a₂
  obtain ⟨dt, hd⟩ := pre₂.1.trans pre₃.1
  obtain ⟨st, hs⟩ := pre₂.2.trans pre₃.2
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 old
  obtain ⟨hw, -⟩ := List.getElem?_eq_some_iff.1 drawn₁
  have old' : (a₂.next H ch q₂ e q₃).sent[i]? = some (t₁, l₁, w₁) := by
    rw [← hs, List.getElem?_append_left hi]
    exact old
  have drawn₁' : (a₂.next H ch q₂ e q₃).drawn[w₁]? = some d₁ := by
    rw [← hd, List.getElem?_append_left hw]
    exact drawn₁
  have bound := (counted reads).2 i j t₁ t₂ l₁ l₂ w₁ w₂ d₁ d₂ (by omega) old' new drawn₁' drawn₂
    n₁ n₂ later alive same
  dsimp only at bound
  have h₁ := Nat.le_trans bound (List.length_filter_le _ _)
  have h₂ := Nat.le_trans h₁ (List.length_take_le _ _)
  omega

/-- A host that sends two non-atomic IPv4 datagrams with one identity, the
second while the first may be alive (`t₁ ≤ t₂ < t₁ + MDL`), with fewer than
65,535 IDs drawn between them, is refused: whatever ran between the two sends
(`mid`), the second send breaks `Ipv4IdentificationCounted`. -/
theorem counted_refuses_repeat (counter : BitVec 32 → BitVec 32 → Nat → Nat) {H : Hosts}
    {ch : Choices} {q q₁ q₃ : State} {a a₁ a₃ : Draws4} {p₂ : State × Draws4} {mid : List Ev}
    {t₁ c₁ t₂ c₂ : Nat} {req₁ req₂ : Send} {x₁ x₂ : List UInt8} {d₁ d₂ : Ipv4Datagram}
    {r₁ r₂ : List Ipv4Datagram} {fr₁ fr₂ : List StackBoundary.Frame}
    {u₁ u₂ : StackBoundary.SendResult}
    (s₁ : StepDraws4 (CountedIds4 counter) H ch (q, a)
      (.send4 t₁ c₁ req₁ (.sent x₁ (d₁ :: r₁)) fr₁ u₁) (q₁, a₁))
    (between : Rfc.Runs (· = (q₁, a₁)) (StepDraws4 (CountedIds4 counter) H ch) mid p₂)
    (s₂ : StepDraws4 (CountedIds4 counter) H ch p₂
      (.send4 t₂ c₂ req₂ (.sent x₂ (d₂ :: r₂)) fr₂ u₂) (q₃, a₃))
    (same : SameIpv4Datagram d₁ d₂) (n₁ : ¬ Ipv4Atomic d₁) (n₂ : ¬ Ipv4Atomic d₂)
    (later : t₁ ≤ t₂) (alive : t₂ < t₁ + (H.now q).mdl)
    (few : p₂.2.drawn.length < a₁.drawn.length + 65535) : False := by
  obtain ⟨q₂, a₂⟩ := p₂
  obtain ⟨rfl, -⟩ := draws4_send4 s₁
  obtain ⟨e₃, -⟩ := draws4_send4 s₂
  have pre := draws4_runs_prefix between
  have len := pre.1.length_le
  have slen := pre.2.length_le
  simp only [List.length_append, List.length_singleton] at len slen few
  refine counted_refuses_left counter (i := a.sent.length) (j := a₂.sent.length)
    (t₂ := t₂) (l₂ := (H.now q₂).mdl) (w₁ := a.drawn.length) (w₂ := a₂.drawn.length)
    (by simp) (by simp) between s₂ rfl
    (by rw [e₃]; simp) (by simpa using slen) (by rw [e₃]; simp) same n₁ n₂ later alive ?_
  omega

/-- A host that sends the same non-atomic IPv4 Identification twice in a row
to one destination, the second while the first may be alive, is refused. -/
theorem counted_refuses_back_to_back (counter : BitVec 32 → BitVec 32 → Nat → Nat) {H : Hosts}
    {ch : Choices} {q q₁ q₂ : State} {a a₁ a₂ : Draws4}
    {t₁ c₁ t₂ c₂ : Nat} {req₁ req₂ : Send} {x₁ x₂ : List UInt8} {d₁ d₂ : Ipv4Datagram}
    {r₁ r₂ : List Ipv4Datagram} {fr₁ fr₂ : List StackBoundary.Frame}
    {u₁ u₂ : StackBoundary.SendResult}
    (s₁ : StepDraws4 (CountedIds4 counter) H ch (q, a)
      (.send4 t₁ c₁ req₁ (.sent x₁ (d₁ :: r₁)) fr₁ u₁) (q₁, a₁))
    (s₂ : StepDraws4 (CountedIds4 counter) H ch (q₁, a₁)
      (.send4 t₂ c₂ req₂ (.sent x₂ (d₂ :: r₂)) fr₂ u₂) (q₂, a₂))
    (same : SameIpv4Datagram d₁ d₂) (n₁ : ¬ Ipv4Atomic d₁) (n₂ : ¬ Ipv4Atomic d₂)
    (later : t₁ ≤ t₂) (alive : t₂ < t₁ + (H.now q).mdl) : False :=
  counted_refuses_repeat counter s₁ (Rfc.Runs.nil rfl) s₂ same n₁ n₂ later alive (by simp)

end FictionetSpec.Ip.Host.Whole
