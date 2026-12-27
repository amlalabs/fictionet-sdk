import IpLayer.Lemmas.Id4.DrawsRun
import IpLayer.Lemmas.Reassemble.Drain

/-! # A run whose draws meet the rule of the counters

`CountedRun H ct counter l q`: the run of `DrawsRun` whose record meets
`Ipv4IdentificationCounted counter`. It is a run of `wholeExceptIds4`'s steps
(`CountedRun.rfc`), and the events that bring the host to rest keep it
(`countedRun_drainKeeps`): an owed IPv4 message is atomic, so it leaves
without a draw from a counter. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost
set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

/-- `Ipv4IdentificationCounted` stays when more is drawn, and when each datagram
that left since is atomic, with a lifetime. -/
theorem counted_extend {counter : BitVec 32 → BitVec 32 → Nat → Nat}
    {drawn drawn' : List Ipv4Datagram} {asent new : List (Nat × Nat × Nat)}
    (h : Ipv4IdentificationCounted counter drawn asent) (hd : drawn <+: drawn')
    (inside : ∀ t l p, (t, l, p) ∈ asent → p < drawn.length)
    (alive : ∀ t l p, (t, l, p) ∈ new → 0 < l)
    (atomic : ∀ t l p, (t, l, p) ∈ new → ∀ d, drawn'[p]? = some d → Ipv4Atomic d) :
    Ipv4IdentificationCounted counter drawn' (asent ++ new) := by
  have old : ∀ {i t l p : Nat} {d : Ipv4Datagram}, (asent ++ new)[i]? = some (t, l, p) →
      drawn'[p]? = some d → ¬ Ipv4Atomic d → asent[i]? = some (t, l, p) ∧ p < drawn.length := by
    intro i t l p d hi hp na
    by_cases lt : i < asent.length
    · rw [List.getElem?_append_left lt] at hi
      exact ⟨hi, inside t l p (List.mem_of_getElem? hi)⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at hi
      exact absurd (atomic t l p (List.mem_of_getElem? hi) d hp) na
  refine ⟨fun t l p m => (List.mem_append.1 m).elim (h.1 t l p) (alive t l p), ?_⟩
  intro i j t1 t2 l1 l2 p1 p2 d1 d2 ne hi hj hd1 hd2 na1 na2 early live same
  obtain ⟨hi, q1⟩ := old hi hd1 na1
  obtain ⟨hj, q2⟩ := old hj hd2 na2
  rw [getElem?_of_prefix hd q1] at hd1
  rw [getElem?_of_prefix hd q2] at hd2
  have c := h.2 i j t1 t2 l1 l2 p1 p2 d1 d2 ne hi hj hd1 hd2 na1 na2 early live same
  obtain ⟨rest, rfl⟩ := hd
  dsimp only at c ⊢
  have lo : min p1 p2 + 1 ≤ drawn.length := by omega
  rw [List.drop_append_of_le_length lo,
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  exact c

/-- What `out` puts in the record: one datagram, atomic, with the lifetime in force. -/
theorem draws4_next_out {H : Hosts} {ch : Choices} {q q' : State} {a : Draws4} {now : Nat}
    {f : StackBoundary.Frame} (places : Places4 ch q a) (step : HostStepAnyIds4 H ch q (.out now f) q')
    (owed : OwedAtomic ch q) :
    ∃ new, (a.next H ch q (.out now f) q').sent = a.sent ++ new ∧
      ∀ t l p, (t, l, p) ∈ new → l = (H.now q).mdl ∧
        ∀ d, (a.next H ch q (.out now f) q').drawn[p]? = some d → Ipv4Atomic d := by
  obtain ⟨q₁, s, rfl⟩ := step
  by_cases left : q₁.sent4 = []
  · exact ⟨[], by rw [List.append_nil, draws4_next_sent_keep (by simp [left])], by simp⟩
  · obtain ⟨p, d, hw, hd, hf, hs⟩ := out_placed places s left
    have first : f ∈ q.owed := by
      simp only [HostStep, Step] at s
      obtain ⟨rest, _, ho, -⟩ := s
      have ho' : q.owed = f :: rest := ho
      rw [ho']
      exact List.mem_cons_self
    refine ⟨[(now, (H.now q).mdl, p)], ?_, ?_⟩
    · simp only [Draws4.next, List.drop_left, hs, Draws4.out, hw, List.map_cons, List.map_nil]
    · intro t l p' m
      simp only [List.mem_singleton, Prod.mk.injEq] at m
      obtain ⟨-, rfl, rfl⟩ := m
      refine ⟨rfl, fun d' hd' => ?_⟩
      have same : (a.next H ch q (.out now f) { q₁ with sent4 := q.sent4 ++ q₁.sent4 }).drawn = a.drawn := by
        simp only [Draws4.next, draws4_out_drawn]
      rw [same, hd, Option.some.injEq] at hd'
      subst hd'
      exact owed f first d hf

end FictionetSpec.Ip.Host.Whole

namespace IpLayerTop

/-- The run of `DrawsRun` whose record of draws meets the rule of the counters
`counter` picks. -/
def CountedRun (H : Whole.Hosts) (ct : Whole.State → Prop) (counter : BitVec 32 → BitVec 32 → Nat → Nat)
    (l : List Whole.Ev) (q : Whole.State) : Prop :=
  ∃ a, Machines.Rfc.Runs (DrawsStart H ct) (Whole.StepDraws4Any H ipChoices) l (q, a) ∧
    DrawsAgree q a ∧ Ipv4IdentificationCounted counter a.drawn a.sent

/-- A run meets the rule of the counters when the datagrams it sent do, in the
order of their times. -/
theorem DrawsRun.counted {H : Whole.Hosts} {ct : Whole.State → Prop}
    {counter : BitVec 32 → BitVec 32 → Nat → Nat} {l : List Whole.Ev} {q : Whole.State}
    (r : DrawsRun H ct l q) (sent : Ipv4IdentificationCountedSent counter q.sent4)
    (ordered : ∀ (i j t1 t2 l1 l2 : Nat) (d1 d2 : Ipv4Datagram), i < j → q.sent4[i]? = some (t1, l1, d1) →
      q.sent4[j]? = some (t2, l2, d2) → t1 ≤ t2) : CountedRun H ct counter l q := by
  obtain ⟨a, r, agree⟩ := r
  exact ⟨a, r, agree, Whole.counted_of_sent sent ordered agree.aligned⟩

/-- The run is one of `wholeExceptIds4`'s steps: the rule holds at each of them. -/
theorem CountedRun.rfc {H : Whole.Hosts} {ct : Whole.State → Prop}
    {counter : BitVec 32 → BitVec 32 → Nat → Nat} {l : List Whole.Ev} {q : Whole.State}
    (r : CountedRun H ct counter l q) :
    ∃ a, Machines.Rfc.Runs (Whole.StartDraws4 H)
      (Whole.StepDraws4 (fun _ a => Ipv4IdentificationCounted counter a.drawn a.sent) H ipChoices) l (q, a) := by
  obtain ⟨a, r, -, counted⟩ := r
  exact ⟨a, runs_start_imp (fun _ s => ⟨s.1.1.1, s.1.1.2, s.2⟩) (Whole.runs_keeps_of_last r counted)⟩

/-- The events that bring the host to rest keep the rule: the frames they let
leave were owed, and every IPv4 one is atomic. -/
theorem countedRun_drainKeeps {H : Whole.Hosts} {ct : Whole.State → Prop}
    {counter : BitVec 32 → BitVec 32 → Nat → Nat} {cfg : HostConfig} (alive : 0 < cfg.mdl)
    {P : StackBoundary.Frame → Prop}
    (atomic : ∀ f, P f → ∀ d, Whole.owedDatagram4 ipChoices f = some d → Ipv4Atomic d) :
    IpLayerReassemble.DrainKeeps H cfg ipChoices P (CountedRun H ct counter) := by
  intro l q e q' ⟨a, r, agree, counted⟩ now drains step owes
  have owed : Whole.OwedAtomic ipChoices q' := fun f mf =>
    (owes f mf).elim (agree.owed f) (atomic f)
  refine ⟨a.next H ipChoices q e q', .snoc r ⟨step, rfl⟩, agree.step step owed, ?_⟩
  have grown := (Whole.draws4_next_prefix H ipChoices q e q' a).1
  have kept : q'.sent4 = q.sent4 → Ipv4IdentificationCounted counter
      (a.next H ipChoices q e q').drawn (a.next H ipChoices q e q').sent := by
    intro same
    rw [Whole.draws4_next_sent_keep same]
    simpa using Whole.counted_extend (new := []) counted grown agree.aligned.inside (by simp) (by simp)
  cases e with
  | out t f =>
      obtain ⟨new, eq, each⟩ := Whole.draws4_next_out agree.places step agree.owed
      rw [eq]
      exact Whole.counted_extend counted grown agree.aligned.inside
        (fun t l p m => by rw [(each t l p m).1, now]; exact alive) (fun t l p m => (each t l p m).2)
  | outTooBig t f =>
      obtain ⟨q₁, s, rfl⟩ := step
      exact kept (Whole.sent4_kept (Whole.keeps_outTooBig H ipChoices _ _ t f s))
  | expireReasm4 t k owe =>
      obtain ⟨q₁, s, rfl⟩ := step
      exact kept (Whole.sent4_kept (Whole.keeps_expireReasm4 H ipChoices _ _ t k owe s))
  | expireReasm6 t k owe =>
      obtain ⟨q₁, s, rfl⟩ := step
      exact kept (Whole.sent4_kept (Whole.keeps_expireReasm6 H ipChoices _ _ t k owe s))
  | _ => exact drains.elim

end IpLayerTop
