import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.Runs

/-! # The event that takes an IPv4 fragment in

Once `v4.slot_for` has named the slot of the fragment's datagram, the fragment is
taken by `frag4`: `frag4_event`. The table after it is the slot
table's entries other than the fragment's own (`rest`) with the fragment's. -/

set_option autoImplicit false

open FictionetSpec.Ip FictionetSpec.Ip.Host

namespace FictionetSpec.Ip.Host.Whole

theorem filter_append_key {l : List (Key × Reassembly)} {k : Key} {x : Reassembly} :
    (l ++ [(k, x)]).filter (fun e => decide (e.1 ≠ k)) = l.filter (fun e => decide (e.1 ≠ k)) := by
  simp [List.filter_append]

/-- Every entry of `q.keep k r'` was in `q.reasm` or is `(k, r')`. -/
theorem mem_keep {q : State} {k : Key} {r' : Reassembly} {e : Key × Reassembly}
    (he : e ∈ q.keep k r') : e ∈ q.reasm ∨ e = (k, r') := by
  unfold State.keep at he
  split_ifs at he
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl hx
  · rcases List.mem_append.mp he with h | h
    · left
      cases hq : q.reasm with
      | nil => simp [hq] at h
      | cons _ _ => exact List.mem_cons_of_mem _ (by simpa [hq] using h)
    · exact Or.inr (List.mem_singleton.mp h)
  · rcases List.mem_append.mp he with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)

/-- What the slot table says of the fragment's datagram after `v4.slot_for`: its
reassembly kept, or newly opened in a place that no waiting message has (evicting the oldest entry when full). -/
def SlotTable4 (cfg : HostConfig) (q : State) (k : Key) (t : Nat) (qr0 : List (Key × Reassembly)) : Prop :=
  (qr0 = q.reasm ∧ ∃ qx, (k, qx) ∈ q.reasm ∧ qx.abandoned = false) ∨
  ((∀ qx, (k, qx) ∉ q.reasm) ∧
    ((q.waiting = 0 ∨ q.taken < q.slots) ∧ (q.slots ≤ q.reasm.length → ∀ e ∈ q.reasm, t < e.2.deadline)) ∧
    qr0 = (if q.slots ≤ q.reasm.length then q.reasm.tail else q.reasm) ++
      [(k, { first := t, deadline := t + timeout cfg k, fragments := [], last := none, zero := none, abandoned := false })])

/-- Replacing `k`'s entry in `qr0` in place is `q.keep k r'`. -/
theorem keep_eq_map {cfg : HostConfig} {q : State} {k : Key} {t : Nat}
    {qr0 : List (Key × Reassembly)} (hcases : SlotTable4 cfg q k t qr0) (r' : Reassembly) :
    qr0.map (fun e => if e.1 = k then (k, r') else e) = q.keep k r' := by
  have map_ne : ∀ (xs : List (Key × Reassembly)), (∀ e ∈ xs, e.1 ≠ k) →
      xs.map (fun e => if e.1 = k then (k, r') else e) = xs := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hne
      simp [hne x List.mem_cons_self, ih fun e he => hne e (List.mem_cons_of_mem _ he)]
  unfold State.keep
  rcases hcases with ⟨rfl, qx, hmem, _⟩ | ⟨hfresh, _, rfl⟩
  · have hany : (q.reasm.any fun e => decide (e.1 = k)) = true :=
      List.any_eq_true.mpr ⟨(k, qx), hmem, by simp⟩
    simp only [hany, ↓reduceIte]
  · have hany : (q.reasm.any fun e => decide (e.1 = k)) = false := by
      rw [List.any_eq_false]
      intro e he
      simp only [decide_eq_true_eq]
      intro hk
      exact hfresh e.2 (by rwa [← hk])
    simp only [hany, Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, ↓reduceIte]
    congr 1
    apply map_ne
    intro e he hk
    have hmem : e ∈ q.reasm := by
      split_ifs at he
      · cases hq : q.reasm with
        | nil => simp [hq] at he
        | cons _ _ => exact List.mem_cons_of_mem _ (by simpa [hq] using he)
      · exact he
    exact hfresh e.2 (by rwa [← hk])

/-- The event taking the IPv4 fragment `p` in, and the states it reaches. -/
theorem frag4_event {cfg : HostConfig} {ch : Choices} {q : State} {t : Nat} {p : List UInt8}
    {link : StackBoundary.LinkCast}
    (hch : ch.dropPartialOverlap4 = true)
    (hheld : q.held = none) (hwf : WellFormed4 p) (hclean : Clean4 p ch.timestampOption)
    (hallowed : SourceRouteAllowed4 ch p) (haddr : Addressed4 cfg p link) (hnwh : ¬ Whole4 p)
    (haligned : Aligned (piece4 p)) (hdata : (piece4 p).bytes ≠ [])
    (qr0 : List (Key × Reassembly)) (q_base : Reassembly) (hmem0 : (Host.key4 p, q_base) ∈ qr0)
    (hcases : SlotTable4 cfg q (Host.key4 p) t qr0)
    (hlive : ∀ qx, (Host.key4 p, qx) ∈ q.reasm → t < qx.deadline) :
    let g := piece4 p
    let z0 := zeroIf4 cfg p link g
    let r_new : Reassembly :=
      { q_base with
        fragments := q_base.fragments ++ [g],
        last := if g.more then q_base.last else some g.finish,
        zero := match q_base.zero with | some z' => some z' | none => z0 }
    let next := qr0.map (fun e => if e.1 = Host.key4 p then (Host.key4 p, r_new) else e)
    let rest := qr0.filter (fun e => decide (e.1 ≠ Host.key4 p))
    (next = q.keep (Host.key4 p) r_new) ∧
      (¬ g.PartialOverlap q_base.fragments → (¬ ∃ n z, Finished r_new n z) →
        Step cfg ch q (.frag4 t p link) { q with reasm := next }) ∧
      (¬ g.PartialOverlap q_base.fragments → (∃ n z, Finished r_new n z) →
        Step cfg ch q (.frag4 t p link) { q with reasm := next, held := some (Host.key4 p) }) ∧
      (g.PartialOverlap q_base.fragments →
        Step cfg ch q (.discardOverlap4 t p link) { q with reasm := rest }) ∧
      (∀ e ∈ rest, e ∈ q.reasm) ∧ (∀ e ∈ rest, e.1 ≠ Host.key4 p) := by
  intro g z0 r_new next rest
  have hkeep : next = q.keep (Host.key4 p) r_new := keep_eq_map hcases r_new
  have hrest_ne : ∀ e ∈ rest, e.1 ≠ Host.key4 p := fun e he => by
    simpa using (List.mem_filter.mp he).2
  rcases hcases with ⟨rfl, _, _, _⟩ | ⟨hfresh, hlive_all, rfl⟩
  · -- The datagram's reassembly is kept.
    have hbase : (Host.key4 p, q_base) ∈ q.reasm := hmem0
    refine ⟨hkeep, fun disjoint hun => ?_, fun disjoint hfin => ?_,
      fun overlap => ?_, fun e he => (List.mem_filter.mp he).1, hrest_ne⟩
    · exact ⟨hheld, hwf, ⟨hclean, hallowed⟩, haddr, hnwh, ⟨haligned, hdata⟩, r_new,
        Or.inr ⟨q_base, hbase, hlive q_base hbase, fun _ => disjoint, rfl⟩, Or.inl ⟨hun, by rw [hkeep]⟩⟩
    · exact ⟨hheld, hwf, ⟨hclean, hallowed⟩, haddr, hnwh, ⟨haligned, hdata⟩, r_new,
        Or.inr ⟨q_base, hbase, hlive q_base hbase, fun _ => disjoint, rfl⟩, Or.inr ⟨hfin, by rw [hkeep]⟩⟩
    · exact StepDiscardOverlap4Facts.step {
        held_none := hheld
        input := ⟨hwf, hclean, haddr, hnwh⟩
        source_route_allowed := hallowed
        aligned := haligned
        reassembly := q_base
        mem := hbase
        before_deadline := hlive q_base hbase
        ends := .inr ⟨hch, overlap⟩
        state_eq := rfl }
  · -- A new reassembly, in a free or evicted slot.
    have hmem_base : ∀ e ∈ (if q.slots ≤ q.reasm.length then q.reasm.tail else q.reasm), e ∈ q.reasm := by
      intro e he
      split_ifs at he
      · cases hq : q.reasm with
        | nil => simp [hq] at he
        | cons _ _ => exact List.mem_cons_of_mem _ (by simpa [hq] using he)
      · exact he
    have hq_base : q_base = { first := t, deadline := t + timeout cfg (Host.key4 p), fragments := [], last := none, zero := none, abandoned := false } := by
      rcases List.mem_append.mp hmem0 with hm | hm
      · exact absurd (hmem_base _ hm) (hfresh q_base)
      · simpa using hm
    subst hq_base
    have hrest : rest = (if q.slots ≤ q.reasm.length then q.reasm.tail else q.reasm).filter (fun e => decide (e.1 ≠ Host.key4 p)) := filter_append_key
    have hentry : r_new = { first := t, deadline := t + timeout cfg (Host.key4 p), fragments := [g], last := (if g.more then none else some g.finish), zero := z0, abandoned := false } := by
      simp only [r_new, List.nil_append]
    refine ⟨hkeep, fun _ hun => ?_, fun _ hfin => ?_, fun overlap => ?_,
      fun e he => ?_, hrest_ne⟩
    · exact ⟨hheld, hwf, ⟨hclean, hallowed⟩, haddr, hnwh, ⟨haligned, hdata⟩, r_new,
        Or.inl ⟨hfresh, hlive_all, hentry⟩, Or.inl ⟨hun, by rw [hkeep]⟩⟩
    · exact ⟨hheld, hwf, ⟨hclean, hallowed⟩, haddr, hnwh, ⟨haligned, hdata⟩, r_new,
        Or.inl ⟨hfresh, hlive_all, hentry⟩, Or.inr ⟨hfin, by rw [hkeep]⟩⟩
    · obtain ⟨_, _, _, fragment, present, _, _⟩ := overlap.1
      exact absurd present List.not_mem_nil
    · rw [hrest] at he; exact hmem_base e (List.mem_filter.mp he).1

end FictionetSpec.Ip.Host.Whole
