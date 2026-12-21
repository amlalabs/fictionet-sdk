import IpLayer.Lemmas.SpecFields.StepEvict
import IpLayer.Lemmas.Runs

/-! # The event that takes an IPv4 fragment in

Once `v4.slot_for` has named the slot of the fragment's datagram, the fragment is
taken by `frag4` (a slot kept or newly opened) or by `evictReasm4` (a slot given up
by the reassembly begun earliest): `frag4_event`. The table after it is the slot
table's entries other than the fragment's own (`rest`) with the fragment's. -/

set_option autoImplicit false

open FictionetSpec.Ip FictionetSpec.Ip.Host

namespace FictionetSpec.Ip.Host.Whole

theorem filter_append_key {l : List (Key × Reassembly)} {k : Key} {x : Reassembly} :
    (l ++ [(k, x)]).filter (fun e => decide (e.1 ≠ k)) = l.filter (fun e => decide (e.1 ≠ k)) := by
  simp [List.filter_append]

/-- What the slot table says of the fragment's datagram after `v4.slot_for`, with `cnt` the
number of slots: its reassembly kept, newly opened, or opened in the place of `kv`'s. -/
def SlotTable4 (cfg : HostConfig) (q : State) (k : Key) (t cnt : Nat) (qr0 : List (Key × Reassembly)) : Prop :=
  (qr0 = q.reasm ∧ ∃ qx, (k, qx) ∈ q.reasm ∧ qx.abandoned = false) ∨
  ((∀ qx, (k, qx) ∉ q.reasm) ∧
    qr0 = q.reasm ++ [(k, { first := t, deadline := t + timeout cfg k, fragments := [], last := none, zero := none, abandoned := false })]) ∨
  ((∀ qx, (k, qx) ∉ q.reasm) ∧ cnt ≤ q.reasm.length ∧
    ∃ kv rv, (kv, rv) ∈ q.reasm ∧ (∀ e ∈ q.reasm, rv.first ≤ e.2.first) ∧
      qr0 = q.reasm.filter (fun e => decide (e.1 ≠ kv)) ++
        [(k, { first := t, deadline := t + timeout cfg k, fragments := [], last := none, zero := none, abandoned := false })])

/-- The event taking the IPv4 fragment `p` in, and the states it reaches. -/
theorem frag4_event {cfg : HostConfig} {ch : Choices} {q : State} {t cnt : Nat} {p : List UInt8}
    {link : StackBoundary.LinkCast}
    (hch : ch.dropPartialOverlap4 = true)
    (hheld : q.held = none) (hwf : WellFormed4 p) (hclean : Clean4 p ch.timestampOption)
    (hallowed : SourceRouteAllowed4 ch p) (haddr : Addressed4 cfg p link) (hnwh : ¬ Whole4 p)
    (haligned : Aligned (piece4 p))
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hslots : q.slots = cnt)
    (qr0 : List (Key × Reassembly)) (q_base : Reassembly) (hmem0 : (Host.key4 p, q_base) ∈ qr0)
    (hcases : SlotTable4 cfg q (Host.key4 p) t cnt qr0)
    (hlive : ∀ qx, (Host.key4 p, qx) ∈ q.reasm → t < qx.deadline) :
    let g := piece4 p
    let z0 := zeroIf4 cfg p link g
    let r_new : Reassembly :=
      { q_base with
        fragments := q_base.fragments ++ [g],
        last := if g.more then q_base.last else some g.finish,
        zero := match q_base.zero with | some z' => some z' | none => z0 }
    let rest := qr0.filter (fun e => decide (e.1 ≠ Host.key4 p))
    ∃ ev0, Frag4Ev t p link ev0 ∧
      (¬ g.PartialOverlap q_base.fragments → (¬ ∃ n z, Finished r_new n z) →
        Step cfg ch q ev0 { q with reasm := rest ++ [(Host.key4 p, r_new)] }) ∧
      (¬ g.PartialOverlap q_base.fragments → (∃ n z, Finished r_new n z) →
        Step cfg ch q ev0 { q with reasm := rest ++ [(Host.key4 p, r_new)], held := some (Host.key4 p) }) ∧
      (g.PartialOverlap q_base.fragments →
        Step cfg ch q (.discardOverlap4 t p link) { q with reasm := rest }) ∧
      (∀ e ∈ rest, e ∈ q.reasm) ∧ (∀ e ∈ rest, e.1 ≠ Host.key4 p) := by
  intro g z0 r_new rest
  have hrest_ne : ∀ e ∈ rest, e.1 ≠ Host.key4 p := fun e he => by
    simpa using (List.mem_filter.mp he).2
  rcases hcases with ⟨rfl, _, _, _⟩ | ⟨hfresh, rfl⟩ | ⟨hfresh, hle, kv, rv, hkv, hmin, rfl⟩
  · -- The datagram's reassembly is kept.
    have hbase : (Host.key4 p, q_base) ∈ q.reasm := hmem0
    refine ⟨.frag4 t p link, Or.inl rfl, fun disjoint hun => ?_, fun disjoint hfin => ?_,
      fun overlap => ?_, fun e he => (List.mem_filter.mp he).1, hrest_ne⟩
    · exact ⟨hheld, hwf, ⟨hclean, hallowed⟩, haddr, hnwh, haligned, r_new,
        Or.inr ⟨q_base, hbase, hlive q_base hbase, fun _ => disjoint, rfl⟩, Or.inl ⟨hun, rfl⟩⟩
    · exact ⟨hheld, hwf, ⟨hclean, hallowed⟩, haddr, hnwh, haligned, r_new,
        Or.inr ⟨q_base, hbase, hlive q_base hbase, fun _ => disjoint, rfl⟩, Or.inr ⟨hfin, rfl⟩⟩
    · exact StepDiscardOverlap4Facts.step {
        held_none := hheld
        enabled := hch
        input := ⟨hwf, hclean, haddr, hnwh⟩
        source_route_allowed := hallowed
        aligned := haligned
        reassembly := q_base
        mem := hbase
        before_deadline := hlive q_base hbase
        overlaps := overlap
        state_eq := rfl }
  · -- A new reassembly, in a free slot.
    have hq_base : q_base = { first := t, deadline := t + timeout cfg (Host.key4 p), fragments := [], last := none, zero := none, abandoned := false } := by
      rcases List.mem_append.mp hmem0 with hm | hm
      · exact absurd hm (hfresh q_base)
      · simpa using hm
    subst hq_base
    have hrest : rest = q.reasm.filter (fun e => decide (e.1 ≠ Host.key4 p)) := filter_append_key
    have hentry : r_new = { first := t, deadline := t + timeout cfg (Host.key4 p), fragments := [g], last := (if g.more then none else some g.finish), zero := z0, abandoned := false } := by
      simp only [r_new, List.nil_append]
    refine ⟨.frag4 t p link, Or.inl rfl, fun _ hun => ?_, fun _ hfin => ?_, fun overlap => ?_,
      fun e he => ?_, hrest_ne⟩
    · rw [hrest]
      exact ⟨hheld, hwf, ⟨hclean, hallowed⟩, haddr, hnwh, haligned, r_new,
        Or.inl ⟨hfresh, hentry⟩, Or.inl ⟨hun, rfl⟩⟩
    · rw [hrest]
      exact ⟨hheld, hwf, ⟨hclean, hallowed⟩, haddr, hnwh, haligned, r_new,
        Or.inl ⟨hfresh, hentry⟩, Or.inr ⟨hfin, rfl⟩⟩
    · obtain ⟨_, _, _, fragment, present, _, _⟩ := overlap.1
      exact absurd present List.not_mem_nil
    · rw [hrest] at he; exact (List.mem_filter.mp he).1
  · -- A new reassembly, in the slot of `kv`, begun earliest.
    have hq_base : q_base = { first := t, deadline := t + timeout cfg (Host.key4 p), fragments := [], last := none, zero := none, abandoned := false } := by
      rcases List.mem_append.mp hmem0 with hm | hm
      · exact absurd (List.mem_filter.mp hm).1 (hfresh q_base)
      · simpa using hm
    subst hq_base
    have hrest : rest = q.reasm.filter (fun e => decide (e.1 ≠ kv)) := by
      show (q.reasm.filter (fun e => decide (e.1 ≠ kv)) ++ _).filter _ = _
      rw [filter_append_key]
      exact filter_fresh_self (evict_fresh hfresh)
    have hentry : r_new = { first := t, deadline := t + timeout cfg (Host.key4 p), fragments := [g], last := (if g.more then none else some g.finish), zero := z0, abandoned := false } := by
      simp only [r_new, List.nil_append]
    have hcond : EvictCond q (Host.key4 p) kv :=
      ⟨hfresh, by rw [hslots]; exact hle, ⟨rv, hkv, hunf _ hkv, fun e he _ => hmin e he⟩⟩
    have hevict_rest : (q.evict kv).reasm.filter (fun e => decide (e.1 ≠ Host.key4 p)) =
        q.reasm.filter (fun e => decide (e.1 ≠ kv)) := filter_fresh_self (evict_fresh hfresh)
    refine ⟨.evictReasm4 t p link kv, Or.inr ⟨kv, rfl⟩, fun _ hun => ?_, fun _ hfin => ?_,
      fun overlap => ?_, fun e he => ?_, hrest_ne⟩
    · refine step_evict4_iff.mpr ⟨hcond, ?_⟩
      have hs : Step cfg ch (q.evict kv) (.frag4 t p link)
          { q.evict kv with reasm := (q.evict kv).reasm.filter (fun e => decide (e.1 ≠ Host.key4 p)) ++
            [(Host.key4 p, r_new)] } :=
        ⟨hheld, hwf, ⟨hclean, hallowed⟩, haddr, hnwh, haligned, r_new,
          Or.inl ⟨evict_fresh hfresh, hentry⟩, Or.inl ⟨hun, rfl⟩⟩
      rw [hevict_rest] at hs
      rw [hrest]
      exact hs
    · refine step_evict4_iff.mpr ⟨hcond, ?_⟩
      have hs : Step cfg ch (q.evict kv) (.frag4 t p link)
          { q.evict kv with reasm := (q.evict kv).reasm.filter (fun e => decide (e.1 ≠ Host.key4 p)) ++
            [(Host.key4 p, r_new)], held := some (Host.key4 p) } :=
        ⟨hheld, hwf, ⟨hclean, hallowed⟩, haddr, hnwh, haligned, r_new,
          Or.inl ⟨evict_fresh hfresh, hentry⟩, Or.inr ⟨hfin, rfl⟩⟩
      rw [hevict_rest] at hs
      rw [hrest]
      exact hs
    · obtain ⟨_, _, _, fragment, present, _, _⟩ := overlap.1
      exact absurd present List.not_mem_nil
    · rw [hrest] at he; exact (List.mem_filter.mp he).1

end FictionetSpec.Ip.Host.Whole
