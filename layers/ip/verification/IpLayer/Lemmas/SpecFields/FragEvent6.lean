import IpLayer.Lemmas.SpecFields.FragEvent4

/-! # The event that takes an IPv6 fragment in

The IPv6 form of `frag4_event`: `frag6` for a slot kept or newly opened, `evictReasm6`
for a slot given up by the reassembly begun earliest. The table after it keeps the
entries of `q` other than `kr`'s, where `kr` is the fragment's own key or the key of
the reassembly given up. -/

set_option autoImplicit false

open FictionetSpec.Ip FictionetSpec.Ip.Host

namespace FictionetSpec.Ip.Host.Whole

open scoped Classical

/-- The event taking the IPv6 fragment `p` in, and the states it reaches. -/
theorem frag6_event {cfg : HostConfig} {ch : Choices} {q : State} {t cnt : Nat} {p : List UInt8}
    {group : Bool} {position field : Nat}
    (hch6 : ch.dropDuplicates6 = true)
    (hheld : q.held = none) (hwf : WellFormed6 p) (haddr : Addressed6 cfg p)
    (hwalk : walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment position field)
    (hqueue : Queueable cfg p (limit6 p) position)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hslots : q.slots = cnt)
    (qr0 : List (Key × Reassembly)) (q_base : Reassembly)
    (hmem0 : (Key.v6 (source6 p) (destination6 p) (fragId p position), q_base) ∈ qr0)
    (hq_nab : q_base.abandoned = false)
    (hcases : SlotTable4 cfg q (Key.v6 (source6 p) (destination6 p) (fragId p position)) t cnt qr0)
    (hlive : ∀ qx, (Key.v6 (source6 p) (destination6 p) (fragId p position), qx) ∈ q.reasm →
      t < qx.deadline) :
    let k := Key.v6 (source6 p) (destination6 p) (fragId p position)
    let g := piece6 p (limit6 p) position
    let z0 := zeroIf6 cfg p (limit6 p) position field group g
    let hasOv := ∃ h0 ∈ q_base.fragments, Overlap g h0
    let r_new : Reassembly :=
      { q_base with
        fragments := q_base.fragments ++ [g],
        last := if g.more then q_base.last else some g.finish,
        zero := match q_base.zero with | some z' => some z' | none => z0 }
    let r_next : Reassembly := if hasOv then { q_base with abandoned := true } else r_new
    ∃ ev0 kr, Frag6Ev t p group position field ev0 ∧
      (∀ e ∈ q.reasm.filter (fun e => decide (e.1 ≠ kr)), e.1 ≠ k) ∧
      (∀ k0 q0, k0 ≠ k → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ q.reasm.filter (fun e => decide (e.1 ≠ kr)))) ∧
      ((k, q_base) ∈ q.reasm ∨
        q_base = { first := t, deadline := t + timeout cfg k, fragments := [], last := none, zero := none, abandoned := false }) ∧
      ((∃ qx, (k, qx) ∈ q.reasm) → ev0 = .frag6 t p group position field ∧ kr = k ∧ qr0 = q.reasm) ∧
      ((¬ ∃ n z, Finished r_next n z) →
        Step cfg ch q ev0 { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_next)] }) ∧
      ((∃ n z, Finished r_next n z) →
        Step cfg ch q ev0
          { q with
            reasm := q.reasm.filter (fun e => decide (e.1 ≠ kr)) ++ [(k, r_next)]
            held := some k }) := by
  intro k g z0 hasOv r_new r_next
  have hne_self : ∀ e ∈ q.reasm.filter (fun e => decide (e.1 ≠ k)), e.1 ≠ k := fun e he => by
    simpa using (List.mem_filter.mp he).2
  rcases hcases with ⟨rfl, _, _, _⟩ | ⟨hfresh, rfl⟩ | ⟨hfresh, hle, kv, rv, hkv, hmin, rfl⟩
  · -- The datagram's reassembly is kept.
    have hbase : (k, q_base) ∈ q.reasm := hmem0
    have hentry : (∃ r, (k, r) ∈ q.reasm ∧ t < r.deadline ∧
        let bad := r.abandoned = true ∨
          ∃ h ∈ r.fragments, Overlap g h ∧ (ch.dropDuplicates6 = true ∨ ¬ SameFragment g h)
        (bad ∧ r_next = { r with abandoned := true }) ∨
        (¬ bad ∧ r_next =
          { r with
            fragments := r.fragments ++ [g]
            last := if g.more then r.last else some g.finish
            zero := match r.zero with | some z0 => some z0 | none => z0 })) := by
      refine ⟨q_base, hbase, hlive q_base hbase, ?_⟩
      by_cases hov : hasOv
      · left
        refine ⟨Or.inr ?_, by simp only [r_next, hov, ↓reduceIte]⟩
        obtain ⟨h0, hh0, hov0⟩ := hov
        exact ⟨h0, hh0, hov0, Or.inl hch6⟩
      · right
        refine ⟨?_, by simp only [r_next, hov, ↓reduceIte, r_new]⟩
        rintro (hab | ⟨h0, hh0, hov0, _⟩)
        · rw [hq_nab] at hab; cases hab
        · exact hov ⟨h0, hh0, hov0⟩
    refine ⟨.frag6 t p group position field, k, Or.inl rfl, hne_self, ?_, Or.inl hbase,
      fun _ => ⟨rfl, rfl, rfl⟩, fun hun => ?_, fun hfin => ?_⟩
    · intro k0 q0 hkne; simp [hkne]
    · exact ⟨hheld, hwf, haddr, hwalk, hqueue, r_next, Or.inr hentry, Or.inl ⟨hun, rfl⟩⟩
    · exact ⟨hheld, hwf, haddr, hwalk, hqueue, r_next, Or.inr hentry, Or.inr ⟨hfin, rfl⟩⟩
  · -- A new reassembly, in a free slot.
    have hq_base : q_base = { first := t, deadline := t + timeout cfg k, fragments := [], last := none, zero := none, abandoned := false } := by
      rcases List.mem_append.mp hmem0 with hm | hm
      · exact absurd hm (hfresh q_base)
      · simpa using hm
    subst hq_base
    have hno_ov : ¬ hasOv := by rintro ⟨_, hm, _⟩; cases hm
    have hentry : r_next = { first := t, deadline := t + timeout cfg k, fragments := [g], last := (if g.more then none else some g.finish), zero := z0, abandoned := false } := by
      simp only [r_next, hno_ov, ↓reduceIte, r_new, List.nil_append]
    refine ⟨.frag6 t p group position field, k, Or.inl rfl, hne_self, ?_, Or.inr rfl,
      fun ⟨qx, hqx⟩ => absurd hqx (hfresh qx), fun hun => ?_, fun hfin => ?_⟩
    · intro k0 q0 hkne
      rw [List.mem_append, List.mem_singleton, Prod.mk.injEq, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact ⟨h, hkne⟩
        · exact absurd h hkne
      · intro h; exact Or.inl h.1
    · exact ⟨hheld, hwf, haddr, hwalk, hqueue, r_next, Or.inl ⟨hfresh, hentry⟩, Or.inl ⟨hun, rfl⟩⟩
    · exact ⟨hheld, hwf, haddr, hwalk, hqueue, r_next, Or.inl ⟨hfresh, hentry⟩, Or.inr ⟨hfin, rfl⟩⟩
  · -- A new reassembly, in the slot of `kv`, begun earliest.
    have hq_base : q_base = { first := t, deadline := t + timeout cfg k, fragments := [], last := none, zero := none, abandoned := false } := by
      rcases List.mem_append.mp hmem0 with hm | hm
      · exact absurd (List.mem_filter.mp hm).1 (hfresh q_base)
      · simpa using hm
    subst hq_base
    have hno_ov : ¬ hasOv := by rintro ⟨_, hm, _⟩; cases hm
    have hentry : r_next = { first := t, deadline := t + timeout cfg k, fragments := [g], last := (if g.more then none else some g.finish), zero := z0, abandoned := false } := by
      simp only [r_next, hno_ov, ↓reduceIte, r_new, List.nil_append]
    have hcond : EvictCond q k kv :=
      ⟨hfresh, by rw [hslots]; exact hle, ⟨rv, hkv, hunf _ hkv, fun e he _ => hmin e he⟩⟩
    have hevict_rest : (q.evict kv).reasm.filter (fun e => decide (e.1 ≠ k)) =
        q.reasm.filter (fun e => decide (e.1 ≠ kv)) := filter_fresh_self (evict_fresh hfresh)
    have hne_kv : ∀ e ∈ q.reasm.filter (fun e => decide (e.1 ≠ kv)), e.1 ≠ k := fun e he heq => by
      have hm := (List.mem_filter.mp he).1
      rw [show e = (k, e.2) from Prod.ext heq rfl] at hm
      exact hfresh e.2 hm
    refine ⟨.evictReasm6 t p group position field kv, kv, Or.inr ⟨kv, rfl⟩, hne_kv, ?_, Or.inr rfl,
      fun ⟨qx, hqx⟩ => absurd hqx (hfresh qx), fun hun => ?_, fun hfin => ?_⟩
    · intro k0 q0 hkne
      rw [List.mem_append, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact h
        · exact absurd h hkne
      · intro h; exact Or.inl h
    · refine step_evict6_iff.mpr ⟨hcond, ?_⟩
      have hs : Step cfg ch (q.evict kv) (.frag6 t p group position field)
          { q.evict kv with reasm := (q.evict kv).reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_next)] } :=
        ⟨hheld, hwf, haddr, hwalk, hqueue, r_next, Or.inl ⟨evict_fresh hfresh, hentry⟩, Or.inl ⟨hun, rfl⟩⟩
      rw [hevict_rest] at hs
      exact hs
    · refine step_evict6_iff.mpr ⟨hcond, ?_⟩
      have hs : Step cfg ch (q.evict kv) (.frag6 t p group position field)
          { q.evict kv with
            reasm := (q.evict kv).reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, r_next)]
            held := some k } :=
        ⟨hheld, hwf, haddr, hwalk, hqueue, r_next, Or.inl ⟨evict_fresh hfresh, hentry⟩, Or.inr ⟨hfin, rfl⟩⟩
      rw [hevict_rest] at hs
      exact hs

end FictionetSpec.Ip.Host.Whole
