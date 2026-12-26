import IpLayer.Lemmas.SpecFields.FragEvent4

/-! # The event that takes an IPv6 fragment in

The IPv6 form of `frag4_event`. -/

set_option autoImplicit false

open FictionetSpec.Ip FictionetSpec.Ip.Host

namespace FictionetSpec.Ip.Host.Whole

open scoped Classical

/-- The event taking the IPv6 fragment `p` in, and the states it reaches. -/
theorem frag6_event {cfg : HostConfig} {ch : Choices} {q : State} {t : Nat} {p : List UInt8}
    {group : Bool} {position field : Nat}
    (hch6 : ch.dropDuplicates6 = true)
    (hheld : q.held = none) (hwf : WellFormed6 p) (haddr : Addressed6 cfg p)
    (hwalk : walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment position field)
    (hqueue : Queueable cfg p (limit6 p) position)
    (qr0 : List (Key × Reassembly)) (q_base : Reassembly)
    (hmem0 : (Key.v6 (source6 p) (destination6 p) (fragId p position), q_base) ∈ qr0)
    (hq_nab : q_base.abandoned = false)
    (hcases : SlotTable4 cfg q (Key.v6 (source6 p) (destination6 p) (fragId p position)) t qr0)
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
    (qr0.map (fun e => if e.1 = k then (k, r_next) else e) = q.keep k r_next) ∧
      (∀ k0 q0, k0 ≠ k → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ (q.keep k r_next).filter (fun e => decide (e.1 ≠ k)))) ∧
      ((k, q_base) ∈ q.reasm ∨
        q_base = { first := t, deadline := t + timeout cfg k, fragments := [], last := none, zero := none, abandoned := false }) ∧
      ((∃ qx, (k, qx) ∈ q.reasm) → qr0 = q.reasm) ∧
      ((¬ ∃ n z, Finished r_next n z) →
        Step cfg ch q (.frag6 t p group position field) { q with reasm := q.keep k r_next }) ∧
      ((∃ n z, Finished r_next n z) →
        Step cfg ch q (.frag6 t p group position field)
          { q with
            reasm := q.keep k r_next
            held := some k }) := by
  intro k g z0 hasOv r_new r_next
  have hkeep : qr0.map (fun e => if e.1 = k then (k, r_next) else e) = q.keep k r_next :=
    keep_eq_map hcases r_next
  have hothers : ∀ k0 q0, k0 ≠ k → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ (q.keep k r_next).filter (fun e => decide (e.1 ≠ k))) := by
    intro k0 q0 hkne
    rw [← hkeep, List.mem_filter, decide_eq_true_eq, List.mem_map]
    constructor
    · intro hm
      exact ⟨⟨(k0, q0), hm, by simp [hkne]⟩, hkne⟩
    · rintro ⟨⟨e, he, hmap⟩, _⟩
      split_ifs at hmap with h
      · cases hmap; exact absurd rfl hkne
      · cases hmap; exact he
  rcases hcases with ⟨rfl, _, _, _⟩ | ⟨hfresh, hlive_all, rfl⟩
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
    refine ⟨hkeep, hothers, Or.inl hbase, fun _ => rfl, fun hun => ?_, fun hfin => ?_⟩
    · exact ⟨hheld, hwf, haddr, hwalk, hqueue, r_next, Or.inr hentry, Or.inl ⟨hun, rfl⟩⟩
    · exact ⟨hheld, hwf, haddr, hwalk, hqueue, r_next, Or.inr hentry, Or.inr ⟨hfin, rfl⟩⟩
  · -- A new reassembly, in a free or evicted slot.
    have hmem_base : ∀ e ∈ (if q.slots ≤ q.reasm.length then q.reasm.tail else q.reasm), e ∈ q.reasm := by
      intro e he
      split_ifs at he
      · cases hq : q.reasm with
        | nil => simp [hq] at he
        | cons _ _ => exact List.mem_cons_of_mem _ (by simpa [hq] using he)
      · exact he
    have hq_base : q_base = { first := t, deadline := t + timeout cfg k, fragments := [], last := none, zero := none, abandoned := false } := by
      rcases List.mem_append.mp hmem0 with hm | hm
      · exact absurd (hmem_base _ hm) (hfresh q_base)
      · simpa using hm
    subst hq_base
    have hno_ov : ¬ hasOv := by rintro ⟨_, hm, _⟩; cases hm
    have hentry : r_next = { first := t, deadline := t + timeout cfg k, fragments := [g], last := (if g.more then none else some g.finish), zero := z0, abandoned := false } := by
      simp only [r_next, hno_ov, ↓reduceIte, r_new, List.nil_append]
    refine ⟨hkeep, hothers, Or.inr rfl, fun ⟨qx, hqx⟩ => absurd hqx (hfresh qx), fun hun => ?_, fun hfin => ?_⟩
    · exact ⟨hheld, hwf, haddr, hwalk, hqueue, r_next, Or.inl ⟨hfresh, hlive_all, hentry⟩, Or.inl ⟨hun, rfl⟩⟩
    · exact ⟨hheld, hwf, haddr, hwalk, hqueue, r_next, Or.inl ⟨hfresh, hlive_all, hentry⟩, Or.inr ⟨hfin, rfl⟩⟩

end FictionetSpec.Ip.Host.Whole
