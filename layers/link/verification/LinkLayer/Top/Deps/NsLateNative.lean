import LinkLayer.Inv.State.NsLate
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Effect.WhenReadyAt

/-! # `NsLate` from the link: an owed solicitation not ready yet

A solicitation the link wants and that is not ready at the link's time
(`whenReady` past it) is due, in the RFC state, after the link's time: its
entry's `since` plus RetransTimer is past it (`StateInv.cache_spaced_le_since`,
`cache_fields`). With no address assigned, every wanted solicitation is not
ready, or the link would have one to send from. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

/-- No address assigned, and every wanted solicitation has a source or is not
ready: every owed solicitation is due after the link's time. -/
theorem nsDue_of_native {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hnoa : ¬ ∃ a, q.nd.assigned a = true)
    (hns : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
      (∃ asrc, nd.Nd.assigned_source Mem s.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
      s.now.val < whenReady n.ns_spaced_from s.nd.retrans_ms.val) :
    ∀ p ∈ q.nd.owedNs, s.now.val ≤ LinkLayerProgress.nsDue q.nd p.1 := by
  rintro ⟨a, act⟩ hmem
  have hret_eq : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
  have hmem_f := inv.owedNs_perm.mem_iff.mp hmem
  rw [List.mem_filterMap] at hmem_f
  obtain ⟨n, hn_mem, hn_eq⟩ := hmem_f
  by_cases hnz : n.address = 0#u128
  · simp [hnz] at hn_eq
  · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
    simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hn_eq
    have hwn : n.want_ns ≠ .Nothing := fun h => by rw [h] at hn_eq; cases hn_eq
    have haeq : ip6Of n.address = a := by
      cases h : n.want_ns <;> rw [h] at hn_eq <;> simp [readSolicit] at hn_eq
      · exact hn_eq.1
      · exact hn_eq.1
    have hlate : s.now.val < whenReady n.ns_spaced_from s.nd.retrans_ms.val := by
      rcases hns n hn_mem hnz hwn with ⟨asrc, hasrc, hne⟩ | h
      · exact absurd ⟨_, (LinkLayerNdWire.assigned_source_iff_assigned inv hasrc).1 hne⟩ hnoa
      · exact h
    have hsn : n.since.val ≤ q.nd.since a :=
      haeq ▸ ((inv.cache_fields n hn_mem hnz).since_owed
        (LinkLayerNdCore.live_of_want inv hn_mem hnz hwn)).1
    have hwr_le : s.now.val < q.nd.since a + s.nd.retrans_ms.val := by
      cases hl : n.ns_spaced_from with
      | Never => rw [hl] at hlate; simp [whenReady] at hlate
      | At l =>
        have hll := inv.cache_spaced_le_since n hn_mem hnz l hl
        rw [hl] at hlate; simp only [whenReady] at hlate; omega
    show s.now.val ≤ max (max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) +
      q.nd.vars.retransTimer) q.nd.retransChangedAt
    rw [hret_eq]
    have hmax1 : q.nd.since a ≤ max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) :=
      le_max_right _ _
    have hmax2 : max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val ≤
        max (max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val)
          q.nd.retransChangedAt :=
      le_max_left _ _
    omega

end LinkLayerTop
