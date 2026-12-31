import LinkLayer.Inv.State.NsLate
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.Nd.Bridge.Base.Settled

/-! # `NsLate` from the link: an owed solicitation not ready yet

Once the timers have run, a solicitation the link wants while it has no address and tests none is not ready
(`Settled.unready`). In the RFC state it is then due after the link's time: its entry's `since` plus
RetransTimer is past it (`StateInv.cache_spaced_le_since`, `cache_fields`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- With no unicast address assigned and none tested, every owed solicitation is due after the link's time. -/
theorem nsDue_of_native {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hnoa : ¬ ∃ a, q.nd.assignedUnicast a = true)
    (settled : LinkLayerNdBridge.Settled s)
    (room : ∀ n ∈ s.nd.cache.val, isPendingNd n = true → s.owed_up_len.val < s.owed_up.val.length) (sends : ¬ q.nd.AwaitsTest) :
    ∀ p ∈ q.nd.owedNs, s.now.val < LinkLayerProgress.nsDue q.nd p.1 := by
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
    have source := LinkLayerNdCore.assigned_source_eq s.nd inv.own_len_le
    have none_ : sourceIn (s.nd.own.val.take s.nd.own_len.val) = 0#u128 := by
      by_contra assigned
      exact hnoa ⟨_, (LinkLayerNdWire.assigned_source_iff_assigned inv source).1 assigned⟩
    have hlate := (LinkLayerNdBridge.spaced_iff hnz hwn).mpr
      (settled.unready inv room (none_ ▸ source) (inv.awaitsTest_iff.not.mpr sends) hn_mem hnz)
    have hsn : n.since.val ≤ q.nd.since a :=
      haeq ▸ ((inv.cache_fields n hn_mem hnz).since_owed
        (LinkLayerNdCore.live_of_want inv hn_mem hnz hwn)).1
    have hwr_le : s.now.val < q.nd.since a + s.nd.retrans_ms.val := by
      cases hl : n.ns_spaced_from with
      | Never => simp [hl] at hlate
      | At l =>
        have hll := inv.cache_spaced_le_since n hn_mem hnz l hl
        simp only [hl] at hlate; omega
    show s.now.val < max (max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) +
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
