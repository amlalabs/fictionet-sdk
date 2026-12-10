import LinkLayer.Top.Deps.SilentAtRuns

/-! # Clock advancement on Ethernet with IPv6 (`TopRel`): `Link::advance`

The fused stack moves the link's clock with `Link::advance` alone
(`Stack::new`, `advance_link_now`, `advance_link_needs_drain`), not through a
`Takes`, `Layer` or API call. `advance` changes nothing but the clock, and
the link relation ties the clock to the log (`StateInv.clock_eq`), so the
call keeps `TopRel` with the log grown by the time passing (`Ev.tick`, none
if the clock does not move) at the call's clock, nothing crossed, and the log
as finishable as before. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkDriven

open LinkLayerTop

/-- **`TopRel`.** `Link::advance` keeps the relation: the log grows by
events at the call's clock that take nothing, and stays as finishable. -/
theorem advance_keeps_top {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev}
    {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    (now : U64) (hrel : TopRel c s l h) :
    ∃ es, TopRel c (LinkEffect.advancedLink s now) (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv, hsol, ⟨hcap, -⟩, hquiet, hlate, hqn⟩ := hrel
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hs1 : LinkEffect.advancedLink s now = s1 := rfl
  have hcap1 : ResolutionCapacity s1 := hcap.frame rfl rfl (le_refl _)
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c q.nd now1.val
  let q1 : _root_.Link.Calls.State :=
    { q.at now1.val with nd := { q.nd with missedDeadline := m_tick } }
  have hstep1 : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hle, m_tick, hm_tick, rfl⟩
  have hrun1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep1
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hle).with_missedDeadline m_tick (fun hm => hm_tick.mpr (Or.inl hm))
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick hsol now1
  have hclean1 : CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) →
      CleanAt c s1 q1 (max s.now.val (min now.val (U64.max - 1))) := by
    intro hcl
    rw [← hnow1_val] at hcl ⊢
    have hcl_t := cleanAt_tick inv hle hcl
    have hm_f : m_tick = false := by
      cases hm : m_tick with
      | false => rfl
      | true =>
        exfalso; rcases hm_tick.mp hm with h1 | h2
        · rw [hcl.1] at h1; cases h1
        · exact hcl.2.1 h2
    exact cleanAt_of_nd_eq hcl_t (le_refl _)
      (by change { q.nd with missedDeadline := false } = q.nd; exact nd_with_missed_false hcl.1)
      hm_f rfl rfl
  obtain ⟨es_all, _, post⟩ :=
    finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun1 (xs := [])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, _root_.Link.Calls.rfc,
        Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, _root_.Link.Calls.rfc,
        Machines.Rfc.ofSteps])
      (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      inv1 hsol1 hcap1 hnow1_val hclean1
  rw [hs1]
  exact ⟨es_all, by simpa using post.rel, post.at_time, post.on_time⟩

end LinkDriven
