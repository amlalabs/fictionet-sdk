import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Lemmas.Progress.Encode

/-! # Clock advancement on a bare IP medium (`BareIpRel`): `Link::advance`

As for `TopRel`: the call keeps the relation with the log grown by the
time passing (`Ev.tick` at the call's clock), nothing crossed. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerBareIp

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The clock advance on bare IP adds exactly one tick to the existing log. -/
theorem advance_keeps_bare_tick {c : _root_.Link.Calls.Config} {s : lm.State}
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
    (now : U64) (hrel : BareIpRel c s l h) :
    ∃ t, BareIpRel c (LinkEffect.advancedLink s now) (l ++ [.tick t]) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) [.tick t] ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l [.tick t]
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  obtain ⟨-, hnow1, hstep_t, inv1⟩ := bare_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  have hs1 : LinkEffect.advancedLink s now = { s with now := now1 } := rfl
  change now1.val = max s.now.val (min now.val (U64.max - 1)) at hnow1
  have hclk_eq := bare_clock_eq_max hrun inv now
  have hrun1 := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hstep_t)
  have hkept1 := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hstep_t) hkept (xs := [])
    (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
  rw [hs1]
  refine ⟨now1.val, ⟨_, hrun1, by rw [List.append_nil] at hkept1; exact hkept1, inv1⟩,
    fun e he => ?_, bare_onTime hrun1 inv1 _ _⟩
  rw [hclk_eq]; simp at he; subst he
  simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1]

/-- **`BareIpRel`.** -/
theorem advance_keeps_bare {c : _root_.Link.Calls.Config} {s : lm.State}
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
    (now : U64) (hrel : BareIpRel c s l h) :
    ∃ es, BareIpRel c (LinkEffect.advancedLink s now) (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨t, reached, at_, timed⟩ := advance_keeps_bare_tick now hrel
  exact ⟨[.tick t], reached, at_, timed⟩

end LinkDriven
