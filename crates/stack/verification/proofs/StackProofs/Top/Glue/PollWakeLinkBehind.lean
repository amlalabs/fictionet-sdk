import StackProofs.Acceptance.OnMemory
import LayerOnTime
import LinkLayer.Top.WakeClock
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkLaws

/-! # Link's wake between a settings call and Link's next call

A settings call logs its Link events at the stack's clock, and Link's own clock moves at
Link's next call. In between, Link's wake as it stands comes before every deadline of its log. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines Machines.Calls LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {cfg : _root_.Link.Calls.Config} {mtu : U32} {medium : fictionet_layer_link.Medium} {ahead : Prop}
  {link : lm.State} {t : U64} {l : List LinkConfigEv} {h : List PollLinkEv}

/-- While Link is behind, its log's last event is at the clock it is to move to, and moving the
clock gives a link at that log. -/
theorem configuredLinkStage_behind
    (staged : (configuredLinkStagedClockLaws lm R MB cfg mtu medium ahead).Stage link t l h) (behind : link.now ≠ t) :
    (linkConfigRfc cfg).latest l = t.val ∧
      configuredLinkLogRelForMedium cfg mtu medium ahead { link with now := t } l h := by
  cases medium with
  | Ip => exact absurd staged.1.2 behind
  | Ethernet =>
    by_cases six : 1280 ≤ mtu.val
    · rw [configuredLinkStage_ethernet six] at staged
      obtain ⟨⟨cs, body⟩, unlimited⟩ := staged
      refine ⟨?_, ?_⟩
      · exact linkConfigRuns_latest body.at_target.runs body.at_target.inv
      · simp only [configuredLinkLogRelForMedium, six, ↓reduceIte]
        exact ⟨⟨cs, body.at_target⟩, unlimited⟩
    · rw [configuredLinkStage_disabledV6 six] at staged
      refine ⟨?_, ?_⟩
      · obtain ⟨_, _, _, _, _, _, _, _, latest, _⟩ := disabledV6EthConfigRel_readback staged.1.at_target
        exact latest.symm
      · simp only [configuredLinkLogRelForMedium, six, ↓reduceIte]
        exact ⟨staged.1.at_target, staged.2⟩

/-- Link's wake as it stands, while Link is behind the clock `t` of its log. `meets` is what a
link at its log gives (`MeetsRfc.wake`). -/
theorem link_wake_before_behind
    (staged : (configuredLinkStagedClockLaws lm R MB cfg mtu medium ahead).Stage link t l h) (behind : link.now ≠ t)
    (small : t.val < U64.max)
    (meets : ∀ {s : lm.State}, configuredLinkLogRelForMedium cfg mtu medium ahead s l h →
      ∃ w, lm.takes.LayerInst.wake s = ok w ∧ WakeBefore (linkConfigRfc cfg) l w) :
    ∃ w, lm.takes.LayerInst.wake link = ok w ∧ WakeBefore (linkConfigRfc cfg) l w := by
  have le := (configuredLinkStagedClockLaws lm R MB cfg mtu medium ahead).clock_le staged
  have before : link.now.val < t.val := Nat.lt_of_le_of_ne le fun same => behind (UScalar.eq_of_val_eq same)
  obtain ⟨latest, rel⟩ := configuredLinkStage_behind staged behind
  obtain ⟨moved, movedRun, bound⟩ := meets rel
  obtain ⟨w, other, run, otherRun, near⟩ := LinkLayerTop.wake_behind lm.mem link before
  cases Library.ok_inj (otherRun.symm.trans movedRun)
  refine ⟨w, run, ?_⟩
  rcases near with earlier | passed
  · exact bound.le earlier
  · intro can t' cannot
    have late : t.val < t' := Nat.lt_of_not_le fun early => cannot (can.mono (by omega))
    exact ⟨by omega, by omega⟩

#print axioms link_wake_before_behind

end StackGlue.Poll
