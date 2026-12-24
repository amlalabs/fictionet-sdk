import LinkLayer.Top.WakeLate
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkLaws
import StackProofs.Top.Glue.PollNetTraceReached

/-! # Link's wake at a reached state, for a deadline that has passed

`PublicReached.link_wake_late`: when a deadline of Neighbor Discovery is overdue at `t + 1`, however long ago it passed,
Link's wake is at `t` or before. It asks that the device put nothing off at Link's time, and that no anycast address was
asked for. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-- The same for each medium, while Link's clock is behind its log or at it. Only an Ethernet with IPv6 has such a
deadline. -/
theorem configuredLinkStage_wake_late {R MB : Usize} {cfg : _root_.Link.Calls.Config} {mtu : U32}
    {medium : fictionet_layer_link.Medium} {link : StackDriven.LinkState} {clock : U64} {l : List LinkConfigEv}
    {h : List PollLinkEv} (staged : (configuredLinkStagedClockLaws R MB cfg mtu medium).Stage link clock l h)
    (free : LinkEffect.deferredAt link.deferred link.now = false) (none_ : NoAnycast l) :
    ∃ w, StackHeadlineJoin.linkTakes.LayerInst.wake link = ok w ∧
      ∀ t, ¬ Ahead cfg l (t + 1) → w.val ≠ U64.max ∧ w.val ≤ t := by
  have never (ahead : ∀ t, Ahead cfg l t) : ∃ w, StackHeadlineJoin.linkTakes.LayerInst.wake link = ok w ∧
      ∀ t, ¬ Ahead cfg l (t + 1) → w.val ≠ U64.max ∧ w.val ≤ t :=
    ⟨_, LinkEffect.wake_plain StackEffect.Tx.linkMem link free, fun t late => absurd (ahead _) late⟩
  cases medium with
  | Ip => exact never fun _ => staged.1.1.ahead
  | Ethernet =>
    by_cases six : 1280 ≤ mtu.val
    · rw [configuredLinkStage_ethernet six] at staged
      exact staged.1.1.wake_late free none_
    · rw [configuredLinkStage_disabledV6 six] at staged
      exact never fun _ => staged.1.1.at_target.ahead

theorem PublicReached.link_wake_late {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) (none_ : NoAnycast m.linkLog)
    (free : LinkEffect.deferredAt state.ifaceState.stack.link.deferred state.ifaceState.stack.link.now = false) :
    ∃ w, StackHeadlineJoin.linkTakes.LayerInst.wake state.ifaceState.stack.link = ok w ∧
      ∀ t, ¬ Ahead m.base.linkCfg m.linkLog (t + 1) → w.val ≠ U64.max ∧ w.val ≤ t := by
  change ∃ w, StackHeadlineJoin.linkTakes.LayerInst.wake (unlimitedStack state.ifaceState.stack).link = ok w ∧ _
  rcases reached.lower.lower with staged | aligned
  · have stage := staged.link
    change ((configuredLinkStagedClockLaws p.R p.MB m.base.linkCfg m.base.mtu m.base.medium).cast
      m.base.linkRel.symm).Stage _ _ _ _ at stage
    rw [LinkStagedClockLaws.cast_stage] at stage
    exact configuredLinkStage_wake_late stage free none_
  · have rel := aligned.link
    rw [m.base.linkRel] at rel
    exact configuredLinkStage_wake_late
      ((configuredLinkStagedClockLaws p.R p.MB m.base.linkCfg m.base.mtu m.base.medium).of_rel rel) free none_

#print axioms PublicReached.link_wake_late

end StackGlue.Poll
