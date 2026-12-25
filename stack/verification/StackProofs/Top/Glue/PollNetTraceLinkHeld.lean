import LinkLayer.Top.Form.DeviceMtu
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicPollJoinRoutesLower
import StackProofs.Top.Glue.PollWakeLinkBehind

/-! # The Link log of a reached state is one a link holds

After a settings call the stack's Link is behind the clock its log has come to. Moving that clock gives a link that
stands at the log, no later than the stack's clock. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicReached.link_held {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) :
    ∃ now, now.val ≤ state.ifaceState.stack.last_now.val ∧
      configuredLinkLogRelForMedium m.base.linkCfg m.base.mtu m.base.medium True
        { (unlimitedStack state.ifaceState.stack).link with now } m.linkLog m.linkEvents := by
  obtain ⟨linkDue, linkClock, ipClock⟩ := reached.lower.ready
  obtain ⟨target, staged⟩ := reached.lower.lower.staged ⟨linkDue, linkClock, ipClock⟩ reached.lower.maxTime
  have early := staged.targetTime
  rw [(callNow_eq_of_le_max_instant_ms reached.lower.maxTime).2] at early
  refine ⟨target, early, ?_⟩
  by_cases there : (unlimitedStack state.ifaceState.stack).link.now = target
  · subst there
    exact m.base.linkRel ▸ m.base.linkClock.to_rel staged.link rfl
  · have stage := staged.link
    change ((configuredLinkStagedClockLaws p.R p.MB m.base.linkCfg m.base.mtu m.base.medium True).cast
      m.base.linkRel.symm).Stage _ _ _ _ at stage
    rw [LinkStagedClockLaws.cast_stage] at stage
    exact (configuredLinkStage_behind stage there).2

/-- The MTU Link holds for the device is the one the interface was made with. -/
theorem PublicReached.link_device_mtu {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) : state.ifaceState.stack.link.device_mtu = m.base.mtu := by
  obtain ⟨_, -, held⟩ := reached.link_held
  refine UScalar.eq_of_val_eq (Eq.trans ?_ m.base.linkMtu)
  generalize m.base.medium = medium at held
  unfold configuredLinkLogRelForMedium at held
  split at held
  · exact held.1.device_mtu
  · split at held <;> exact held.1.device_mtu

#print axioms PublicReached.link_held
#print axioms PublicReached.link_device_mtu

end StackGlue.Poll
