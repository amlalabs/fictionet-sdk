import LinkLayer.Top.Form.DeviceMtu
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollWakeLinkBehind

/-! # The Link log of a reached state is one a link holds

After a settings call the stack's Link is behind the clock its log has come to. Moving that clock gives a link that
stands at the log. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicReached.link_held {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) :
    ∃ now, configuredLinkRelForMedium m.base.linkCfg m.base.mtu m.base.medium
      { (unlimitedStack state.ifaceState.stack).link with now } m.linkLog m.linkEvents := by
  rcases reached.lower.lower with staged | aligned
  · by_cases there : (unlimitedStack state.ifaceState.stack).link.now = m.linkTarget
    · exact ⟨(unlimitedStack state.ifaceState.stack).link.now, m.base.linkRel ▸ m.base.linkClock.to_rel staged.link there⟩
    · have stage := staged.link
      change ((configuredLinkStagedClockLaws p.R p.MB m.base.linkCfg m.base.mtu m.base.medium).cast
        m.base.linkRel.symm).Stage _ _ _ _ at stage
      rw [LinkStagedClockLaws.cast_stage] at stage
      exact ⟨_, (configuredLinkStage_behind stage there).2⟩
  · exact ⟨(unlimitedStack state.ifaceState.stack).link.now, m.base.linkRel ▸ aligned.link⟩

/-- The MTU Link holds for the device is the one the interface was made with. -/
theorem PublicReached.link_device_mtu {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) : state.ifaceState.stack.link.device_mtu = m.base.mtu := by
  obtain ⟨_, held⟩ := reached.link_held
  refine UScalar.eq_of_val_eq (Eq.trans ?_ m.base.linkMtu)
  generalize m.base.medium = medium at held
  unfold configuredLinkRelForMedium at held
  split at held
  · exact held.1.device_mtu
  · split at held <;> exact held.1.device_mtu

#print axioms PublicReached.link_held
#print axioms PublicReached.link_device_mtu

end StackGlue.Poll
