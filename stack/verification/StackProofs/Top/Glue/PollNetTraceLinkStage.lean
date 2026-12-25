import StackProofs.Top.Glue.PollNetTraceReached

/-! # Link's relation at a reached state, by medium -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm LinkReceiveLimit

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

theorem PublicBase.linkClock_stage {b : PublicBase p} : b.linkClock.Stage =
    (configuredLinkStagedClockLaws p.R p.MB b.linkCfg b.mtu b.medium).Stage := by
  have cast_stage : ∀ {Rel Rel' : StackDriven.LinkState → List LinkConfigEv → List PollLinkEv → Prop}
      (same : Rel = Rel') (laws : LinkStagedClockLaws p.R p.MB Rel), (same ▸ laws).Stage = laws.Stage := by
    intro _ _ same _; cases same; rfl
  exact cast_stage b.linkRel.symm _

/-- On bare IP Link has its relation, whether or not its clock has gone on. -/
theorem PublicLowerReached.bare_link {s : p.Iface} {m : PublicModel p} (reached : PublicLowerReached p s m)
    (bare : s.stack.link.medium = .Ip) :
    BareIpConfigRel m.base.linkCfg (unlimitedStack s.stack).link m.linkLog m.linkEvents := by
  have medium : m.base.medium = .Ip := reached.medium.symm.trans bare
  have link : Unlimited (BareIpConfigRel m.base.linkCfg) (unlimitedStack s.stack).link m.linkLog m.linkEvents := by
    rcases reached.lower with staged | still
    · have link := staged.link
      rw [PublicBase.linkClock_stage, medium] at link
      exact (configuredLinkStagedClockLaws p.R p.MB m.base.linkCfg m.base.mtu .Ip).at_target link
    · have link := still.link
      rw [m.base.linkRel, medium] at link
      exact link
  exact link.1

#print axioms PublicLowerReached.bare_link

end StackGlue.Poll
