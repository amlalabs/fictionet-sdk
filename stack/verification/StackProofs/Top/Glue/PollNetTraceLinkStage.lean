import StackProofs.Top.Glue.PollNetTraceReached

/-! # Link's relation at a reached state, by medium -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm LinkReceiveLimit

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- On bare IP Link has its relation, whether or not its clock has gone on. -/
theorem PublicLowerReached.bare_link {s : p.Iface} {m : PublicModel p} (reached : PublicLowerReached p s m)
    (bare : s.stack.link.medium = .Ip) :
    BareIpLogRel True m.base.linkCfg (unlimitedStack s.stack).link m.linkLog m.linkEvents := by
  have medium : m.base.medium = .Ip := reached.medium.symm.trans bare
  rcases reached.lower with staged | still
  · have link := staged.link
    rw [m.base.linkClock_stage, medium] at link
    exact link.1.1
  · have link := still.link
    rw [m.base.linkRel, medium] at link
    exact link.1

#print axioms PublicLowerReached.bare_link

end StackGlue.Poll
