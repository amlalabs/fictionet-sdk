import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicLinkPrepared
import StackProofs.Top.Glue.PollPublicPollJoinLinkClock

/-! # Link at the clock of the stack

At a state that public calls reach Link may be behind the stack's clock. Told that time it stands at a log
(`PublicLowerReached.link_at_clock`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {s : p.Iface} {m : PublicModel p}

theorem PublicLowerReached.link_at_clock (reached : PublicLowerReached p s m) :
    LinkRelated m.base (LinkLayerTop.limited core.num.Usize.MAX (advancedLink s.stack.link s.stack.last_now)) := by
  rw [← LinkLayerTop.advanced_limited]
  rcases reached.lower with staged | aligned
  · obtain ⟨_, later, -⟩ := m.base.link_clock_step (m.base.linkClock.at_target staged.link) s.stack.last_now
    have same := m.base.linkClock.advance_bridge staged.link staged.targetTime
    rw [advance_eq, advance_eq] at same
    exact ⟨_, _, Library.ok_inj same ▸ later⟩
  · obtain ⟨_, later, -⟩ := m.base.link_clock_step aligned.link s.stack.last_now
    exact ⟨_, _, later⟩

#print axioms PublicLowerReached.link_at_clock

end StackGlue.Poll
