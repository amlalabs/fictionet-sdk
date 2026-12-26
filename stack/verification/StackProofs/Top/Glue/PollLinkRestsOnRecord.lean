import LinkLayer.Top.Ahead
import LinkLayer.Top.TimersRest
import StackProofs.Top.Glue.PollNetTraceModel

/-! # What Link's record says after a poll that sends -/

open Aeneas Aeneas.Std LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- No timer of Link is due at the clock of the stack; or the device refused a frame, its "later" at that clock ends Link's
record, and by it nothing there is overdue at the next time. A link that was asked for an anycast address is not spoken
of: it may owe an answer for ever. -/
def LinkRestsOnRecord (refused : Prop) (state : p.State) (m : PublicModel p) : Prop :=
  NoAnycast m.linkLog → TimersRest state.ifaceState.stack.link state.ifaceState.stack.last_now ∨
    refused ∧ (∃ l, m.linkLog = l ++ [.normal (.deferred state.ifaceState.stack.last_now.val)]) ∧
      AheadBy id m.base.linkCfg m.linkLog (state.ifaceState.stack.last_now.val + 1)

/-- It reads the stack, the settings of Link and its record alone. -/
theorem LinkRestsOnRecord.frame {refused : Prop} {before after : p.State} {m next : PublicModel p}
    (rests : LinkRestsOnRecord refused before m)
    (stack : after.ifaceState.stack = before.ifaceState.stack) (base : next.base = m.base)
    (log : next.linkLog = m.linkLog) : LinkRestsOnRecord refused after next := by
  unfold LinkRestsOnRecord at *
  rwa [stack, base, log]

end StackGlue.Poll
