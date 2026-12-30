import StackProofs.Acceptance.ControlOwed
import StackProofs.Top.Glue.PollNetTraceReached

/-! # Every frame Link leaves alone is a control frame left while its rules are not finished

At every state reached by public calls, the model's Link log and boundary events satisfy `StackAccept.LeftOnly`
under the link layer's form of its rules (`PublicReached.link_left`). The clause of the whole-stack statement,
`RecordsHold.linkLeft`, reads the log by `linkRules` and without the ticks of the start: that step is not here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- At every reached state, every frame Link left alone is a control frame left while Link's rules
were not finished. -/
theorem _root_.StackGlue.Poll.PublicReached.link_left {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    LeftOnly (linkConfigRfc m.base.linkCfg) _root_.Link.Calls.linkReading
      (fun log _ => ¬ (linkConfigRfc m.base.linkCfg).Finished log) m.linkLog m.linkEvents :=
  (m.base.linkRfc ▸ reached.linkLeft : LinkLeftOnly _ _ _ _).mono fun _ _ => And.left

#print axioms StackGlue.Poll.PublicReached.link_left

end StackAccept
