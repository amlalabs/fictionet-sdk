module

public import FictionetStack.Groups.tx_LowerStep_frame_len
import all FictionetStack.Groups.tx_LowerStep_frame_len

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

/-- The length of the frame a lower step sends. -/
theorem frame_len_eq (step : tx.LowerStep) :
    tx.LowerStep.frame_len step = ok (match step with | .Link plan => plan.frame_len | .Ip plan => plan.frame_len) := by
  cases step <;> rfl

end StackEffect.Tx
