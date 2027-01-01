import StackProofs.Top.Glue.PollEntryRoutesSpec
import LinkLayer.Top.Form.Ethernet.Clock

/-! # The stack's clock is one a call can run at -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- A poll clock that `Time` can hold in milliseconds is strictly below
`U64.max`, so `Machines.callNow` keeps it verbatim and discharges the `U64.max`
exclusion for native Link clock recovery. -/
theorem callNow_eq_of_le_max_instant_ms {t : U64} (hle : t.val ≤ U64.max / 1000) :
    t.val < U64.max ∧ Machines.callNow t = t := by
  have hlt : t.val < U64.max := lt_of_le_of_lt hle (by rw [U64.max_eq]; decide)
  refine ⟨hlt, UScalar.eq_of_val_eq ?_⟩
  rw [Machines.callNow_val]
  omega

end StackGlue.Poll
