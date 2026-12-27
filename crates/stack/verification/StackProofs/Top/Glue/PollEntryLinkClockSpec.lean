import StackProofs.Top.Glue.PollEntryRoutesSpec
import LinkLayer.Top.Form.Ethernet.Clock

/-! # A clock up to `MAX_INSTANT_MS` is one a call can run at -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- Any real poll clock bounded by `facade.MAX_INSTANT_MS` is strictly below
`U64.max`, so `Machines.callNow` keeps it verbatim and discharges the `U64.max`
exclusion for native Link clock recovery. -/
theorem callNow_eq_of_le_max_instant_ms {t : U64} (hle : t ≤ facade.MAX_INSTANT_MS) :
    t.val < U64.max ∧ Machines.callNow t = t := by
  have hlt : t.val < U64.max := by
    have h1 : t.val ≤ facade.MAX_INSTANT_MS.val := hle
    have h2 : facade.MAX_INSTANT_MS.val = 9223372036854775 := by
      unfold facade.MAX_INSTANT_MS; decide
    rw [LinkLayerState.u64_max_nat]
    omega
  refine ⟨hlt, UScalar.eq_of_val_eq ?_⟩
  rw [Machines.callNow_val]
  omega

end StackGlue.Poll
