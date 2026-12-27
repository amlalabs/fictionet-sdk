import LinkLayer.Effect.Wake
import LinkLayer.Inv.State.Memory

/-! # `wake` always answers -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

/-- `wake` succeeds on any link state. -/
theorem wake_runs (s : ArrayLink) :
    ∃ wake, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s = ok wake :=
  let ⟨wake, runs, _⟩ := LinkEffect.wake_effect Mem s
  ⟨wake, runs⟩

end LinkLayerTop
