import LinkLayer.Effect.Wake
import LinkLayer.Inv.State.Memory

/-! # `wake` always answers -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `wake` succeeds on any link state. -/
theorem wake_runs (s : lm.State) :
    ∃ wake, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake lm.mem s = ok wake :=
  let ⟨wake, runs, _⟩ := LinkEffect.wake_effect lm.mem s
  ⟨wake, runs⟩

end LinkLayerTop
