import LinkLayer.Effect.ReceiveLimit.Receive
import LinkLayer.Effect.ReceiveLimit.TimersBase

/-! The link names the same time to be called again under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkLayerState

set_option autoImplicit false

namespace LinkReceiveLimit
/-- `wake` reads no receive limit. -/
theorem wake_same {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (link : Link M A N O N6 R6 D6 Ow OU) (limit : Usize) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem (withLimit limit link) =
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem link := by
  rfl

/-- `wake` on the comparison Link names the same time. -/
theorem unboundedReceive_wake (link : ArrayLink) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem (unboundedReceive link) =
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem link := by
  exact wake_same Mem link core.num.Usize.MAX

end LinkReceiveLimit
