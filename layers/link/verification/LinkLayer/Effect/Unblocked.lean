import FictionetLayerLink

/-! # `Link::unblocked` (the `Layer` impl), the one place proofs read it

The layer below may take what it deferred: the deferral mark is cleared. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Pure effect equation of the `unblocked` call. -/
theorem unblocked_eq
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked mem s =
      ok { s with deferred := .Never } := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked
  rfl

end LinkEffect
