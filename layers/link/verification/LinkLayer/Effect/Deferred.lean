import LinkLayer.Effect.Advance

/-! # `Link::deferred` (the `Layer` impl), the one place proofs read it

The layer below answered "later" for the frame `prepare` offered: the clock
moves as `Link::advance` moves it, and the deferral mark is set at it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Pure effect equation of the `deferred` call. -/
theorem deferred_eq
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred mem s now =
      ok { advancedLink s now with deferred := .At (advancedNow s.now now) } := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
  rw [advance_eq, Std.bind_ok]
  rfl

end LinkEffect
