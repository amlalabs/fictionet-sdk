import LinkLayer.Effect.Advance
import LinkLayer.Effect.DeferredNow

/-! # `Link::deferred` (the `Layer` impl), the one place proofs read it

The layer below answered "later" for the frame `prepare` offered: the clock
moves as `Link::advance` moves it, the deferral mark is set at it, and the
time of the last "later" moves to it, the one before kept as the prior
"later" when it was at an earlier time. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The link after the layer below answered "later" at its time. -/
def markDeferred {M A N O N6 R6 D6 Ow OU : Type _} (s : Link M A N O N6 R6 D6 Ow OU) :
    Link M A N O N6 R6 D6 Ow OU :=
  { s with deferred := .At s.now, last_deferral := .At s.now,
           prior_deferral := if deferredAt s.last_deferral s.now then s.prior_deferral
             else s.last_deferral }

/-- Pure effect equation of the `deferred` call. -/
theorem deferred_eq
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred mem s now =
      ok (markDeferred (advancedLink s now)) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
  rw [advance_eq, Std.bind_ok]
  unfold markDeferred
  cases h : (advancedLink s now).last_deferral with
  | Never => simp [h, deferredAt]
  | At t =>
    by_cases ht : t = (advancedLink s now).now
    · subst ht; simp [h, deferredAt]
    · simp [h, deferredAt, ht]

end LinkEffect
