import LinkLayer.Effect.Deferred
import LinkLayer.Effect.Entry
import LinkLayer.Effect.Unblocked

/-! # `deferred` and `unblocked` keep what their steps keep -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

theorem deferred_preserves {P : ArrayLink → Prop} {heard : Slice U8 → Prop} {moved : Prop} (K : Keeper P heard (moved := moved)) {s s' : ArrayLink} {now : U64} (before : P s)
    (ran : linkLayer.deferred s now = ok s') : P s' := by
  rw [← Library.ok_inj ((LinkEffect.deferred_eq Mem s now).symm.trans ran)]
  exact K.step (K.step before (advance_step_kept (LinkEffect.advance_eq Mem s now))) (.kept rfl)

theorem unblocked_preserves {P : ArrayLink → Prop} {heard : Slice U8 → Prop} {moved : Prop} (K : Keeper P heard (moved := moved)) {s s' : ArrayLink} (before : P s)
    (ran : linkLayer.unblocked s = ok s') : P s' := by
  rw [← Library.ok_inj ((LinkEffect.unblocked_eq Mem s).symm.trans ran)]
  exact K.step before (.kept rfl)

end LinkLayerArp
