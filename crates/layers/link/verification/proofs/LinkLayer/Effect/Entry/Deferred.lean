import LinkLayer.Effect.Deferred
import LinkLayer.Effect.Entry
import LinkLayer.Effect.Unblocked

/-! # `deferred` and `unblocked` keep what their steps keep -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

theorem deferred_preserves {P : lm.State → Prop} {heard : Slice U8 → Prop} {moved : Prop} {told : U64 → Prop}
    (K : Keeper P heard (moved := moved) (told := told)) {s s' : lm.State} {now : U64} (before : P s)
    (ran : lm.layer.deferred s now = ok s') (time : told now := by trivial) : P s' := by
  rw [← Library.ok_inj ((LinkEffect.deferred_eq lm.mem s now).symm.trans ran)]
  exact K.step (K.advance time before) (.kept rfl)

theorem unblocked_preserves {P : lm.State → Prop} {heard : Slice U8 → Prop} {moved : Prop} {told : U64 → Prop}
    (K : Keeper P heard (moved := moved) (told := told)) {s s' : lm.State} (before : P s)
    (ran : lm.layer.unblocked s = ok s') : P s' := by
  rw [← Library.ok_inj ((LinkEffect.unblocked_eq lm.mem s).symm.trans ran)]
  exact K.step before (.kept rfl)

end LinkLayerArp
