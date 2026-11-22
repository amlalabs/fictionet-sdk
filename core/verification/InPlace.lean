module
public import FictionetCore
public import Refinement
@[expose] public section

/-! A source read in place. `front` shows the next item where it sits and
`discard` drops it. A source is `InPlace` when, from every state, `front`
shows the very item `next` would give and `discard` ends at the very state
`next` ends at. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines

/-- From every state, `front` then `discard` is `next`. -/
def InPlace {S T : Type} (src : Source S T) : Prop :=
  ∀ s, ∃ o s', src.front s = ok o ∧ src.discard s = ok s' ∧ src.next s = ok (o, s')

/-- A source that is in place meets the `front` law of `SourceRefines`,
under any relation. -/
theorem InPlace.front {S B T : Type} {src : Source S T} (h : InPlace src) (R : S → B → Prop) :
    ∀ s b, R s b → ∃ o s',
      src.front s = ok o ∧ src.discard s = ok s' ∧ src.next s = ok (o, s') :=
  fun s _ _ => h s

end Machines
