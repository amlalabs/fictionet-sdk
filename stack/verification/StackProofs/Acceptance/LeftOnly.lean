import LayerRfc.Form

/-! # When a layer may leave a packet it was given alone -/

open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

/-- Every packet the layer was given and left alone is one its rules let it leave, and `busy`
held of its record at that moment. -/
def LeftOnly {E B U W D Bl Ab Rq Ur Rd Rf Q A N : Type} (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (busy : List E → B → Prop)
    (log : List E) (events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  ∀ before b after, events = before ++ .offered b :: after →
    ∃ done later, log = done ++ later ∧ Kept r rd done before ∧
      r.controlOnly done (rd.below (downs before) (.record b)) ∧ busy done (rd.below (downs before) (.record b))

end StackAccept
