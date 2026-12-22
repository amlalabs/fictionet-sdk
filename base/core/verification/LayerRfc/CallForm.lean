module
public import LayerRfc.Form
@[expose] public section

/-! # The constructor of a layer, in the form every layer publishes

A layer's top theorem is core's `Machines.Calls.MeetsRfc` (`LayerRfc/Form.lean`) for a relation
between a state, the RFC log and what crossed the layer's sides. `Starts` says where that relation
begins: every input the constructor takes gives a state related to the empty log with nothing
crossed. The relation, the RFC spec and its reading may depend on the input. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {S E Bl Ab Rq Rd Rf Ur Q A N C : Type}

/-- The constructor `new` starts the layer: whatever it is given it returns, and every state it
gives is related to the empty log with nothing crossed. -/
def Starts (new : C → Result (Option S))
    (Rel : C → S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) : Prop :=
  ∀ c, ∃ o, new c = ok o ∧ ∀ s, o = some s → Rel c s [] []

end Calls
end Machines
