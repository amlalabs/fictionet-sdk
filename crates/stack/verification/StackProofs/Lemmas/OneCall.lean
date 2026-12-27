import LayerRfc.Form

/-! # What crosses a layer in one call

A layer that asks the layer below for a unit it cannot give hears so in the same call: the refusal stands right
behind the request. No other call passes a request or a refusal of one. -/

open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

variable {Bl Ab Rq Ur Rd Rf Q A N : Type}

/-- Neither a packet left alone, nor a request that got no unit, nor the refusal of one. -/
def PlainItem : Ev Bl Ab Rq Ur Rd Rf Q A N → Prop
  | .offered _ | .unsent _ | .down (.request _) => False
  | _ => True

/-- What one call passes: a request with its refusal, the request of the layer above with it if there is one, or
plain items alone. -/
inductive OneCall : List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop
  | plain {items} (each : ∀ e ∈ items, PlainItem e) : OneCall items
  | refused (asked : Rd) (why : N) : OneCall [.down (.request asked), .unsent why]
  | handedOn (above : Rq) (asked : Rd) (why told : N) :
      OneCall [.above (.request above), .down (.request asked), .unsent why, .up (.never told)]

theorem OneCall.none_offered {items : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (call : OneCall items) (b : Bl) :
    .offered b ∉ items := by
  cases call with
  | plain each => exact each _
  | _ => simp

end StackAccept
