import CallTime
import FictionetLayerLink.Groups.Link_learn

/-! # `Link::learn` is `Link::merge` at the time the call runs at -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
  {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U32} {mac : Std.Array U8 6#usize} {now : U64}
  {insert : Insert} {announced : Announced} {merged : Bool}

theorem learn_eq : Link.learn mem s address mac now insert announced =
    Link.merge mem s address mac (Machines.callNow now) insert announced := by
  rw [Link.learn, Machines.call_time_eq, Std.bind_ok]

/-- What a call of `learn` did. -/
theorem merge_of_learn (ran : Link.learn mem s address mac now insert announced = ok (merged, s')) :
    Link.merge mem s address mac (Machines.callNow now) insert announced = ok (merged, s') :=
  learn_eq.symm.trans ran

/-- Before the last number of the clock the call runs at the time it is given. -/
theorem learn_early (early : now.val < U64.max) : Link.learn mem s address mac now insert announced =
    Link.merge mem s address mac now insert announced := by
  rw [learn_eq, Machines.callNow_of_lt early]

end LinkEffect
