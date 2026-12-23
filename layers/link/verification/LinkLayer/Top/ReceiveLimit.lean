import LinkLayer.Effect.New
import LinkLayer.Effect.ReceiveLimitRead
import LinkLayer.Effect.SetReceiveLimit

/-! # Link's receive limit: a new link's, what a read answers, and what the setter does, for the stack -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- The limit a program reads is the one the link keeps. -/
theorem receive_limit_eq (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) :
    Link.impl.receive_limit mem s = ok s.receive_limit :=
  LinkEffect.receive_limit_eq mem s

/-- The setter stores the limit it is given and changes nothing else. -/
theorem set_receive_limit_eq (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU)
    (limit : Usize) : Link.set_receive_limit mem s limit = ok { s with receive_limit := limit } :=
  LinkEffect.set_receive_limit_eq mem s limit

/-- A new link takes a frame of any length. -/
theorem new_receive_limit {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {config : memory.Config}
    {arenas : memory.Arenas M A N O N6 R6 D6 Ow OU} {medium : Medium} {address : Std.Array U8 6#usize}
    {sources : Sources} {deviceMtu : U32} {s : Link M A N O N6 R6 D6 Ow OU}
    (made : Link.new mem config arenas medium address sources deviceMtu = ok (some s)) :
    s.receive_limit = core.num.Usize.MAX :=
  match LinkEffect.link_new_to_run mem config arenas medium address sources deviceMtu (some s) made with
  | .created (fields := fields) .. => fields.receiveLimitEq

#print axioms receive_limit_eq
#print axioms set_receive_limit_eq
#print axioms new_receive_limit

end LinkLayerTop
