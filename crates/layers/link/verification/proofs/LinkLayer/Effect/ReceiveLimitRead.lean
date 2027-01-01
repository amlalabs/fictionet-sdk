import LinkLayer.Effect.New

/-! # `Link::receive_limit` reads the field, which a new link has at its largest -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

theorem receive_limit_eq (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) :
    Link.impl.receive_limit mem s = ok s.receive_limit := by
  unfold Link.impl.receive_limit
  rfl

theorem new_receive_limit {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {config : memory.Config}
    {arenas : memory.Arenas M A N O N6 R6 D6 Ow OU} {medium : Medium} {address : Std.Array U8 6#usize}
    {sources : Sources} {deviceMtu : U32} {s : Link M A N O N6 R6 D6 Ow OU}
    (made : Link.new mem config arenas medium address sources deviceMtu = ok (some s)) :
    s.receive_limit = core.num.Usize.MAX :=
  match link_new_to_run mem config arenas medium address sources deviceMtu (some s) made with
  | .created (fields := fields) .. => fields.receiveLimitEq

end LinkEffect
