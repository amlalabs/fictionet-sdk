import FictionetLayerUdp

/-! # Effect of UDP's `learned`

The only proof that unfolds it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- UDP hands over the Too Big lesson it keeps, once. -/
theorem learned_eq (s : Udp X M P R AD) :
    (Udp.Insts.Fictionet_coreLayerLearnsTooBig mem).learned s =
      ok (s.too_big, { s with too_big := none }) := rfl

end UdpEffect
