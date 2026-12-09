import FictionetLayerTcp.Groups.Arrived_Insts_CoreCmpEq_assert_fields_are_eq

/-! The translated Arrived assert fields are eq call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem arrived_assert_eq_eq
  (self : Arrived) :
    Arrived.Insts.CoreCmpEq.assert_fields_are_eq self = ok () := rfl

end TcpEffect
