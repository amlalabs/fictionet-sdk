import FictionetLayerTcp.Groups.Prepared_Insts_CoreCmpEq_assert_fields_are_eq

/-! The translated Prepared assert fields are eq call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem prepared_assert_eq_eq
  (self : Prepared) :
    Prepared.Insts.CoreCmpEq.assert_fields_are_eq self = ok () := rfl

end TcpEffect
