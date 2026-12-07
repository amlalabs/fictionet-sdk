import FictionetLayerTcp

/-! The derived equality compares CallError constructor discriminants. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem call_error_compare_eq (left right : user.CallError) :
    user.CallError.Insts.CoreCmpPartialEqCallError.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := rfl

end TcpEffect
