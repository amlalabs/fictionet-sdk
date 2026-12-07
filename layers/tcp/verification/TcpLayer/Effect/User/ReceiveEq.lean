import FictionetLayerTcp

/-! The derived equality compares Receive constructor discriminants. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem receive_answer_compare_eq (left right : user.Receive) :
    user.Receive.Insts.CoreCmpPartialEqReceive.eq left right =
      ok (decide (read_discriminant left = read_discriminant right)) := rfl

end TcpEffect
