import FictionetLayerTcp

/-! The derived clone preserves the CallError value. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem call_error_clone_eq (value : user.CallError) :
    user.CallError.Insts.CoreCloneClone.clone value = ok value := rfl

end TcpEffect
