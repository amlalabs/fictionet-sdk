import FictionetLayerTcp

/-! The derived clone preserves the Receive value. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem receive_answer_clone_eq (value : user.Receive) :
    user.Receive.Insts.CoreCloneClone.clone value = ok value := rfl

end TcpEffect
