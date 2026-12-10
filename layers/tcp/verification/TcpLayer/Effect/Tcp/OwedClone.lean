import FictionetLayerTcp.Groups.Owed_Insts_CoreCloneClone_clone

/-! The translated Owed clone call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem owed_clone_eq (self : Owed) :
    Owed.Insts.CoreCloneClone.clone self = ok self := rfl

end TcpEffect
