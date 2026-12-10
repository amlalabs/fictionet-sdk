import FictionetLayerTcp.Groups.Arrived_Insts_CoreCloneClone_clone

/-! The translated Arrived clone call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem arrived_clone_eq (self : Arrived) :
    Arrived.Insts.CoreCloneClone.clone self = ok self := rfl

end TcpEffect
