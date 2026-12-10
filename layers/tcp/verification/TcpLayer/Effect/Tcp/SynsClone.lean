import FictionetLayerTcp.Groups.Syns_Insts_CoreCloneClone_clone

/-! The translated Syns clone call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem syns_clone_eq (self : Syns) :
    Syns.Insts.CoreCloneClone.clone self = ok self := rfl

end TcpEffect
