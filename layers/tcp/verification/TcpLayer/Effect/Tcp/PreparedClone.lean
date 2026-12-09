import FictionetLayerTcp.Groups.Prepared_Insts_CoreCloneClone_clone

/-! The translated Prepared clone call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem prepared_clone_eq
  (self : Prepared) :
    Prepared.Insts.CoreCloneClone.clone self = ok self := rfl

end TcpEffect
