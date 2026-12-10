import FictionetLayerTcp.Groups.Syns_Insts_CoreCmpPartialEqSyns_eq

/-! The translated Syns eq call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem syns_partial_eq_eq
  (self : Syns) (other : Syns) :
    Syns.Insts.CoreCmpPartialEqSyns.eq self other =
      ((do
      let self1 := read_discriminant self
      let other1 := read_discriminant other
      ok (self1 = other1)
      ) : Result Bool) := rfl

end TcpEffect
