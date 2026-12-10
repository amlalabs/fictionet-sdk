import FictionetLayerTcp.Groups.Prepared_Insts_CoreCmpPartialEqPrepared_eq

/-! The translated Prepared eq call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem prepared_partial_eq_eq
  (self : Prepared) (other : Prepared) :
    Prepared.Insts.CoreCmpPartialEqPrepared.eq self other =
      ((do
      let self1 := read_discriminant self
      let other1 := read_discriminant other
      if self1 = other1
      then
        match self with
        | Prepared.Nothing => ok true
        | Prepared.Reset => ok true
        | Prepared.Row __self_0 =>
          match other with
          | Prepared.Nothing => ok true
          | Prepared.Reset => ok true
          | Prepared.Row __arg1_0 =>
            lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      else ok false
      ) : Result Bool) := rfl

end TcpEffect
