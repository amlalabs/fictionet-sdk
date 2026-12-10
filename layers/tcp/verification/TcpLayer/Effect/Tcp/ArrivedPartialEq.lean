import FictionetLayerTcp.Groups.Arrived_Insts_CoreCmpPartialEqArrived_eq

/-! The translated Arrived eq call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem arrived_partial_eq_eq
  (self : Arrived) (other : Arrived) :
    Arrived.Insts.CoreCmpPartialEqArrived.eq self other =
      ((do
      let self1 := read_discriminant self
      let other1 := read_discriminant other
      if self1 = other1
      then
        match self with
        | Arrived.Untaken => ok true
        | Arrived.Dropped => ok true
        | Arrived.Ignored => ok true
        | Arrived.Row __self_0 =>
          match other with
          | Arrived.Untaken => ok true
          | Arrived.Dropped => ok true
          | Arrived.Ignored => ok true
          | Arrived.Row __arg1_0 =>
            lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
          | Arrived.Closed => ok true
          | Arrived.Cookie => ok true
        | Arrived.Closed => ok true
        | Arrived.Cookie => ok true
      else ok false
      ) : Result Bool) := rfl

end TcpEffect
