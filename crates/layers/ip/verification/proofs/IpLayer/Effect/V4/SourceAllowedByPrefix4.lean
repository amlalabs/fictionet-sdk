import FictionetLayerIp.Groups.v4_source_allowed_by_prefix4

/-! A prefix rejects its directed broadcast as a source and permits its
assigned address as a source on a loopback link.

`source_allowed_by_prefix4_eq` is the only proof that unfolds the check. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

theorem source_allowed_by_prefix4_eq
    (cidr : Cidr4) (source : U32) (loopback : Bool) (broadcast : Option U32)
    (read : v4.broadcast_of cidr = ok broadcast) :
    v4.source_allowed_by_prefix4 cidr source loopback =
      ok (if broadcast = some source then false else (cidr.address != source) || loopback) := by
  unfold v4.source_allowed_by_prefix4
  rw [read, bind_ok]
  cases broadcast with
  | none => rfl
  | some address => by_cases equal : address = source <;> simp [equal]

end IpEffect
