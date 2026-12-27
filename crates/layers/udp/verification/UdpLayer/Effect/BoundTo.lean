import FictionetLayerUdp.Groups.bound_to
import PzProofs

/-! # `bound_to`, the one place proofs read it

`bound_to address destination` checks whether an optional local bind address
matches `destination`: `none` matches any address, and `some a` matches when
both have the same IP family and equal octets.

`bound_to_eq` states its exact result. This is the only file that unfolds
`bound_to`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Whether an optional bound address matches `destination`. -/
def boundToOf (address : Option fictionet_core.addresses.Address)
    (destination : fictionet_core.addresses.Address) : Bool :=
  match address, destination with
  | none, _ => true
  | some (.V4 a1), .V4 d =>
    (((a1.val[0]! = d.val[0]!) && (a1.val[1]! = d.val[1]!)) &&
      (a1.val[2]! = d.val[2]!)) && (a1.val[3]! = d.val[3]!)
  | some (.V6 a1), .V6 d =>
    decide (core.num.U128.from_be_bytes a1 = core.num.U128.from_be_bytes d)
  | _, _ => false

/-- `bound_to` always returns `boundToOf address destination`. -/
theorem bound_to_eq (address : Option fictionet_core.addresses.Address)
    (destination : fictionet_core.addresses.Address) :
    bound_to address destination = ok (boundToOf address destination) := by
  unfold bound_to boundToOf
  cases address with
  | none => rfl
  | some a =>
    cases destination with
    | V4 d =>
      cases a with
      | V4 a1 =>
        dsimp only
        rw [Pz.arr_index a1 0#usize (by decide), bind_ok,
          Pz.arr_index d 0#usize (by decide), bind_ok,
          Pz.arr_index a1 1#usize (by decide), bind_ok,
          Pz.arr_index d 1#usize (by decide), bind_ok,
          Pz.arr_index a1 2#usize (by decide), bind_ok,
          Pz.arr_index d 2#usize (by decide), bind_ok,
          Pz.arr_index a1 3#usize (by decide), bind_ok,
          Pz.arr_index d 3#usize (by decide), bind_ok]
        simp only [UScalar.ofNatCore_val_eq]
      | V6 _ => rfl
    | V6 d =>
      cases a with
      | V4 _ => rfl
      | V6 a1 =>
        simp only [lift, bind_ok]

end UdpEffect
