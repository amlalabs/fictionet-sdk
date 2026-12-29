import CodecMeaning.Equality
import Endpoints.Core

/-! # Two addresses, or two endpoints, compared with `==` -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses

set_option autoImplicit false

namespace AddressSame

private theorem decided {x : Result Bool} {p : Prop} [Decidable p]
    (answer : ∃ same, x = ok same ∧ (same = true ↔ p)) : x = ok (decide p) := by
  obtain ⟨same, rfl, iff⟩ := answer
  exact congrArg ok (Bool.eq_iff_iff.mpr (iff.trans decide_eq_true_iff.symm))

theorem octets_eq {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) :=
  decided (CodecMeaning.byte_array_eq a b)

theorem address_eq (a b : Address) :
    Address.Insts.CoreCmpPartialEqAddress.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [Address.Insts.CoreCmpPartialEqAddress.eq, Address.read_discriminant, octets_eq]

instance : DecidableEq Endpoint := fun a b =>
  decidable_of_iff (a.address = b.address ∧ a.port = b.port) (by cases a; cases b; simp)

theorem endpoint_eq (a b : Endpoint) :
    Endpoint.Insts.CoreCmpPartialEqEndpoint.eq a b = ok (decide (a = b)) := by
  cases a
  cases b
  simp only [Endpoint.Insts.CoreCmpPartialEqEndpoint.eq, address_eq, Endpoint.mk.injEq]
  split <;> simp_all

end AddressSame
