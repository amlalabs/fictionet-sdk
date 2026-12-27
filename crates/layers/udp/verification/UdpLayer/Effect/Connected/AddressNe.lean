import CodecMeaning.Equality
import FictionetCore

/-! # Two addresses compared with `!=` -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses

set_option autoImplicit false

namespace UdpEffect

theorem address_eq (a b : Address) :
    ∃ same, Address.Insts.CoreCmpPartialEqAddress.eq a b = ok same ∧ (same = true ↔ a = b) := by
  unfold Address.Insts.CoreCmpPartialEqAddress.eq
  cases a with
  | V4 a =>
    cases b with
    | V4 b => simpa [Address.read_discriminant] using CodecMeaning.byte_array_eq a b
    | V6 b => simp [Address.read_discriminant]
  | V6 a =>
    cases b with
    | V4 b => simp [Address.read_discriminant]
    | V6 b => simpa [Address.read_discriminant] using CodecMeaning.byte_array_eq a b

theorem address_ne (a b : Address) :
    ∃ other, core.cmp.PartialEq.ne.trait_default Address.Insts.CoreCmpPartialEqAddress a b =
        ok other ∧ (other = false ↔ a = b) := by
  obtain ⟨same, compares, iff⟩ := address_eq a b
  refine ⟨!same, ?_, by simp [iff]⟩
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, compares]

end UdpEffect
