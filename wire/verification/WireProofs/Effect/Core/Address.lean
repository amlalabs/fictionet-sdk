module

public import FictionetCore
public import WireProofs.Lemmas.Header

@[expose] public section

/-! # Effect lemmas for `fictionet_core.addresses`

The only module in `wire` that unfolds `Address.v4`, `Address.v6`, `width`,
`Prefix.impl.address`, `Prefix.impl.length`, and `Prefix.new`.
-/

open Aeneas Aeneas.Std Result WP
open fictionet_core

namespace WireEffectCore

theorem address_v4_eq (v : U32) :
    fictionet_core.addresses.Address.v4 v = ok (.V4 (core.num.U32.to_be_bytes v)) := by
  unfold fictionet_core.addresses.Address.v4
  simp [lift]

theorem address_v6_eq (v : U128) :
    fictionet_core.addresses.Address.v6 v = ok (.V6 (core.num.U128.to_be_bytes v)) := by
  unfold fictionet_core.addresses.Address.v6
  simp [lift]

theorem prefix_address_eq (p : fictionet_core.addresses.Prefix) :
    fictionet_core.addresses.Prefix.impl.address p = ok p.address := by
  unfold fictionet_core.addresses.Prefix.impl.address
  rfl

theorem prefix_length_eq (p : fictionet_core.addresses.Prefix) :
    fictionet_core.addresses.Prefix.impl.length p = ok p.length := by
  unfold fictionet_core.addresses.Prefix.impl.length
  rfl

/-- `Prefix::new` accepts exactly valid prefix lengths and preserves `address`
and `length` on the returned prefix without constructing a native literal in
callers. -/
theorem prefix_new_spec (address : fictionet_core.addresses.Address) (length : U8) :
    fictionet_core.addresses.Prefix.new address length ⦃ o =>
      (length.val ≤ (NetHeader.specAddress address).width →
        ∃ p, o = some p ∧ p.address = address ∧ p.length = length) ∧
      (¬ length.val ≤ (NetHeader.specAddress address).width → o = none) ⦄ := by
  unfold fictionet_core.addresses.Prefix.new
  cases address with
  | V4 v =>
    simp only [fictionet_core.addresses.width, bind_ok, NetHeader.specAddress,
      NetworkSpec.Address.width]
    split
    · simp only [spec_ok]
      exact ⟨fun h => absurd h (by scalar_tac), fun _ => trivial⟩
    · simp only [spec_ok]
      exact ⟨fun _ => ⟨_, rfl, rfl, rfl⟩, fun h => absurd (by scalar_tac) h⟩
  | V6 v =>
    simp only [fictionet_core.addresses.width, bind_ok, NetHeader.specAddress,
      NetworkSpec.Address.width]
    split
    · simp only [spec_ok]
      exact ⟨fun h => absurd h (by scalar_tac), fun _ => trivial⟩
    · simp only [spec_ok]
      exact ⟨fun _ => ⟨_, rfl, rfl, rfl⟩, fun h => absurd (by scalar_tac) h⟩

end WireEffectCore
