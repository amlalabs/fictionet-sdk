module

public import FictionetCore.Groups.addresses_Address
public import Library

@[expose] public section

/-! # `Prefix::new`, the one place proofs read it

`Prefix::new` answers no prefix when the length is more than the address's
bits (`width`), and otherwise the prefix of that address and length.

`prefix_new_effect` states a run as `PrefixNewRun`. It is the only proof
that unfolds `addresses.Prefix.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Addresses

/-- A run of `Prefix::new`: refused, or made. -/
inductive PrefixNewRun (address : addresses.Address) (length : U8) :
    Option addresses.Prefix → Prop
  | refused {w : U8} (width : addresses.width address = ok w) (long : length > w) :
      PrefixNewRun address length none
  | made {w : U8} (width : addresses.width address = ok w) (fits : ¬ length > w) :
      PrefixNewRun address length (some ⟨address, length⟩)

theorem prefix_new_to_run {address : addresses.Address} {length : U8}
    {r : Option addresses.Prefix} (h : addresses.Prefix.new address length = ok r) :
    PrefixNewRun address length r := by
  unfold addresses.Prefix.new at h
  obtain ⟨w, hw, h⟩ := Library.bind_ok_inv h
  by_cases long : length > w
  · simp only [long, ↓reduceIte] at h
    cases Library.ok_inj h
    exact .refused hw long
  · simp only [long, ↓reduceIte] at h
    cases Library.ok_inj h
    exact .made hw long

theorem prefix_new_of_run {address : addresses.Address} {length : U8}
    {r : Option addresses.Prefix} (run : PrefixNewRun address length r) :
    addresses.Prefix.new address length = ok r := by
  cases run with
  | refused width long =>
    unfold addresses.Prefix.new
    simp only [width, bind_ok, long, ↓reduceIte]
  | made width fits =>
    unfold addresses.Prefix.new
    simp only [width, bind_ok, fits, ↓reduceIte]

theorem prefix_new_effect (address : addresses.Address) (length : U8)
    (r : Option addresses.Prefix) :
    addresses.Prefix.new address length = ok r ↔ PrefixNewRun address length r :=
  ⟨prefix_new_to_run, prefix_new_of_run⟩

end CoreEffect.Addresses
