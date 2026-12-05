module

public import Aeneas
public import PrefixInt.Facts.ProtoSpec
public import PrefixIntProofs.Lemmas.SpecFacts

@[expose] public section

open Aeneas Aeneas.Std Result
open PrefixInt
open PrefixIntFacts

namespace PrefixIntRefines

/-! ## Octets: the translation's `U8` and the spec's `UInt8` -/

/-- The spec's octet for a translated byte. -/
def oct (b : U8) : UInt8 := UInt8.ofNat b.val

theorem oct_toNat (b : U8) : (oct b).toNat = b.val := by
  have := b.hmax
  simp only [oct, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem and128 (n : Nat) (h : n < 256) : n &&& 128 = 0 ↔ n < 128 := by
  rw [Nat.land_comm, show (128 : Nat) = 2 ^ 7 from rfl, Nat.two_pow_and,
    Nat.testBit_eq_decide_div_mod_eq]
  have h7 : (2 : Nat) ^ 7 = 128 := rfl
  rw [h7]
  constructor
  · intro h0
    by_contra hn
    have : n / 128 % 2 = 1 := by omega
    simp [this] at h0
  · intro hl
    have : n / 128 % 2 = 0 := by omega
    simp [this]

theorem contFlag_oct (b : U8) : contFlag (oct b) = decide (128 ≤ b.val) := by
  simp [contFlag, oct_toNat]

theorem contBits_oct (b : U8) : contBits (oct b) = b.val % 128 := by
  simp [contBits, oct_toNat]

theorem prefixBits_oct (N : PrefixSize) (b : U8) : prefixBits N (oct b) = b.val % 2 ^ N.n := by
  simp [prefixBits, oct_toNat]

end PrefixIntRefines
