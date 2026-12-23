import Library
import Ip.Spec.HostRules

/-! # The interface-local groups in the bits of an address (RFC 4291 2.7)

`interfaceLocal6` reads the octets of an address. Here is the same test on its 128 bits. -/

open Aeneas Aeneas.Std Result
open FictionetSpec.Ip FictionetSpec.Ip.Host

namespace IpAddress

theorem interfaceLocal6_octets (address : Nat) (small : address < 2 ^ 128) :
    interfaceLocal6 (natBytes 16 address) = true ↔
      address / 2 ^ 120 = 255 ∧ address / 2 ^ 112 % 256 % 16 = 1 := by
  have first : byteAt (natBytes 16 address) 0 = address / 2 ^ 120 % 256 := by
    simp [byteAt, natBytes]
  have second : byteAt (natBytes 16 address) 1 = address / 2 ^ 112 % 256 := by
    simp [byteAt, natBytes]
  unfold interfaceLocal6 multicast6
  rw [first, second]
  simp only [Bool.and_eq_true, beq_iff_eq]
  omega

/-- The first two octets, with the group's flags masked out. -/
private theorem masked (x : Nat) :
    x &&& 65295 = 65281 ↔ x / 256 % 256 = 255 ∧ x % 256 % 16 = 1 := by
  have high : (x &&& 65295) / 2 ^ 8 = x / 2 ^ 8 % 2 ^ 8 := by
    rw [Nat.and_div_two_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have low : (x &&& 65295) % 2 ^ 8 = x % 2 ^ 8 % 2 ^ 4 := by
    rw [Nat.and_mod_two_pow]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
  omega

theorem interfaceLocal6_test (address : U128) :
    ∃ top, address >>> 112#i32 = ok top ∧
      decide (top &&& 65295#u128 = 65281#u128) = interfaceLocal6 (natBytes 16 address.val) := by
  refine Library.ok_of_spec (m := address >>> 112#i32) ?_
  step as ⟨top, top_, _⟩
  have value : top.val = address.val / 2 ^ 112 := by rw [top_, Nat.shiftRight_eq_div_pow]
  have small : address.val < 2 ^ 128 := by scalar_tac
  rw [Bool.eq_iff_iff, interfaceLocal6_octets _ small, decide_eq_true_eq, UScalar.eq_equiv, UScalar.val_and]
  refine (masked top.val).trans ?_
  rw [value]; omega

end IpAddress
