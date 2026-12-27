import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `responder::resolve::be32`, the one place proofs read it

`be32 x at` is the 32-bit number in network order (RFC 1035 2.3.2) of the
four octets `names::octet` reads at `at` to `at + 3` (0 past the end). It
answers whenever `at + 3` is a word. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The number `be32` answers. -/
def be32Of (x : Slice U8) (at_ : Nat) : Nat :=
  octetAt x at_ * 16777216 + octetAt x (at_ + 1) * 65536 + octetAt x (at_ + 2) * 256 +
    octetAt x (at_ + 3)

private theorem shl_val (b : U8) (n : Nat) (hn : n ≤ 24) (v : U32)
    (hv : v.val = (UScalar.cast .U32 b).val <<< n % UScalar.size .U32) : v.val = b.val <<< n := by
  have hb : b.val < 256 := by scalar_tac
  have hc : (UScalar.cast .U32 b).val = b.val := by scalar_tac
  have hsize : UScalar.size .U32 = 4294967296 := by rw [UScalar.size_def]; decide
  rw [hv, hc, hsize]
  apply Nat.mod_eq_of_lt
  rw [Nat.shiftLeft_eq]
  have : 2 ^ n ≤ 2 ^ 24 := Nat.pow_le_pow_right (by omega) hn
  have h24 : (2 : Nat) ^ 24 = 16777216 := by norm_num
  have := Nat.mul_le_mul_left b.val this
  omega

/-- The effect lemma of `be32`. -/
theorem be32_eq (x : Slice U8) (at_ : Usize) (h : at_.val + 3 ≤ Usize.max) :
    ∃ v : U32, responder.resolve.be32 x at_ = ok v ∧ v.val = be32Of x at_.val := by
  obtain ⟨a1, ha1, ha1v⟩ := add_fits at_ 1#usize (by simp; omega)
  obtain ⟨a2, ha2, ha2v⟩ := add_fits at_ 2#usize (by simp; omega)
  obtain ⟨a3, ha3, ha3v⟩ := add_fits at_ 3#usize (by simp; omega)
  have e1 : (1#usize : Usize).val = 1 := rfl
  have e2 : (2#usize : Usize).val = 2 := rfl
  have e3 : (3#usize : Usize).val = 3 := rfl
  rw [e1] at ha1v; rw [e2] at ha2v; rw [e3] at ha3v
  generalize hb0 : (if at_.val < x.val.length then x.val[at_.val]! else 0#u8) = b0
  generalize hb1 : (if a1.val < x.val.length then x.val[a1.val]! else 0#u8) = b1
  generalize hb2 : (if a2.val < x.val.length then x.val[a2.val]! else 0#u8) = b2
  generalize hb3 : (if a3.val < x.val.length then x.val[a3.val]! else 0#u8) = b3
  have v0 := octet_val x _ b0 hb0.symm
  have v1 := octet_val x _ b1 hb1.symm
  have v2 := octet_val x _ b2 hb2.symm
  have v3 := octet_val x _ b3 hb3.symm
  rw [ha1v] at v1; rw [ha2v] at v2; rw [ha3v] at v3
  have hb0' : b0.val < 256 := by scalar_tac
  have hb1' : b1.val < 256 := by scalar_tac
  have hb2' : b2.val < 256 := by scalar_tac
  have hb3' : b3.val < 256 := by scalar_tac
  have hc3 : (UScalar.cast .U32 b3).val = b3.val := by scalar_tac
  obtain ⟨s0, hs0, hs0v, -⟩ := spec_ok (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U32 b0) (y := 24#i32) (size := UScalar.size .U32)
    (by decide) (by decide) rfl)
  obtain ⟨s1, hs1, hs1v, -⟩ := spec_ok (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U32 b1) (y := 16#i32) (size := UScalar.size .U32)
    (by decide) (by decide) rfl)
  obtain ⟨s2, hs2, hs2v, -⟩ := spec_ok (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U32 b2) (y := 8#i32) (size := UScalar.size .U32)
    (by decide) (by decide) rfl)
  rw [show (24#i32).toNat = 24 by decide] at hs0v
  rw [show (16#i32).toNat = 16 by decide] at hs1v
  rw [show (8#i32).toNat = 8 by decide] at hs2v
  have hs0v' := shl_val _ 24 le_rfl s0 hs0v
  have hs1v' := shl_val _ 16 (by omega) s1 hs1v
  have hs2v' := shl_val _ 8 (by omega) s2 hs2v
  refine ⟨((s0 ||| s1) ||| s2) ||| UScalar.cast .U32 b3, ?_, ?_⟩
  · unfold responder.resolve.be32
    simp only [octet_eq, hb0, ha1, hb1, ha2, hb2, ha3, hb3, lift, bind_ok, hs0, hs1, hs2]
  · rw [UScalar.val_or, UScalar.val_or, UScalar.val_or, hs0v', hs1v', hs2v', hc3, Nat.or_assoc,
      Nat.or_assoc,
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) (by simp only [Nat.reducePow]; omega),
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 16) (by simp only [Nat.shiftLeft_eq, Nat.reducePow]; omega),
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 24) (by simp only [Nat.shiftLeft_eq, Nat.reducePow]; omega)]
    simp only [Nat.shiftLeft_eq, Nat.reducePow]
    unfold be32Of
    omega

/-- Four octets inside the slice: `be32` reads them. -/
theorem be32Of_in (x : Slice U8) (at_ : Nat) (h : at_ + 4 ≤ x.val.length) :
    be32Of x at_ = (x.val[at_]!).val * 16777216 + (x.val[at_ + 1]!).val * 65536 +
      (x.val[at_ + 2]!).val * 256 + (x.val[at_ + 3]!).val := by
  unfold be32Of octetAt
  simp only [show at_ < x.val.length by omega, show at_ + 1 < x.val.length by omega,
    show at_ + 2 < x.val.length by omega, show at_ + 3 < x.val.length by omega, ↓reduceIte]

end DnsEffect.Responder.Resolve
