import Checksum
import Ip.Checksum
import Ip.Header

open Aeneas Aeneas.Std Result ControlFlow

namespace ChecksumProofs

private theorem rep_step (n : Nat) :
    Ip.Checksum.rep (n % 65536 + n / 65536) = Ip.Checksum.rep n := by
  apply Ip.Checksum.rep_congr <;> omega

@[step]
theorem fold_loop_spec (acc : U64) :
    checksum.checksum.fold_loop acc ⦃ result =>
      result.val = Ip.Checksum.rep acc.val ⦄ := by
  unfold checksum.checksum.fold_loop
  apply loop.spec_decr_nat (fun x => x.val)
    (fun x => Ip.Checksum.rep x.val = Ip.Checksum.rep acc.val)
  · intro x hx
    unfold checksum.checksum.fold_loop.body
    step as ⟨ shifted, hshifted, _ ⟩
    have hshift : shifted.val = x.val / 65536 := by
      simpa [Nat.shiftRight_eq_div_pow] using hshifted
    split
    · step as ⟨ masked, hmasked, _ ⟩
      have hmask : masked.val = x.val % 65536 := by
        simp only [UScalar.val_and] at hmasked
        change masked.val = x.val &&& (2 ^ 16 - 1) at hmasked
        simpa only [Nat.and_two_pow_sub_one_eq_mod] using hmasked
      step as ⟨ next, hnext ⟩
      constructor
      · rw [hnext, hmask, hshift, rep_step]
        exact hx
      · scalar_tac
    · simp only [WP.spec_ok]
      have hsmall : x.val < 65536 := by scalar_tac
      have hrep : Ip.Checksum.rep x.val = x.val := by
        unfold Ip.Checksum.rep
        split <;> omega
      omega
  · rfl

@[step]
theorem fold_spec (acc : U64) :
    checksum.checksum.fold acc ⦃ result =>
      result.val = Ip.Checksum.fold acc.val ⦄ := by
  unfold checksum.checksum.fold
  step as ⟨ folded, hfolded ⟩
  step as ⟨ casted, hcasted ⟩
  subst casted
  have hsmall := Ip.Checksum.rep_lt acc.val
  change (~~~ (folded.bv.setWidth 16)).toNat = Ip.Checksum.fold acc.val
  rw [BitVec.toNat_not, BitVec.toNat_setWidth]
  change 65535 - folded.val % 65536 = Ip.Checksum.fold acc.val
  rw [hfolded, Nat.mod_eq_of_lt hsmall]
  simp only [Ip.Checksum.fold, Ip.Checksum.foldNat_eq_rep]

@[step]
theorem update_spec (hc old new : U16) :
    checksum.checksum.update hc old new ⦃ result =>
      result.val = Ip.Checksum.fold (65535 - hc.val + (65535 - old.val) + new.val) ⦄ := by
  unfold checksum.checksum.update
  simp only [lift]
  have hhc : (~~~hc).val = 65535 - hc.val := by
    change (~~~hc.bv).toNat = 65535 - hc.bv.toNat
    rw [BitVec.toNat_not]
  have hold : (~~~old).val = 65535 - old.val := by
    change (~~~old.bv).toNat = 65535 - old.bv.toNat
    rw [BitVec.toNat_not]
  step as ⟨ subtotal, hsubtotal ⟩
  step as ⟨ total, htotal ⟩
  step as ⟨ result, hresult ⟩
  rw [hresult]
  congr 1
  simp only [htotal, hsubtotal, core.convert.num.FromU64U16.from_val_eq, hhc, hold]

/-- The translated update supplies the checksum bytes in the existing
recomputation theorem. The byte reads and packet mutation remain outside
this theorem's translated boundary. -/
theorem update_is_recompute (hc old new : U16)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Nat) (rest : List Nat)
    (hb : Ip.Checksum.Octets [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11])
    (hr : Ip.Checksum.Octets rest) (hv : b0 / 16 = 4) (ht : 1 < b8)
    (hverify : Ip.Checksum.checksum
      ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] ++ rest) = 0)
    (hhc : hc.val = b10 * 256 + b11)
    (hold : old.val = b8 * 256 + b9)
    (hnew : new.val = (b8 - 1) * 256 + b9) :
    checksum.checksum.update hc old new ⦃ result =>
      [b0, b1, b2, b3, b4, b5, b6, b7, b8 - 1, b9,
        result.val / 256, result.val % 256] ++ rest =
      Ip.Header.setHeaderChecksum
        ([b0, b1, b2, b3, b4, b5, b6, b7, b8 - 1, b9, b10, b11] ++ rest) ⦄ := by
  step with update_spec as ⟨ result, hresult ⟩
  have heq : result.val = Ip.Header.hopChecksum b8 b9 b10 b11 := by
    simpa only [hhc, hold, hnew, Ip.Header.hopChecksum, Ip.Header.be16] using hresult
  rw [heq]
  exact Ip.Header.hop_is_recompute b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    rest hb hr hv ht hverify

end ChecksumProofs

#print axioms ChecksumProofs.fold_spec
#print axioms ChecksumProofs.update_spec
#print axioms ChecksumProofs.update_is_recompute
