module

public import FictionetEngineMptcp.Groups.dss_resolve
import all Aeneas.Std.Scalar.SaturatingOps

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_mptcp

namespace MptcpRustProofs.Dsn

/-- Lift a residue to the reference's nearest epoch, flooring at zero. -/
def promote (reference raw bits : Nat) : Nat :=
  let modulus := 2 ^ bits
  let base := reference / modulus * modulus + raw
  if base + modulus / 2 < reference then base + modulus
  else if reference + modulus / 2 < base then base - modulus else base

private theorem satSub (x y : U128) :
    (core.num.U128.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.U128.saturating_sub, UScalar.saturating_sub, Nat.zero_max,
    UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem promote_spec (reference raw modulus : U128) (bits : Nat)
    (width : modulus.val = 2 ^ bits) (nonzero : 0 < modulus.val)
    (bounded : modulus.val ≤ 2 ^ 64) (ref : reference.val < 2 ^ 65)
    (wire : raw.val < 2 ^ 64) :
    dss.promote reference raw modulus ⦃ v => v.val = promote reference.val raw.val bits ⦄ := by
  unfold dss.promote
  step as ⟨half, hhalf⟩
  step as ⟨rem, hrem⟩
  have remainder := Nat.mod_le reference.val modulus.val
  step as ⟨epoch, hepoch⟩
  step as ⟨base, hbase⟩
  step as ⟨above, habove⟩
  have sameEpoch : base.val = reference.val / (2 ^ bits) * 2 ^ bits + raw.val := by
    have identity := Nat.mod_add_div reference.val modulus.val
    rw [hbase, hepoch, hrem, ← width, Nat.mul_comm (reference.val / modulus.val)]
    omega
  unfold promote
  rw [← width] at sameEpoch
  simp only [← width, ← sameEpoch, ← hhalf, ← habove]
  split
  · rename_i below
    have selected : above.val < reference.val := by scalar_tac
    simp only [selected, ↓reduceIte]
    step
    omega
  · rename_i below
    have selected : ¬ above.val < reference.val := by scalar_tac
    simp only [selected, ↓reduceIte]
    step as ⟨limit, hlimit⟩
    rw [← hlimit]
    split
    · rename_i beyond
      have selected : limit.val < base.val := by scalar_tac
      simp [selected, satSub]
    · rename_i beyond
      have selected : ¬ limit.val < base.val := by scalar_tac
      simp [selected]

private theorem width_spec (idsn reference raw : U64) (modulus : U128) (bits : Nat)
    (width : modulus.val = 2 ^ bits) (nonzero : 0 < modulus.val)
    (bounded : modulus.val ≤ 2 ^ 64) :
    dss.resolve_width idsn reference raw modulus ⦃ v =>
      v.val = promote (idsn.val + reference.val) raw.val bits - idsn.val ⦄ := by
  unfold dss.resolve_width
  simp only [lift, bind_ok]
  step as ⟨absolute, habsolute⟩
  have hr : absolute.val < 2 ^ 65 := by
    rw [habsolute]
    scalar_tac
  step with promote_spec absolute (UScalar.cast .U128 raw) modulus bits width nonzero bounded hr
  simp [satSub, *]

theorem resolve_words (idsn reference : U64) (field : fictionet_proto_mptcp.mptcp.Sequence) :
    dss.resolve idsn reference field ⦃ v =>
      v.val = (match field with
        | .Short n => promote (idsn.val + reference.val) n.val 32
        | .Long n => promote (idsn.val + reference.val) n.val 64) - idsn.val ⦄ := by
  cases field with
  | Short raw =>
    have cast : (UScalar.cast .U64 raw).val = raw.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    simpa [dss.resolve, lift, UScalar.cast_val_eq,
      UScalarTy.U64_numBits_eq, cast] using
      width_spec idsn reference (UScalar.cast .U64 raw)
        4294967296#u128 32 rfl (by decide) (by decide)
  | Long raw =>
    simpa [dss.resolve] using
      width_spec idsn reference raw
        18446744073709551616#u128 64 rfl (by decide) (by decide)

end MptcpRustProofs.Dsn
