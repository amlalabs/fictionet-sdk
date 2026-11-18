module

public import FictionetEngineMptcp.Groups.dss_resolve

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_mptcp
open fictionet_proto_mptcp.mptcp

namespace MptcpRustProofs.Dsn

/-- Lift a residue to the reference's nearest epoch, flooring at zero. -/
def promote (reference raw bits : Nat) : Nat :=
  let modulus := 2 ^ bits
  let base := reference / modulus * modulus + raw
  if base + modulus / 2 < reference then base + modulus
  else if reference + modulus / 2 < base then base - modulus else base

def relative (origin candidate : Nat) : Option Nat :=
  if candidate < origin then none else some (candidate - origin)

/-- The same epoch choice, with an explicit refusal for candidates before the IDSN. -/
def checked (idsn reference raw bits : Nat) : Option Nat :=
  let absolute := idsn + reference
  let modulus := 2 ^ bits
  let base := absolute / modulus * modulus + raw
  if base + modulus / 2 < absolute then relative idsn (base + modulus)
  else if absolute + modulus / 2 < base then relative (idsn + modulus) base
  else relative idsn base

def offset (idsn reference : Nat) : Sequence → Option Nat
  | .Short raw => checked idsn reference raw.val 32
  | .Long raw => checked idsn reference raw.val 64

private theorem relative_words (origin candidate : U128) :
    dss.relative origin candidate ⦃ out =>
      out.map (·.val) = relative origin.val candidate.val ⦄ := by
  unfold dss.relative relative
  split
  · rename_i h
    have lt : candidate.val < origin.val := by scalar_tac
    simp [lt]
  · rename_i h
    have le : ¬ candidate.val < origin.val := by scalar_tac
    simp only [le, ↓reduceIte]
    step
    simp_all

private theorem width_words (idsn reference raw : U64) (modulus : U128) (bits : Nat)
    (width : modulus.val = 2 ^ bits) (nonzero : 0 < modulus.val)
    (bounded : modulus.val ≤ 2 ^ 64) :
    dss.resolve_width idsn reference raw modulus ⦃ out =>
      out.map (·.val) = checked idsn.val reference.val raw.val bits ⦄ := by
  unfold dss.resolve_width
  simp only [lift, bind_ok]
  step as ⟨absolute, habsolute⟩
  have sameAbsolute : absolute.val = idsn.val + reference.val := by scalar_tac
  have refBound : absolute.val < 2 ^ 65 := by rw [sameAbsolute]; scalar_tac
  step as ⟨half, hhalf⟩
  step as ⟨rem, hrem⟩
  have remainder := Nat.mod_le absolute.val modulus.val
  step as ⟨epoch, hepoch⟩
  step as ⟨base, hbase⟩
  have sameBase : base.val = absolute.val / modulus.val * modulus.val + raw.val := by
    have identity := Nat.mod_add_div absolute.val modulus.val
    rw [Nat.mul_comm modulus.val, ← hrem] at identity
    scalar_tac
  step as ⟨above, habove⟩
  unfold checked
  simp only [← sameAbsolute, ← width, ← sameBase, ← hhalf, ← habove]
  split
  · rename_i h
    have lt : above.val < absolute.val := by scalar_tac
    simp only [lt, ↓reduceIte]
    step as ⟨candidate, hc⟩
    step with relative_words
    simp_all
  · rename_i h
    have le : ¬ above.val < absolute.val := by scalar_tac
    simp only [le, ↓reduceIte]
    step as ⟨limit, hlimit⟩
    rw [← hlimit]
    split
    · rename_i h
      have lt : limit.val < base.val := by scalar_tac
      simp only [lt, ↓reduceIte]
      step as ⟨origin, ho⟩
      step with relative_words
      simp_all
    · rename_i h
      have le' : ¬ limit.val < base.val := by scalar_tac
      simp only [le', ↓reduceIte]
      step with relative_words
      simp_all

theorem resolve_checked_words (idsn reference : U64) (field : Sequence) :
    dss.resolve_checked idsn reference field ⦃ out =>
      out.map (·.val) = offset idsn.val reference.val field ⦄ := by
  cases field with
  | Short raw =>
    have cast : (UScalar.cast .U64 raw).val = raw.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    simpa only [dss.resolve_checked, lift, bind_ok, offset, cast] using
      width_words idsn reference (UScalar.cast .U64 raw)
        4294967296#u128 32 rfl (by decide) (by decide)
  | Long raw =>
    simpa only [dss.resolve_checked, offset] using
      width_words idsn reference raw 18446744073709551616#u128 64 rfl (by decide) (by decide)

private theorem relative_floor (origin candidate : Nat) :
    (relative origin candidate).getD 0 = candidate - origin := by
  unfold relative
  split
  · simp only [Option.getD_none]
    omega
  · rfl

private theorem checked_floor (idsn reference raw bits : Nat) :
    (checked idsn reference raw bits).getD 0 = promote (idsn + reference) raw bits - idsn := by
  dsimp only [checked, promote]
  split_ifs <;> rw [relative_floor]
  omega

theorem offset_floor (idsn reference : Nat) (field : Sequence) :
    (offset idsn reference field).getD 0 = (match field with
      | .Short raw => promote (idsn + reference) raw.val 32
      | .Long raw => promote (idsn + reference) raw.val 64) - idsn := by
  cases field <;> apply checked_floor

theorem resolve_words (idsn reference : U64) (field : Sequence) :
    dss.resolve idsn reference field ⦃ v =>
      v.val = (match field with
        | .Short n => promote (idsn.val + reference.val) n.val 32
        | .Long n => promote (idsn.val + reference.val) n.val 64) - idsn.val ⦄ := by
  unfold dss.resolve
  step with resolve_checked_words as ⟨found, hf⟩
  have floor := congrArg (·.getD 0) hf
  cases found <;> cases field <;> simpa [offset, checked_floor] using floor

private theorem relative_eq {origin candidate n : Nat}
    (h : relative origin candidate = some n) : candidate = origin + n := by
  unfold relative at h
  split at h
  · contradiction
  · simp only [Option.some.injEq] at h
    omega

private theorem checked_residue {idsn reference raw bits n : Nat}
    (wire : raw < 2 ^ bits) (found : checked idsn reference raw bits = some n) :
    (idsn + n) % 2 ^ bits = raw := by
  unfold checked at found
  let modulus := 2 ^ bits
  let base := (idsn + reference) / modulus * modulus + raw
  have residue : base % modulus = raw := by
    simpa [base, Nat.mul_comm] using Nat.mod_eq_of_lt wire
  change (if base + modulus / 2 < idsn + reference then relative idsn (base + modulus)
    else if idsn + reference + modulus / 2 < base then relative (idsn + modulus) base
    else relative idsn base) = some n at found
  split at found
  · rw [← relative_eq found]
    simpa [modulus] using residue
  · split at found
    · have position : base = idsn + n + modulus := by have := relative_eq found; omega
      rw [position] at residue
      simpa [modulus] using residue
    · rw [← relative_eq found]
      exact residue

/-- A lifted long field round-trips all 64 received bits. A short field
round-trips its low 32 bits, while the lift supplies the upper bits. -/
theorem offset_residue {idsn reference n : Nat} {field : Sequence}
    (found : offset idsn reference field = some n) :
    match field with
    | .Short raw => (idsn + n) % 2 ^ 32 = raw.val
    | .Long raw => (idsn + n) % 2 ^ 64 = raw.val := by
  cases field <;> exact checked_residue (by scalar_tac) found

end MptcpRustProofs.Dsn
