import Http3Proofs.Lemmas.Kinds

set_option autoImplicit false

/-! # Effect lemmas for `local_limit`, `allowed_length`, and `FrameAt.eq`

Single owning `Effect` module for `http3.local_limit`, `http3.allowed_length`, and
`http3.FrameAt.Insts.CoreCmpPartialEqFrameAt.eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

deriving instance DecidableEq for fictionet_proto_http3.http3.FrameAt

namespace Http3Rfc.Kinds

theorem v2048 : (2048#usize).val = 2048 := by scalar_tac

theorem cast_2048 : (UScalar.cast UScalarTy.U64 2048#usize).val = 2048 := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [v2048]; decide), v2048]

/-- The largest payload the reader keeps of a type: 2048 octets of SETTINGS,
no limit for any other type. -/
theorem local_limit_eq (k : U64) : Nonempty (LocalLimitResult k) := by
  by_cases h4 : k = 4#u64
  · subst h4
    exact ⟨{
      opt := some (UScalar.cast UScalarTy.U64 2048#usize)
      eq := by
        unfold http3.local_limit
        change (do let i ← http3.MAX_SETTINGS_BYTES; let i1 ← lift (UScalar.cast .U64 i); ok (some i1)) = _
        simp only [Settings.max_bytes, bind_tc_ok, lift]
      on_settings := fun _ => ⟨_, rfl, cast_2048⟩
      on_other := fun h => absurd rfl h
    }⟩
  · exact ⟨{
      opt := none
      eq := by
        unfold http3.local_limit
        split
        · exact absurd rfl h4
        · rfl
      on_settings := fun h => absurd (UScalar.eq_of_val_eq h) h4
      on_other := fun _ => rfl
    }⟩

theorem allowed_length_eq (k n : U64) :
    http3.allowed_length k n = ok (decide (¬ OneInt k.val ∨ (1 ≤ n.val ∧ n.val ≤ 8))) := by
  unfold http3.allowed_length
  have hlen : (if 1#u64 ≤ n then (if n ≤ 8#u64 then ok true else ok false) else ok false : Result Bool) =
      ok (decide (1 ≤ n.val ∧ n.val ≤ 8)) := by
    by_cases h1 : 1 ≤ n.val
    · have h1' : 1#u64 ≤ n := by scalar_tac
      by_cases h8 : n.val ≤ 8
      · have h8' : n ≤ 8#u64 := by scalar_tac
        simp [h1', h8', h1, h8]
      · have h8' : ¬ n ≤ 8#u64 := by scalar_tac
        simp [h1', h8', h8]
    · have h1' : ¬ 1#u64 ≤ n := by scalar_tac
      simp [h1', h1]
  split
  · simp (config := { decide := true }) only [bind_ok, ↓reduceIte, hlen, false_or]
  · simp (config := { decide := true }) only [bind_ok, ↓reduceIte, hlen, false_or]
  · simp (config := { decide := true }) only [bind_ok, ↓reduceIte, hlen, false_or]
  · rename_i h3 h7 h13
    have e3 : k.val ≠ 3 := fun e => h3 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have e7 : k.val ≠ 7 := fun e => h7 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have e13 : k.val ≠ 13 := fun e => h13 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp [OneInt, e3, e7, e13]

theorem at_eq (a b : http3.FrameAt) :
    http3.FrameAt.Insts.CoreCmpPartialEqFrameAt.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [http3.FrameAt.Insts.CoreCmpPartialEqFrameAt.eq, http3.FrameAt.read_discriminant]

end Http3Rfc.Kinds
