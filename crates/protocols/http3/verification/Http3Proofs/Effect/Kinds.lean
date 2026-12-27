import Http3Proofs.Lemmas.Kinds

set_option autoImplicit false

/-! # Effect lemmas for `http3.MAX_PRIORITY_BYTES`, `local_limit`, `allowed_length`, and `FrameAt.eq`

Single owning `Effect` module for `http3.MAX_PRIORITY_BYTES`,
`http3.local_limit`, `http3.allowed_length`, and
`http3.FrameAt.Insts.CoreCmpPartialEqFrameAt.eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

deriving instance DecidableEq for fictionet_proto_http3.http3.FrameAt

namespace Http3Rfc.Kinds

theorem max_priority : http3.MAX_PRIORITY_BYTES = 4096#usize := by
  unfold http3.MAX_PRIORITY_BYTES; rfl

theorem v2048 : (2048#usize).val = 2048 := by scalar_tac

theorem v4096 : (4096#usize).val = 4096 := by scalar_tac

theorem cast_2048 : (UScalar.cast UScalarTy.U64 2048#usize).val = 2048 := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [v2048]; decide), v2048]

theorem cast_4096 : (UScalar.cast UScalarTy.U64 4096#usize).val = 4096 := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [v4096]; decide), v4096]

theorem add_4104 : ∃ l : U64, UScalar.cast UScalarTy.U64 4096#usize + 8#u64 = ok l ∧ l.val = 4104 := by
  obtain ⟨l, hl, hlv⟩ := Library.ok_of_spec (U64.add_spec (x := UScalar.cast UScalarTy.U64 4096#usize)
    (y := 8#u64) (by rw [cast_4096]; scalar_tac))
  exact ⟨l, hl, by rw [hlv, cast_4096]; rfl⟩

/-- The largest payload the reader keeps of a type: 2048 octets of SETTINGS,
4104 of a `PRIORITY_UPDATE`, no limit for any other type. -/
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
      on_priority := fun h => by rcases h with h | h <;> exact absurd h (by decide)
      on_other := fun h => absurd rfl h
    }⟩
  · by_cases h1 : k = 984832#u64
    · subst h1
      obtain ⟨l, hl, hlv⟩ := add_4104
      exact ⟨{
        opt := some l
        eq := by
          unfold http3.local_limit
          change (do let i ← lift (UScalar.cast .U64 http3.MAX_PRIORITY_BYTES); let i1 ← i + 8#u64; ok (some i1)) = _
          simp only [lift, bind_tc_ok, max_priority, hl]
        on_settings := fun h => absurd h (by decide)
        on_priority := fun _ => ⟨l, rfl, hlv⟩
        on_other := fun _ h => absurd rfl h
      }⟩
    · by_cases h2 : k = 984833#u64
      · subst h2
        obtain ⟨l, hl, hlv⟩ := add_4104
        exact ⟨{
          opt := some l
          eq := by
            unfold http3.local_limit
            change (do let i ← lift (UScalar.cast .U64 http3.MAX_PRIORITY_BYTES); let i1 ← i + 8#u64; ok (some i1)) = _
            simp only [lift, bind_tc_ok, max_priority, hl]
          on_settings := fun h => absurd h (by decide)
          on_priority := fun _ => ⟨l, rfl, hlv⟩
          on_other := fun _ _ h => absurd rfl h
        }⟩
      · have e4 : k.val ≠ 4 := fun e => h4 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        have e1 : k.val ≠ 984832 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        have e2 : k.val ≠ 984833 := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        exact ⟨{
          opt := none
          eq := by
            unfold http3.local_limit
            split
            · exact absurd rfl h4
            · exact absurd rfl h1
            · exact absurd rfl h2
            · rfl
          on_settings := fun h => absurd h e4
          on_priority := fun h => by rcases h with h | h <;> contradiction
          on_other := fun _ _ _ => rfl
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
