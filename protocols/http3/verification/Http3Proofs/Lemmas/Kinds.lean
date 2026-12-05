import Http3Proofs.Lemmas.Settings

set_option autoImplicit false

/-! # The frame type dispatches of `http3.rs`

Each function of the frame reader that branches on the frame type, in
closed form over the type's value. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

namespace Http3Rfc.Kinds

/-- A literal pattern a value does not have. -/
theorem lit_ne (k : U64) (n : Nat) (lit : U64) (hl : lit.val = n) (h : k.val ≠ n) : ¬ k = lit :=
  fun e => h (by rw [e, hl])

/-- Types with one integer then more (`PUSH_PROMISE`, RFC 9218's
`PRIORITY_UPDATE`) or one integer alone. -/
def IdType (t : Nat) : Prop := t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 13 ∨ t = 984832 ∨ t = 984833

instance (t : Nat) : Decidable (IdType t) := by unfold IdType; infer_instance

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
theorem local_limit_eq (k : U64) :
    ∃ o, http3.local_limit k = ok o ∧
      (k.val = 4 → ∃ l : U64, o = some l ∧ l.val = 2048) ∧
      (k.val = 984832 ∨ k.val = 984833 → ∃ l : U64, o = some l ∧ l.val = 4104) ∧
      (k.val ≠ 4 → k.val ≠ 984832 → k.val ≠ 984833 → o = none) := by
  unfold http3.local_limit
  split
  · refine ⟨_, by simp only [Settings.max_bytes, bind_ok, lift], fun _ => ⟨_, rfl, cast_2048⟩,
      fun h => by rcases h with h | h <;> exact absurd h (by decide),
      fun h => absurd rfl h⟩
  · obtain ⟨l, hl, hlv⟩ := add_4104
    refine ⟨_, by simp only [lift, bind_ok, max_priority, hl], fun h => absurd h (by decide),
      fun _ => ⟨l, rfl, hlv⟩, fun _ h => absurd rfl h⟩
  · obtain ⟨l, hl, hlv⟩ := add_4104
    refine ⟨_, by simp only [lift, bind_ok, max_priority, hl], fun h => absurd h (by decide),
      fun _ => ⟨l, rfl, hlv⟩, fun _ _ h => absurd rfl h⟩
  · rename_i h4 h1 h2
    have e4 : k.val ≠ 4 := fun e => h4 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have e1 : k.val ≠ 984832 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have e2 : k.val ≠ 984833 := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    exact ⟨none, rfl, fun h => absurd h e4, fun h => by rcases h with h | h <;> contradiction,
      fun _ _ _ => rfl⟩

end Http3Rfc.Kinds
