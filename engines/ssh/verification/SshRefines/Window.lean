import SshRefines.Ring
import SshEngineSpec

/-! # Growing a channel window (RFC 4254 section 5.2)

`grant_window_spec`: `connection::grant_window`, which both window grants
use (the peer's WINDOW_ADJUST and the application's grant), returns the
grown window exactly when it stays within 2^32 - 1, and nothing otherwise. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

/-- RFC 4254 section 5.2: the window grown by `b`, or `none` past
`SshSpec.windowLimit`. -/
theorem grant_window_spec (w b : Std.U32) :
    ∃ r, connection.grant_window w b = ok r ∧
      match r with
      | none => SshSpec.windowLimit < w.val + b.val
      | some n => n.val = w.val + b.val ∧ w.val + b.val ≤ SshSpec.windowLimit := by
  unfold connection.grant_window
  obtain ⟨w64, hw64, hw64v⟩ := ok_of_spec (U64.add_spec
    (x := UScalar.cast .U64 w) (y := UScalar.cast .U64 b) (by scalar_tac))
  have wv : w64.val = w.val + b.val := by
    rw [hw64v]; simp
  have lim : connection.WINDOW_LIMIT.val = SshSpec.windowLimit := by
    simp [connection.WINDOW_LIMIT, SshSpec.windowLimit]
  by_cases over : SshSpec.windowLimit < w.val + b.val
  · have big : connection.WINDOW_LIMIT.val < w64.val := by omega
    exact ⟨none, by simp [hw64, big, lift], over⟩
  · have small : ¬ connection.WINDOW_LIMIT.val < w64.val := by omega
    refine ⟨some (UScalar.cast .U32 w64), by simp [hw64, small, lift], ?_, by omega⟩
    have : w64.val < 2 ^ 32 := by unfold SshSpec.windowLimit at over; omega
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simpa using this), wv]

end SshRefines

#print axioms SshRefines.grant_window_spec
