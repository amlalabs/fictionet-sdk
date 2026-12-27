import FictionetLayerTcp.Groups.arrive_Conn_ep_round_check

/-! # `Conn::ep_round_check`, the one place proofs read it

`Conn::ep_round_check self covered` ends the current round and resets
`ep_seg_sent` to `0` when either `covered` holds at or after `ep_min_until`, or
SACK repair is active with a finite `ep_round_until` reached by `now`;
otherwise the connection is unchanged.

`ep_round_check_eq` is the effect lemma and the only proof that unfolds
`arrive.Conn.ep_round_check`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether `ep_round_check` ends the round and resets `ep_seg_sent`: either
`covered` holds at or after `ep_min_until`, or SACK repair is active with a
finite `ep_round_until` reached by `now`. -/
def epRoundCheckResets (self : conn.Conn B E) (covered : Bool) : Bool :=
  (covered && (self.now >= self.incarnation.send_cold.ep_min_until)) ||
  (((match self.incarnation.congestion.repair with
    | .Partial => false
    | .Sack => true) &&
    (self.incarnation.send_cold.ep_round_until < seq.FAR)) &&
    (self.now >= self.incarnation.send_cold.ep_round_until))

/-- The connection after `ep_round_check`: only `ep_seg_sent` can change, to `0`
when the round ends. -/
def epRoundCheck (self : conn.Conn B E) (covered : Bool) : conn.Conn B E :=
  if epRoundCheckResets self covered then
    { self with incarnation := { self.incarnation with
        send_cold := { self.incarnation.send_cold with ep_seg_sent := 0#u64 } } }
  else self

/-- `epRoundCheckResets` holds exactly when `covered` holds at or after
`ep_min_until`, or SACK repair has a finite `ep_round_until` reached by
`now`. -/
theorem epRoundCheckResets_iff (self : conn.Conn B E) (covered : Bool) :
    epRoundCheckResets self covered = true ↔
      (covered = true ∧
        self.incarnation.send_cold.ep_min_until.val ≤ self.now.val) ∨
      (self.incarnation.congestion.repair = .Sack ∧
        self.incarnation.send_cold.ep_round_until.val < seq.FAR.val ∧
        self.incarnation.send_cold.ep_round_until.val ≤ self.now.val) := by
  unfold epRoundCheckResets
  cases self.incarnation.congestion.repair <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_and, Bool.true_and, Bool.or_false, ge_iff_le] <;>
    constructor <;> intro h
  · exact Or.inl h
  · rcases h with h | ⟨habs, -⟩
    · exact h
    · cases habs
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨True.intro, h⟩
  · rcases h with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h

/-- The effect lemma of `Conn::ep_round_check`, the only proof that unfolds
`arrive.Conn.ep_round_check`. -/
theorem ep_round_check_eq (self : conn.Conn B E) (covered : Bool) :
    arrive.Conn.ep_round_check iR iM eR eM self covered =
      ok (epRoundCheck self covered) := by
  unfold arrive.Conn.ep_round_check epRoundCheck epRoundCheckResets
  cases hr : self.incarnation.congestion.repair <;>
    simp only [bind_ok, uncurry_apply_pair] <;>
    split <;> rw [← hr]

/-- When the round ends, `ep_round_check` resets `ep_seg_sent` to `0` and keeps
all other fields unchanged. -/
theorem ep_round_check_reset {self : conn.Conn B E} {covered : Bool}
    (resets : epRoundCheckResets self covered = true) :
    arrive.Conn.ep_round_check iR iM eR eM self covered =
      ok { self with incarnation := { self.incarnation with
          send_cold := { self.incarnation.send_cold with ep_seg_sent := 0#u64 } } } := by
  rw [ep_round_check_eq]
  unfold epRoundCheck
  simp only [resets, ↓reduceIte]

/-- When the round continues, `ep_round_check` leaves the connection unchanged. -/
theorem ep_round_check_keep {self : conn.Conn B E} {covered : Bool}
    (keeps : epRoundCheckResets self covered = false) :
    arrive.Conn.ep_round_check iR iM eR eM self covered = ok self := by
  rw [ep_round_check_eq]
  unfold epRoundCheck
  simp only [keeps, Bool.false_eq_true, ↓reduceIte]

end TcpEffect
