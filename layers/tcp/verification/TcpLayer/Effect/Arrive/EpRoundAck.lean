import FictionetLayerTcp.Groups.arrive_Conn_ep_round_ack

/-! # `Conn::ep_round_ack`, the one place proofs read it

`Conn::ep_round_ack self ack` runs `Conn::ep_round_check` with `covered` set
when `ack > ep_last_seq` (the ACK moves SND.UNA past the round's last segment).
When the ACK covers `ep_last_seq` at or after `ep_min_until`, or when SACK
repair is active with a finite `ep_round_until` reached by `now`, the round
ends and `ep_seg_sent` is reset to `0`; otherwise the connection is unchanged.

`ep_round_ack_eq` is the effect lemma and the only proof that unfolds
`arrive.Conn.ep_round_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether `ep_round_ack` ends the round and resets `ep_seg_sent`: either the
ACK passes `ep_last_seq` at or after `ep_min_until`, or SACK repair is active
with a finite `ep_round_until` reached by `now`. -/
def epRoundAckResets (self : conn.Conn B E) (ack : U64) : Bool :=
  ((ack > self.incarnation.send_cold.ep_last_seq) &&
    (self.now >= self.incarnation.send_cold.ep_min_until)) ||
  (((match self.incarnation.congestion.repair with
    | .Partial => false
    | .Sack => true) &&
    (self.incarnation.send_cold.ep_round_until < seq.FAR)) &&
    (self.now >= self.incarnation.send_cold.ep_round_until))

/-- The connection after `ep_round_ack`: only `ep_seg_sent` can change, to `0`
when the round ends. -/
def epRoundAck (self : conn.Conn B E) (ack : U64) : conn.Conn B E :=
  if epRoundAckResets self ack then
    { self with incarnation := { self.incarnation with
        send_cold := { self.incarnation.send_cold with ep_seg_sent := 0#u64 } } }
  else self

/-- `epRoundAckResets` holds exactly when the ACK covers `ep_last_seq` at or
after `ep_min_until`, or SACK repair has a finite `ep_round_until` reached by
`now`. -/
theorem epRoundAckResets_iff (self : conn.Conn B E) (ack : U64) :
    epRoundAckResets self ack = true ↔
      (self.incarnation.send_cold.ep_last_seq.val < ack.val ∧
        self.incarnation.send_cold.ep_min_until.val ≤ self.now.val) ∨
      (self.incarnation.congestion.repair = .Sack ∧
        self.incarnation.send_cold.ep_round_until.val < seq.FAR.val ∧
        self.incarnation.send_cold.ep_round_until.val ≤ self.now.val) := by
  unfold epRoundAckResets
  cases self.incarnation.congestion.repair <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_and, Bool.true_and, Bool.or_false, gt_iff_lt, ge_iff_le] <;>
    constructor <;> intro h
  · exact Or.inl h
  · rcases h with h | ⟨habs, -⟩
    · exact h
    · cases habs
  · rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨trivial, h⟩
  · rcases h with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h

/-- `ep_round_ack` is `ep_round_check` with `covered` given by
`ack > ep_last_seq`. -/
theorem ep_round_ack_check_eq (self : conn.Conn B E) (ack : U64) :
    arrive.Conn.ep_round_ack iR iM eR eM self ack =
      arrive.Conn.ep_round_check iR iM eR eM self
        (ack > self.incarnation.send_cold.ep_last_seq) := by
  unfold arrive.Conn.ep_round_ack
  rfl

/-- The effect lemma of `Conn::ep_round_ack`. -/
theorem ep_round_ack_eq (self : conn.Conn B E) (ack : U64) :
    arrive.Conn.ep_round_ack iR iM eR eM self ack = ok (epRoundAck self ack) := by
  unfold arrive.Conn.ep_round_ack arrive.Conn.ep_round_check epRoundAck epRoundAckResets
  cases hr : self.incarnation.congestion.repair <;>
    simp only [bind_ok, uncurry_apply_pair] <;>
    split <;> rw [← hr]

/-- When the round ends, `ep_round_ack` resets `ep_seg_sent` to `0` and keeps
all other fields unchanged. -/
theorem ep_round_ack_reset {self : conn.Conn B E} {ack : U64}
    (resets : epRoundAckResets self ack = true) :
    arrive.Conn.ep_round_ack iR iM eR eM self ack =
      ok { self with incarnation := { self.incarnation with
          send_cold := { self.incarnation.send_cold with ep_seg_sent := 0#u64 } } } := by
  rw [ep_round_ack_eq]
  unfold epRoundAck
  simp only [resets, ↓reduceIte]

/-- When the round continues, `ep_round_ack` leaves the connection unchanged. -/
theorem ep_round_ack_keep {self : conn.Conn B E} {ack : U64}
    (keeps : epRoundAckResets self ack = false) :
    arrive.Conn.ep_round_ack iR iM eR eM self ack = ok self := by
  rw [ep_round_ack_eq]
  unfold epRoundAck
  simp only [keeps, Bool.false_eq_true, ↓reduceIte]

end TcpEffect
