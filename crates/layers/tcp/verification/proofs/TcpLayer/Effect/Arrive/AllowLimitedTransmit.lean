import FictionetLayerTcp
import Library
import TcpLayer.Effect.Conn.Unsent

/-! # `Conn::allow_limited_transmit`, the one place proofs read it

One duplicate acknowledgment lets one segment of unsent text go before the third one
(RFC 3042). `allow_limited_transmit_eq`: the call always answers the row
`allowLimited row eceBlock`, which has one more credit when Limited Transmit is open
(`LimitedOpen`) and is unchanged otherwise. No other proof unfolds
`arrive.Conn.allow_limited_transmit`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- One more segment may go: no ECN-Echo reduces the window, fewer than two credits are
open and the send buffer holds unsent text. -/
def LimitedOpen (row : conn.Conn B E) (eceBlock : Bool) : Prop :=
  eceBlock = false ∧ row.incarnation.send_cold.limited_credit < 2#u8 ∧
    row.incarnation.send.next.val - row.incarnation.send.una.val < row.send_buffer.len.val

instance (row : conn.Conn B E) (eceBlock : Bool) : Decidable (LimitedOpen row eceBlock) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The row with one more Limited Transmit credit when `LimitedOpen` holds. -/
def allowLimited (row : conn.Conn B E) (eceBlock : Bool) : conn.Conn B E :=
  if LimitedOpen row eceBlock then
    { row with incarnation := { row.incarnation with
        cold_mask := row.incarnation.cold_mask ||| conn.COLD_LIMITED,
        send_cold := { row.incarnation.send_cold with
          limited_credit :=
            core.num.U8.saturating_add row.incarnation.send_cold.limited_credit 1#u8 } } }
  else row

/-- Only the cold mask and the credit are written. -/
theorem allowLimited_writes (row : conn.Conn B E) (eceBlock : Bool) :
    ∃ (mask credit : U8), allowLimited row eceBlock = { row with
      incarnation.cold_mask := mask, incarnation.send_cold.limited_credit := credit } := by
  unfold allowLimited
  split <;> exact ⟨_, _, rfl⟩

/-- Every other mark of the cold mask stays. -/
theorem allowLimited_mask (row : conn.Conn B E) (eceBlock : Bool) {bits : Nat}
    (apart : conn.COLD_LIMITED.val &&& bits = 0) :
    (allowLimited row eceBlock).incarnation.cold_mask.val &&& bits =
      row.incarnation.cold_mask.val &&& bits := by
  unfold allowLimited
  split
  · change (row.incarnation.cold_mask ||| conn.COLD_LIMITED).val &&& bits = _
    rw [UScalar.val_or, Nat.and_or_distrib_right, apart, Nat.or_zero]
  · rfl

/-- The effect lemma of `Conn::allow_limited_transmit`. -/
theorem allow_limited_transmit_eq
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (eceBlock : Bool) :
    arrive.Conn.allow_limited_transmit iR iM eR eM row eceBlock = ok (allowLimited row eceBlock) := by
  have unsent := unsent_val row
  have isOpen : (((¬ eceBlock) && (row.incarnation.send_cold.limited_credit < 2#u8)) &&
      (core.num.U64.saturating_sub (UScalar.cast .U64 row.send_buffer.len)
        (core.num.U64.saturating_sub row.incarnation.send.next row.incarnation.send.una) > 0#u64)) =
        true ↔ LimitedOpen row eceBlock := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, and_assoc, LimitedOpen,
      gt_iff_lt, UScalar.lt_equiv, unsent]
    exact and_congr_right' (and_congr_right' Nat.sub_pos_iff_lt)
  unfold arrive.Conn.allow_limited_transmit allowLimited
  rw [conn.Conn.unsent_eq, bind_ok]
  by_cases opened : LimitedOpen row eceBlock
  · have few : row.incarnation.send_cold.limited_credit.val < 2 := opened.2.1
    have added : row.incarnation.send_cold.limited_credit + 1#u8 =
        ok (core.num.U8.saturating_add row.incarnation.send_cold.limited_credit 1#u8) := by
      rw [Library.add_iff, core.num.U8.saturating_add_val_eq, UScalar.max_def]
      exact Nat.min_eq_right (Nat.le_trans (Nat.succ_le_of_lt few) (by decide))
    simp only [isOpen.mpr opened, opened, ↓reduceIte, added, lift, bind_ok]
  · simp only [Bool.eq_false_iff.mpr (mt isOpen.mp opened), opened, Bool.false_eq_true, ↓reduceIte]

end TcpEffect
