import FictionetLayerTcp
import TcpLayer.Effect.Conn.Constants
import Library

/-! # `Conn::invalid_ack_paced`, the one place proofs read it

`invalid_ack_paced` paces zero-length answers to unacceptable segments and
challenge ACKs to at most one per `INVALID_RATELIMIT_MS` (500 ms) per
connection incarnation. A positive `length` is never paced and leaves
`invalid_ack_at` untouched. Otherwise, when `invalid_ack_at ≤ now` and
`now - invalid_ack_at < 500`, it returns `true` without updating
`invalid_ack_at`; else it records `invalid_ack_at := now` and returns `false`.

`invalid_ack_paced_eq` is the only proof that unfolds
`conn.Conn.invalid_ack_paced`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the row is currently within the 500 ms invalid/challenge ACK pacing
window. -/
def invalidAckWithinPace (row : conn.Conn B E) : Bool :=
  decide (row.incarnation.recv_cold.invalid_ack_at.val ≤ row.now.val ∧
    row.now.val - row.incarnation.recv_cold.invalid_ack_at.val < conn.INVALID_RATELIMIT_MS.val)

/-- The result of `Conn::invalid_ack_paced` on `row` and `length`: whether the
reply is paced and the updated row. -/
def invalidAckPacedRow (row : conn.Conn B E) (length : U64) : Bool × conn.Conn B E :=
  if length > 0#u64 then
    (false, row)
  else if invalidAckWithinPace row then
    (true, row)
  else
    (false, { row with incarnation.recv_cold.invalid_ack_at := row.now })

/-- The effect lemma of `Conn::invalid_ack_paced`. -/
theorem invalid_ack_paced_eq (row : conn.Conn B E) (length : U64) :
    conn.Conn.invalid_ack_paced iR iM eR eM row length = ok (invalidAckPacedRow row length) := by
  unfold conn.Conn.invalid_ack_paced invalidAckPacedRow invalidAckWithinPace
  by_cases hpos : length > 0#u64
  · rw [ite_eq_left hpos, ite_eq_left hpos]
  · rw [ite_eq_right hpos, ite_eq_right hpos]
    by_cases hle : row.incarnation.recv_cold.invalid_ack_at ≤ row.now
    · have hleV : row.incarnation.recv_cold.invalid_ack_at.val ≤ row.now.val := hle
      rw [ite_eq_left hle]
      obtain ⟨d, hd, hdv⟩ :=
        Library.ok_of_spec (UScalar.sub_spec (x := row.now)
          (y := row.incarnation.recv_cold.invalid_ack_at) hleV)
      rw [hd, bind_ok]
      by_cases hlt : d < conn.INVALID_RATELIMIT_MS
      · have hltV : row.now.val - row.incarnation.recv_cold.invalid_ack_at.val <
            conn.INVALID_RATELIMIT_MS.val := by
          have : d.val < conn.INVALID_RATELIMIT_MS.val := hlt
          omega
        rw [ite_eq_left hlt, ite_eq_left (decide_eq_true ⟨hleV, hltV⟩)]
      · have hnlt : ¬ (row.incarnation.recv_cold.invalid_ack_at.val ≤ row.now.val ∧
            row.now.val - row.incarnation.recv_cold.invalid_ack_at.val <
              conn.INVALID_RATELIMIT_MS.val) := by
          have : ¬ d.val < conn.INVALID_RATELIMIT_MS.val := hlt
          omega
        rw [ite_eq_right hlt, ite_eq_right (by simpa [decide_eq_true_eq] using hnlt)]
    · have hnle : ¬ (row.incarnation.recv_cold.invalid_ack_at.val ≤ row.now.val ∧
          row.now.val - row.incarnation.recv_cold.invalid_ack_at.val <
            conn.INVALID_RATELIMIT_MS.val) := by
        intro ⟨h, _⟩
        exact hle h
      rw [ite_eq_right hle, ite_eq_right (by simpa [decide_eq_true_eq] using hnle)]

theorem invalidAckPacedRow_pos (row : conn.Conn B E) {length : U64} (h : length > 0#u64) :
    invalidAckPacedRow row length = (false, row) := by
  unfold invalidAckPacedRow
  rw [ite_eq_left h]

theorem invalidAckPacedRow_zero_paced (row : conn.Conn B E)
    (h : invalidAckWithinPace row = true) :
    invalidAckPacedRow row 0#u64 = (true, row) := by
  unfold invalidAckPacedRow
  simp [h]

theorem invalidAckPacedRow_zero_unpaced (row : conn.Conn B E)
    (h : invalidAckWithinPace row = false) :
    invalidAckPacedRow row 0#u64 =
      (false, { row with incarnation.recv_cold.invalid_ack_at := row.now }) := by
  unfold invalidAckPacedRow
  simp [h]

theorem invalidAckWithinPace_iff (row : conn.Conn B E) :
    invalidAckWithinPace row = true ↔
      row.incarnation.recv_cold.invalid_ack_at.val ≤ row.now.val ∧
        row.now.val - row.incarnation.recv_cold.invalid_ack_at.val < 500 := by
  unfold invalidAckWithinPace
  rw [decide_eq_true_eq, conn.INVALID_RATELIMIT_MS_val]

/-- Whether `seg` carries payload text, `<SYN>`, or `<FIN>` (positive sequence length). -/
def segHasLen (seg : arrive.Seg) : Bool :=
  decide (seg.text > 0#usize) || ((seg.flags &&& arrive.SYN) != 0#u8) ||
    ((seg.flags &&& arrive.FIN) != 0#u8)

/-- The row left by `arrive_ack_with` when an ACK is out of range (dropped):
a segment with positive length always sets `ack_owed`; a zero-length segment
checks `invalid_ack_paced 0#u64`, staying unchanged when paced and otherwise
refreshing `invalid_ack_at` and setting `ack_owed`. -/
def dropBadAckRow (row : conn.Conn B E) (seg : arrive.Seg) : conn.Conn B E :=
  if segHasLen seg then
    { row with incarnation.ack_owed := true }
  else if invalidAckWithinPace row then
    row
  else
    { row with incarnation.recv_cold.invalid_ack_at := row.now, incarnation.ack_owed := true }

theorem dropBadAckRow_frame (row : conn.Conn B E) (seg : arrive.Seg) :
    dropBadAckRow row seg =
      { row with
        incarnation.ack_owed := (dropBadAckRow row seg).incarnation.ack_owed,
        incarnation.recv_cold.invalid_ack_at :=
          (dropBadAckRow row seg).incarnation.recv_cold.invalid_ack_at } := by
  unfold dropBadAckRow
  split
  · rfl
  · split <;> rfl

theorem dropBadAckRow_ack_mono (row : conn.Conn B E) (seg : arrive.Seg)
    (h : row.incarnation.ack_owed = true) :
    (dropBadAckRow row seg).incarnation.ack_owed = true := by
  unfold dropBadAckRow
  split
  · rfl
  · split
    · exact h
    · rfl

theorem dropBadAckRow_ack_owed_of_unpaced (row : conn.Conn B E) (seg : arrive.Seg)
    (h : segHasLen seg = true ∨ invalidAckWithinPace row = false) :
    (dropBadAckRow row seg).incarnation.ack_owed = true := by
  unfold dropBadAckRow
  cases hs : segHasLen seg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hp : invalidAckWithinPace row = false := h.elim (fun e => by rw [hs] at e; cases e) id
    simp [hp]
  · simp

theorem dropBadAckRow_invalid_ack_at (row : conn.Conn B E) (seg : arrive.Seg) :
    (dropBadAckRow row seg).incarnation.recv_cold.invalid_ack_at =
      if !segHasLen seg && !invalidAckWithinPace row then row.now
      else row.incarnation.recv_cold.invalid_ack_at := by
  unfold dropBadAckRow
  cases segHasLen seg <;> cases invalidAckWithinPace row <;> rfl

/-- The row after the unacceptable-segment pacing check and optional owed ACK. -/
def oowAckRow (row : conn.Conn B E) (pacedLength : U64) : conn.Conn B E :=
  let res := invalidAckPacedRow row pacedLength
  if res.1 then res.2 else { res.2 with owes := true, incarnation.ack_owed := true }

theorem oowAckRow_frame (row : conn.Conn B E) (pacedLength : U64) :
    oowAckRow row pacedLength =
      { row with
        owes := (oowAckRow row pacedLength).owes,
        incarnation.ack_owed := (oowAckRow row pacedLength).incarnation.ack_owed,
        incarnation.recv_cold.invalid_ack_at :=
          (oowAckRow row pacedLength).incarnation.recv_cold.invalid_ack_at } := by
  unfold oowAckRow invalidAckPacedRow
  split
  · rfl
  · split <;> rfl

theorem oowAckRow_owes_mono (row : conn.Conn B E) (pacedLength : U64)
    (h : row.owes = true) :
    (oowAckRow row pacedLength).owes = true := by
  unfold oowAckRow invalidAckPacedRow
  split
  · rfl
  · split
    · exact h
    · rfl

theorem oowAckRow_ack_mono (row : conn.Conn B E) (pacedLength : U64)
    (h : row.incarnation.ack_owed = true) :
    (oowAckRow row pacedLength).incarnation.ack_owed = true := by
  unfold oowAckRow invalidAckPacedRow
  split
  · rfl
  · split
    · exact h
    · rfl

theorem oowAckRow_invalid_ack_at (row : conn.Conn B E) (pacedLength : U64) :
    (oowAckRow row pacedLength).incarnation.recv_cold.invalid_ack_at =
      if !(pacedLength > 0#u64) && !invalidAckWithinPace row then row.now
      else row.incarnation.recv_cold.invalid_ack_at := by
  unfold oowAckRow invalidAckPacedRow
  by_cases hp : pacedLength > 0#u64
  · rw [ite_eq_left hp]
    simp only [decide_eq_true hp, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · rw [ite_eq_right hp]
    simp only [decide_eq_false hp, Bool.not_false, Bool.true_and]
    cases invalidAckWithinPace row <;> rfl

end TcpEffect
