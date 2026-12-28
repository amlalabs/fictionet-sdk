import TcpLayer.Effect.Output.TsByteRoom
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Sub0

/-! # A millisecond with no octet left for Timestamps

With Timestamps on, a millisecond has room for 2^31 - 1 octets (`ts_byte_room`, output.rs). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type}

/-- Timestamps are on and this millisecond has no octet left. -/
def StampSpent (row : conn.Conn B E) : Prop := TcpEffect.TsByteRoomRun row 0#u64

/-- Frame: the clock, the terms agreed and the count of this millisecond decide it. -/
theorem StampSpent.of_same {before after : conn.Conn B E} (spent : StampSpent before)
    (now : after.now = before.now) (stamps : after.incarnation.agreed.stamps = before.incarnation.agreed.stamps)
    (octets : after.incarnation.send_cold.ts_bytes = before.incarnation.send_cold.ts_bytes)
    (at_ : after.incarnation.send_cold.ts_bytes_at = before.incarnation.send_cold.ts_bytes_at) :
    StampSpent after := by
  have used : TcpEffect.tsByteUsed after = TcpEffect.tsByteUsed before := by
    unfold TcpEffect.tsByteUsed; rw [now, octets, at_]
  unfold StampSpent at *
  generalize value : (0#u64 : U64) = out at *
  cases spent with
  | stamps_off off => exact .stamps_off (stamps.trans off)
  | stamps_on on left_ => exact .stamps_on (stamps.trans on) (by rw [used]; exact left_)

/-- What it says of the row: Timestamps are on, the clock has not passed the millisecond counted, and the count
is at its limit. -/
theorem StampSpent.full {row : conn.Conn B E} (spent : StampSpent row) :
    row.incarnation.agreed.stamps = .On ∧
      row.now.val ≤ row.incarnation.send_cold.ts_bytes_at.val ∧
      2147483647 ≤ row.incarnation.send_cold.ts_bytes.val := by
  unfold StampSpent at spent
  generalize value : (0#u64 : U64) = out at spent
  have zero : out.val = 0 := by rw [← value]; rfl
  cases spent with
  | stamps_off _ => rw [seq.FAR_val] at zero; omega
  | stamps_on on left_ =>
    have left_ := TcpEffect.sub0_val left_
    have limit : (2147483647#u64 : U64).val = 2147483647 := rfl
    unfold TcpEffect.tsByteUsed at left_
    split at left_
    · have none_ : (0#u64 : U64).val = 0 := rfl
      omega
    · rename_i before
      have count : (UScalar.cast .U64 row.incarnation.send_cold.ts_bytes).val =
          row.incarnation.send_cold.ts_bytes.val := UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide)
      exact ⟨on, Nat.le_of_not_lt before, by omega⟩

/-- A new millisecond has room for 2^31 - 1 octets. -/
theorem room_of_new {row : conn.Conn B E} {room : U64} (new : row.incarnation.send_cold.ts_bytes_at.val < row.now.val)
    (run : TcpEffect.TsByteRoomRun row room) : 2147483647 ≤ room.val := by
  cases run with
  | stamps_off _ => rw [seq.FAR_val]; decide
  | stamps_on _ left_ =>
    have used : TcpEffect.tsByteUsed row = 0#u64 := ite_eq_left (show _ < _ from new)
    rw [used] at left_
    have value := TcpEffect.sub0_val left_
    have limit : (2147483647#u64 : U64).val = 2147483647 := rfl
    have none_ : (0#u64 : U64).val = 0 := rfl
    omega

end TcpLayerTopTimersPlan

