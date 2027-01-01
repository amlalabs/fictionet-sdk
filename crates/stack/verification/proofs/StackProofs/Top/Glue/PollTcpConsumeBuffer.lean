import TcpLayer.Effect.User.Consume
import TcpLayer.Effect.User.ConsumeCold
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec

/-! # What a consumed row holds unread -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open TcpLayerTopInv (RingWf)
open TcpLayerTopDataRing (ring_consume_spec ring_clear_spec ringBytes ringSlice_length)

set_option autoImplicit false

namespace StackGlue.Poll

variable {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- After `count` octets the row holds the rest, in order. -/
theorem consume_recv_buffer (law : PoolProofs.Lawful bR bM) {row next : conn.Conn B E} {count : Usize}
    (wf : RingWf law row.recv_buffer) (run : user.Conn.consume bR bM eR eM row count = ok next) :
    RingWf law next.recv_buffer ∧
      next.recv_buffer.len.val = row.recv_buffer.len.val - min count.val row.recv_buffer.len.val ∧
      ringBytes law next.recv_buffer =
        (ringBytes law row.recv_buffer).drop (min count.val row.recv_buffer.len.val) := by
  cases (TcpEffect.conn_consume_effect _ _ _ _ _ _ _).mp run with
  | @consumed trimmed remembered _ offered capacity trim remember _ _ update =>
    have same1 : remembered.recv_buffer = trimmed := by
      unfold TcpEffect.consumeRemember at remember
      obtain ⟨_, _, remember⟩ := Library.bind_ok_inv remember
      split at remember
      · cases (TcpEffect.consume_cold_effect _ _ _ _ _ _).mp remember with
        | past _ _ _ refresh =>
          obtain ⟨_, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM _
          obtain rfl := Library.ok_inj (refreshed.symm.trans refresh)
          rfl
        | before _ _ _ => rfl
      · cases Library.ok_inj remember; rfl
    have same2 : next.recv_buffer = remembered.recv_buffer := by
      unfold TcpEffect.consumeWindowUpdate at update
      obtain ⟨⟨_, _⟩, _, update⟩ := Library.bind_ok_inv update
      simp only [Std.uncurry_apply_pair] at update
      repeat' first
        | (cases Library.ok_inj update; rfl)
        | split at update
        | (obtain ⟨_, _, update⟩ := Library.bind_ok_inv update)
    rw [same2, same1]
    unfold TcpEffect.consumeTrim at trim
    split at trim
    · rename_i all
      simp only [Bool.and_eq_true, decide_eq_true_eq] at all
      have over : row.recv_buffer.len.val ≤ count.val := all.1
      obtain ⟨_, clear, _, _, none_, wf', empty⟩ := ring_clear_spec law row.recv_buffer wf
      obtain rfl := Library.ok_inj (clear.symm.trans trim)
      have size : (ringBytes law row.recv_buffer).length = row.recv_buffer.len.val := by
        by_cases cap : 0 < (law.view row.recv_buffer.storage).length
        · exact ringSlice_length _ _ _ cap
        · have := wf.sized.2.2.2 (wf.stored.symm.trans (Nat.eq_zero_of_not_pos cap))
          simp [ringBytes, TcpLayerTopDataRing.ringSlice, this.2]
      refine ⟨wf', by rw [none_]; change 0 = _; omega, ?_⟩
      rw [empty, List.drop_eq_nil_of_le (by omega)]
    · obtain ⟨_, consumed, _, wf', len, _, bytes⟩ := ring_consume_spec law row.recv_buffer count wf
      obtain rfl := Library.ok_inj (consumed.symm.trans trim)
      exact ⟨wf', len, bytes⟩

end StackGlue.Poll
