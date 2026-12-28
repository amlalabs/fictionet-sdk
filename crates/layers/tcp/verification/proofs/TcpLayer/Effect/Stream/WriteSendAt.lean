import FictionetLayerTcp.Groups.stream_Tcp_write_send_at
import Library
import TcpLayer.Effect.Output.TextUntimed
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TcpErrorOf
import TcpLayer.Effect.User.SendRefusal
import TcpLayer.Effect.User.SendWrittenUrgent

/-! # `Tcp::write_send_at`, the one place proofs read it

It refuses as the SEND of the host does, a released row as no connection, and leaves the table as it was. Else
it writes the octets that fit in the row's send buffer (`Ring::write`), and if there were any the row owes a segment,
the host's clock is at the time of the call, and the host notes text that no timer runs for (`textUntimed`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerStepClock

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) (place : Usize)
  (data : Slice U8) {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}

/-- No row at the place. -/
theorem write_send_at_vacant
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows place = ok (none, back)) :
    stream.Tcp.write_send_at mem s now place data =
      ok (.Err .ConnectionDoesNotExist, { s with rows := back none }) := by
  simp only [stream.Tcp.write_send_at, select, bind_ok, uncurry_apply_pair]

/-- The application released the row. -/
theorem write_send_at_released
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows place = ok (some row, back))
    (released : row.orphaned = true) :
    stream.Tcp.write_send_at mem s now place data =
      ok (.Err .ConnectionDoesNotExist, { s with rows := back (some row) }) := by
  simp only [stream.Tcp.write_send_at, select, bind_ok, uncurry_apply_pair, released, ↓reduceIte]

/-- The row refuses a SEND. -/
theorem write_send_at_refused
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows place = ok (some row, back))
    (owned : row.orphaned = false) {e : user.CallError} (refusal : sendRefusal row = some e)
    {te : fictionet_interface_streams.tcp.TcpError} (told : tcp_error_of e = ok te) :
    stream.Tcp.write_send_at mem s now place data = ok (.Err te, { s with rows := back (some row) }) := by
  simp only [stream.Tcp.write_send_at, select, bind_ok, uncurry_apply_pair, owned, Bool.false_eq_true, ↓reduceIte,
    send_refusal_eq, refusal, told]

/-- The sequence numbers of the connection are used up. -/
theorem write_send_at_past
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows place = ok (some row, back))
    (owned : row.orphaned = false) (accepts : sendRefusal row = none)
    (past : user.Conn.send_past_limit mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok true) :
    stream.Tcp.write_send_at mem s now place data =
      ok (.Err .InsufficientResources, { s with rows := back (some row) }) := by
  simp only [stream.Tcp.write_send_at, select, bind_ok, uncurry_apply_pair, owned, Bool.false_eq_true, ↓reduceIte,
    send_refusal_eq, accepts, past]

/-- The octets that fit are taken, at `now`. With none taken the clock stays, as at the time 0. -/
theorem write_send_at_taken
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows place = ok (some row, back))
    (owned : row.orphaned = false) (accepts : sendRefusal row = none)
    (within : user.Conn.send_past_limit mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    {count : Usize} {held : ring.Ring Bf}
    (wrote : ring.Ring.write mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      row.send_buffer data = ok (count, held)) :
    stream.Tcp.write_send_at mem s now place data =
      ok (.Ok count, { s with
        text_untimed :=
          if count.val = 0 then s.text_untimed else s.text_untimed || textUntimed (plainRow row count held)
        clock := effNow s (if count.val = 0 then 0#u64 else now)
        rows := back (some (plainRow row count held)) }) := by
  simp only [stream.Tcp.write_send_at, select, bind_ok, uncurry_apply_pair, owned, Bool.false_eq_true, ↓reduceIte,
    send_refusal_eq, accepts, within, wrote]
  by_cases some_ : count > 0#usize
  · have : count.val ≠ 0 := Nat.ne_of_gt some_
    simp only [some_, ↓reduceIte, text_held_eq, plainRow, sendOwes, decide_true, Bool.true_and, Bool.or_true, owned, text_untimed_eq,
      step_clock_eq, bind_ok, uncurry_apply_pair, stepped_eq, this, effNow]
  · have : count.val = 0 := Nat.eq_zero_of_not_pos some_
    simp only [some_, ↓reduceIte, plainRow, rearmedIf, sendOwes, decide_false, Bool.false_and, Bool.false_eq_true, Bool.or_false, owned, this,
      effNow_of_le s 0#u64 (Nat.zero_le _)]

/-- The device MTU is not read: at another one the call answers the same, and leaves that MTU as it was. -/
theorem write_send_at_any_mtu {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {place : Usize} {data : Slice U8}
    {answer : core.result.Result Usize fictionet_interface_streams.tcp.TcpError}
    (ran : stream.Tcp.write_send_at mem s now place data = ok (answer, s')) (mtu : U32) :
    stream.Tcp.write_send_at mem { s with device_mtu := mtu } now place data =
      ok (answer, { s' with device_mtu := mtu }) := by
  unfold stream.Tcp.write_send_at at ran ⊢
  obtain ⟨⟨found, back⟩, place, ran⟩ := Library.bind_ok_inv ran
  simp only [place, bind_ok, uncurry_apply_pair] at ran ⊢
  cases found with
  | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; rfl
  | some row =>
    dsimp only at ran ⊢
    split at ran
    · next gone => rw [ite_eq_left gone]; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; rfl
    · next held =>
      rw [ite_eq_right held]
      obtain ⟨refusal, read, ran⟩ := Library.bind_ok_inv ran
      rw [read, bind_ok]
      cases refusal with
      | some e =>
        dsimp only at ran ⊢
        obtain ⟨told, said, ran⟩ := Library.bind_ok_inv ran
        rw [said, bind_ok]
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; rfl
      | none =>
        dsimp only at ran ⊢
        obtain ⟨past, limit, ran⟩ := Library.bind_ok_inv ran
        rw [limit, bind_ok]
        split at ran
        · next over => rw [ite_eq_left over]; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; rfl
        · next within =>
          rw [ite_eq_right within]
          obtain ⟨⟨count, ring⟩, wrote, ran⟩ := Library.bind_ok_inv ran
          simp only [wrote, bind_ok, uncurry_apply_pair] at ran ⊢
          split at ran
          · next more =>
            rw [ite_eq_left more]
            simp only [text_held_eq, text_untimed_eq, step_clock_eq, stepped_eq, bind_ok, uncurry_apply_pair] at ran ⊢
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; rfl
          · next none_ => rw [ite_eq_right none_]; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; rfl

end TcpEffect
