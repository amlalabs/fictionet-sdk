import StackProofs.Top.Glue.PollTcpReadInPlace
import StackProofs.Top.Glue.PollTcpRowReads
import TcpLayer.Lemmas.Data.User.Closed.Slot
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import StackProofs.Top.Glue.PollTcpRingWrites

/-! # A read of a CLOSED row runs

A row whose connection has closed keeps the octets it received in order. `read_recv_at` takes them
with no premise but that the buffer is well formed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open TcpLayerTopDataUserClosed (closedRead)
open Machines.Storage TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll

variable {M B G C O : Type}

section Consume

variable {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef G (Slice assemble.Run)} {eM : core.convert.AsMut G (Slice assemble.Run)}

theorem consume_nonempty_closed (law : PoolProofs.Lawful bR bM) {row : conn.Conn B G} {count : Usize}
    (closed : row.incarnation.state = .Closed) (wf : RingWf law row.recv_buffer) :
    ∃ buffer cold mask, user.Conn.consume_nonempty bR bM eR eM row count =
        ok (closedRead row row.now buffer cold mask) ∧ RingWf law buffer ∧
      buffer.len.val = row.recv_buffer.len.val - min count.val row.recv_buffer.len.val ∧
      buffer.storage = row.recv_buffer.storage := by
  obtain ⟨buffer, trim, ring, len, stored⟩ : ∃ buffer, (if (decide (count ≥ row.recv_buffer.len) &&
        decide (row.early.len = 0#usize)) = true then ring.Ring.clear bR bM row.recv_buffer
      else ring.Ring.consume bR bM row.recv_buffer count) = ok buffer ∧ RingWf law buffer ∧
      buffer.len.val = row.recv_buffer.len.val - min count.val row.recv_buffer.len.val ∧
      buffer.storage = row.recv_buffer.storage := by
    split
    · rename_i all
      simp only [Bool.and_eq_true, decide_eq_true_eq] at all
      have over : row.recv_buffer.len.val ≤ count.val := all.1
      obtain ⟨buffer, run, stored, _, zero, ring, _⟩ := TcpLayerTopDataRing.ring_clear_spec law row.recv_buffer wf
      exact ⟨buffer, run, ring, by rw [zero, Nat.min_eq_right over, Nat.sub_self]; rfl, stored⟩
    · obtain ⟨buffer, run, stored, ring, len, _⟩ := TcpLayerTopDataRing.ring_consume_spec law row.recv_buffer count wf
      exact ⟨buffer, run, ring, len, stored⟩
  have small : buffer.len.val ≤ Usize.max / 2 := by
    have := wf.sized.1
    have := wf.sized.2.1
    omega
  obtain ⟨next, cold, shape, _⟩ := TcpLayerTopDataUser.user_consume_cold_spec bR bM eR eM { row with recv_buffer := buffer } small
  unfold user.Conn.consume_nonempty
  rw [trim, Std.bind_ok, show lift (row.incarnation.cold_mask &&& conn.COLD_RX) = ok _ from rfl, Std.bind_ok]
  split
  · rw [cold, Std.bind_ok, show next.incarnation.state = .Closed by rw [shape]; exact closed]
    refine ⟨buffer, next.incarnation.recv_cold, next.incarnation.cold_mask, ?_, ring, len, stored⟩
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [shape, ← closed]
    rfl
  · rw [Std.bind_ok, closed]
    refine ⟨buffer, row.incarnation.recv_cold, row.incarnation.cold_mask, ?_, ring, len, stored⟩
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [← closed]
    rfl

end Consume

variable {mem : memory.Memory M B G C O}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The native read of a CLOSED row with unread octets, into a buffer with room. -/
theorem tcp_read_recv_at_closed
    (buffers : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    {host : Tcp M B G C O} (now : U64) {at_ : Usize} {row : conn.Conn B G}
    {back : Option (conn.Conn B G) → C} {out : Slice U8}
    (place : layer.Rows.row_mut rowOps host.rows at_ = ok (some row, back)) (owned : row.orphaned = false)
    (closed : row.incarnation.state = .Closed) (wf : RingWf buffers row.recv_buffer)
    (unread : 0 < row.recv_buffer.len.val) (room : 0 < out.length) :
    ∃ count buffer cold mask written,
      stream.Tcp.read_recv_at mem host now at_ out =
        ok (.Ok (count, row.owes),
          { host with
            clock := TcpLayerStepClock.effNow host now
            rows := back (some (closedRead row row.now buffer cold mask)) }, written) ∧
      count.val = min out.length row.recv_buffer.len.val ∧ RingWf buffers buffer ∧
      buffer.len.val = row.recv_buffer.len.val - count.val ∧ buffer.storage = row.recv_buffer.storage ∧
      written.val = (ringBytes buffers row.recv_buffer).take count.val ++ out.val.drop count.val := by
  obtain ⟨first, second, count, written, ready, counted, bytes, reads⟩ :=
    TcpTop.read_recv_at_ready buffers place owned wf unread room
  obtain ⟨_, _, front, octets⟩ := ring_front_spec buffers row.recv_buffer wf
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((show _ = ok _ from front).symm.trans ready)
  have held : count.val ≤ row.recv_buffer.len.val := by omega
  obtain ⟨buffer, cold, mask, native, ring, len, stored⟩ := consume_nonempty_closed
    (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst) (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
    buffers (count := count) closed wf
  refine ⟨count, buffer, cold, mask, written, ?_, counted, ring, by rw [len, Nat.min_eq_left held], stored, by rw [bytes, octets]⟩
  rw [reads, native, Std.bind_ok]
  rfl

#print axioms consume_nonempty_closed
#print axioms tcp_read_recv_at_closed

end StackGlue.Poll
