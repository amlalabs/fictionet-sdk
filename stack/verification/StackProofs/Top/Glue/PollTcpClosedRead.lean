import StackProofs.Top.Glue.PollTcpReadInPlace
import StackProofs.Top.Glue.PollTcpRowReads
import TcpLayer.Lemmas.Data.User.Closed.Slot
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import StackProofs.Top.Glue.PollTcpRingWrites

/-! # A read of a CLOSED row runs

A row whose connection has closed keeps the octets it received in order. `read_recv_at` takes them
with no premise but that the buffer is well formed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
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
      buffer.len.val = row.recv_buffer.len.val - min count.val row.recv_buffer.len.val := by
  obtain ⟨buffer, trim, ring, len⟩ : ∃ buffer, (if (decide (count ≥ row.recv_buffer.len) &&
        decide (row.early.len = 0#usize)) = true then ring.Ring.clear bR bM row.recv_buffer
      else ring.Ring.consume bR bM row.recv_buffer count) = ok buffer ∧ RingWf law buffer ∧
      buffer.len.val = row.recv_buffer.len.val - min count.val row.recv_buffer.len.val := by
    split
    · rename_i all
      simp only [Bool.and_eq_true, decide_eq_true_eq] at all
      have over : row.recv_buffer.len.val ≤ count.val := all.1
      obtain ⟨buffer, run, _, _, zero, ring, _⟩ := TcpLayerTopDataRing.ring_clear_spec law row.recv_buffer wf
      exact ⟨buffer, run, ring, by rw [zero, Nat.min_eq_right over, Nat.sub_self]; rfl⟩
    · obtain ⟨buffer, run, _, ring, len, _⟩ := TcpLayerTopDataRing.ring_consume_spec law row.recv_buffer count wf
      exact ⟨buffer, run, ring, len⟩
  have small : buffer.len.val ≤ Usize.max / 2 := by
    have := wf.1
    have := wf.2.1
    omega
  obtain ⟨next, cold, shape, _⟩ := TcpLayerTopDataUser.user_consume_cold_spec bR bM eR eM { row with recv_buffer := buffer } small
  unfold user.Conn.consume_nonempty
  rw [trim, Std.bind_ok, show lift (row.incarnation.cold_mask &&& conn.COLD_RX) = ok _ from rfl, Std.bind_ok]
  split
  · rw [cold, Std.bind_ok, show next.incarnation.state = .Closed by rw [shape]; exact closed]
    refine ⟨buffer, next.incarnation.recv_cold, next.incarnation.cold_mask, ?_, ring, len⟩
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [shape, ← closed]
    rfl
  · rw [Std.bind_ok, closed]
    refine ⟨buffer, row.incarnation.recv_cold, row.incarnation.cold_mask, ?_, ring, len⟩
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    rw [← closed]
    rfl

end Consume

variable {mem : memory.Memory M B G C O}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The native read of a CLOSED row with unread octets, into a buffer with room. -/
theorem tcp_read_recv_at_closed (law : RowsLawful rowOps)
    (buffers : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    {host : Tcp M B G C O} {at_ : Usize} {row : conn.Conn B G} {back : Option (conn.Conn B G) → C} {out : Slice U8}
    (place : layer.Rows.row_mut rowOps host.rows at_ = ok (some row, back)) (owned : row.orphaned = false)
    (closed : row.incarnation.state = .Closed) (wf : RingWf buffers row.recv_buffer)
    (unread : 0 < row.recv_buffer.len.val) (room : 0 < out.length) :
    ∃ count buffer cold mask written,
      stream.Tcp.read_recv_at mem host at_ out =
        ok (.Ok (count, row.owes), { host with rows := back (some (closedRead row row.now buffer cold mask)) }, written) ∧
      count.val = min out.length row.recv_buffer.len.val ∧ RingWf buffers buffer ∧
      buffer.len.val = row.recv_buffer.len.val - count.val ∧
      written.val = (ringBytes buffers row.recv_buffer).take count.val ++ out.val.drop count.val := by
  obtain ⟨first, second, front, octets⟩ := ring_front_spec buffers row.recv_buffer wf
  have ready : stream.ready_of mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (first, second) := front
  have cap : 0 < (buffers.view row.recv_buffer.storage).length := by have := wf.2.1; omega
  have total : first.length + second.length = row.recv_buffer.len.val := by
    have size := congrArg List.length octets
    rw [List.length_append, ringBytes, ringSlice_length _ _ _ cap] at size
    exact size
  suffices runs : ∃ answer, stream.Tcp.read_recv_at mem host at_ out = ok answer by
    obtain ⟨⟨said, next, written⟩, run⟩ := runs
    have read := rowsLawful_row_of_row_mut law place
    have outcome := tcp_read_recv_at_outcome law buffers
      (fun found there => by obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans read)); exact wf) run
    cases outcome with
    | took found row1 back' first' second' _ count place' _ ready' counted some_ bytes consumed =>
      obtain ⟨sameRow, rfl⟩ := Library.ok_pair_inj (place.symm.trans place')
      cases sameRow
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ready.symm.trans ready')
      have held : count.val ≤ row.recv_buffer.len.val := by omega
      obtain ⟨buffer, cold, mask, native, ring, len⟩ := consume_nonempty_closed
        (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst) (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
        buffers (count := count) closed wf
      cases Library.ok_inj ((user_conn_consume_eq_nonempty buffers some_ held native).symm.trans consumed)
      exact ⟨count, buffer, cold, mask, written, run, counted, ring, by rw [len, Nat.min_eq_left held], by rw [bytes, octets]⟩
    | kept rows answer same nothing =>
      cases nothing with
      | absent gone => have := gone row read; rw [owned] at this; cases this
      | noRoom _ _ _ none_ => omega
      | empty found there none_ _ _ =>
        obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans read))
        rw [none_] at unread; exact absurd unread (lt_irrefl 0)
  unfold stream.Tcp.read_recv_at
  rw [place, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  have outSome : core.slice.Slice.is_empty out = ok false := by
    unfold core.slice.Slice.is_empty
    exact congrArg ok (decide_eq_false (by omega))
  have some_ : row.recv_buffer.len > 0#usize := unread
  rw [owned, outSome, Std.bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, some_, decide_true, not_false_eq_true, Bool.and_self]
  rw [ready, Std.bind_ok, Std.uncurry_apply_pair]
  obtain ⟨taken, out1, copy1, takenVal, out1Val⟩ := observed_copy_prefix out first
  rw [show stream.copy_prefix out first = ok (taken, out1) from copy1, Std.bind_ok, Std.uncurry_apply_pair]
  obtain ⟨none2, empty2, none2Is⟩ : ∃ b, core.slice.Slice.is_empty second = ok b ∧ b = decide (second.length = 0) :=
    ⟨_, rfl, rfl⟩
  rw [empty2, Std.bind_ok]
  obtain ⟨both, _, runs, countVal, _⟩ := observed_copy_runs first second out
  unfold sockets.tcp_calls.copy_runs at runs
  rw [copy1, Std.bind_ok, Std.uncurry_apply_pair, empty2, Std.bind_ok] at runs
  have size : (Slice.len first).val = first.length := Slice.len_val first
  have size1 : (Slice.len out1).val = out1.length := Slice.len_val out1
  have out1Len : out1.length = out.length := by
    have := congrArg List.length out1Val
    rw [List.length_append, List.length_take, List.length_drop] at this
    change out1.length = _ at this
    have : first.val.length = first.length := rfl
    have : out.val.length = out.length := rfl
    omega
  suffices copied : ∃ (written : Slice U8) (count : Usize), (if ((decide (taken = Slice.len first)) &&
      (decide (taken < Slice.len out1))) && (decide (¬ none2 = true)) then (do
        let (s, index_mut_back) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := taken }
        let (i2, s1) ← stream.copy_prefix s second
        let count1 ← taken + i2
        let out3 := index_mut_back s1
        ok (out3, count1)) else ok (out1, taken)) = ok (written, count) ∧
      0 < count.val ∧ count.val ≤ row.recv_buffer.len.val by
    obtain ⟨written, count, copied, some_, held⟩ := copied
    obtain ⟨_, _, _, native, _⟩ := consume_nonempty_closed
      (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst) (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
      buffers (count := count) closed wf
    rw [copied, Std.bind_ok, Std.uncurry_apply_pair, native, Std.bind_ok]
    exact ⟨_, rfl⟩
  split
  · rename_i more
    simp only [Bool.and_eq_true, decide_eq_true_eq] at more
    have less : taken.val < (Slice.len out1).val := more.1.2
    rw [ite_eq_right (by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
      exact ⟨fun over => absurd less (Nat.not_lt.mpr over), more.2⟩)] at runs
    have firstAll : taken.val = first.length := by rw [more.1.1]; exact size
    have secondSome : second.length ≠ 0 := by simpa [none2Is] using more.2
    obtain ⟨⟨window', back1⟩, cut, runs⟩ := Library.bind_ok_inv runs
    simp only [Std.uncurry_apply_pair] at runs
    obtain ⟨⟨more_, part⟩, copy2, runs⟩ := Library.bind_ok_inv runs
    simp only [Std.uncurry_apply_pair] at runs
    obtain ⟨sum, added, runs⟩ := Library.bind_ok_inv runs
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj runs
    refine ⟨back1 part, sum, ?_, by rw [countVal]; omega, by rw [countVal]; omega⟩
    rw [cut, Std.bind_ok, Std.uncurry_apply_pair, show stream.copy_prefix window' second = ok (more_, part) from copy2,
      Std.bind_ok, Std.uncurry_apply_pair, added, Std.bind_ok]
  · rename_i done
    refine ⟨out1, taken, rfl, ?_, by omega⟩
    by_contra none_
    refine done ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨UScalar.eq_of_val_eq (by omega), show taken.val < (Slice.len out1).val by omega⟩, ?_⟩
    rw [none2Is, decide_eq_true_eq]
    omega

#print axioms consume_nonempty_closed
#print axioms tcp_read_recv_at_closed

end StackGlue.Poll
