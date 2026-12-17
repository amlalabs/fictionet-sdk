import StackProofs.Top.Glue.PollReturnsTcpReads
import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import TcpLayer.Lemmas.Data.Recv.CallReceiveRecords
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Top.Join.RowsKept

/-! # `consume` and `recv_slice` of a TCP socket return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv (RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

/-- `consume_nonempty` runs where `consume` runs, for a count from one to the unread octets. -/
theorem user_conn_nonempty_of_consume {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row row1 : conn.Conn B E} {count : Usize}
    (some_ : 0 < count.val) (held : count.val ≤ row.recv_buffer.len.val)
    (ran : user.Conn.consume bR bM eR eM row count = ok row1) :
    ∃ row2, user.Conn.consume_nonempty bR bM eR eM row count = ok row2 := by
  unfold user.Conn.consume at ran
  unfold user.Conn.consume_nonempty
  have takes : (if count < row.recv_buffer.len then ok count else ok row.recv_buffer.len) = ok count := by
    by_cases less : count < row.recv_buffer.len
    · rw [ite_eq_left less]
    · rw [ite_eq_right less, show row.recv_buffer.len = count from UScalar.eq_of_val_eq (by
        have : ¬ count.val < row.recv_buffer.len.val := less
        omega)]
  rw [takes, Std.bind_ok] at ran
  obtain ⟨ring, rings, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨cold, colds, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨self1, selfs, ran⟩ := Library.bind_ok_inv ran
  rw [rings, Std.bind_ok, colds, Std.bind_ok, selfs, Std.bind_ok]
  have whole : ∀ state, self1.incarnation.state = state →
      ({ self1 with incarnation := { self1.incarnation with state } } : conn.Conn B E) = self1 := by
    intro _ same; rw [← same]
  obtain ⟨window, windows, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨capacity, capacities, ran⟩ := Library.bind_ok_inv ran
  simp only [lift, Std.bind_ok] at ran
  have positive : count > 0#usize := some_
  cases state : self1.incarnation.state <;> rw [state] at ran <;>
    simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, positive, whole _ state] at ran ⊢
  case Established | FinWait1 | FinWait2 =>
    obtain ⟨twice, doubles, ran⟩ := Library.bind_ok_inv ran
    rw [windows, Std.bind_ok, capacities, Std.bind_ok]
    simp only [lift, Std.bind_ok, doubles]
    split at ran
    · rename_i less
      rw [ite_eq_left less]
      unfold user.Conn.consume_window_update
      obtain ⟨next, nexts, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨shifted, shifts, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨least, leasts, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨scaled, scales, _⟩ := Library.bind_ok_inv ran
      rw [nexts, Std.bind_ok, shifts, Std.bind_ok, leasts, Std.bind_ok, scales, Std.bind_ok]
      split <;> exact ⟨_, rfl⟩
    · rename_i more
      rw [ite_eq_right more]
      exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {one : p.TcpTable}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

private theorem TcpTableLive.consumes (live : TcpTableLive p m one) {at_ : Usize} {row : conn.Conn p.B p.G}
    (read : layer.Rows.row (TcpMem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst one.host.rows at_ = ok (some row))
    {count : Usize} (some_ : 0 < count.val) (held : count.val ≤ row.recv_buffer.len.val) :
    ∃ row1, user.Conn.consume_nonempty (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst
      (TcpMem).coreconvertAsMutSelf_BufferSliceU8Inst (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst
      (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst row count = ok row1 := by
  obtain ⟨n, counted⟩ := live.count
  obtain ⟨_, _, _, _, top, _⟩ := live
  obtain ⟨_, _, rows, _, _⟩ := top.witness
  obtain ⟨ring, window, open_⟩ := TcpLayerTopDataRecv.receive_row rows.1
    (TcpLayerTopJoin.slotSome_of_read p.storage.tcpLayer ⟨n, counted⟩ read)
  obtain ⟨_, ran, _⟩ := TcpLayerTopDataUser.user_consume_spec (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst
    (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst (bufLaw p.storage.tcpLayer) row count ring window
    (fun state => (open_ state).1) (fun state => (open_ state).2)
  exact user_conn_nonempty_of_consume some_ held ran

private theorem is_empty_eq (octets : Slice U8) :
    core.slice.Slice.is_empty octets = ok (decide (octets.length = 0)) := by
  unfold core.slice.Slice.is_empty
  simp

/-- The unread octets of a row that has some are copied out and consumed. -/
private theorem TcpTableLive.read_row (live : TcpTableLive p m one) {at_ : Usize} {row : conn.Conn p.B p.G}
    (read : layer.Rows.row (TcpMem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst one.host.rows at_ = ok (some row))
    (unread : 0 < row.recv_buffer.len.val) (out : Slice U8) (wanted : 0 < out.length) :
    ∃ first second taken out1 out2 count row1,
      stream.ready_of (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst (TcpMem).coreconvertAsMutSelf_BufferSliceU8Inst
        (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst row =
          ok (first, second) ∧
      stream.copy_prefix out first = ok (taken, out1) ∧
      (if ((taken = Slice.len first) && (taken < Slice.len out1)) && (¬ decide (second.length = 0)) then do
          let (s, index_mut_back) ← core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out1 { start := taken }
          let (i2, s1) ← stream.copy_prefix s second
          let count1 ← taken + i2
          let out3 := index_mut_back s1
          ok (out3, count1)
        else ok (out1, taken)) = ok (out2, count) ∧
      user.Conn.consume_nonempty (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst
        (TcpMem).coreconvertAsMutSelf_BufferSliceU8Inst (TcpMem).coreconvertAsRefSelf_RunsSliceRunInst
        (TcpMem).coreconvertAsMutSelf_RunsSliceRunInst row count = ok row1 := by
  have ring := (live.rings read).2
  obtain ⟨first, second, front, runs⟩ := tcpUnreadRuns_of_front (bufLaw p.storage.tcpLayer) row.recv_buffer ring
  have firstSome : 0 < first.length := by
    have held := ring.2.1
    have start := ring.2.2.1 (by omega)
    rw [runs.firstRun]
    omega
  obtain ⟨taken, out1, copy1, takenVal, out1Val⟩ := observed_copy_prefix out first
  have out1Len : out1.length = out.length := by
    change out1.val.length = _
    have : first.val.length = first.length := rfl
    have : out.val.length = out.length := rfl
    rw [out1Val, List.length_append, List.length_take, List.length_drop]
    omega
  obtain ⟨out2, count, copies, some_, held⟩ : ∃ out2 count,
      (if ((taken = Slice.len first) && (taken < Slice.len out1)) && (¬ decide (second.length = 0)) then do
          let (s, index_mut_back) ← core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out1 { start := taken }
          let (i2, s1) ← stream.copy_prefix s second
          let count1 ← taken + i2
          let out3 := index_mut_back s1
          ok (out3, count1)
        else ok (out1, taken)) = ok (out2, count) ∧ 0 < count.val ∧ count.val ≤ row.recv_buffer.len.val := by
    have total := runs.total
    split
    · rename_i more
      simp only [Bool.and_eq_true, decide_eq_true_eq] at more
      have all : taken.val = first.length := by rw [more.1.1]; exact Slice.len_val first
      obtain ⟨⟨window, back⟩, put, _, windowLen, _⟩ := Library.ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
          ({ start := taken } : core.ops.range.RangeFrom Usize) out1 (by change taken.val ≤ out1.length; omega))
      have windowSize : window.length = out1.length - taken.val := windowLen
      obtain ⟨b, part, copy2, bVal, _⟩ := observed_copy_prefix window second
      have bound : out.length ≤ Usize.max := out.property
      obtain ⟨count, sum, countVal⟩ := Library.ok_of_spec (Usize.add_spec (x := taken) (y := b) (by omega))
      refine ⟨back part, count, ?_, by omega, by omega⟩
      rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, put, Std.bind_ok, uncurry_apply_pair, layer_copy_prefix,
        copy2, Std.bind_ok, uncurry_apply_pair, sum, Std.bind_ok]
    · exact ⟨_, _, rfl, by omega, by omega⟩
  obtain ⟨row1, consumes⟩ := live.consumes read some_ held
  exact ⟨first, second, taken, out1, out2, count, row1, front, copy1, copies, consumes⟩

theorem TcpTableLive.read_recv_at (live : TcpTableLive p m one) (at_ : Usize) (out : Slice U8) :
    ∃ answer next filled, stream.Tcp.read_recv_at TcpMem one.host at_ out = ok (answer, next, filled) := by
  suffices returns : ∃ r, stream.Tcp.read_recv_at TcpMem one.host at_ out = ok r by
    obtain ⟨⟨answer, next, filled⟩, run⟩ := returns
    exact ⟨answer, next, filled, run⟩
  unfold stream.Tcp.read_recv_at
  obtain ⟨found, back, read, borrow⟩ := p.storage.tcpLayer.rows.1 one.host.rows at_
  simp only [borrow, Std.bind_ok, uncurry_apply_pair]
  cases found with
  | none => exact ⟨_, rfl⟩
  | some row =>
    simp only [is_empty_eq, Std.bind_ok]
    split
    · exact ⟨_, rfl⟩
    · split
      · rename_i both
        simp only [Bool.and_eq_true, decide_eq_true_eq] at both
        obtain ⟨first, second, taken, out1, out2, count, row1, ready, copy, copies, consumes⟩ :=
          live.read_row read both.1 out (Nat.pos_of_ne_zero (by simpa using both.2))
        simp only [ready, copy, copies, consumes, Std.bind_ok, uncurry_apply_pair]
        exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · obtain ⟨refusal, ends⟩ := tcp_read_empty_returns row
          simp only [ends, Std.bind_ok]
          cases refusal <;> exact ⟨_, rfl⟩

theorem TcpTableLive.read_into (live : TcpTableLive p m one) (at_ : Usize) (out : Slice U8) :
    ∃ r, sockets.tcp_data.TcpSockets.read_into p.tcp one at_ out = ok r := by
  unfold sockets.tcp_data.TcpSockets.read_into
  obtain ⟨answer, next, filled, reads⟩ := live.read_recv_at at_ out
  simp only [reads, Std.bind_ok, uncurry_apply_pair, sockets.tcp.TcpSockets.mark_input]
  cases answer with
  | Ok given =>
    obtain ⟨count, owes⟩ := given
    cases owes <;> exact ⟨_, rfl⟩
  | Err error =>
    obtain ⟨said, named⟩ := tcp_recv_error_returns error
    simp only [named, Std.bind_ok]
    exact ⟨_, rfl⟩

theorem PublicReached.tcpRecvSlice_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (out : Slice U8) :
    (PublicAsk.tcpRecvSlice handle minted out : PublicAsk p).Returns before := by
  suffices returns : ∃ r, sockets.tcp_data.TcpSockets.recv_slice p.tcp before.sockets.tcp handle out = ok r by
    obtain ⟨⟨answer, next, filled⟩, run⟩ := returns
    exact ⟨answer, next, filled, run⟩
  unfold sockets.tcp_data.TcpSockets.recv_slice sockets.tcp_data.TcpSockets.recv_none
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ => exact ⟨_, rfl⟩
  | Ok slot =>
    obtain ⟨_, ready⟩ := tcp_row_ready_returns before.sockets.tcp slot
    obtain ⟨_, may⟩ := tcp_row_may_recv_returns before.sockets.tcp slot
    simp only [ready, may, Std.bind_ok]
    split
    · exact reached.tcpLive.read_into slot out
    · split
      · exact ⟨_, rfl⟩
      · exact reached.tcpLive.read_into slot out

theorem PublicReached.tcpConsume_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (count : Usize) :
    (PublicAsk.tcpConsume handle minted count : PublicAsk p).Returns before := by
  suffices returns : ∃ r, sockets.tcp_data.TcpSockets.consume p.tcp before.sockets.tcp handle count = ok r by
    obtain ⟨⟨answer, next⟩, run⟩ := returns
    exact ⟨answer, next, run⟩
  unfold sockets.tcp_data.TcpSockets.consume
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ => exact ⟨_, rfl⟩
  | Ok slot =>
    obtain ⟨said, named⟩ := tcp_recv_name_returns before.sockets.tcp slot
    simp only [named, Std.bind_ok]
    cases said with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    | Ok nm =>
      obtain ⟨first, second, runs⟩ := reached.tcpLive.readable nm
      obtain ⟨marked, marks⟩ := tcp_mark_input_returns before.sockets.tcp
      obtain ⟨_, _, ran⟩ := (reached.tcpLive.of_host (tcp_mark_input_host marks)).host_call marked.now
        (.ReceiveRead nm count) nofun nofun
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, runs, uncurry_apply_pair, marks, ran]
      split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩

#print axioms PublicReached.tcpRecvSlice_returns
#print axioms PublicReached.tcpConsume_returns

end StackGlue.Poll
