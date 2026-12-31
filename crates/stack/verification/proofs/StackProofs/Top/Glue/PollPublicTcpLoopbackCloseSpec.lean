import StackProofs.Top.Glue.PollTcpRowReads
import StackProofs.Top.Glue.PollPublicTcpLoopbackAdd
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSpec
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import TcpLayer.Top.Calls.Status

/-! # The end of a TCP connection on the bare-IP loopback

`LoopbackStaleHandleRefusals`: a handle whose row is gone is refused by each of the eight calls that take one. After it,
what `settle`, `status` and `add_tcp` do with a closed row: `add_tcp` uses the free row 0 again. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec
open TcpProtoSpec.HostCalls (rowPlaces)

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Full executable native stale-handle refusal bundle across all eight TCP
socket operations (`row_of`, `status`, `recv_slice`, `send_slice`,
`peek_slice`, `consume`, `close`, `release_tcp`). -/
structure LoopbackStaleHandleRefusals (ss : AppVecSockets) (h : sockets.TcpHandle) : Prop where
  rowOfErr : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp h = ok (.Err ())
  statusErr : sockets.tcp.TcpSockets.status vecTcpSocketsMemory ss.tcp h = ok (.Err ())
  recvErr : ∀ out : Slice U8,
    sockets.tcp_data.TcpSockets.recv_slice vecTcpSocketsMemory ss.tcp h out =
      ok (.Err .InvalidHandle, ss.tcp, out)
  sendErr : ∀ data : Slice U8,
    sockets.tcp_data.TcpSockets.send_slice vecTcpSocketsMemory ss.tcp h data =
      ok (.Err .InvalidHandle, ss.tcp)
  peekErr : ∀ out : Slice U8,
    sockets.tcp_data.TcpSockets.peek_slice vecTcpSocketsMemory ss.tcp h out =
      ok (.Err .InvalidHandle, ss.tcp, out)
  consumeErr : ∀ n : Usize,
    sockets.tcp_data.TcpSockets.consume vecTcpSocketsMemory ss.tcp h n =
      ok (.Err .InvalidHandle, ss.tcp)
  closeErr : sockets.tcp_calls.TcpSockets.close vecTcpSocketsMemory ss.tcp h =
    ok (.Err .InvalidHandle, ss.tcp)
  releaseErr : sockets.SocketSet.release_tcp vecTcpSocketsMemory udpSockMem ss h =
    ok (.Err (), ss)

/-- Any handle rejected by `TcpSockets.row_of` is rejected by all eight native
TCP socket calls with zero state mutation. -/
theorem loopbackStaleHandleRefusals_of_row_of_err {ss : AppVecSockets} {h : sockets.TcpHandle}
    (hRow : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp h = ok (.Err ())) :
    LoopbackStaleHandleRefusals ss h :=
  { rowOfErr := hRow,
    statusErr := tcpSockets_status_err_of_row_of_err hRow,
    recvErr := fun _ => tcpSockets_recv_slice_invalid_handle hRow,
    sendErr := fun _ => tcpSockets_send_slice_invalid_handle hRow,
    peekErr := fun _ => tcpSockets_peek_slice_invalid_handle hRow,
    consumeErr := fun _ => tcpSockets_consume_invalid_handle hRow,
    closeErr := tcpSockets_close_invalid_handle hRow,
    releaseErr := socketSet_release_tcp_invalid_handle hRow }

#print axioms loopbackStaleHandleRefusals_of_row_of_err

theorem tcp_settle_not_closed {host : AppVecTcpHost} {at_ : Usize} {row : LoopbackTcpRow}
    (hRow : tcpRows.row host.rows at_ = ok (some row))
    (hNotClosed : row.incarnation.state ≠ .Closed) :
    Tcp.settle vecTcpMemory host at_ = ok (false, host) := by
  rw [TcpEffect.Tcp.settle_eq, hRow, Std.bind_ok]
  cases hSt : row.incarnation.state with
  | Closed => exact (hNotClosed hSt).elim
  | _ => simp [hSt]

theorem tcpSockets_status_closeWait_empty
    {ts : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
      (alloc.vec.Vec fictionet_layer_tcp.Owed)}
    {h : sockets.TcpHandle} {e : sockets.TcpEntry} {row : LoopbackTcpRow}
    (hLook : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts h = ok (.Ok 0#usize))
    (hAt0 : ts.entries.val[0]? = some e)
    (hOpened : e.opened = some row.generation)
    (hRow0 : tcpRows.row ts.host.rows 0#usize = ok (some row))
    (hCw : row.incarnation.state = .CloseWait)
    (hNotOrph : row.orphaned = false)
    (hSendEmpty : row.send_buffer.len = 0#usize)
    (hRecvEmpty : row.recv_buffer.len = 0#usize) :
    ∃ st : sockets.tcp.TcpStatus,
      sockets.tcp.TcpSockets.status vecTcpSocketsMemory ts h = ok (.Ok st) ∧
      st.state = .CloseWait ∧ st.may_recv = false ∧ st.send_queue = 0#usize ∧ st.recv_queue = 0#usize := by
  have hRow0' : vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      ts.host.rows 0#usize = ok (some row) := hRow0
  have hStateAt : sockets.tcp.TcpSockets.state_at vecTcpSocketsMemory ts 0#usize = ok .CloseWait := by
    unfold sockets.tcp.TcpSockets.state_at stream.Tcp.row_state
    rw [hRow0', Std.bind_ok]; simp [hCw, tcp_state_of, sockets.tcp.state_of]
  have hGet0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ts.entries.slice 0#usize = ok (some e) := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
    change ok ts.entries.val[0]? = _; rw [hAt0]
  have hNameAt : sockets.tcp.TcpSockets.name_at vecTcpSocketsMemory ts 0#usize =
      ok (some { row := 0#usize, generation := row.generation }) := by
    unfold sockets.tcp.TcpSockets.name_at
    rw [show vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
      ok ts.entries.slice from rfl, Std.bind_ok, hGet0, Std.bind_ok]
    simp [hOpened]
  have hRoomOk : ∃ rm, ring.Ring.room vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer = ok rm := by
    unfold ring.Ring.room
    rw [show vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage =
      ok row.send_buffer.storage.slice from rfl, Std.bind_ok, hSendEmpty]
    have ⟨rm, hRm, _⟩ := Library.ok_of_spec (Usize.sub_spec (x := row.send_buffer.storage.slice.len) (y := 0#usize) (by scalar_tac))
    exact ⟨rm, hRm⟩
  obtain ⟨rm, hRm⟩ := hRoomOk
  obtain ⟨stTcp, hTcpSt, hReady0, hQueued0⟩ : ∃ stTcp,
      stream.Tcp.status vecTcpMemory ts.host { row := 0#usize, generation := row.generation } = ok (some stTcp) ∧
      stTcp.ready = 0#usize ∧ stTcp.queued = 0#usize := by
    obtain ⟨status, run, said, _⟩ := TcpTop.status_live vecTcpStorageLaws
      (nm := { row := 0#usize, generation := row.generation }) hRow0 ⟨rfl, hNotOrph⟩ (by simp [hCw])
      (by rw [hSendEmpty]; exact Nat.zero_le _)
    exact ⟨status, run, said.ready.trans hRecvEmpty, said.queued.trans hSendEmpty⟩
  have hMaySend : ∃ b3, stream.Tcp.row_may_send vecTcpMemory ts.host 0#usize = ok b3 := by
    unfold stream.Tcp.row_may_send; rw [hRow0, Std.bind_ok]
    refine ⟨(match row.incarnation.send.fin with | .None => true | _ => false), ?_⟩
    cases hFin : row.incarnation.send.fin <;> simp [hCw, hFin]
  have hMayRecv : stream.Tcp.row_may_recv vecTcpMemory ts.host 0#usize = ok false := by
    unfold stream.Tcp.row_may_recv; rw [hRow0, Std.bind_ok]; simp [hCw, hRecvEmpty]
  have hCanSend : ∃ b5, stream.Tcp.row_can_send vecTcpMemory ts.host 0#usize = ok b5 := by
    unfold stream.Tcp.row_can_send; rw [hRow0, Std.bind_ok]
    refine ⟨(match row.incarnation.send.fin with | .None => decide (rm > 0#usize) | _ => false), ?_⟩
    cases hFin : row.incarnation.send.fin <;> simp [hCw, hFin, hRm]
  have hRowReady : stream.Tcp.row_ready vecTcpMemory ts.host 0#usize = ok false := by
    rw [tcp_row_ready_eq hRow0]; simp [hRecvEmpty]
  have hListened : sockets.tcp.TcpSockets.listened_at vecTcpSocketsMemory ts 0#usize .CloseWait = ok e.listen := by
    unfold sockets.tcp.TcpSockets.listened_at
    simp only [Bool.false_eq_true, ↓reduceIte,
      show vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
        ok ts.entries.slice from rfl, Std.bind_ok, hGet0]
  obtain ⟨b3, hB3⟩ := hMaySend
  obtain ⟨b5, hB5⟩ := hCanSend
  have hTcpSt' : stream.Tcp.status vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ts.host
      { row := 0#usize, generation := row.generation } = ok (some stTcp) := hTcpSt
  have hB3' : stream.Tcp.row_may_send vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ts.host 0#usize = ok b3 := hB3
  have hMayRecv' : stream.Tcp.row_may_recv vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ts.host 0#usize = ok false := hMayRecv
  have hB5' : stream.Tcp.row_can_send vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ts.host 0#usize = ok b5 := hB5
  have hRowReady' : stream.Tcp.row_ready vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ts.host 0#usize = ok false := hRowReady
  refine ⟨{
    state := .CloseWait, is_open := true, is_listening := false, is_active := true,
    may_send := b3, may_recv := false, can_send := b5, can_recv := false,
    recv_capacity := (rowPlaces vecTcpMemory ts.host.rows 0).receive_bytes,
    send_capacity := (rowPlaces vecTcpMemory ts.host.rows 0).send_bytes,
    recv_queue := stTcp.ready, send_queue := stTcp.queued,
    «local» := some { address := stTcp.local_address, port := stTcp.local_port },
    remote := some { address := stTcp.remote_address, port := stTcp.remote_port },
    listen := e.listen }, ?_, rfl, rfl, hQueued0, hReady0⟩
  unfold sockets.tcp.TcpSockets.status
  rw [hLook, Std.bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  unfold sockets.tcp.TcpSockets.status_at
  rw [hStateAt, Std.bind_ok, hNameAt, Std.bind_ok]
  dsimp only
  rw [hTcpSt', Std.bind_ok]
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, Std.uncurry_apply_pair,
    not_false_eq_true, decide_true, hB3', hMayRecv', hB5', hRowReady', hListened,
    tcpSockets_buffer_sizes (tcp := vecTcpSocketsMemory) vecTcpStorageLaws hRow0]
  rfl

/-- `add_tcp` takes row 0 when its entry is free. The other entries stay. -/
theorem add_tcp_reuses_free_slot0 (ss : AppVecSockets)
    (e0 e1 : sockets.TcpEntry) (e2Opt : Option sockets.TcpEntry) {row : LoopbackTcpRow}
    (hRowCnt : tcpRows.count ss.tcp.host.rows = ok (loopbackEntriesCount e2Opt))
    (hEntries : ss.tcp.entries.val = loopbackEntriesList e0 e1 e2Opt)
    (hE0Free : e0.state = .Free)
    (hGenLt : e0.generation < core.num.U32.MAX)
    (hCntLt : ss.tcp.count.val < Usize.max)
    (hRow : tcpRows.row ss.tcp.host.rows 0#usize = ok (some row)) (room : LoopbackRoom row) :
    ∃ hNew ss',
      sockets.SocketSet.add_tcp vecTcpSocketsMemory udpSockMem ss loopbackTcpBuffers = ok (.Ok hNew, ss') ∧
      hNew.row = 0#u32 ∧
      ss'.tcp.set = ss.tcp.set ∧
      ss'.tcp.entries.val[1]? = some e1 ∧
      (∀ e2, e2Opt = some e2 → ss'.tcp.entries.val[2]? = some e2) := by
  have hRows : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ss.tcp = ok (loopbackEntriesCount e2Opt) := by
    unfold sockets.tcp.TcpSockets.rows Tcp.memory; rw [Std.bind_ok]; exact hRowCnt
  have hPosRows : (0#usize : Usize).val < (loopbackEntriesCount e2Opt).val := by cases e2Opt <;> simp [loopbackEntriesCount]
  have hAt0 : ss.tcp.entries.slice[0#usize]? = some e0 := by
    change ss.tcp.entries.val[0]? = _
    rw [hEntries]; cases e2Opt <;> rfl
  obtain ⟨generation, grown, -⟩ := Library.ok_of_spec (U32.add_spec (x := e0.generation) (y := 1#u32) (by
    simpa [core.num.U32.MAX, U32.max, U32.numBits, U32.rMax] using Nat.succ_le_of_lt hGenLt))
  obtain ⟨tag, tagged⟩ := tag_of_exists ss.tcp.set generation
  obtain ⟨count, more, -⟩ := Library.ok_of_spec (Usize.add_spec (x := ss.tcp.count) (y := 1#usize) hCntLt)
  have wrote (e : sockets.TcpEntry) :
      (ss.tcp.entries.slice.set_opt 0#usize (some e)).val = loopbackEntriesList e e1 e2Opt := by
    rw [Slice.set_opt_val_eq, list_set_opt_some]
    change ss.tcp.entries.val.set 0 e = _
    rw [hEntries]; cases e2Opt <;> rfl
  refine ⟨_, _, loopback_add_tcp hRows hPosRows hRow room (fun _ low => absurd low (Nat.not_lt_zero _)) hAt0 hE0Free
    (.inl rfl) grown tagged more, UScalar.eq_of_val_eq (by simp), rfl, ?_, fun e2 is => ?_⟩
  · change (ss.tcp.entries.slice.set_opt 0#usize _).val[1]? = _
    rw [wrote]; cases e2Opt <;> rfl
  · change (ss.tcp.entries.slice.set_opt 0#usize _).val[2]? = _
    rw [wrote, is]; rfl

theorem row_of_at_entry {ts : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry)
    (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec fictionet_layer_tcp.Owed)}
    {h : sockets.TcpHandle} {at_ : Usize} {e : sockets.TcpEntry}
    (hRowCast : UScalar.cast .Usize h.row = at_)
    (hAt : ts.entries.val[at_.val]? = some e)
    (hTag : h.tag = e.tag) :
    sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts h = ok (.Ok at_) := by
  unfold sockets.tcp.TcpSockets.row_of
  rw [show lift (UScalar.cast .Usize h.row) = ok at_ by simp [lift, hRowCast], Std.bind_ok,
    show vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
      ok ts.entries.slice from rfl, Std.bind_ok]
  have hGet : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ts.entries.slice at_ = ok (some e) := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
    change ok ts.entries.val[at_.val]? = _; rw [hAt]
  rw [hGet, Std.bind_ok]; dsimp only
  rw [hTag]; simp

#print axioms tcp_settle_not_closed
#print axioms tcpSockets_status_closeWait_empty
#print axioms add_tcp_reuses_free_slot0
#print axioms row_of_at_entry

end StackGlue.Poll
