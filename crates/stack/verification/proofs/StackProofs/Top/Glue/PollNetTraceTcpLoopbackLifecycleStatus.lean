import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycle
import StackProofs.Top.Glue.PollPublicTcpLoopbackListenerHandoff
import StackProofs.Top.Glue.PollTcpRowReads

/-! # What a fresh socket on a swept row answers -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- A socket that has not been opened, on a closed row with nothing in its buffers, is closed and
has no octet to read or to send. -/
theorem status_of_unopened {ss : AppVecSockets} {handle : sockets.TcpHandle} {i : Usize} {row : LoopbackTcpRow}
    {entry : sockets.TcpEntry} (named : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp handle = ok (.Ok i))
    (at_ : tcpRows.row ss.tcp.host.rows i = ok (some row)) (entryAt : ss.tcp.entries.val[i.val]? = some entry)
    (unopened : entry.opened = none) (closed : row.incarnation.state = .Closed)
    (unread : row.recv_buffer.len = 0#usize) (unsent : row.send_buffer.len = 0#usize) :
    ∃ status, sockets.tcp.TcpSockets.status vecTcpSocketsMemory ss.tcp handle = ok (.Ok status) ∧
      status.state = .Closed ∧ status.recv_queue = 0#usize ∧ status.send_queue = 0#usize := by
  have state : sockets.tcp.TcpSockets.state_at vecTcpSocketsMemory ss.tcp i = ok .Closed := by
    unfold sockets.tcp.TcpSockets.state_at stream.Tcp.row_state
    change (do let o ← (do let o ← tcpRows.row ss.tcp.host.rows i; _); _) = _
    rw [at_]
    simp [closed, tcp_state_of, sockets.tcp.state_of]
  have name_ : sockets.tcp.TcpSockets.name_at vecTcpSocketsMemory ss.tcp i = ok none := by
    unfold sockets.tcp.TcpSockets.name_at
    have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) ss.tcp.entries.slice i =
        ok (some entry) := by
      change ok ss.tcp.entries.val[i.val]? = _
      rw [entryAt]
    rw [show vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries =
      ok ss.tcp.entries.slice from rfl, Std.bind_ok, read, Std.bind_ok]
    simp [unopened]
  obtain ⟨room, hasRoom⟩ : ∃ room, ring.Ring.room vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer = ok room := by
    unfold ring.Ring.room
    rw [show vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage =
      ok row.send_buffer.storage.slice from rfl, Std.bind_ok, unsent]
    obtain ⟨room, run, _⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := row.send_buffer.storage.slice.len) (y := 0#usize) (by scalar_tac))
    exact ⟨room, run⟩
  have maySend : stream.Tcp.row_may_send vecTcpMemory ss.tcp.host i = ok false := by
    unfold stream.Tcp.row_may_send
    rw [at_, Std.bind_ok]
    cases fin : row.incarnation.send.fin <;> simp [closed, fin]
  have mayRecv : stream.Tcp.row_may_recv vecTcpMemory ss.tcp.host i = ok false := by
    unfold stream.Tcp.row_may_recv
    rw [at_, Std.bind_ok]
    simp [closed, unread]
  have canSend : stream.Tcp.row_can_send vecTcpMemory ss.tcp.host i = ok false := by
    unfold stream.Tcp.row_can_send
    rw [at_, Std.bind_ok]
    cases fin : row.incarnation.send.fin <;> simp [closed, fin, hasRoom]
  have noOctets : stream.Tcp.row_unread vecTcpMemory ss.tcp.host i = ok 0#usize := by
    rw [tcp_row_unread_eq at_, unread]
  have notReady : stream.Tcp.row_ready vecTcpMemory ss.tcp.host i = ok false := by
    rw [tcp_row_ready_eq at_, unread]
    simp
  have whole : vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst = vecTcpMemory := rfl
  have sizes := tcpSockets_buffer_sizes (tcp := vecTcpSocketsMemory) (table := ss.tcp) vecTcpStorageLaws at_
  have status : ∃ status, sockets.tcp.TcpSockets.status_at vecTcpSocketsMemory ss.tcp i = ok status ∧
      status.state = .Closed ∧ status.recv_queue = 0#usize ∧ status.send_queue = 0#usize := by
    unfold sockets.tcp.TcpSockets.status_at sockets.tcp.TcpSockets.listened_at sockets.ListenEndpoint.Insts.CoreDefaultDefault.default
    simp only [state, name_, whole, Std.bind_ok, Std.uncurry_apply_pair, noOctets, maySend, mayRecv, canSend,
      notReady, sizes, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨status, run, facts⟩ := status
  refine ⟨status, ?_, facts⟩
  unfold sockets.tcp.TcpSockets.status
  rw [named, Std.bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  exact thenOk run rfl
where
  thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
      (first : run = ok a) (rest : f a = target) : (do let x ← run; f x) = target := by
    rw [first, Std.bind_ok, rest]

#print axioms status_of_unopened

end StackGlue.Poll.TcpLoopback
