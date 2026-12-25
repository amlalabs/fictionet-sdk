import StackProofs.Effect.Sockets.TcpReadInto
import StackProofs.Top.Glue.PollTcpClosedRead
import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import StackProofs.Top.Glue.PollPublicSocketTcpRecvSlice

/-! # `recv_slice` on a CLOSED row

It gives the octets the row holds unread, and once none is left answers that the peer finished,
with the table and the caller's buffer as they were. Both for any storage. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec
open TcpLayerTopDataUserClosed (closedRead)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (tcp) in
/-- The table after a read of row `slot` that changed only the rows, the host's clock, how many of the shown octets are
left, and perhaps when input is due. -/
structure TcpOnlyRows (slot : Usize) (before after : TcpSocks) (rows : C) : Prop where
  host : after.host = { before.host with clock := tcpCallClock before, rows := rows }
  entries : ∃ mid, StackEffect.TcpShownMoved tcp slot before mid ∧ after.entries = mid.entries
  set : after.set = before.set
  count : after.count = before.count
  now : after.now = before.now

theorem tcpSockets_recv_slice_closed (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    {back : Option (conn.Conn B G) → C} {out : Slice U8} (at_ : TcpLiveAt tcp table handle slot entry row)
    (place : layer.Rows.row_mut TcpRows table.host.rows slot = ok (some row, back))
    (closed : row.incarnation.state = .Closed) (wf : RingWf (bufLaw laws) row.recv_buffer)
    (unread : 0 < row.recv_buffer.len.val) (room : 0 < out.length) :
    ∃ count buffer cold mask written after,
      sockets.tcp_data.TcpSockets.recv_slice tcp table handle out = ok (.Ok count, after, written) ∧
      TcpOnlyRows tcp slot table after (back (some (closedRead row row.now buffer cold mask))) ∧
      count.val = min out.length row.recv_buffer.len.val ∧ RingWf (bufLaw laws) buffer ∧
      buffer.len.val = row.recv_buffer.len.val - count.val ∧
      written.val = (ringBytes (bufLaw laws) row.recv_buffer).take count.val ++ out.val.drop count.val := by
  obtain ⟨count, buffer, cold, mask, written, run, rest⟩ :=
    tcp_read_recv_at_closed (bufLaw laws) table.now place at_.owned closed wf unread room
  have ready : stream.Tcp.row_ready tcp.fictionet_layer_tcpmemoryMemoryInst table.host slot = ok true := by
    rw [tcp_row_ready_eq at_.rowAt]
    exact congrArg ok (decide_eq_true unread)
  refine ⟨count, buffer, cold, mask, written, ?_⟩
  unfold sockets.tcp_data.TcpSockets.recv_slice
  rw [at_.selected, Std.bind_ok]
  dsimp only
  rw [ready, Std.bind_ok]
  simp only [↓reduceIte]
  obtain ⟨mid, moved, _, taken⟩ := StackEffect.TcpReadIntoRun.given_returns entries run
  refine ⟨_, StackEffect.tcpSockets_read_into_effect.mpr taken, ?_, rest⟩
  have frame := moved.frame
  cases row.owes <;> exact ⟨rfl, ⟨mid, moved, rfl⟩, congrArg (·.set) frame, congrArg (·.count) frame,
    congrArg (·.now) frame⟩

theorem tcpSockets_recv_slice_finished {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row : conn.Conn B G} {back : Option (conn.Conn B G) → C} (out : Slice U8)
    (at_ : TcpLiveAt tcp table handle slot entry row)
    (place : layer.Rows.row_mut TcpRows table.host.rows slot = ok (some row, back))
    (same : back (some row) = table.host.rows) (closed : row.incarnation.state = .Closed)
    (finished : row.incarnation.recv.fin = true) (zero : row.recv_buffer.len = 0#usize) :
    sockets.tcp_data.TcpSockets.recv_slice tcp table handle out = ok (.Err .Finished, table, out) := by
  have native : stream.Tcp.read_recv_at tcp.fictionet_layer_tcpmemoryMemoryInst table.host table.now slot out =
      ok (.Err .ConnectionClosing, table.host, out) := by
    rw [TcpTop.read_recv_at_nothing place at_.owned zero]
    simp [TcpTop.readEnd, TcpEffect.receiveEnd, TcpTop.toldAs, finished, same]
  have ready : stream.Tcp.row_ready tcp.fictionet_layer_tcpmemoryMemoryInst table.host slot = ok false := by
    rw [tcp_row_ready_eq at_.rowAt, zero]; rfl
  have may : stream.Tcp.row_may_recv tcp.fictionet_layer_tcpmemoryMemoryInst table.host slot = ok false := by
    unfold stream.Tcp.row_may_recv
    rw [at_.rowAt, Std.bind_ok]
    simp [closed, zero]
  unfold sockets.tcp_data.TcpSockets.recv_slice
  rw [at_.selected, Std.bind_ok]
  dsimp only
  rw [ready, Std.bind_ok, may, Std.bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [tcp_recv_none_eq out (tcp_listens_false at_.rowAt (by rw [closed]; nofun))]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact StackEffect.tcpSockets_read_into_effect.mpr (.refused native rfl)

#print axioms tcpSockets_recv_slice_closed
#print axioms tcpSockets_recv_slice_finished

end StackGlue.Poll
