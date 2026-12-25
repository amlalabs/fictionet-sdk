import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveLookup
import FictionetStack.Groups.sockets_ListenEndpoint_Insts_CoreDefaultDefault
import FictionetStack.Groups.sockets_tcp_TcpSockets_status
import TcpLayer.Top.Calls.RowReads
import TcpLayer.Top.Join.Unopened

/-! # The native result of `status` on a socket that opened no connection -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- What `status` shows of a socket that opened no connection: CLOSED, and nothing else but the capacities. -/
def tcpStatusUnopened (table : TcpSocks) : sockets.tcp.TcpStatus where
  state := .Closed
  is_open := false
  is_listening := false
  is_active := false
  may_send := false
  may_recv := false
  can_send := false
  can_recv := false
  recv_capacity := table.receive_bytes
  send_capacity := table.send_bytes
  recv_queue := 0#usize
  send_queue := 0#usize
  «local» := none
  remote := none
  listen := ⟨none, 0#u16⟩

/-- `status` on a socket whose entry names no connection, on a row no OPEN named. -/
theorem tcpSockets_status_unopened (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    (at_ : TcpSocketAt tcp table handle slot entry) (never : entry.opened = none) {place : Option (conn.Conn B G)}
    (rowAt : tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      table.host.rows slot = ok place)
    (unopened : ∀ row, place = some row → TcpEffect.Unopened row ∧ RingWf (bufLaw laws) row.send_buffer) :
    sockets.tcp.TcpSockets.status tcp table handle = ok (.Ok (tcpStatusUnopened table)) := by
  obtain ⟨entries, read, entryAt⟩ := at_.entryAt
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) entries slot =
      ok (some entry) := by rw [← entryAt]; rfl
  have name_ : sockets.tcp.TcpSockets.name_at tcp table slot = ok none := by
    unfold sockets.tcp.TcpSockets.name_at
    simp only [read, get, Std.bind_ok, never]
  unfold sockets.tcp.TcpSockets.status sockets.tcp.TcpSockets.status_at sockets.tcp.TcpSockets.state_at
    sockets.tcp.TcpSockets.listened_at sockets.ListenEndpoint.Insts.CoreDefaultDefault.default tcpStatusUnopened
  simp only [at_.selected, core.result.Result.Insts.CoreOpsTry.branch, name_, Std.bind_ok, uncurry_apply_pair]
  cases place with
  | none =>
    obtain ⟨state, unread, ready, maySend, mayRecv, canSend⟩ := TcpTop.row_reads_none rowAt
    simp [state, unread, ready, maySend, mayRecv, canSend, sockets.tcp.state_of, uncurry_apply_pair]
  | some row =>
    obtain ⟨un, sends⟩ := unopened row rfl
    obtain ⟨room, free, _⟩ := tcpSendRoom_of_wf (bufLaw laws) row.send_buffer sends
    simp [TcpTop.row_state_closed rowAt un.closed, TcpTop.row_unread_some rowAt, TcpTop.row_ready_some rowAt,
      TcpTop.row_may_send_some rowAt, TcpTop.row_may_recv_some rowAt, TcpTop.row_can_send_some rowAt free,
      sockets.tcp.state_of, un.closed, un.unread, TcpTop.sendsIn, TcpTop.receivesIn, uncurry_apply_pair]

#print axioms tcpSockets_status_unopened

end StackGlue.Poll
