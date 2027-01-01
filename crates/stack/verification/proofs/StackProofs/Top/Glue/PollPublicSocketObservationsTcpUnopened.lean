import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveLookup
import FictionetStack.Groups.sockets_ListenEndpoint_Insts_CoreDefaultDefault
import FictionetStack.Groups.sockets_tcp_TcpSockets_status
import TcpLayer.Effect.Ring.Room
import TcpLayer.Top.Calls.RowReads
import TcpLayer.Top.Join.Unopened

/-! # The native result of `status` on a socket that opened no connection -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec
open TcpProtoSpec.HostCalls (RowPlaces rowPlaces)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- What `status` shows of a socket that opened no connection: CLOSED, and nothing else but the capacities. -/
def tcpStatusUnopened (places : RowPlaces) : sockets.tcp.TcpStatus where
  state := .Closed
  is_open := false
  is_listening := false
  is_active := false
  may_send := false
  may_recv := false
  can_send := false
  can_recv := false
  recv_capacity := places.receive_bytes
  send_capacity := places.send_bytes
  recv_queue := 0#usize
  send_queue := 0#usize
  «local» := none
  remote := none
  listen := ⟨none, 0#u16⟩

/-- `status` on a socket whose entry names no connection, on a row no OPEN named. -/
theorem tcpSockets_status_unopened (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    (at_ : TcpSocketAt tcp table handle slot entry) (never : entry.opened = none) {row : conn.Conn B G}
    (rowAt : tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      table.host.rows slot = ok (some row))
    (unopened : TcpEffect.Unopened row) (sends : RingWf (bufLaw laws) row.send_buffer) :
    sockets.tcp.TcpSockets.status tcp table handle = ok (.Ok (tcpStatusUnopened
      (rowPlaces tcp.fictionet_layer_tcpmemoryMemoryInst table.host.rows slot.val))) := by
  obtain ⟨entries, read, entryAt⟩ := at_.entryAt
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) entries slot =
      ok (some entry) := by rw [← entryAt]; rfl
  have name_ : sockets.tcp.TcpSockets.name_at tcp table slot = ok none := by
    unfold sockets.tcp.TcpSockets.name_at
    simp only [read, get, Std.bind_ok, never]
  obtain ⟨room, free, _⟩ := Library.ok_of_spec (Usize.sub_spec sends.sized.2.1)
  unfold sockets.tcp.TcpSockets.status sockets.tcp.TcpSockets.status_at sockets.tcp.TcpSockets.state_at
    sockets.tcp.TcpSockets.listened_at sockets.ListenEndpoint.Insts.CoreDefaultDefault.default tcpStatusUnopened
  simp [at_.selected, core.result.Result.Insts.CoreOpsTry.branch, name_, tcpSockets_buffer_sizes laws rowAt,
    TcpTop.row_state_closed rowAt unopened.closed, TcpTop.row_unread_some rowAt, TcpTop.row_ready_some rowAt,
    TcpTop.row_may_send_some rowAt, TcpTop.row_may_recv_some rowAt, TcpTop.row_can_send_some rowAt (TcpEffect.room_eq.trans free),
    sockets.tcp.state_of, unopened.closed, unopened.unread, TcpTop.sendsIn, TcpTop.receivesIn, uncurry_apply_pair]

#print axioms tcpSockets_status_unopened

end StackGlue.Poll
