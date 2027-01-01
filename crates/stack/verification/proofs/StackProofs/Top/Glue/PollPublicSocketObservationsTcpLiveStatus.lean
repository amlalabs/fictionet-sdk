import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveLookup
import FictionetCore.Groups.addresses_Endpoint
import FictionetStack.Groups.sockets_ListenEndpoint_Insts_CoreDefaultDefault
import FictionetStack.Groups.sockets_tcp_TcpSockets_status
import TcpLayer.Effect.Ring.Room
import TcpLayer.Top.Calls.RowReads
/-! # The native result of `status` on a connection, CLOSED or not -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec
open TcpProtoSpec.HostCalls (rowPlaces)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

private theorem unread_iff (len : Usize) : 0 < len.val ↔ len ≠ 0#usize := by
  constructor
  · intro h none_
    rw [none_] at h
    exact absurd h (lt_irrefl 0)
  · intro h
    exact Nat.pos_of_ne_zero fun zero => h (UScalar.eq_of_val_eq zero)

private theorem status_closed (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (sends : RingWf (bufLaw laws) row.send_buffer)
    (gone : row.incarnation.state = .Closed) :
    ∃ status, sockets.tcp.TcpSockets.status tcp table handle = ok (.Ok status) ∧
      TcpLiveStatus (bufLaw laws) (rowPlaces tcp.fictionet_layer_tcpmemoryMemoryInst table.host.rows slot.val)
        entry row status := by
  have unread := unread_iff row.recv_buffer.len
  obtain ⟨room, free, _⟩ := Library.ok_of_spec (Usize.sub_spec sends.sized.2.1)
  have status := at_.layer_status_closed gone
  unfold sockets.tcp.TcpSockets.status sockets.tcp.TcpSockets.status_at sockets.tcp.TcpSockets.state_at
    sockets.tcp.TcpSockets.listened_at sockets.ListenEndpoint.Insts.CoreDefaultDefault.default
  simp only [at_.selected, core.result.Result.Insts.CoreOpsTry.branch, tcpSockets_buffer_sizes laws at_.rowAt,
    TcpTop.row_state_closed at_.rowAt gone,
    sockets.tcp.state_of, at_.name_at, status, TcpTop.row_unread_some at_.rowAt, TcpTop.row_ready_some at_.rowAt,
    TcpTop.row_may_send_some at_.rowAt, TcpTop.row_may_recv_some at_.rowAt, TcpTop.row_can_send_some at_.rowAt (TcpEffect.room_eq.trans free),
    gone, TcpTop.sendsIn, TcpTop.receivesIn, Bool.false_and, Bool.false_or, Std.bind_ok, uncurry_apply_pair]
  refine ⟨_, by simp; rfl, ?_⟩
  constructor <;> simp [tcpSocketState, TcpMaySend, TcpReceiveOpen, gone, unread,
    sockets.ListenEndpoint.Insts.CoreDefaultDefault.default]

private theorem status_open (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (sends : RingWf (bufLaw laws) row.send_buffer)
    (live : row.incarnation.state ≠ .Closed) :
    ∃ status, sockets.tcp.TcpSockets.status tcp table handle = ok (.Ok status) ∧
      TcpLiveStatus (bufLaw laws) (rowPlaces tcp.fictionet_layer_tcpmemoryMemoryInst table.host.rows slot.val)
        entry row status := by
  have unread := unread_iff row.recv_buffer.len
  obtain ⟨entries, read, entryAt⟩ := at_.entryAt
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) entries slot =
      ok (some entry) := by rw [← entryAt]; rfl
  obtain ⟨said, socketOf, fields, roomVal, status⟩ :=
    at_.layer_status laws live sends
  have stateOf := fields.state
  have free := fields.room
  have connected := fields.connected
  have stateAt : sockets.tcp.TcpSockets.state_at tcp table slot = ok (tcpSocketState row.incarnation.state) := by
    unfold sockets.tcp.TcpSockets.state_at stream.Tcp.row_state
    simp only [at_.rowAt, stateOf, socketOf, Std.bind_ok]
  have stored := sends.stored
  have roomPos : 0 < said.room.val ↔ row.send_buffer.len.val < ((bufLaw laws).view row.send_buffer.storage).length := by
    omega
  unfold sockets.tcp.TcpSockets.status sockets.tcp.TcpSockets.status_at
  simp only [at_.selected, core.result.Result.Insts.CoreOpsTry.branch, stateAt, at_.name_at, status, Std.bind_ok,
    uncurry_apply_pair]
  clear stateAt status stateOf socketOf
  cases at' : row.incarnation.state
  case Closed => exact absurd at' live
  all_goals
    simp only [tcpSocketState, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    unfold stream.Tcp.row_may_send stream.Tcp.row_may_recv stream.Tcp.row_can_send stream.Tcp.row_ready
      stream.Tcp.row_unread sockets.tcp.TcpSockets.listened_at
    simp only [at_.rowAt, at', read, get, free, tcpSockets_buffer_sizes laws at_.rowAt, Std.bind_ok]
    cases fin : row.incarnation.send.fin <;>
    · refine ⟨_, by simp; rfl, ?_⟩
      constructor <;> simp [tcpSocketState, TcpMaySend, TcpReceiveOpen, at', fin, unread, roomPos, connected,
        fields.ready, fields.queued, fields.local_port]

/-- `status` on a connection the socket names, in every state. -/
theorem tcpSockets_status_live (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (sends : RingWf (bufLaw laws) row.send_buffer) :
    ∃ status, sockets.tcp.TcpSockets.status tcp table handle = ok (.Ok status) ∧
      TcpLiveStatus (bufLaw laws) (rowPlaces tcp.fictionet_layer_tcpmemoryMemoryInst table.host.rows slot.val)
        entry row status := by
  by_cases gone : row.incarnation.state = .Closed
  · exact status_closed laws at_ sends gone
  · exact status_open laws at_ sends gone

end StackGlue.Poll
