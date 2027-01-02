import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveState
import StackProofs.Top.Glue.PollTcpRecvNone
import TcpLayer.Effect.Tcp.TcpStateOf
import TcpLayer.Top.Calls.Reads
import TcpLayer.Top.Calls.Status
import FictionetStack.Groups.sockets_tcp_RecvError
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_empty
import FictionetStack.Groups.sockets_tcp_data_recv_error

/-! # What the lower lookups give for a connection the socket names -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The entry names the row's connection. -/
theorem TcpLiveAt.name_at {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) :
    sockets.tcp.TcpSockets.name_at tcp table slot = ok (some ⟨slot, row.generation⟩) := by
  obtain ⟨entries, read, entryAt⟩ := at_.entryAt
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) entries slot =
      ok (some entry) := by rw [← entryAt]; rfl
  unfold sockets.tcp.TcpSockets.name_at
  simp only [read, get, Std.bind_ok, at_.opened]

theorem TcpLiveAt.recv_name {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) :
    sockets.tcp_data.TcpSockets.recv_name tcp table slot = ok (.Ok ⟨slot, row.generation⟩) := by
  unfold sockets.tcp_data.TcpSockets.recv_name
  simp only [at_.name_at, Std.bind_ok]

/-- The layer's `readable` gives the two runs of the receive ring. -/
theorem TcpLiveAt.readable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (received : RingWf (bufLaw laws) row.recv_buffer) :
    ∃ first second, stream.Tcp.readable tcp.fictionet_layer_tcpmemoryMemoryInst table.host
        ⟨slot, row.generation⟩ = ok (first, second) ∧
      TcpTop.UnreadRuns (bufLaw laws) row.recv_buffer first second :=
  TcpTop.readable_row (nm := ⟨slot, row.generation⟩) (bufLaw laws) at_.rowAt ⟨rfl, at_.owned⟩ received

/-- The layer's `status` of the connection, field by field, with the free octets of
its send buffer. -/
theorem TcpLiveAt.layer_status (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (live : row.incarnation.state ≠ .Closed)
    (sends : RingWf (bufLaw laws) row.send_buffer) :
    ∃ status,
      sockets.tcp.state_of (some status.state) = ok (tcpSocketState row.incarnation.state) ∧
      TcpTop.StatusOf tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst row status ∧
      status.room.val = ((bufLaw laws).view row.send_buffer.storage).length - row.send_buffer.len.val ∧
      stream.Tcp.status tcp.fictionet_layer_tcpmemoryMemoryInst table.host ⟨slot, row.generation⟩ =
        ok (some status) := by
  obtain ⟨status, run, said, room⟩ :=
    TcpTop.status_held (nm := ⟨slot, row.generation⟩) at_.rowAt ⟨rfl, at_.owned⟩ live sends
  refine ⟨status, ?_, said, room, run⟩
  have stateOf := said.state
  cases at' : row.incarnation.state <;> rw [at', TcpEffect.tcp_state_of_eq] at stateOf <;>
    first
    | exact absurd at' live
    | (rw [← Library.ok_inj stateOf]; unfold sockets.tcp.state_of; rfl)

/-- A CLOSED row has no status in the layer. -/
theorem TcpLiveAt.layer_status_closed {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (gone : row.incarnation.state = .Closed) :
    stream.Tcp.status tcp.fictionet_layer_tcpmemoryMemoryInst table.host ⟨slot, row.generation⟩ = ok none :=
  TcpTop.status_none (nm := ⟨slot, row.generation⟩) at_.rowAt fun _ same _ => Option.some.inj same ▸ gone

/-- The layer finds the row by the entry's name, CLOSED or not. -/
theorem TcpLiveAt.named {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row : conn.Conn B G} (at_ : TcpLiveAt tcp table handle slot entry row) :
    stream.Tcp.named tcp.fictionet_layer_tcpmemoryMemoryInst table.host ⟨slot, row.generation⟩ = ok (some row) :=
  (TcpEffect.named_effect _ _ _ _).mpr (.live at_.rowAt ⟨rfl, at_.owned⟩)

/-- What native decides when no octet is unread. -/
theorem TcpLiveAt.recv_empty {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row : conn.Conn B G} (at_ : TcpLiveAt tcp table handle slot entry row)
    (none_ : row.recv_buffer.len = 0#usize) :
    ∃ answer, sockets.tcp_data.TcpSockets.recv_empty tcp table ⟨slot, row.generation⟩ = ok answer ∧
      TcpNothingUnread row answer := by
  have read := TcpTop.read_refusal_nothing (who := ⟨slot, row.generation⟩) at_.rowAt rfl at_.owned none_
  by_cases heard : row.incarnation.state = .Listen
  · exact ⟨_, by rw [tcp_recv_empty_eq (tcp_listens_true at_.rowAt heard) read, ite_eq_left rfl], .listening heard⟩
  rw [tcp_recv_empty_eq (tcp_listens_false at_.rowAt heard) read, ite_eq_right (by decide)]
  unfold TcpTop.readEnd TcpEffect.receiveEnd sockets.tcp_data.recv_error
  cases fin : row.incarnation.recv.fin with
  | true => exact ⟨_, by simp [TcpTop.toldAs], .finished (.inl fin) heard⟩
  | false =>
    cases at' : row.incarnation.state
    case Closed =>
      refine ⟨_, ?_, .closed (by simp [TcpReceiveEnded, fin, at']) at'⟩
      rcases row.incarnation.ended with _ | why
      · simp [TcpTop.toldAs, tcpEndError]
      · cases why <;> simp [TcpTop.toldAs, tcpEndError]
    case Established | FinWait1 | FinWait2 =>
      exact ⟨_, by simp, .more (by simp [TcpReceiveEnded, fin, at']) (.inl (by simp [TcpReceiveOpen, at']))⟩
    case CloseWait => exact ⟨_, by simp, .more (by simp [TcpReceiveEnded, fin, at']) (.inr at')⟩
    case Closing | LastAck | TimeWait =>
      exact ⟨_, by simp [TcpTop.toldAs], .finished (by simp [TcpReceiveEnded, at']) heard⟩
    case Listen => exact absurd at' heard
    all_goals
      exact ⟨_, by simp, .notOpen (by simp [TcpReceiveEnded, fin, at']) (by simp [TcpReceiveBefore, at'])⟩

end StackGlue.Poll
