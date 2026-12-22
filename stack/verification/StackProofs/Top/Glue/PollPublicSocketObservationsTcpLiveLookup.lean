import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveState
import StackProofs.Top.Glue.PollTcpRecvNone
import TcpLayer.Effect.Tcp.TcpStatusOf
import TcpLayer.Effect.Tcp.TcpStateOf
import TcpLayer.Effect.Ring.Room
import TcpLayer.Top.Calls.Reads
import FictionetStack.Groups.sockets_tcp_RecvError
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_empty
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_name

/-! # What the lower lookups give for a connection the socket names -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The unread octets as the two runs `Ring::front` gives. -/
theorem tcpUnreadRuns_of_front {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
    (law : PoolProofs.Lawful refB mutB) (buffer : ring.Ring B) (wf : RingWf law buffer) :
    ∃ first second, ring.Ring.front refB mutB buffer buffer.len = ok (first, second) ∧
      TcpUnreadRuns law buffer first second := by
  obtain ⟨first, second, run, octets⟩ := ring_front_spec law buffer wf
  obtain ⟨_, held, start, zero⟩ := wf
  have total : first.length + second.length = buffer.len.val := by
    have := congrArg List.length octets
    rw [List.length_append] at this
    refine this.trans ?_
    by_cases none_ : (law.view buffer.storage).length = 0
    · rw [(zero none_).2]
      have : (law.view buffer.storage).val.length = 0 := none_
      simp [ringBytes, ringSlice, this]
    · exact ringSlice_length _ _ _ (Nat.pos_of_ne_zero none_)
  refine ⟨first, second, run, octets, total, ?_⟩
  have size : ∀ s : Slice U8, (Slice.len s).val = s.length := fun s => Slice.len_val s
  cases (TcpEffect.front_effect refB mutB buffer buffer.len _).mp run with
  | empty view none_ =>
    have : buffer.len.val = 0 := by rw [none_]; rfl
    change 0 = _
    omega
  | @whole s stop _ view some_ stopAt fits part =>
    obtain rfl := Library.ok_inj (view.symm.trans (law.as_ref buffer.storage))
    have last : stop.val = buffer.start.val + buffer.len.val := by
      have := UScalar.add_equiv buffer.start buffer.len
      rw [stopAt] at this
      exact this.2.1
    have inside : stop.val ≤ (law.view buffer.storage).length := by rw [← size]; exact fits
    have : (TcpEffect.emptyRun).length = 0 := rfl
    omega
  | @split s stop over _ _ view some_ stopAt past toEnd wrapped fromStart =>
    obtain rfl := Library.ok_inj (view.symm.trans (law.as_ref buffer.storage))
    have last : stop.val = buffer.start.val + buffer.len.val := by
      have := UScalar.add_equiv buffer.start buffer.len
      rw [stopAt] at this
      exact this.2.1
    have outside : ¬ stop.val ≤ (law.view buffer.storage).length := by rw [← size]; exact past
    have inside : buffer.start.val ≤ (law.view buffer.storage).length := by
      by_cases none_ : (law.view buffer.storage).length = 0
      · have := zero none_; omega
      · exact Nat.le_of_lt (start (Nat.pos_of_ne_zero none_))
    obtain ⟨_, cut, _, length⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ({ start := buffer.start } :
        core.ops.range.RangeFrom Usize) (law.view buffer.storage) inside)
    obtain rfl := Library.ok_inj ((show _ = ok first from toEnd).symm.trans cut)
    have : first.length = (law.view buffer.storage).length - buffer.start.val := length
    omega

/-- The free octets of a send buffer. -/
theorem tcpSendRoom_of_wf {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
    (law : PoolProofs.Lawful refB mutB) (buffer : ring.Ring B) (wf : RingWf law buffer) :
    ∃ room, ring.Ring.room refB mutB buffer = ok room ∧
      room.val = (law.view buffer.storage).length - buffer.len.val := by
  obtain ⟨room, roomEq, roomVal, _⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := Slice.len (law.view buffer.storage)) (y := buffer.len)
      (by rw [Slice.len_val]; exact wf.2.1))
  exact ⟨room, (TcpEffect.room_lawful law buffer).trans roomEq, by rw [roomVal, Slice.len_val]⟩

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
        ⟨slot, row.generation⟩ = ok (first, second) ∧ TcpUnreadRuns (bufLaw laws) row.recv_buffer first second := by
  obtain ⟨first, second, run, runs⟩ := tcpUnreadRuns_of_front (bufLaw laws) row.recv_buffer received
  refine ⟨first, second, (TcpEffect.readable_effect _ _ _ _).mpr (.live (row := row) ?_ ?_), runs⟩
  · exact (TcpEffect.named_effect _ _ _ _).mpr (.live at_.rowAt ⟨rfl, at_.owned⟩)
  · rw [TcpEffect.ready_of_eq]
    exact run

/-- The layer's `status` of the connection, field by field, with the free octets of
its send buffer. -/
theorem TcpLiveAt.layer_status (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (live : row.incarnation.state ≠ .Closed)
    (sends : RingWf (bufLaw laws) row.send_buffer) :
    ∃ state here there room closed,
      tcp_state_of row.incarnation.state = ok (some state) ∧
      sockets.tcp.state_of (some state) = ok (tcpSocketState row.incarnation.state) ∧
      addresses_of row.incarnation.ends.network = ok (here, there) ∧
      ring.Ring.room tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer = ok room ∧
      room.val = ((bufLaw laws).view row.send_buffer.storage).length - row.send_buffer.len.val ∧
      stream.Tcp.status tcp.fictionet_layer_tcpmemoryMemoryInst table.host ⟨slot, row.generation⟩ = ok (some
        { state := state, ready := row.recv_buffer.len, queued := row.send_buffer.len, room := room
          closed_here := closed, closed_there := row.incarnation.recv.fin
          local_address := here, local_port := row.incarnation.ends.local_port
          remote_address := there, remote_port := row.incarnation.ends.remote_port }) := by
  obtain ⟨room, free, roomVal⟩ := tcpSendRoom_of_wf (bufLaw laws) row.send_buffer sends
  obtain ⟨here, there, ends⟩ : ∃ here there, addresses_of row.incarnation.ends.network = ok (here, there) := by
    cases row.incarnation.ends.network <;>
      simp [TcpEffect.addresses_of_eq, fictionet_core.addresses.Address.v4, fictionet_core.addresses.Address.v6, lift]
  obtain ⟨state, stateOf, socketOf⟩ : ∃ state, tcp_state_of row.incarnation.state = ok (some state) ∧
      sockets.tcp.state_of (some state) = ok (tcpSocketState row.incarnation.state) := by
    cases at' : row.incarnation.state <;>
      first
      | exact absurd at' live
      | exact ⟨_, by rw [TcpEffect.tcp_state_of_eq], by unfold sockets.tcp.state_of; rfl⟩
  obtain ⟨closed, closedEq⟩ : ∃ closed : Bool, (match row.incarnation.send.fin with
      | conn.Fin.None => ok true | conn.Fin.Queued => ok false | conn.Fin.Sent _ => ok false : Result Bool) = ok closed := by
    cases row.incarnation.send.fin <;> exact ⟨_, rfl⟩
  refine ⟨state, here, there, room, !closed, stateOf, socketOf, ends, free, roomVal, ?_⟩
  unfold stream.Tcp.status
  rw [at_.rowAt, Std.bind_ok]
  simp only [conn.Conn.matches_name_eq, at_.owned, Std.bind_ok, Bool.not_false, Bool.true_and, decide_true, ↓reduceIte]
  rw [TcpEffect.tcp_status_of_eq]
  simp only [stateOf, ends, free, Std.bind_ok, uncurry_apply_pair]
  cases fin : row.incarnation.send.fin <;> rw [fin] at closedEq <;> cases Library.ok_inj closedEq <;> simp

/-- A CLOSED row has no status in the layer. -/
theorem TcpLiveAt.layer_status_closed {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (gone : row.incarnation.state = .Closed) :
    stream.Tcp.status tcp.fictionet_layer_tcpmemoryMemoryInst table.host ⟨slot, row.generation⟩ = ok none := by
  unfold stream.Tcp.status
  rw [at_.rowAt, Std.bind_ok]
  simp only [conn.Conn.matches_name_eq, at_.owned, Std.bind_ok, Bool.not_false, Bool.true_and, decide_true, ↓reduceIte]
  rw [TcpEffect.tcp_status_of_eq]
  simp only [gone, TcpEffect.tcp_state_of_eq, Std.bind_ok]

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
