import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveLookup
import FictionetStack.Groups.sockets_tcp_TcpSockets_status

/-! # The native result of `status` on a live connection -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

theorem tcpSockets_status_live (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry} {row : conn.Conn B G}
    (at_ : TcpLiveAt tcp table handle slot entry row) (sends : RingWf (bufLaw laws) row.send_buffer) :
    ∃ status, sockets.tcp.TcpSockets.status tcp table handle = ok (.Ok status) ∧
      TcpLiveStatus (bufLaw laws) table entry row status := by
  obtain ⟨state, here, there, room, closed, stateOf, socketOf, ends, free, roomVal, status⟩ :=
    at_.layer_status laws sends
  obtain ⟨entries, read, entryAt⟩ := at_.entryAt
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) entries slot =
      ok (some entry) := by rw [← entryAt]; rfl
  have stateAt : sockets.tcp.TcpSockets.state_at tcp table slot = ok (tcpSocketState row.incarnation.state) := by
    unfold sockets.tcp.TcpSockets.state_at stream.Tcp.row_state
    simp only [at_.rowAt, stateOf, socketOf, Std.bind_ok]
  have live := at_.live
  have roomPos : room > 0#usize ↔ row.send_buffer.len.val < ((bufLaw laws).view row.send_buffer.storage).length := by
    change 0 < room.val ↔ _
    omega
  have unread : row.recv_buffer.len > 0#usize ↔ row.recv_buffer.len ≠ 0#usize := by
    constructor
    · intro h none_
      rw [none_] at h
      exact absurd h (lt_irrefl _)
    · intro h
      exact Nat.pos_of_ne_zero fun zero => h (UScalar.eq_of_val_eq zero)
  unfold sockets.tcp.TcpSockets.status sockets.tcp.TcpSockets.status_at
  simp only [at_.selected, core.result.Result.Insts.CoreOpsTry.branch, stateAt, at_.name_at, status, Std.bind_ok,
    uncurry_apply_pair]
  unfold stream.Tcp.row_may_send stream.Tcp.row_may_recv stream.Tcp.row_can_send stream.Tcp.row_ready
    sockets.tcp.TcpSockets.listened_at
  simp only [at_.rowAt, read, get, free, Std.bind_ok]
  cases at' : row.incarnation.state
  case Closed => exact absurd at' live
  all_goals
    cases fin : row.incarnation.send.fin <;> by_cases some_ : row.recv_buffer.len > 0#usize <;>
    · refine ⟨_, by simp [tcpSocketState, some_]; rfl, ?_⟩
      have none_ := unread.not.mp
      constructor <;> simp_all [tcpSocketState, TcpMaySend, TcpReceiveOpen]

end StackGlue.Poll
