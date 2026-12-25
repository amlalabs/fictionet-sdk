import StackProofs.Acceptance.Reads
import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveState

/-! # The status of a TCP socket: the fields the row alone gives

Fields of `TcpStatusOf` that compare parts of one answer, for a socket whose entry names the
connection of its row (`TcpLiveStatus`): `isOpen`, `isListening`, `isActive`, `mayRecv`, the first half
of `ready`, and `listen`. No record is read here.

Fields of an arm of `CallShows.reads`, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Classical
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {TM TE B G C O : Type} {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
  {law : PoolProofs.Lawful refB mutB} {table : sockets.tcp.TcpSockets TM TE B G C O} {entry : sockets.TcpEntry}
  {row : conn.Conn B G} {status : sockets.tcp.TcpStatus}

theorem tcpStatus_closed_iff (seen : TcpLiveStatus law table entry row status) :
    status.state = .Closed ↔ row.incarnation.state = .Closed := by
  rw [seen.state]; cases row.incarnation.state <;> simp [tcpSocketState]

theorem tcpStatus_listen_iff (seen : TcpLiveStatus law table entry row status) :
    status.state = .Listen ↔ row.incarnation.state = .Listen := by
  rw [seen.state]; cases row.incarnation.state <;> simp [tcpSocketState]

/-- "Neither CLOSED nor TIME-WAIT." -/
theorem tcpStatus_isOpen (seen : TcpLiveStatus law table entry row status) :
    status.is_open = true ↔ status.state ≠ .Closed ∧ status.state ≠ .TimeWait := by
  rw [seen.is_open, seen.state]; cases row.incarnation.state <;> simp [tcpSocketState]

/-- "In LISTEN." -/
theorem tcpStatus_isListening (seen : TcpLiveStatus law table entry row status) :
    status.is_listening = true ↔ status.state = .Listen := by
  rw [seen.is_listening, tcpStatus_listen_iff seen]

/-- "Neither CLOSED, LISTEN nor TIME-WAIT." -/
theorem tcpStatus_isActive (seen : TcpLiveStatus law table entry row status) :
    status.is_active = true ↔ status.state ≠ .Closed ∧ status.state ≠ .Listen ∧ status.state ≠ .TimeWait := by
  rw [seen.is_active, seen.state]; cases row.incarnation.state <;> simp [tcpSocketState]

/-- The states in which octets may still come, or an octet is unread. -/
theorem tcpStatus_mayRecv (seen : TcpLiveStatus law table entry row status) :
    status.may_recv = true ↔ status.state = .Established ∨ status.state = .FinWait1 ∨
      status.state = .FinWait2 ∨ status.can_recv = true := by
  rw [seen.may_recv, seen.can_recv, seen.state]
  unfold TcpReceiveOpen
  cases row.incarnation.state <;> simp [tcpSocketState]

/-- The queue is empty exactly when no octet is ready. -/
theorem tcpStatus_ready_empty (seen : TcpLiveStatus law table entry row status) :
    status.recv_queue = 0#usize ↔ status.can_recv = false := by
  rw [seen.recv_queue, ← Bool.not_eq_true, seen.can_recv, not_not]

/-- What the program had the socket listen on, and nothing once it is CLOSED. -/
theorem tcpStatus_listen {p : PublicProfile} {set : p.Sockets} {g : Program} {handle : sockets.TcpHandle}
    (seen : TcpLiveStatus law table entry row status) (socket : TcpSocketOf set g handle entry) :
    status.listen = if status.state = .Closed then ⟨none, 0#u16⟩
      else (g.listens handle).getD ⟨none, 0#u16⟩ := by
  by_cases gone : row.incarnation.state = .Closed
  · rw [ite_eq_left ((tcpStatus_closed_iff seen).mpr gone)]
    have read := seen.listen_closed gone
    unfold sockets.ListenEndpoint.Insts.CoreDefaultDefault.default at read
    exact (Library.ok_inj read).symm
  · rw [ite_eq_right fun is => gone ((tcpStatus_closed_iff seen).mp is), seen.listen gone, socket.listens]

#print axioms tcpStatus_mayRecv
#print axioms tcpStatus_listen

end StackAccept
