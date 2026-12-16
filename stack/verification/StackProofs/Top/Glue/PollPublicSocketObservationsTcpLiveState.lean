import StackProofs.Top.Glue.PollPublicSocketObservationsTcpState
import TcpLayer.Lemmas.Data.Recv.ReadableSpec
import FictionetStack.Groups.sockets_tcp_State
import FictionetStack.Groups.sockets_tcp_RecvError
import FictionetStack.Groups.sockets_tcp_TcpStatus

/-! # What the public reads of a live TCP connection answer: the statement

Only a connection whose row is live: the entry names it, the row has not been
given away, and its state is not CLOSED. The CLOSED row is left out here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- `handle` selects `entry`, which names the live connection `row` on row `slot`. -/
structure TcpLiveAt (tcp : sockets.TcpMemory TM TE B G C O) (table : TcpSocks) (handle : sockets.TcpHandle)
    (slot : Usize) (entry : sockets.TcpEntry) (row : conn.Conn B G) : Prop
    extends TcpSocketAt tcp table handle slot entry where
  opened : entry.opened = some row.generation
  rowAt : tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
    table.host.rows slot = ok (some row)
  owned : row.orphaned = false
  live : row.incarnation.state ≠ .Closed

/-- The unread octets of `buffer`, as the two runs they lie in. The first ends at the
end of the storage when the octets pass it. -/
structure TcpUnreadRuns {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
    (law : PoolProofs.Lawful refB mutB) (buffer : ring.Ring B) (first second : Slice U8) : Prop where
  octets : first.val ++ second.val = ringBytes law buffer
  total : first.length + second.length = buffer.len.val
  firstRun : first.length = min buffer.len.val ((law.view buffer.storage).length - buffer.start.val)

/-- The peer sends no more: its FIN came, or the state says so. -/
def TcpReceiveEnded (row : conn.Conn B G) : Prop :=
  row.incarnation.recv.fin = true ∨ row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck ∨
    row.incarnation.state = .TimeWait

/-- A state in which more octets can come. -/
def TcpReceiveOpen (row : conn.Conn B G) : Prop :=
  row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .FinWait2

/-- What a read finds when no octet of a live connection is unread. -/
inductive TcpNothingUnread (row : conn.Conn B G) : core.result.Result Unit sockets.tcp.RecvError → Prop
  | more (going : ¬ TcpReceiveEnded row) (open_ : TcpReceiveOpen row) : TcpNothingUnread row (.Ok ())
  | finished (ended : TcpReceiveEnded row) : TcpNothingUnread row (.Err .Finished)
  /-- LISTEN, SYN-SENT or SYN-RECEIVED; native gives it too for CLOSE-WAIT with no FIN marked. -/
  | notOpen (going : ¬ TcpReceiveEnded row) (shut : ¬ TcpReceiveOpen row) : TcpNothingUnread row (.Err .InvalidState)

section
variable {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
  (law : PoolProofs.Lawful refB mutB) (row : conn.Conn B G)

/-- What `readable` answers on a live connection. -/
inductive TcpLiveReadable : core.result.Result (Slice U8) sockets.tcp.RecvError → Prop
  | octets (first second : Slice U8) (unread : row.recv_buffer.len ≠ 0#usize)
      (runs : TcpUnreadRuns law row.recv_buffer first second) : TcpLiveReadable (.Ok first)
  | wouldBlock (none_ : row.recv_buffer.len = 0#usize) (why : TcpNothingUnread row (.Ok ())) :
      TcpLiveReadable (.Err .WouldBlock)
  | refused (error : sockets.tcp.RecvError) (none_ : row.recv_buffer.len = 0#usize)
      (why : TcpNothingUnread row (.Err error)) : TcpLiveReadable (.Err error)

/-- What `peek` answers on a live connection: at most `max` octets, and of the first
run only. With `max` zero the answer is empty though octets are unread. -/
inductive TcpLivePeek (max : Usize) : core.result.Result (Slice U8) sockets.tcp.RecvError → Prop
  | octets (first second data : Slice U8) (unread : row.recv_buffer.len ≠ 0#usize)
      (runs : TcpUnreadRuns law row.recv_buffer first second) (value : data.val = first.val.take max.val) :
      TcpLivePeek max (.Ok data)
  | nothing (data : Slice U8) (none_ : row.recv_buffer.len = 0#usize) (why : TcpNothingUnread row (.Ok ()))
      (empty : data.val = []) : TcpLivePeek max (.Ok data)
  | refused (error : sockets.tcp.RecvError) (none_ : row.recv_buffer.len = 0#usize)
      (why : TcpNothingUnread row (.Err error)) : TcpLivePeek max (.Err error)

/-- What `peek_slice` answers on a live connection, and the caller's buffer after it.
It copies from both runs, so it can give more than `peek`. -/
inductive TcpLivePeekSlice (out : Slice U8) :
    core.result.Result Usize sockets.tcp.RecvError → Slice U8 → Prop
  | copied (count : Usize) (written : Slice U8) (unread : row.recv_buffer.len ≠ 0#usize)
      (counted : count.val = min out.length row.recv_buffer.len.val)
      (bytes : written.val = (ringBytes law row.recv_buffer).take count.val ++ out.val.drop count.val) :
      TcpLivePeekSlice out (.Ok count) written
  | nothing (none_ : row.recv_buffer.len = 0#usize) (why : TcpNothingUnread row (.Ok ())) :
      TcpLivePeekSlice out (.Ok 0#usize) out
  | refused (error : sockets.tcp.RecvError) (none_ : row.recv_buffer.len = 0#usize)
      (why : TcpNothingUnread row (.Err error)) : TcpLivePeekSlice out (.Err error) out

end

/-- The state a user reads for the layer's. -/
def tcpSocketState : conn.State → sockets.tcp.State
  | .Closed => .Closed | .Listen => .Listen | .SynSent => .SynSent | .SynReceived => .SynReceived
  | .Established => .Established | .FinWait1 => .FinWait1 | .FinWait2 => .FinWait2 | .CloseWait => .CloseWait
  | .Closing => .Closing | .LastAck => .LastAck | .TimeWait => .TimeWait

/-- The connection still takes octets to send. -/
def TcpMaySend (row : conn.Conn B G) : Prop :=
  (row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait) ∧ row.incarnation.send.fin = .None

/-- What `status` answers on a live connection. -/
structure TcpLiveStatus {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
    (law : PoolProofs.Lawful refB mutB) (table : TcpSocks) (entry : sockets.TcpEntry) (row : conn.Conn B G)
    (status : sockets.tcp.TcpStatus) : Prop where
  state : status.state = tcpSocketState row.incarnation.state
  is_open : status.is_open = true ↔ row.incarnation.state ≠ .TimeWait
  is_listening : status.is_listening = true ↔ row.incarnation.state = .Listen
  is_active : status.is_active = true ↔ row.incarnation.state ≠ .Listen ∧ row.incarnation.state ≠ .TimeWait
  may_send : status.may_send = true ↔ TcpMaySend row
  may_recv : status.may_recv = true ↔ TcpReceiveOpen row ∨ row.recv_buffer.len ≠ 0#usize
  can_send : status.can_send = true ↔
    TcpMaySend row ∧ row.send_buffer.len.val < (law.view row.send_buffer.storage).length
  can_recv : status.can_recv = true ↔ row.recv_buffer.len ≠ 0#usize
  recv_capacity : status.recv_capacity = table.receive_bytes
  send_capacity : status.send_capacity = table.send_bytes
  recv_queue : status.recv_queue = row.recv_buffer.len
  send_queue : status.send_queue = row.send_buffer.len
  listening : row.incarnation.state = .Listen → status.local = none ∧ status.remote = none
  ends : row.incarnation.state ≠ .Listen → ∃ here there,
    addresses_of row.incarnation.ends.network = ok (here, there) ∧
    status.local = some ⟨here, row.incarnation.ends.local_port⟩ ∧
    status.remote = some ⟨there, row.incarnation.ends.remote_port⟩
  listen : status.listen = entry.listen

end StackGlue.Poll
