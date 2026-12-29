import StackProofs.Top.Glue.PollPublicSocketObservationsTcpState
import TcpLayer.Lemmas.Data.Recv.ReadableSpec
import FictionetStack.Groups.sockets_tcp_State
import FictionetStack.Groups.sockets_tcp_RecvError
import FictionetCore.Groups.addresses_Endpoint
import FictionetStack.Groups.sockets_tcp_TcpStatus_Insts_CoreCloneClone_clone
import FictionetStack.Groups.sockets_ListenEndpoint_Insts_CoreDefaultDefault_default
import FictionetStack.Groups.sockets_ListenEndpoint_Insts_CoreDefaultDefault
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_peek
import FictionetStack.Groups.sockets_tcp_TcpSockets_status

/-! # What the public reads of a TCP connection answer: the statement

The entry names the connection and the row has not been given away. The row may
be in any state. One that is CLOSED after a connection still gives the octets it
received in order, and then says how the connection ended. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- `handle` selects `entry`, which names the connection `row` on row `slot`, CLOSED or not. -/
structure TcpLiveAt (tcp : sockets.TcpMemory TM TE B G C O) (table : TcpSocks) (handle : sockets.TcpHandle)
    (slot : Usize) (entry : sockets.TcpEntry) (row : conn.Conn B G) : Prop
    extends TcpSocketAt tcp table handle slot entry where
  opened : entry.opened = some row.generation
  rowAt : tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
    table.host.rows slot = ok (some row)
  owned : row.orphaned = false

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

/-- The handshake is not done: a RECEIVE waits for it (RFC 9293 3.10.3). -/
def TcpReceiveBefore (row : conn.Conn B G) : Prop :=
  row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived

/-- How a CLOSED row says its connection ended, in the user's words. `none` is no
connection, or one the user ended. -/
def tcpEndError : Option user.CallError → sockets.tcp.RecvError
  | some .ConnectionClosing => .Finished
  | some .ConnectionReset => .Reset
  | some .ConnectionRefused => .Refused
  | some .ConnectionTimedOut => .TimedOut
  | _ => .InvalidState

/-- What a read finds when no octet of a connection is unread. -/
inductive TcpNothingUnread (row : conn.Conn B G) : core.result.Result Unit sockets.tcp.RecvError → Prop
  /-- CLOSE-WAIT is here for a row with no FIN marked, which native lets wait. -/
  | more (going : ¬ TcpReceiveEnded row) (open_ : TcpReceiveOpen row ∨ row.incarnation.state = .CloseWait) :
      TcpNothingUnread row (.Ok ())
  | notOpen (going : ¬ TcpReceiveEnded row) (before : TcpReceiveBefore row) : TcpNothingUnread row (.Ok ())
  | finished (ended : TcpReceiveEnded row) (other : row.incarnation.state ≠ .Listen) :
      TcpNothingUnread row (.Err .Finished)
  /-- A listening row has no connection to read. -/
  | listening (listens : row.incarnation.state = .Listen) : TcpNothingUnread row (.Err .InvalidState)
  | closed (going : ¬ TcpReceiveEnded row) (gone : row.incarnation.state = .Closed) :
      TcpNothingUnread row (.Err (tcpEndError row.incarnation.ended))

section
variable {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
  (law : PoolProofs.Lawful refB mutB) (row : conn.Conn B G)

/-- What `readable` answers on a connection. -/
inductive TcpLiveReadable : core.result.Result (Slice U8) sockets.tcp.RecvError → Prop
  | octets (first second : Slice U8) (unread : row.recv_buffer.len ≠ 0#usize)
      (runs : TcpUnreadRuns law row.recv_buffer first second) : TcpLiveReadable (.Ok first)
  | wouldBlock (none_ : row.recv_buffer.len = 0#usize) (why : TcpNothingUnread row (.Ok ())) :
      TcpLiveReadable (.Err .WouldBlock)
  | refused (error : sockets.tcp.RecvError) (none_ : row.recv_buffer.len = 0#usize)
      (why : TcpNothingUnread row (.Err error)) : TcpLiveReadable (.Err error)

/-- What `peek` answers on a connection: at most `max` octets, and of the first
run only. With `max` zero the answer is empty though octets are unread. -/
inductive TcpLivePeek (max : Usize) : core.result.Result (Slice U8) sockets.tcp.RecvError → Prop
  | octets (first second data : Slice U8) (unread : row.recv_buffer.len ≠ 0#usize)
      (runs : TcpUnreadRuns law row.recv_buffer first second) (value : data.val = first.val.take max.val) :
      TcpLivePeek max (.Ok data)
  | nothing (data : Slice U8) (none_ : row.recv_buffer.len = 0#usize) (why : TcpNothingUnread row (.Ok ()))
      (empty : data.val = []) : TcpLivePeek max (.Ok data)
  | refused (error : sockets.tcp.RecvError) (none_ : row.recv_buffer.len = 0#usize)
      (why : TcpNothingUnread row (.Err error)) : TcpLivePeek max (.Err error)

/-- What `peek_slice` answers on a connection, and the caller's buffer after it.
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

/-- What `status` answers on a connection. A CLOSED row shows its unread octets and nothing
else of the connection. -/
structure TcpLiveStatus {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
    (law : PoolProofs.Lawful refB mutB) (table : TcpSocks) (entry : sockets.TcpEntry) (row : conn.Conn B G)
    (status : sockets.tcp.TcpStatus) : Prop where
  state : status.state = tcpSocketState row.incarnation.state
  is_open : status.is_open = true ↔ row.incarnation.state ≠ .TimeWait ∧ row.incarnation.state ≠ .Closed
  is_listening : status.is_listening = true ↔ row.incarnation.state = .Listen
  is_active : status.is_active = true ↔
    row.incarnation.state ≠ .Listen ∧ row.incarnation.state ≠ .TimeWait ∧ row.incarnation.state ≠ .Closed
  may_send : status.may_send = true ↔ TcpMaySend row
  may_recv : status.may_recv = true ↔ TcpReceiveOpen row ∨ row.recv_buffer.len ≠ 0#usize
  can_send : status.can_send = true ↔
    TcpMaySend row ∧ row.send_buffer.len.val < (law.view row.send_buffer.storage).length
  can_recv : status.can_recv = true ↔ row.recv_buffer.len ≠ 0#usize
  recv_capacity : status.recv_capacity = table.receive_bytes
  send_capacity : status.send_capacity = table.send_bytes
  recv_queue : status.recv_queue = row.recv_buffer.len
  send_queue : row.incarnation.state ≠ .Closed → status.send_queue = row.send_buffer.len
  send_queue_closed : row.incarnation.state = .Closed → status.send_queue = 0#usize
  no_ends : row.incarnation.state = .Listen ∨ row.incarnation.state = .Closed →
    status.local = none ∧ status.remote = none
  ends : row.incarnation.state ≠ .Listen → row.incarnation.state ≠ .Closed → ∃ here there,
    addresses_of row.incarnation.ends.network = ok (here, there) ∧
    status.local = some ⟨here, row.incarnation.ends.local_port⟩ ∧
    status.remote = some ⟨there, row.incarnation.ends.remote_port⟩
  listen : row.incarnation.state ≠ .Closed → status.listen = entry.listen
  listen_closed : row.incarnation.state = .Closed →
    sockets.ListenEndpoint.Insts.CoreDefaultDefault.default = ok status.listen

end StackGlue.Poll
