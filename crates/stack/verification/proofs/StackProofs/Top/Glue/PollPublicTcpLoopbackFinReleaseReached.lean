import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAfterEcho
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinCloseHandle
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinServerRelease
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoOptionsPair
import StackProofs.Lemmas.StandardMessages

/-! Native status, close and release of the original accepted socket after echo. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

/-- The accepted entry read at the real fifth echo output also belongs to the
receiving CloseWait row after the second close. -/
structure LoopbackTcpEchoAcceptedRelease
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra client out serverEnd}
    (two : LoopbackTcpEchoFirstTwoClose echo) (server : sockets.TcpHandle) where
  entry : sockets.TcpEntry
  entryBefore : echo.fifth.socketsAfter.tcp.entries.val[0]? = some entry
  entryAt : two.second.socketsAfter.tcp.entries.val[0]? = some entry
  tag : entry.tag = server.tag
  lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory two.second.socketsAfter.tcp server =
    ok (.Ok 0#usize)
  status : sockets.tcp.TcpStatus
  statusCall : sockets.tcp.TcpSockets.status vecTcpSocketsMemory two.second.socketsAfter.tcp server =
    ok (.Ok status)
  state : status.state = .CloseWait
  mayRecv : status.may_recv = false
  sendQueue : status.send_queue = 0#usize
  recvQueue : status.recv_queue = 0#usize
  release : LoopbackTcpServerCloseRelease two.second.socketsAfter server entry
    (loopbackPureAckSentRow two.receiver) two.first.sent extra

/-- Read the actual accepted socket's native status, close it, then release
it before the next poll. The old handle is invalid on the returned sockets. -/
theorem LoopbackTcpEchoFirstTwoClose.releaseAccepted
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra client out serverEnd}
    (two : LoopbackTcpEchoFirstTwoClose echo) (server : sockets.TcpHandle)
    (tagNonzero : server.tag ≠ 0#u64) (owned : sent.orphaned = false)
    (named : LoopbackEchoServerName echo.fifth.socketsAfter.tcp server sent.generation) :
    Nonempty (LoopbackTcpEchoAcceptedRelease two server) := by
  obtain ⟨entry, entryBefore, entryAt, tag, lookup⟩ :=
    loopback_second_close_server_handle two.first two.second named.row
  have opened := loopback_server_entry_opened_of_recv_name echo.fifth.socketsAfter entry
    sent.generation entryBefore named.recvName
  have generation := two.received.generation.trans echo.serverReadback.generation
  have entryOpened : entry.opened = some two.receiver.generation := opened.trans (congrArg some generation).symm
  have receiverOwned := two.received.ownership.trans (echo.serverReadback.ownership.trans owned)
  have sendEmpty := (congrArg ring.Ring.len two.received.sendRing).trans two.ready.sendEmpty
  have recvEmpty := (congrArg ring.Ring.len two.received.recvRing).trans two.peer.recvLen
  have rowAt := loopbackTcpRowsOf_row0 (loopbackPureAckSentRow two.receiver) two.first.sent extra
  rw [← two.second.rows] at rowAt
  obtain ⟨status, statusCall, state, mayRecv, sendQueue, recvQueue⟩ :=
    tcpSockets_status_closeWait_empty (row := loopbackPureAckSentRow two.receiver)
      lookup entryAt entryOpened rowAt two.received.state
      receiverOwned sendEmpty recvEmpty
  obtain ⟨release⟩ := loopback_native_server_close_release_after_second two.second server entry
    entryAt lookup tagNonzero entryOpened two.received.state receiverOwned
    (by rw [two.received.window.1]; decide) (two.readback.fin.trans two.peer.fin) sendEmpty two.noReports
    (two.readback.arrival.now.trans two.peer.now)
  exact ⟨⟨entry, entryBefore, entryAt, tag, lookup, status, statusCall, state, mayRecv, sendQueue, recvQueue, release⟩⟩

#print axioms LoopbackTcpEchoFirstTwoClose.releaseAccepted

end StackGlue.Poll
