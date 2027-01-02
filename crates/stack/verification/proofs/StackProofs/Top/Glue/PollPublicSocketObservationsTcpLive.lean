import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveRead
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveStatus
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpOptions

/-! # The public reads of a TCP connection, CLOSED or not, and of a handle the table does not know -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}

/-- The three reads of the connection `row` return, each with its answer. -/
structure TcpLiveObservations (tcp : sockets.TcpMemory TM TE B G C O)
    (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) (table : sockets.tcp.TcpSockets TM TE B G C O)
    (handle : sockets.TcpHandle) (slot : Usize) (entry : sockets.TcpEntry) (row : conn.Conn B G) : Prop where
  status : ∃ status, sockets.tcp.TcpSockets.status tcp table handle = ok (.Ok status) ∧
    TcpLiveStatus (bufLaw laws) (TcpProtoSpec.HostCalls.rowPlaces tcp.fictionet_layer_tcpmemoryMemoryInst
      table.host.rows slot.val) entry row status
  peek : ∀ max, ∃ answer, sockets.tcp_data.TcpSockets.peek tcp table handle max = ok answer ∧
    TcpLivePeek (bufLaw laws) row max answer
  /-- It changes the table by no more than the count of shown octets of its own entry. -/
  peekSlice : ∀ out, ∃ answer after written,
    sockets.tcp_data.TcpSockets.peek_slice tcp table handle out = ok (answer, after, written) ∧
    StackEffect.TcpShownMoved tcp slot table after ∧ TcpLivePeekSlice (bufLaw laws) row out answer written

/-- A handle the table does not know, such as a removed socket's, is refused by all
four reads, and the buffer is as it was. -/
theorem tcpSockets_observations_refused {tcp : sockets.TcpMemory TM TE B G C O}
    {table : sockets.tcp.TcpSockets TM TE B G C O} {handle : sockets.TcpHandle} (max : Usize) (out : Slice U8)
    (refused : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ())) :
    sockets.tcp.TcpSockets.status tcp table handle = ok (.Err ()) ∧
    sockets.tcp.TcpSockets.options tcp table handle = ok (.Err ()) ∧
    sockets.tcp_data.TcpSockets.peek tcp table handle max = ok (.Err .InvalidHandle) ∧
    sockets.tcp_data.TcpSockets.peek_slice tcp table handle out = ok (.Err .InvalidHandle, table, out) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sockets.tcp.TcpSockets.status
    simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · unfold sockets.tcp.TcpSockets.options
    simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · unfold sockets.tcp_data.TcpSockets.peek
    simp only [refused, Std.bind_ok]
  · exact StackEffect.tcpSockets_peek_slice_effect.mpr (.badHandle refused)

end StackGlue.Poll
