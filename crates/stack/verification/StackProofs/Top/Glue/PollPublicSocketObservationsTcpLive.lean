import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveRead
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveStatus
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpOptions
import TcpLayer.Inv.TopInv.RowsInv

/-! # The public reads of a TCP connection, CLOSED or not, from the host's row invariant, in
both storage forms, and of a handle the table does not know -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}

/-- The four reads of the connection `row` return, each with its answer. -/
structure TcpLiveObservations (tcp : sockets.TcpMemory TM TE B G C O)
    (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) (table : sockets.tcp.TcpSockets TM TE B G C O)
    (handle : sockets.TcpHandle) (slot : Usize) (entry : sockets.TcpEntry) (row : conn.Conn B G) : Prop where
  status : ∃ status, sockets.tcp.TcpSockets.status tcp table handle = ok (.Ok status) ∧
    TcpLiveStatus (bufLaw laws) table entry row status
  readable : ∃ answer, sockets.tcp_data.TcpSockets.readable tcp table handle = ok answer ∧
    TcpLiveReadable (bufLaw laws) row answer
  peek : ∀ max, ∃ answer, sockets.tcp_data.TcpSockets.peek tcp table handle max = ok answer ∧
    TcpLivePeek (bufLaw laws) row max answer
  /-- It changes the table by no more than the count of shown octets of its own entry. -/
  peekSlice : ∀ out, ∃ answer after written,
    sockets.tcp_data.TcpSockets.peek_slice tcp table handle out = ok (answer, after, written) ∧
    StackEffect.TcpShownMoved tcp slot table after ∧ TcpLivePeekSlice (bufLaw laws) row out answer written

/-- From the row invariant of any TCP host the table holds. -/
theorem tcpSockets_live_observations {tcp : sockets.TcpMemory TM TE B G C O}
    (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {table : sockets.tcp.TcpSockets TM TE B G C O} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row : conn.Conn B G} {config key cookieKey deviceMtu cs l}
    (rows : RowsBody tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey deviceMtu table.host cs l)
    (at_ : TcpLiveAt tcp table handle slot entry row) : TcpLiveObservations tcp laws table handle slot entry row := by
  obtain ⟨n, count, _⟩ := rows.count_ok
  have inside : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (at_.rowAt.symm.trans (laws.rows.2.2.1 _ _ slot count (Nat.le_of_not_lt past)))
  have wf := rows.slot_wf slot row ⟨n, count, inside, at_.rowAt⟩
  exact ⟨tcpSockets_status_live laws at_ wf.send_ring,
    tcpSockets_readable_live laws at_ wf.recv_ring,
    tcpSockets_peek_live laws at_ wf.recv_ring,
    tcpSockets_peek_slice_live laws entries at_ wf.recv_ring⟩

theorem vecTcpSockets_live_observations {table} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row} {config key cookieKey deviceMtu cs l}
    (rows : RowsBody vecTcpMemory vecTcpStorageLaws config key cookieKey deviceMtu table.host cs l)
    (at_ : TcpLiveAt vecTcpSocketsMemory table handle slot entry row) :
    TcpLiveObservations vecTcpSocketsMemory vecTcpStorageLaws table handle slot entry row :=
  tcpSockets_live_observations (tcp := vecTcpSocketsMemory) vecTcpStorageLaws vecTcpEntriesLawful rows at_

theorem borrowTcpSockets_live_observations {table} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} {row} {config key cookieKey deviceMtu cs l}
    (rows : RowsBody borrowTcpMemory borrowTcpStorageLaws config key cookieKey deviceMtu table.host cs l)
    (at_ : TcpLiveAt borrowTcpSocketsMemory table handle slot entry row) :
    TcpLiveObservations borrowTcpSocketsMemory borrowTcpStorageLaws table handle slot entry row :=
  tcpSockets_live_observations (tcp := borrowTcpSocketsMemory) borrowTcpStorageLaws borrowTcpEntriesLawful rows at_

/-- A handle the table does not know, such as a removed socket's, is refused by all
five reads, and the buffer is as it was. -/
theorem tcpSockets_observations_refused {tcp : sockets.TcpMemory TM TE B G C O}
    {table : sockets.tcp.TcpSockets TM TE B G C O} {handle : sockets.TcpHandle} (max : Usize) (out : Slice U8)
    (refused : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ())) :
    sockets.tcp.TcpSockets.status tcp table handle = ok (.Err ()) ∧
    sockets.tcp.TcpSockets.options tcp table handle = ok (.Err ()) ∧
    sockets.tcp_data.TcpSockets.readable tcp table handle = ok (.Err .InvalidHandle) ∧
    sockets.tcp_data.TcpSockets.peek tcp table handle max = ok (.Err .InvalidHandle) ∧
    sockets.tcp_data.TcpSockets.peek_slice tcp table handle out = ok (.Err .InvalidHandle, table, out) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold sockets.tcp.TcpSockets.status
    simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · unfold sockets.tcp.TcpSockets.options
    simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · unfold sockets.tcp_data.TcpSockets.readable
    simp only [refused, Std.bind_ok]
  · unfold sockets.tcp_data.TcpSockets.peek
    simp only [refused, Std.bind_ok]
  · exact StackEffect.tcpSockets_peek_slice_effect.mpr (.badHandle refused)

end StackGlue.Poll
