import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain
import StackProofs.Top.Glue.PollPublicNetListenerHandles

/-! # Reads of TCP reports on owned and borrowed storage, and on a removed socket -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Both reads on one table: what each answers and leaves, and that each finds
nothing at once after. -/
def TcpReportReadsReturn {TM TE B G C O : Type} (tcp : sockets.TcpMemory TM TE B G C O) : Prop :=
  ∀ (table : sockets.tcp.TcpSockets TM TE B G C O) (handle : sockets.TcpHandle),
    (∃ answer after, sockets.tcp_calls.TcpSockets.take_icmp_error tcp table handle = ok (answer, after) ∧
      TcpIcmpErrorRead tcp table handle answer after ∧
      sockets.tcp_calls.TcpSockets.take_icmp_error tcp after handle =
        ok (tcpReadAgain none answer, after)) ∧
    (∃ answer after, sockets.tcp_calls.TcpSockets.take_abandoned tcp table handle = ok (answer, after) ∧
      TcpAbandonedRead tcp table handle answer after ∧
      sockets.tcp_calls.TcpSockets.take_abandoned tcp after handle =
        ok (tcpReadAgain 0#u64 answer, after))

theorem tcpReportReadsReturn {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (writeBack : SliceMutId tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) : TcpReportReadsReturn tcp := by
  intro table handle
  obtain ⟨_, _, ran, read⟩ := tcpSockets_take_icmp_error_returns law table handle
  obtain ⟨_, _, ran', read'⟩ := tcpSockets_take_abandoned_returns law table handle
  exact ⟨⟨_, _, ran, read, read.again law writeBack⟩, _, _, ran', read', read'.again law writeBack⟩

theorem vecTcpSockets_report_reads : TcpReportReadsReturn vecTcpSocketsMemory :=
  tcpReportReadsReturn vecTcpEntriesLawful vecTcpEntries_sliceMutId

theorem borrowTcpSockets_report_reads : TcpReportReadsReturn borrowTcpSocketsMemory :=
  tcpReportReadsReturn borrowTcpEntriesLawful borrowTcpEntries_sliceMutId

/-- After native `remove_tcp`, both reads refuse the old handle and leave the
sockets as they were. -/
theorem tcp_report_reads_after_remove {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {handle : sockets.TcpHandle}
    (named : handle.tag ≠ 0#u64)
    (ran : sockets.SocketSet.remove_tcp tcp udp before handle = ok (.Ok (), after)) :
    sockets.tcp_calls.TcpSockets.take_icmp_error tcp after.tcp handle = ok (.Err (), after.tcp) ∧
    sockets.tcp_calls.TcpSockets.take_abandoned tcp after.tcp handle = ok (.Err (), after.tcp) := by
  have refused := (socketSet_remove_tcp_invalidates_handle law named ran).2.2.2.1
  exact ⟨tcpSockets_take_icmp_error_refused refused, tcpSockets_take_abandoned_refused refused⟩

end StackGlue.Poll
