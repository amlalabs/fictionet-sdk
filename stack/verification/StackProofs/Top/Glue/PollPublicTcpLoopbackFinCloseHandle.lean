import StackProofs.Top.Glue.PollPublicTcpLoopbackFinSecondPoll
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore

/-! Native accepted-handle metadata survives client close and the first two polls. -/

open Aeneas Aeneas.Std Result fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Client close updates only the client entry. The actual accepted server's
entry and tag and successful native lookup therefore survive close poll two. -/
theorem loopback_second_close_server_handle
    {ifc : iface.InterfaceOf 7172#usize 6000#usize} {ss : AppVecSockets}
    {clientHandle serverHandle : sockets.TcpHandle}
    {server client receiver : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (first : LoopbackTcpFirstClosePoll ifc ss clientHandle server client extra)
    (second : LoopbackTcpSecondClosePoll first.ifcAfter first.socketsAfter first.frame receiver first.sent extra)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp serverHandle = ok (.Ok 0#usize)) :
    ∃ entry : sockets.TcpEntry,
      ss.tcp.entries.val[0]? = some entry ∧
      second.socketsAfter.tcp.entries.val[0]? = some entry ∧
      entry.tag = serverHandle.tag ∧
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory second.socketsAfter.tcp serverHandle = ok (.Ok 0#usize) := by
  obtain ⟨entries, entry, stored, index, found, tag⟩ := tcpSockets_row_of_ok_iff.mp lookup
  have native : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries =
      ok ss.tcp.entries.slice := rfl
  rw [native] at stored
  cases Library.ok_inj stored
  have next : second.socketsAfter.tcp.entries.val[0]? = some entry := by
    rw [second.entries]
    exact (first.otherEntry 0#usize (by decide)).trans found
  refine ⟨entry, found, next, tag, tcpSockets_row_of_ok_iff.mpr ?_⟩
  exact ⟨second.socketsAfter.tcp.entries.slice, entry, rfl, index, next, tag⟩

#print axioms loopback_second_close_server_handle

end StackGlue.Poll
