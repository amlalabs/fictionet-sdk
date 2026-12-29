import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinSecondPoll
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAnchor
import StackProofs.Lemmas.StandardMessages

/-! Native accepted-handle metadata survives client close and the first two polls. -/

open Aeneas Aeneas.Std Result fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Client close updates only the client entry. The actual accepted server's
entry and tag and successful native lookup therefore survive close poll two. -/
theorem loopback_second_close_server_handle
    {ifc : ifaceOn! lm 7172#usize standardMessages} {ss : AppVecSockets}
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

/-- Native client close changes only room on the selected client entry of
the same physical two- or three-slot arena. -/
theorem LoopbackTcpFirstClosePoll.entries_of_list
    {ifc : ifaceOn! lm 7172#usize standardMessages} {ss : AppVecSockets} {handle : sockets.TcpHandle}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (first : LoopbackTcpFirstClosePoll ifc ss handle server client extra)
    (serverEntry clientEntry : sockets.TcpEntry) (extraEntry : Option sockets.TcpEntry)
    (entries : ss.tcp.entries.val = loopbackEntriesList serverEntry clientEntry extraEntry) :
    first.socketsAfter.tcp.entries.val =
      loopbackEntriesList serverEntry { clientEntry with room := 0#usize } extraEntry := by
  have selected : ss.tcp.entries.val[1]? = some clientEntry := by rw [entries]; cases extraEntry <;> rfl
  have same := Option.some.inj (first.clientEntryAt.symm.trans selected)
  rw [first.entriesWriteback]
  change (ss.tcp.entries.slice.set_opt 1#usize (some { first.clientEntry with room := 0#usize })).val = _
  rw [Slice.set_opt_val_eq, list_set_opt_some, same]
  change ss.tcp.entries.val.set 1 { clientEntry with room := 0#usize } = _
  rw [entries]
  cases extraEntry <;> rfl

#print axioms loopback_second_close_server_handle
#print axioms LoopbackTcpFirstClosePoll.entries_of_list

end StackGlue.Poll
