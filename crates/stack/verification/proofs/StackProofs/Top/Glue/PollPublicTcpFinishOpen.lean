import StackProofs.Top.Glue.PollPublicReachedSettingsCalls
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsTable

/-! # What `finish_open` writes -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- `finish_open` writes the name and the listen endpoint in the entry, and leaves the connection's state, name and
owner. -/
theorem finish_open_entry
    {a b : p.TcpTable} {slot : Usize}
    {«name» : fictionet_interface_streams.tcp.TcpName} {endpoint : sockets.ListenEndpoint}
    (run : sockets.tcp.TcpSockets.finish_open p.tcp a slot «name» endpoint = ok b) :
    TcpRowSendKept p.tcp.fictionet_layer_tcpmemoryMemoryInst slot a.host b.host ∧
      ∀ entries entry, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref b.entries = ok entries →
        entries[slot]? = some entry → entry.opened = some «name».generation ∧ entry.listen = endpoint := by
  unfold sockets.tcp.TcpSockets.finish_open at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
  obtain ⟨⟨t, _⟩, write, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at run
  refine ⟨(tcpSockets_give_changed_frame p.storage.tcpLayer slot run).row, fun entries' entry read there => ?_⟩
  rw [(tcp_give_changed_keeps_entries run).entries] at read
  obtain ⟨held, back', readHeld, lent', stored⟩ := p.storage.tcpEntries a.entries
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (lent'.symm.trans lent))
  cases here : held[slot]? with
  | none =>
    rw [here] at write
    cases (Library.ok_pair_inj write).1
    cases Library.ok_inj ((stored (held.set_opt slot none) (by simp [Slice.length])).symm.trans read)
    rw [slice_set_opt_none_getElem?, here] at there
    cases there
  | some e =>
    rw [here] at write
    cases (Library.ok_pair_inj write).1
    cases Library.ok_inj ((stored (held.set_opt slot (some _)) (by simp [Slice.length])).symm.trans read)
    have inside := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans here)).1
    rw [slice_set_opt_some_getElem?_self held slot _ inside] at there
    cases there
    exact ⟨rfl, rfl⟩

end StackGlue.Poll
