import StackProofs.Effect.Sockets.TcpListen
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicReachedSettingsCalls
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveStatus
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsTable
import StackProofs.Top.Glue.PollReturnsTcpRowReads
import TcpLayer.Top.Calls.OpenPassive

/-! # What `status` tells of a TCP socket just told to listen -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- `finish_open` writes the name and the listen endpoint in the entry, and leaves the connection's state, name and
owner. -/
private theorem finish_open_entry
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

/-- After a listen that was taken, `status` tells a socket in LISTEN on the endpoint asked for. -/
theorem tcp_listen_status {before after : p.TcpTable} {m : PublicModel p} {handle : sockets.TcpHandle}
    {endpoint : sockets.ListenEndpoint} {found : Usize} (left : TcpTableLive p m after)
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before handle endpoint = ok (.Ok (), after))
    (names : sockets.tcp.TcpSockets.row_of p.tcp after handle = ok (.Ok found)) :
    endpoint.port ≠ 0#u16 ∧ ∃ status, sockets.tcp.TcpSockets.status p.tcp after handle = ok (.Ok status) ∧
      status.state = .Listen ∧ status.listen = endpoint := by
  obtain ⟨nonzero, slot, «name», mid, lookup, ⟨asked, bound, host, rfl, called⟩, finish⟩ := tcp_listen_taken ran
  obtain ⟨-, row, read, generation, owned, listens⟩ := TcpTop.open_passive_listens p.storage.tcpLayer called
  obtain ⟨kept, wrote⟩ := finish_open_entry finish
  obtain ⟨last, now, same⟩ := kept row read
  obtain ⟨_, _, _, place, _, _⟩ := tcpSockets_row_of_ok_iff.mp lookup
  obtain ⟨entries, entry, readEntries, place', there, tag⟩ := tcpSockets_row_of_ok_iff.mp names
  obtain rfl : found = slot := place'.trans place.symm
  obtain ⟨opened, listen⟩ := wrote entries entry readEntries there
  obtain ⟨status, told, fields⟩ := tcpSockets_status_live p.storage.tcpLayer (table := after) (handle := handle)
    (slot := found) (entry := entry) (row := last)
    { selected := names
      place := by rw [place']; simp
      entryAt := ⟨entries, readEntries, there⟩
      tag := tag
      opened := by rw [opened, same.generation, generation]
      rowAt := now
      owned := same.orphaned.trans owned } (left.rings now).1
  have state : last.incarnation.state = .Listen := same.state.trans listens
  exact ⟨nonzero, status, told, by rw [fields.state, state]; rfl, (fields.listen (by rw [state]; simp)).trans listen⟩

#print axioms tcp_listen_status

end StackGlue.Poll
