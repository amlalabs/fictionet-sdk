import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollPublicReachedSettingsCalls
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsSockets

/-! # An entry without a room stays without one

Only `send_room` gives a room. So an entry that has none (`TcpNoRoom`) has none after each step of a call on a listener,
also where the entry was freed and given to a new socket in between. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open StackEffect.StorageSliceVec (TcpMemoryLaws)
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {slot : Usize}

section

variable {before after : sockets.tcp.TcpSockets TM TE B G C O}

private theorem TcpNoRoom.of_rel (gone : TcpNoRoom tcp slot before)
    (rel : TcpEntriesRel tcp (fun e e' => e.room = 0#usize → e'.room = 0#usize) before after) :
    TcpNoRoom tcp slot after := by
  obtain ⟨es, e, read, here, no⟩ := gone
  obtain ⟨es', read', length, each⟩ := rel es read
  have inside : slot.val < es'.val.length :=
    (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans here)).1.trans_eq length.symm
  have here' := (slice_getElem?_eq_val es' slot).trans (List.getElem?_eq_getElem inside)
  exact ⟨es', _, read', here', each slot e _ here here' no⟩

variable (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include law

private theorem TcpNoRoom.written (gone : TcpNoRoom tcp slot before) {entries : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {at_ : Usize} {next : Option sockets.TcpEntry}
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut before.entries = ok (entries, back))
    (wrote : after.entries = back (entries.set_opt at_ next))
    (kept : ∀ e, entries[at_]? = some e → ∀ e', next = some e' → e.room = 0#usize → e'.room = 0#usize) :
    TcpNoRoom tcp slot after :=
  gone.of_rel (tcp_entry_written law (fun _ => id) lent wrote kept)

/-- To write which socket comes next leaves every room. -/
theorem tcpSockets_set_next_frame (slot : Usize) {handle next}
    (run : sockets.tcp_calls.TcpSockets.set_next tcp before handle next = ok after) :
    TcpSlotFrame tcp slot before after := by
  have alone := set_next_only run
  suffices entry : TcpEntryRoomKept tcp slot before after by
    rw [alone] at entry ⊢; exact ⟨⟨entry, rfl, id, id⟩, .of_rows rfl⟩
  rcases tcpSockets_set_next_written run with same | ⟨entries, _, at_, lent, wrote, -⟩
  · exact .of_same same
  · refine .of_update law (at_ := at_) (f := fun e : sockets.TcpEntry => { e with next }) lent ?_
      fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
    rw [wrote, entriesUpdated]
    cases entries[at_]? <;> rfl

/-- The writes of a poll give no room. -/
theorem tcpNoRoom_frame (slot : Usize) : TcpPollFrame tcp (TcpNoRoom tcp slot) where
  same gone same := by unfold TcpNoRoom; rw [same]; exact gone
  forgot rooms gone := gone.of_rel fun es read => by
    obtain ⟨_, new, was, now, length, same⟩ := rooms.read law
    cases Library.ok_inj (was.symm.trans read)
    refine ⟨new, now, length, fun i _ e' _ here' _ => ?_⟩
    obtain ⟨_, _, rfl⟩ := same i.val e' here'
    rfl
  unwritten gone lent wrote := gone.written law lent wrote fun _ _ _ eq => nomatch eq
  reported gone lent here wrote := gone.written law lent wrote fun _ there _ eq => by
    cases here.symm.trans there; cases eq; exact id
  freed gone _ lent here wrote := gone.written law lent wrote fun _ there _ eq => by
    cases here.symm.trans there; cases eq; exact id

end

variable {ss last : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {known : sockets.TcpHandle → Prop}
variable (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include law

private theorem TcpNoRoom.add_tcp (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (memory : TcpMemoryLaws tcp) (gone : TcpNoRoom tcp slot ss.tcp) (sized : StackEffect.TcpTableSized tcp ss.tcp)
    {buffers answer} (run : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, last)) :
    TcpNoRoom tcp slot last.tcp := by
  obtain ⟨_, larger, _, fitted, grown, given, -, entries⟩ := public_tcp_add_entries laws memory law sized run
  obtain ⟨es, e, read, here, no⟩ := gone
  obtain ⟨now, readNow, is⟩ := grown.storage.entries _ read
  have there : now[slot]? = some e := by
    rw [slice_getElem?_eq_val] at here ⊢
    rw [is, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1, here]
  refine TcpNoRoom.of_rel (before := fitted) ⟨now, e, given.entries ▸ readNow, there, no⟩ fun es read =>
    (entries es read).imp fun _ ⟨now, length, each⟩ => ⟨now, length, fun i e e' here here' no => ?_⟩
  rcases each i e e' here here' with rfl | ⟨-, _, _, -, rfl⟩
  · exact no
  · simp [StackEffect.newTcpEntry, sockets.TcpEntry.EMPTY]

/-- Each step of a call on a listener leaves an entry without a room as it is. -/
theorem TcpNoRoom.listener_step (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (memory : TcpMemoryLaws tcp) (gone : TcpNoRoom tcp slot ss.tcp) (sized : StackEffect.TcpTableSized tcp ss.tcp)
    (step : ListenerStep tcp udp known ss last) : TcpNoRoom tcp slot last.tcp := by
  cases step with
  | next _ run => exact gone.kept (tcpSockets_set_next_frame law slot run).entry
  | add run => exact gone.add_tcp law laws memory sized run
  | setOptions _ run => exact gone.kept (tcpSockets_set_options_frame laws law slot run).entry
  | listen _ run =>
    exact (tcpNoRoom_frame law slot).listen
      (fun _ _ _ _ _ _ _ _ _ _ gone lent _ wrote => gone.written law lent wrote fun _ _ _ eq _ => by cases eq; rfl) run gone
  | @release _ h _ run =>
    rcases StackEffect.socketSet_release_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨at_, _, _, released, _, rfl⟩
    · exact gone
    · by_cases own : slot = at_
      · obtain ⟨_, _, read, here, -⟩ := gone
        exact tcpSockets_release_no_room laws law read here (own ▸ released)
      · exact gone.kept (tcpSockets_release_other laws memory law own released).entry
  | @remove _ h _ run =>
    rcases StackEffect.socketSet_remove_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨at_, _, _, removed, _, rfl⟩
    · exact gone
    · by_cases own : slot = at_
      · obtain ⟨_, _, read, here, -⟩ := gone
        exact tcpSockets_remove_no_room laws law read here (own ▸ removed)
      · exact gone.kept (tcpSockets_remove_other laws memory law own removed).entry

end StackGlue.Poll
