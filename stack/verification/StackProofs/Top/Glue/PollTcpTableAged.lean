import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpTable
import StackProofs.Top.Glue.PollPublicReachedSettingsTable

/-! # What a poll writes in the TCP entries

A poll writes the two reports of a connection in its entry, may forget the room, and makes an entry free that its
socket left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- What a poll may write in an entry. -/
def TcpEntryAged (before after : sockets.TcpEntry) : Prop :=
  ∃ icmp abandoned room, after = { before with icmp, abandoned, room } ∨
    before.state = .Leaving ∧ after = { before with icmp, abandoned, room, state := .Free }

namespace TcpEntryAged

variable {a b : sockets.TcpEntry}

theorem refl (a : sockets.TcpEntry) : TcpEntryAged a a := ⟨a.icmp, a.abandoned, a.room, .inl rfl⟩

theorem trans (a b c : sockets.TcpEntry) (first : TcpEntryAged a b) (second : TcpEntryAged b c) :
    TcpEntryAged a c := by
  obtain ⟨_, _, _, rfl | ⟨left_, rfl⟩⟩ := first <;> obtain ⟨icmp, abandoned, room, rfl | ⟨again, rfl⟩⟩ := second
  · exact ⟨icmp, abandoned, room, .inl rfl⟩
  · exact ⟨icmp, abandoned, room, .inr ⟨again, rfl⟩⟩
  · exact ⟨icmp, abandoned, room, .inr ⟨left_, rfl⟩⟩
  · cases again

theorem tag (aged : TcpEntryAged a b) : b.tag = a.tag := by
  obtain ⟨_, _, _, rfl | ⟨_, rfl⟩⟩ := aged <;> rfl

theorem generation (aged : TcpEntryAged a b) : b.generation = a.generation := by
  obtain ⟨_, _, _, rfl | ⟨_, rfl⟩⟩ := aged <;> rfl

/-- An entry in use by a socket is written its reports and its room alone. -/
theorem of_named (aged : TcpEntryAged a b) (named : a.state = .Named) :
    ∃ icmp abandoned room, b = { a with icmp, abandoned, room } := by
  obtain ⟨icmp, abandoned, room, rfl | ⟨left_, _⟩⟩ := aged
  · exact ⟨icmp, abandoned, room, rfl⟩
  · cases named.symm.trans left_

end TcpEntryAged

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {a b : sockets.tcp.TcpSockets TM TE B G C O}
  {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {slot : Usize} {old : sockets.TcpEntry}
  (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

/-- An entry the sweep asked about, and was told its socket left, is Leaving. -/
private theorem leaving_state (asked : sockets.tcp.TcpSockets.leaving tcp a slot = ok true)
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back))
    (here : entries[slot]? = some old) : old.state = .Leaving := by
  obtain ⟨_, read, left_⟩ := StackEffect.tcpSockets_leaving_iff.mp asked
  obtain ⟨_, _, read0, lent0, _⟩ := tcpEntries a.entries
  cases Library.ok_inj (lent0.symm.trans lent)
  cases Library.ok_inj (read0.symm.trans read)
  rw [here] at left_
  have gone : StackEffect.isLeaving old = true := left_.symm
  unfold StackEffect.isLeaving at gone
  split at gone <;> first | assumption | cases gone

/-- An aged entry in the place of the one lent. -/
private theorem write_aged
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back))
    (here : entries[slot]? = some old) {new : sockets.TcpEntry}
    (wrote : b.entries = back (entries.set_opt slot (some new)))
    (aged : TcpEntryAged old new) : TcpEntriesRel tcp TcpEntryAged a b :=
  tcp_entry_written tcpEntries .refl lent wrote fun _ there _ is =>
    Option.some.inj (here.symm.trans there) ▸ Option.some.inj is ▸ aged

private theorem rooms_forgotten (forgot : StackEffect.RoomsForgot tcp a b) : TcpEntriesRel tcp TcpEntryAged a b := by
  intro es read
  obtain ⟨old, new, was, now, length, same⟩ := forgot.read tcpEntries
  obtain rfl := Library.ok_inj (was.symm.trans read)
  refine ⟨new, now, length, fun i e e' here here' => ?_⟩
  obtain ⟨_, at_, rfl⟩ := same i.val e' here'
  obtain rfl := Option.some.inj (at_.symm.trans here)
  exact ⟨_, _, _, .inl rfl⟩

/-- Every poll keeps it: the entries are those of `start`, aged. -/
theorem TcpPollFrame.aged (start : sockets.tcp.TcpSockets TM TE B G C O) :
    TcpPollFrame tcp (TcpEntriesRel tcp TcpEntryAged start) where
  same aged same := by
    unfold TcpEntriesRel
    rw [same.entries]
    exact aged
  forgot rooms aged := aged.trans .trans (rooms_forgotten tcpEntries rooms)
  unwritten aged lent wrote := aged.trans .trans
    (tcp_entry_written tcpEntries .refl lent wrote.entries fun _ _ _ no => nomatch no)
  reported aged lent here wrote := aged.trans .trans
    (write_aged tcpEntries lent here wrote.entries ⟨_, _, _, .inl rfl⟩)
  freed aged leaving lent here wrote := aged.trans .trans
    (write_aged tcpEntries lent here wrote.entries ⟨_, _, _, .inr ⟨leaving_state tcpEntries leaving lent here, rfl⟩⟩)

#print axioms TcpPollFrame.aged

end StackGlue.Poll
