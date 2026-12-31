import StackProofs.Top.Glue.PollReturnsTcpTable

/-! # The TCP table never gets shorter

No public call takes an entry out of the table, and where rows keep the memory they came with none adds one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The table has `size` entries, or more where rows take their memory at an open. -/
def TcpEntriesFrom (tcp : sockets.TcpMemory TM TE B G C O) (size : Nat) (table : TcpSocks) : Prop :=
  ∀ entries, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries →
    size ≤ entries.length ∧ (tcp.AT_OPEN = ok false → entries.length = size)

variable (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include entriesLaw

theorem tcpEntriesFrom_frame (size : Nat) : TcpSettingsFrame tcp (TcpEntriesFrom tcp size) where
  same sized kept := by unfold TcpEntriesFrom; rw [kept]; exact sized
  forgot rooms sized final read := by
    obtain ⟨_, _, was, now, length, _⟩ := rooms.read entriesLaw
    cases Library.ok_inj (now.symm.trans read)
    exact length ▸ sized _ was
  written {before entries back slot next} sized lent _ := by
    intro final read
    obtain ⟨actual, restore, readBefore, native, readBack⟩ := entriesLaw before.entries
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans lent)
    cases Library.ok_inj ((readBack _ (by simp [Slice.length])).symm.trans read)
    simpa [Slice.length] using sized _ readBefore
  grown {before _ more} sized grown final read := by
    obtain ⟨was, _, readBefore, -⟩ := entriesLaw before.entries
    obtain ⟨_, now, is⟩ := grown.storage.entries _ readBefore
    cases Library.ok_inj (now.symm.trans read)
    obtain ⟨least, exact_⟩ := sized _ readBefore
    rw [Slice.length, is, List.length_append, List.length_replicate]
    refine ⟨Nat.le_add_right_of_le least, fun keeps => ?_⟩
    cases more with
    | false => exact exact_ keeps
    | true => cases Library.ok_inj (keeps.symm.trans (grown.gives rfl))

theorem tcpEntriesFrom_set (size : Nat) : TcpSettingsSet tcp (TcpEntriesFrom tcp size) := by
  intro before after handle options answer run sized final read
  obtain ⟨entries, _, readBefore, _⟩ := entriesLaw before.entries
  obtain ⟨_, readAfter, length, _⟩ := (tcp_set_options_kept entriesLaw run).kept.tags entries readBefore
  cases Library.ok_inj (readAfter.symm.trans read)
  exact length ▸ sized _ readBefore

omit entriesLaw

variable {p : PublicProfile} {before after : p.State}

theorem PublicCall.tcp_entries_from (call : PublicCall p before after)
    (kept : PublicTcpTableKept p before.sockets.tcp) {was now : Slice sockets.TcpEntry}
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok was)
    (readNow : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.sockets.tcp.entries = ok now) :
    was.length ≤ now.length ∧ (p.tcp.AT_OPEN = ok false → now.length = was.length) :=
  (tcpEntriesFrom_frame p.storage.tcpEntries was.length).step (tcpEntriesFrom_set p.storage.tcpEntries was.length)
    p.storage.tcpLayer p.storage.tcpMemory (call.socket_step kept.tagged)
    (fun _ again => by cases Library.ok_inj (read.symm.trans again); exact ⟨Nat.le_refl _, fun _ => rfl⟩) _ readNow

end StackGlue.Poll
