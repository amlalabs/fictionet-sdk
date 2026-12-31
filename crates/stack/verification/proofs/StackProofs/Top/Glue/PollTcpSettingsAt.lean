import StackProofs.Top.Glue.PollPublicReachedSettingsTable
import StackProofs.Top.Glue.PollTcpSlotFrameSteps

/-! # The settings of one entry, over the calls that do not set them

Every write but those of `set_options` and `add_tcp` leaves them, that of an OPEN too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {slot at_ : Usize}
  {settings : sockets.tcp.Settings}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The entry at `slot` has the settings `settings`. -/
def TcpSettingsAt (tcp : sockets.TcpMemory TM TE B G C O) (slot : Usize) (settings : sockets.tcp.Settings)
    (table : TcpSocks) : Prop :=
  ∃ es e, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok es ∧ es[slot]? = some e ∧
    e.settings = settings

variable (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include law

private theorem TcpSettingsAt.write {one two : TcpSocks} {es : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE}
    {next : Option sockets.TcpEntry} (has : TcpSettingsAt tcp slot settings one)
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut one.entries = ok (es, back))
    (wrote : two.entries = back (es.set_opt at_ next))
    (left : ∀ new, next = some new → ∃ old, es[at_]? = some old ∧ new.settings = old.settings) :
    TcpSettingsAt tcp slot settings two := by
  obtain ⟨_, e, read, here, is⟩ := has
  have ⟨was, now⟩ := tcp_entry_lent_written law lent wrote
  rw [Library.ok_inj (read.symm.trans was)] at here
  cases next with
  | none => exact ⟨_, e, now, by rwa [slice_set_opt_none_getElem?], is⟩
  | some new =>
    by_cases same : slot = at_
    · subst same
      obtain ⟨_, there, kept⟩ := left new rfl
      cases here.symm.trans there
      exact ⟨_, new, now, slice_set_opt_some_getElem?_self es slot new
        (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val ..).symm.trans here)).1, kept.trans is⟩
    · exact ⟨_, e, now, (slice_set_opt_some_getElem?_ne es at_ slot new (Ne.symm same)).trans here, is⟩

theorem tcpSettingsAt_frame : TcpEntryFrame tcp (TcpSettingsAt tcp slot settings) where
  same := fun ⟨es, e, read, has⟩ same => ⟨es, e, same ▸ read, has⟩
  forgot rooms := fun ⟨_, e, read, here, is⟩ => by
    obtain ⟨_, es, was, now, length, same⟩ := rooms.read law
    cases Library.ok_inj (was.symm.trans read)
    have inside := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val ..).symm.trans here)).1
    have there : es[slot]? = some (es.val[slot.val]'(inside.trans_eq length.symm)) :=
      (slice_getElem?_eq_val ..).trans (List.getElem?_eq_getElem _)
    obtain ⟨_, before, rest⟩ := same slot.val _ ((slice_getElem?_eq_val ..).symm.trans there)
    cases ((slice_getElem?_eq_val ..).trans before).symm.trans here
    exact ⟨es, _, now, there, by rw [rest]; exact is⟩
  written has lent left := has.write law lent rfl fun new is =>
    have ⟨old, here, kept, _⟩ := left new is
    ⟨old, here, kept⟩

theorem tcpSettingsAt_opens : TcpOpenWritten tcp (TcpSettingsAt tcp slot settings) at_ :=
  fun has lent here wrote => has.write law lent wrote fun _ is => ⟨_, here, by cases is; rfl⟩

end StackGlue.Poll
