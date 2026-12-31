import StackProofs.Top.Glue.PollTcpSlotFrameSteps
import StackProofs.Top.Glue.PollPublicReachedSettingsCalls
import StackProofs.Top.Glue.PollTcpEntriesMetaEq
import StackProofs.Top.Glue.SliceEntryWritten

/-! # The entries after it is written which socket comes next

The entry that a handle finds names the socket asked for, and no entry changes its state, tag or generation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {before after : sockets.tcp.TcpSockets TM TE B G C O}
  {h : sockets.TcpHandle} {next : Option sockets.TcpHandle} {slot : Usize}
  (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
  (run : sockets.tcp_calls.TcpSockets.set_next tcp before h next = ok after)
include law run

theorem tcpSockets_set_next_metaEq : TcpEntriesMetaEq tcp before after := by
  intro es read
  rcases tcpSockets_set_next_written run with same | ⟨_, _, at_, lent, wrote, -⟩
  · exact TcpEntriesMetaEq.refl tcp before es read |>.imp fun _ is => same ▸ is
  · have ⟨again, now⟩ := tcp_entry_lent_written law lent wrote
    cases Library.ok_inj (again.symm.trans read)
    refine ⟨_, now, by simp [Slice.length], fun i e e' was is => ?_⟩
    rw [slice_getElem?_eq_val] at was is
    rw [slice_set_opt_map, was] at is
    cases is
    split <;> exact ⟨rfl, rfl, rfl⟩

theorem tcpSockets_next_of_written (row : sockets.tcp.TcpSockets.row_of tcp before h = ok (.Ok slot)) :
    sockets.tcp_calls.TcpSockets.next_of tcp after h = ok next := by
  have row' := tcpSockets_row_of_of_entriesMetaEq (tcpSockets_set_next_metaEq law run) row
  obtain ⟨es, e, read, -, here, -⟩ := tcpSockets_row_of_ok_iff.mp row
  obtain ⟨_, again, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj (row.symm.trans again)
  obtain ⟨⟨_, _⟩, lent, run⟩ := Library.bind_ok_inv run
  have ⟨again, now⟩ := tcp_entry_lent_written law lent (at_ := slot) (next := some { e with next }) rfl
  cases Library.ok_inj (again.symm.trans read)
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, here, Std.bind_ok] at run
  cases Library.ok_inj run
  simp only [sockets.tcp_calls.TcpSockets.next_of, row', now, Std.bind_ok, core.slice.Slice.get,
    slice_set_opt_some_getElem?_self _ _ _ (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val ..).symm.trans here)).1]

end StackGlue.Poll
