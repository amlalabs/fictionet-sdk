import StackProofs.Effect.AddTcp
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpTable

/-! # What `add_tcp` does to the entries

Whatever it answers, every entry of the grown table is as it was, but for a free one that is now a new socket's. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open StackEffect (TcpRowGiven TcpTableGrown TcpTableSized newTcpEntry)
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

/-- `now` is the entry there was, or a new socket's where that one was free. -/
def KeptOrNew (was now : sockets.TcpEntry) : Prop :=
  now = was ∨ was.state = .Free ∧ ∃ generation tag, tag ≠ 0#u64 ∧ now = newTcpEntry generation tag

/-- `add_tcp` grows the table (`larger`), gives a row its memory (`fitted`) and writes at most one entry. -/
theorem public_tcp_add_entries (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (memory : TcpMemoryLaws tcp) (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) (sized : TcpTableSized tcp ss.tcp) {answer}
    {buffers} (run : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after)) :
    ∃ more larger found fitted, TcpTableGrown tcp ss.tcp larger more ∧ TcpRowGiven tcp larger buffers found fitted ∧
      after.tcp = { fitted with entries := after.tcp.entries, count := after.tcp.count } ∧
      TcpEntriesRel tcp KeptOrNew fitted after.tcp := by
  cases answer with
  | Err _ =>
    obtain ⟨larger, looked⟩ := StackEffect.add_tcp_refused laws memory entriesLaw sized run
    obtain ⟨more, grown, given, -⟩ := looked.took laws memory sized
    exact ⟨more, larger, _, _, grown, given, rfl, fun es read =>
      ⟨es, read, rfl, fun _ _ _ here here' => .inl (Option.some.inj (here'.symm.trans here))⟩⟩
  | Ok h =>
    obtain ⟨larger, fitted, looked, is, entries, final, old, generation, taken⟩ :=
      StackEffect.add_tcp_taken laws memory entriesLaw sized run
    obtain ⟨more, grown, given, -⟩ := looked.took laws memory sized
    refine ⟨more, larger, _, fitted, grown, given, by rw [is], fun es read => ?_⟩
    cases Library.ok_inj ((given.entries ▸ read).symm.trans taken.read)
    refine ⟨final, taken.left, taken.length, fun i e e' here here' => ?_⟩
    by_cases at_ : i = UScalar.cast .Usize h.row
    · subst at_
      cases here.symm.trans taken.was
      cases here'.symm.trans taken.now
      exact .inr ⟨taken.free, generation, h.tag, taken.tag, rfl⟩
    · exact .inl (Option.some.inj (here'.symm.trans ((taken.others i at_).trans here)))

end StackGlue.Poll
