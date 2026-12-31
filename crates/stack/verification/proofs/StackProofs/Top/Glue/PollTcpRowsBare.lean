import StackProofs.Top.Glue.PollTcpFreeUnnamed
import StackProofs.Top.Glue.SliceEntryWritten
import TcpLayer.Top.Calls.MemoryFitted

/-! # The rows of entries that become free give their memory back

Where a row takes its memory at an open, a settlement leaves the row it settled with memory that has no place, and only
then its entry is made free. So after a poll, and after a call that gives a socket up, an entry that was in use is in
use, or its row has no memory (`TcpRowsSettled.held_or_bare`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)
open TcpProtoSpec.HostCalls (rowPlaces)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {one two : sockets.tcp.TcpSockets TM TE B G C O}
  {i at_ : Usize}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

variable (tcp) in
/-- The entry at `i` is in use, or its row has no memory. -/
def TcpHeldOrBare (table : sockets.tcp.TcpSockets TM TE B G C O) (i : Usize) : Prop :=
  TcpEntryInUse tcp table i ∨ ¬ (rowPlaces Mem table.host.rows i.val).HasMemory

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

/-- An entry stays in use through a step that makes none free. -/
theorem TcpEntryInUse.kept (used : TcpEntryInUse tcp one i)
    (rel : TcpEntriesRel tcp (fun e e' => e.state ≠ .Free → e'.state ≠ .Free) one two) : TcpEntryInUse tcp two i := by
  obtain ⟨es, _, read, _⟩ := tcpEntries one.entries
  obtain ⟨es', read', length, each⟩ := rel es read
  obtain ⟨e, here, inUse⟩ := used es read
  intro _ again
  cases Library.ok_inj (again.symm.trans read')
  have inside : i.val < es'.val.length :=
    (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans here)).1.trans_eq length.symm
  have here' := (slice_getElem?_eq_val es' i).trans (List.getElem?_eq_getElem inside)
  exact ⟨_, here', each i e _ here here' inUse⟩

theorem TcpEntryInUse.of_meta (used : TcpEntryInUse tcp one i) (same : TcpEntriesMetaEq tcp one two) :
    TcpEntryInUse tcp two i :=
  used.kept tcpEntries fun es read =>
    have ⟨es', read', length, each⟩ := same es read
    ⟨es', read', length, fun i e e' here here' => ((each i e e' here here').1 ▸ ·)⟩

/-- A write of the entry at `at_`. -/
theorem TcpEntryInUse.written (used : TcpEntryInUse tcp one i) {es : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {f : sockets.TcpEntry → sockets.TcpEntry}
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut one.entries = ok (es, back))
    (wrote : two.entries = back (es.set_opt at_ (es[at_]?.map f))) (stays : at_ = i → ∀ e, (f e).state ≠ .Free) :
    TcpEntryInUse tcp two i := by
  obtain ⟨_, _, read, lent', view⟩ := tcpEntries one.entries
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent'.symm.trans lent)
  obtain ⟨e, here, inUse⟩ := used _ read
  intro _ again
  rw [wrote, view _ (by simp [Slice.length])] at again
  cases Library.ok_inj again
  refine ⟨if at_ = i then f e else e, ?_, ?_⟩
  · rw [slice_getElem?_eq_val, slice_set_opt_map, ← slice_getElem?_eq_val, here, Option.map_some]
  · split
    · next own => exact stays own e
    · exact inUse

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
include laws

private theorem TcpEntrySettled.held_or_bare (settled : TcpEntrySettled tcp at_ one two) (gives : tcp.AT_OPEN = ok true)
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count one.host.rows = ok n)
    (was : TcpHeldOrBare tcp one i) : TcpHeldOrBare tcp two i := by
  obtain ⟨did, ⟨_, _, atOpen, sized, settle⟩, entries⟩ := settled
  cases Library.ok_inj (gives.symm.trans atOpen)
  have bare := TcpTop.settle_empties laws (i := i) counted sized
    (by rw [sockets.layout.TcpPlaces.NONE]; simp [TcpProtoSpec.HostCalls.RowPlaces.HasMemory]) settle
  rcases was with used | none_
  · rcases entries with ⟨rfl, same⟩ | ⟨rfl, _, _, lent, wrote⟩
    · exact .inl (used.of_meta tcpEntries (.of_entries same))
    · by_cases own : i = at_
      · exact .inr (bare (.inl ⟨rfl, own⟩))
      · exact .inl (used.written tcpEntries lent wrote fun is => (own is.symm).elim)
  · exact .inr (bare (.inr none_))

theorem TcpRowsSettled.held_or_bare {start : Nat} (settled : TcpRowsSettled tcp start one two) (gives : tcp.AT_OPEN = ok true)
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count one.host.rows = ok n)
    (used : TcpEntryInUse tcp one i) : TcpHeldOrBare tcp two i := by
  obtain ⟨mid, last, kept, -, entries, steps, host, same⟩ := settled
  suffices reached : (∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count last.host.rows = ok n) ∧
      TcpHeldOrBare tcp last i by
    rw [TcpHeldOrBare, host]
    exact reached.2.imp_left (·.of_meta tcpEntries (.of_entries same))
  clear host same
  induction steps with
  | refl => exact ⟨kept.count ▸ counted, .inl (used.of_meta tcpEntries entries)⟩
  | tail _ step ih =>
    obtain ⟨_, settled⟩ := step
    refine ⟨?_, settled.held_or_bare tcpEntries laws gives ih.1 ih.2⟩
    obtain ⟨_, ⟨_, _, _, _, settle⟩, _⟩ := settled
    exact (TcpTop.settle_others laws settle).count ▸ ih.1

end StackGlue.Poll
