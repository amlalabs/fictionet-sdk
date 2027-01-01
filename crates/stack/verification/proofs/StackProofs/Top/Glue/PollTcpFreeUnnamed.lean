import StackProofs.Top.Glue.PollTcpRowsFrame
import TcpLayer.Top.Join.NumbersKept

/-! # The TCP row of a place without an entry in use was named by no OPEN

`TcpFreeUnnamed` says that the row of a place has generation 0 where no entry lies, or one in state Free.
An OPEN writes the next generation on its row, which is never 0, and a settlement writes 0 back: the table frees an
entry once TCP settled its row, and opens only the row of an entry in use. A poll keeps it (`tcpFreeUnnamed_frame`).

This is no fact of every socket set. `SocketSet::new` takes any TCP layer and reads none of its
rows, so a set built on a layer that was used before can have a free entry over a row with another
generation: `OpenPassive`, `Abort`, then `SocketSet::new`. It holds of a set built on a fresh layer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect.StorageSliceVec
open TcpLayerTopInv (SlotSome)
open TcpLayerTopJoin (NumbersKept settle_numbers)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The row of a place where no entry in use lies has generation 0. -/
def TcpFreeUnnamed (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) : Prop :=
  ∀ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es →
    ∀ (i : Usize) row, (∀ e, es[i]? = some e → e.state = .Free) →
      SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst ts.host i row → row.generation = 0#u64

/-- An entry in use lies at `i`. -/
def TcpEntryInUse (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) (i : Usize) : Prop :=
  ∀ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es →
    ∃ e, es[i]? = some e ∧ e.state ≠ .Free

variable {one two : sockets.tcp.TcpSockets TM TE B G C O} {opens : Usize → Prop}

/-- The row of a free entry has generation 0. -/
theorem TcpFreeUnnamed.entry (free : TcpFreeUnnamed tcp one) {es : Slice sockets.TcpEntry} {i : Usize}
    {e : sockets.TcpEntry} {row : fictionet_layer_tcp.conn.Conn B G}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es) (here : es[i]? = some e)
    (isFree : e.state = .Free) (slot : SlotSome Mem one.host i row) : row.generation = 0#u64 :=
  free es read i row (fun _ there => by cases here.symm.trans there; exact isFree) slot

/-- The frame: a place without an entry in use after the step had none before it and its row was not opened, or the
step left its row with generation 0. -/
theorem TcpFreeUnnamed.step (free : TcpFreeUnnamed tcp one) (numbers : NumbersKept Mem opens one.host two.host)
    (entries : ∀ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref two.entries = ok es' →
      ∃ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es ∧
        ∀ i : Usize, (∀ e', es'[i]? = some e' → e'.state = .Free) →
          ((∀ e, es[i]? = some e → e.state = .Free) ∧ ¬ opens i) ∨
            ∀ row, SlotSome Mem two.host i row → row.generation = 0#u64) :
    TcpFreeUnnamed tcp two := by
  intro es' read' i row unused' slot
  obtain ⟨es, read, back⟩ := entries es' read'
  rcases back i unused' with ⟨unused, other⟩ | zero
  · exact numbers.zero other (fun old held => free es read i old unused held) slot
  · exact zero row slot

section

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

/-- A step that keeps the state of every entry, and opens rows of entries in use alone. -/
theorem TcpFreeUnnamed.keep (free : TcpFreeUnnamed tcp one) (numbers : NumbersKept Mem opens one.host two.host)
    (entries : TcpEntriesMetaEq tcp one two) (opened : ∀ i, opens i → TcpEntryInUse tcp one i) :
    TcpFreeUnnamed tcp two := by
  refine free.step numbers fun es' read' => ?_
  obtain ⟨es, _, read, _⟩ := tcpEntries one.entries
  obtain ⟨es'', read'', length, same⟩ := entries es read
  obtain rfl := Library.ok_inj (read''.symm.trans read')
  refine ⟨es, read, fun i unused' => ?_⟩
  have unused (e) (here : es[i]? = some e) : e.state = .Free := by
    have lt : i.val < es''.val.length := by
      have : i.val < es.val.length := (List.getElem?_eq_some_iff.mp here).1
      have : es''.val.length = es.val.length := length
      omega
    have here' : es''[i]? = some (es''.val[i.val]'lt) := by
      rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem lt
    exact (same i e _ here here').1.symm.trans (unused' _ here')
  exact .inl ⟨unused, fun asked => let ⟨e, here, used⟩ := opened i asked es read; used (unused e here)⟩

/-- A step that writes one entry, on a row it left with generation 0 if the new entry is free. -/
theorem TcpFreeUnnamed.write (free : TcpFreeUnnamed tcp one)
    (numbers : NumbersKept Mem (fun _ => False) one.host two.host) {es : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {at_ : Usize} {next : Option sockets.TcpEntry}
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut one.entries = ok (es, back))
    (wrote : two.entries = back (es.set_opt at_ next))
    (zero : ∀ e, next = some e → e.state = .Free → ∀ row, SlotSome Mem two.host at_ row → row.generation = 0#u64) :
    TcpFreeUnnamed tcp two := by
  refine free.step numbers fun es' read' => ?_
  obtain ⟨esRef, back0, read, lent0, view⟩ := tcpEntries one.entries
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (lent0.symm.trans lent))
  have again := view (esRef.set_opt at_ next) (by simp [Slice.length])
  rw [← wrote] at again
  obtain rfl := Library.ok_inj (again.symm.trans read')
  refine ⟨esRef, read, fun i unused' => ?_⟩
  cases next with
  | none => exact .inl ⟨fun e here => unused' e (by rw [slice_set_opt_none_getElem?]; exact here), id⟩
  | some new =>
    by_cases eq : i = at_
    · subst eq
      by_cases lt : i.val < esRef.val.length
      · exact .inr (zero new rfl (unused' new (slice_set_opt_some_getElem?_self esRef i new lt)))
      · exact .inl ⟨fun _ here => (lt (List.getElem?_eq_some_iff.mp here).1).elim, id⟩
    · exact .inl ⟨fun e here => unused' e
        (by rw [slice_set_opt_some_getElem?_ne esRef at_ i new (Ne.symm eq)]; exact here), id⟩

theorem tcpFreeUnnamed_frame {start : Nat} (laws : TcpLayerTopInv.TcpStorageLaws Mem)
    (memory : StackEffect.StorageSliceVec.TcpMemoryLaws tcp) : TcpRowsFrame tcp start (TcpFreeUnnamed tcp) where
  phase held _ entries free := free.keep (opens := fun _ => False) tcpEntries held.holders.numbers entries fun _ no => no.elim
  settled := by
    rintro _ _ _ ⟨_, settled, ⟨rfl, entries⟩ | ⟨rfl, _, _, lent, wrote⟩⟩ free
    · exact free.keep (opens := fun _ => False) tcpEntries (settled.numbers laws memory) (.of_entries entries)
        fun _ no => no.elim
    · exact free.write tcpEntries (settled.numbers laws memory) lent wrote fun _ _ _ _ slot => settled.zero laws rfl slot

end

/-- A step that leaves the host and the entries. -/
theorem TcpFreeUnnamed.same (free : TcpFreeUnnamed tcp one) (host : two.host = one.host)
    (entries : two.entries = one.entries) : TcpFreeUnnamed tcp two := by
  unfold TcpFreeUnnamed
  rw [host, entries]
  exact free

end StackGlue.Poll
