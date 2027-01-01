import StackProofs.Top.Glue.PollTcpNamedNumbered

/-! # The rows of the entries are held as they were through a poll

The phases of a poll leave who holds each row. The sweep that ends it settles the rows of leaving entries alone, and
leaves generation 0 in the row of an entry it frees. A removed or released socket's entry is left and settled
the same way. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (SlotSome TcpStorageLaws)
open TcpLayerTopJoin (HeldAs ListensEmpty HoldersKept RowsHeldBut settle_held)

open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {one two three : sockets.tcp.TcpSockets TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- An entry in use after the step was in use before it, and its row is held as it was. -/
def TcpNamedRowsKept (tcp : sockets.TcpMemory TM TE B G C O) (one two : TcpSocks) : Prop :=
  ∀ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref two.entries = ok es' →
    ∃ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es ∧
      ∀ (i : Usize) e', es'[i]? = some e' → e'.state = .Named → (∃ e, es[i]? = some e ∧ e.state = .Named) ∧
        ∀ row, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst two.host i row →
          ∃ old, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst one.host i old ∧ HeldAs old row

theorem TcpNamedRowsKept.trans (first : TcpNamedRowsKept tcp one two) (second : TcpNamedRowsKept tcp two three) :
    TcpNamedRowsKept tcp one three := by
  intro es' read'
  obtain ⟨mid, readMid, back⟩ := second es' read'
  obtain ⟨es, read, start⟩ := first mid readMid
  refine ⟨es, read, fun i e' here' inUse => ?_⟩
  obtain ⟨⟨e, here, was⟩, late⟩ := back i e' here' inUse
  obtain ⟨before, early⟩ := start i e here was
  refine ⟨before, fun row slot => ?_⟩
  obtain ⟨old, held, same⟩ := late row slot
  obtain ⟨older, there, equal⟩ := early old held
  exact ⟨older, there, equal.trans same⟩

/-- A step that keeps the entries and who holds each row. -/
theorem TcpNamedRowsKept.of_entries (held : RowsHeldBut Mem (fun _ => False) one.host two.host)
    (entries : two.entries = one.entries) : TcpNamedRowsKept tcp one two :=
  fun es read => ⟨es, entries ▸ read, fun i e here inUse => ⟨⟨e, here, inUse⟩, fun row slot => held i row slot id⟩⟩

/-- The two halves of a step: what became of the rows, and what the entries keep. -/
theorem TcpNamedNumbered.rows_kept (named : TcpNamedNumbered tcp one) (rows : TcpNamedRowsKept tcp one two)
    (entries : TcpOpenedKept tcp (fun _ => False) one two) : TcpNamedNumbered tcp two := by
  intro es' read' i e' row here' inUse slot
  obtain ⟨es, read, back⟩ := entries es' read'
  obtain ⟨e, here, was, same⟩ := back i e' id here' inUse
  obtain ⟨_, _, held⟩ := rows es' read'
  obtain ⟨old, prior, same_⟩ := (held i e' here' inUse).2 row slot
  rw [same]
  exact (named es read i e old here was prior).kept same_

section

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

theorem TcpNamedRowsKept.of_meta (held : HoldersKept Mem one.host two.host) (entries : TcpEntriesMetaEq tcp one two) :
    TcpNamedRowsKept tcp one two := by
  intro es' read'
  obtain ⟨es, _, read, _⟩ := tcpEntries one.entries
  obtain ⟨es'', read'', length, same⟩ := entries es read
  obtain rfl := Library.ok_inj (read''.symm.trans read')
  refine ⟨es, read, fun i e' here' inUse => ⟨?_, held.back i⟩⟩
  have lt : i.val < es.val.length := by
    have : i.val < es''.val.length := (List.getElem?_eq_some_iff.mp here').1
    have : es''.val.length = es.val.length := length
    omega
  have here : es[i]? = some (es.val[i.val]'lt) := by
    rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem lt
  exact ⟨_, here, (same i _ e' here here').1.symm.trans inUse⟩

/-- One entry written that is not in use after it. The step numbers no row but that entry's. -/
private theorem TcpNamedRowsKept.write {at_ : Usize} {but : Usize → Prop} {es : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {f : sockets.TcpEntry → sockets.TcpEntry}
    (held : RowsHeldBut Mem but one.host two.host) (one_ : ∀ i, but i → i = at_)
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut one.entries = ok (es, back))
    (wrote : two.entries = back (es.set_opt at_ (es[at_]?.map f))) (left : ∀ old, (f old).state ≠ .Named) :
    TcpNamedRowsKept tcp one two := by
  intro es' read'
  obtain ⟨esRef, back0, read, lent0, view⟩ := tcpEntries one.entries
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (lent0.symm.trans lent))
  have again := view (esRef.set_opt at_ (esRef[at_]?.map f)) (by simp [Slice.length])
  rw [← wrote] at again
  obtain rfl := Library.ok_inj (again.symm.trans read')
  refine ⟨esRef, read, fun i e' here' inUse => ?_⟩
  have found : esRef[i]? = some e' ∧ i ≠ at_ := by
    cases there : esRef[at_]? with
    | none =>
      rw [there, Option.map_none, slice_set_opt_none_getElem?] at here'
      exact ⟨here', fun eq => by rw [eq, there] at here'; cases here'⟩
    | some old =>
      rw [there, Option.map_some] at here'
      by_cases eq : i = at_
      · subst eq
        rw [slice_set_opt_some_getElem?_self esRef i _ (List.getElem?_eq_some_iff.mp there).1] at here'
        cases Option.some.inj here'
        exact (left old inUse).elim
      · rw [slice_set_opt_some_getElem?_ne esRef at_ i _ (Ne.symm eq)] at here'
        exact ⟨here', eq⟩
  exact ⟨⟨e', found.1, inUse⟩, fun row slot => held i row slot fun asked => found.2 (one_ i asked)⟩

/-- An entry left after a host call that changes who holds no row but that entry's. -/
theorem TcpNamedRowsKept.leave {slot : Usize} {left : TcpSocks} (entries : two.entries = one.entries)
    (run : sockets.tcp.TcpSockets.leave tcp two slot = ok left) (same : three.entries = left.entries)
    (held : RowsHeldBut Mem (· = slot) one.host three.host) : TcpNamedRowsKept tcp one three := by
  obtain ⟨_, _, lent, rfl⟩ := StackEffect.tcpSockets_leave_iff.mp run
  exact .write tcpEntries held (fun _ here => here) (entries ▸ lent) same nofun

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
include laws

theorem tcpNamedRowsKept_frame {start : Nat} (memory : TcpMemoryLaws tcp) (one : TcpSocks) : TcpRowsFrame tcp start (TcpNamedRowsKept tcp one) where
  phase held _ entries kept := kept.trans (.of_meta tcpEntries held.holders entries)
  settled := by
    rintro _ _ _ ⟨_, settled, ⟨rfl, entries⟩ | ⟨rfl, _, _, lent, wrote⟩⟩ kept
    · exact kept.trans (.of_entries (fun i row slot _ => (settled.heldBut laws memory) i row slot nofun) entries)
    · exact kept.trans (.write tcpEntries (settled.heldBut laws memory) (fun _ asked => asked.2) lent wrote nofun)

/-- What a poll does to the rows of the entries in use. -/
theorem TcpTablePolled.named_rows {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {reads : U64} (moved : TcpTablePolled tcp udp reads one after) (memory : TcpMemoryLaws tcp) : TcpNamedRowsKept tcp one after.tcp :=
  (tcpNamedRowsKept_frame tcpEntries laws memory one).polled laws tcpEntries moved
    (.of_entries (HoldersKept.refl _).heldBut rfl)

omit tcpEntries in
private theorem listensEmpty_frame {start : Nat} (memory : TcpMemoryLaws tcp) : TcpRowsFrame tcp start fun ts : TcpSocks => ListensEmpty Mem ts.host where
  phase held _ _ empty := empty.of_holders held.holders
  settled := fun ⟨_, settled, _⟩ empty => settled.keep memory (fun empty _ settle _ _ slot => empty.of_settle laws
    (slot.imp fun _ held => (TcpTop.settle_others laws settle).count.symm.trans held.1) settle _ _ slot) empty

/-- A poll keeps the rows of the entries. -/
theorem TcpTablePolled.rows_numbered {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {reads : U64} (moved : TcpTablePolled tcp udp reads one after) (memory : TcpMemoryLaws tcp) (numbered : TcpRowsNumbered tcp one)
    (entries : TcpOpenedKept tcp (fun _ => False) one after.tcp) : TcpRowsNumbered tcp after.tcp :=
  ⟨(tcpFreeUnnamed_frame tcpEntries laws memory).polled laws tcpEntries moved numbered.free,
    numbered.named.rows_kept (moved.named_rows tcpEntries laws memory) entries,
    (tcpSeated_frame tcpEntries laws memory).polled laws tcpEntries moved numbered.seated,
    (listensEmpty_frame laws memory).polled laws tcpEntries moved numbered.listens⟩

end

end StackGlue.Poll
