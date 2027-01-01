import StackProofs.Top.Glue.PollPublicReachedSettingsCalls
import StackProofs.Top.Glue.PollTcpFreeUnnamed
import StackProofs.Top.Glue.PollTcpHeldFor
import StackProofs.Top.Glue.PollTcpSeated
import TcpLayer.Top.Join.ListenEmpty

/-! # The TCP row of an entry in use is of the OPEN the entry keeps

`finish_open` writes the generation of the name an OPEN was answered with into the entry. Nothing else
writes it while the entry is in use, a refused OPEN numbers no row, and the stack settles the row of no
entry in use. So the row has that generation, and 0 where the entry keeps none. RELEASE alone leaves a row
released, and the stack leaves the entry with it.

`TcpRowsNumbered` puts it beside `TcpFreeUnnamed`: `add_tcp` takes a free entry, whose row has generation 0.
Both speak of the row there is; `TcpSeated` says that there is one. No row of the table is in LISTEN with
something to send (`ListensEmpty`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect.StorageSliceVec
open TcpLayerTopInv (SlotSome)
open TcpLayerTopJoin (RowsHeldBut)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The row of an entry in use is held for what the entry keeps. -/
def TcpNamedNumbered (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) : Prop :=
  ∀ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es →
    ∀ (i : Usize) e row, es[i]? = some e → e.state = .Named →
      SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst ts.host i row → HeldFor e.opened row

/-- Every entry has a TCP row, and who holds it where the entry is not leaving. A row in LISTEN has nothing to send. -/
structure TcpRowsNumbered (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) : Prop where
  free : TcpFreeUnnamed tcp ts
  named : TcpNamedNumbered tcp ts
  seated : TcpSeated tcp ts
  listens : TcpLayerTopJoin.ListensEmpty tcp.fictionet_layer_tcpmemoryMemoryInst ts.host

/-- Outside the places `but`, an entry in use after the step was in use before it and keeps the same
generation. -/
def TcpOpenedKept (tcp : sockets.TcpMemory TM TE B G C O) (but : Usize → Prop) (one two : TcpSocks) : Prop :=
  ∀ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref two.entries = ok es' →
    ∃ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es ∧
      ∀ (i : Usize) e', ¬ but i → es'[i]? = some e' → e'.state = .Named →
        ∃ e, es[i]? = some e ∧ e.state = .Named ∧ e'.opened = e.opened

variable {one two three : sockets.tcp.TcpSockets TM TE B G C O} {but : Usize → Prop}

/-- The frame: outside the places `but` the step keeps the entries in use and the generations of the rows. -/
theorem TcpNamedNumbered.step (named : TcpNamedNumbered tcp one) (held : RowsHeldBut Mem but one.host two.host)
    (entries : TcpOpenedKept tcp but one two)
    (there : ∀ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref two.entries = ok es' →
      ∀ (i : Usize) e' row, but i → es'[i]? = some e' → e'.state = .Named → SlotSome Mem two.host i row →
        HeldFor e'.opened row) : TcpNamedNumbered tcp two := by
  intro es' read' i e' row here' inUse slot
  by_cases other : but i
  · exact there es' read' i e' row other here' inUse slot
  · obtain ⟨es, read, back⟩ := entries es' read'
    obtain ⟨e, here, was, same⟩ := back i e' other here' inUse
    obtain ⟨old, prior, same_⟩ := held i row slot other
    rw [same]
    exact (named es read i e old here was prior).kept same_

/-- No connection is on the row of an entry in use that keeps none. -/
theorem TcpNamedNumbered.unopened (named : TcpNamedNumbered tcp one) {es} {i : Usize} {e row}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es) (here : es[i]? = some e)
    (inUse : e.state = .Named) (unopened : e.opened = none) (slot : SlotSome Mem one.host i row) :
    row.generation = 0#u64 :=
  (unopened ▸ named es read i e row here inUse slot : HeldFor none row).generation

theorem TcpNamedNumbered.same (named : TcpNamedNumbered tcp one) (host : two.host = one.host)
    (entries : two.entries = one.entries) : TcpNamedNumbered tcp two := by
  unfold TcpNamedNumbered
  rw [host, entries]
  exact named

theorem TcpOpenedKept.refl (ts : TcpSocks) : TcpOpenedKept tcp but ts ts :=
  fun es read => ⟨es, read, fun _ e _ here inUse => ⟨e, here, inUse, rfl⟩⟩

section

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

private theorem TcpOpenedKept.write (kept : TcpOpenedKept tcp but one two) {es : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {at_ : Usize} {next : Option sockets.TcpEntry}
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut two.entries = ok (es, back))
    (wrote : three.entries = back (es.set_opt at_ next))
    (left : ∀ new, next = some new → new.state = .Named → but at_ ∨
      ∃ old, es[at_]? = some old ∧ old.state = .Named ∧ new.opened = old.opened) : TcpOpenedKept tcp but one three := by
  intro es' read'
  obtain ⟨esRef, back0, read, lent0, view⟩ := tcpEntries two.entries
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (lent0.symm.trans lent))
  have again := view (esRef.set_opt at_ next) (by simp [Slice.length])
  rw [← wrote] at again
  obtain rfl := Library.ok_inj (again.symm.trans read')
  obtain ⟨start, first, before⟩ := kept esRef read
  refine ⟨start, first, fun i e' other here' inUse => ?_⟩
  cases next with
  | none =>
    rw [slice_set_opt_none_getElem?] at here'
    exact before i e' other here' inUse
  | some new =>
    by_cases eq : i = at_
    · subst eq
      have lt : i.val < esRef.val.length := by
        have : i.val < (esRef.set_opt i (some new)).val.length := (List.getElem?_eq_some_iff.mp here').1
        simpa using this
      rw [slice_set_opt_some_getElem?_self esRef i new lt] at here'
      cases Option.some.inj here'
      rcases left e' rfl inUse with asked | ⟨old, here, was, same⟩
      · exact (other asked).elim
      · obtain ⟨e, there, named, opened⟩ := before i old other here was
        exact ⟨e, there, named, same.trans opened⟩
    · rw [slice_set_opt_some_getElem?_ne esRef at_ i new (Ne.symm eq)] at here'
      exact before i e' other here' inUse

/-- Every write but `add_tcp`'s and an OPEN's keeps it. -/
theorem tcpOpenedKept_frame (one : TcpSocks) (but : Usize → Prop) : TcpEntryFrame tcp (TcpOpenedKept tcp but one) where
  same kept same := fun es read => kept es (same ▸ read)
  forgot rooms kept := by
    intro es read
    obtain ⟨_, _, was, now, _, same⟩ := rooms.read tcpEntries
    obtain rfl := Library.ok_inj (now.symm.trans read)
    obtain ⟨start, first, before⟩ := kept _ was
    refine ⟨start, first, fun i e' other here' inUse => ?_⟩
    obtain ⟨old, here, rfl⟩ := same i.val e' here'
    exact before i old other here inUse
  written kept lent left := kept.write tcpEntries lent rfl fun new eq inUse =>
    let ⟨old, here, _, named, _⟩ := left new eq
    .inr ⟨old, here, (named inUse).1, (named inUse).2.2⟩

/-- An OPEN writes the entry at its own place. -/
theorem tcpOpenedKept_opens (one : TcpSocks) {slot : Usize} (asked : but slot) :
    TcpOpenWritten tcp (TcpOpenedKept tcp but one) slot :=
  fun kept lent _ wrote => kept.write tcpEntries lent wrote fun _ _ _ => .inl asked

theorem tcpOpenedKept_set_options {handle : sockets.TcpHandle} {options answer}
    (run : sockets.tcp.TcpSockets.set_options tcp one handle options = ok (answer, two)) :
    TcpOpenedKept tcp but one two := by
  have start : TcpOpenedKept tcp but one one := .refl one
  rcases tcpSockets_set_options_written run with same | ⟨_, _, _, _, lent, wrote, left⟩
  · exact fun es read => start es (same ▸ read)
  · refine start.write tcpEntries lent wrote fun new eq inUse => .inr ?_
    obtain ⟨old, _, here, rfl⟩ := left new eq
    exact ⟨old, here, inUse, rfl⟩

/-- One entry written, on a table whose rows keep their generations. -/
theorem TcpNamedNumbered.write (named : TcpNamedNumbered tcp one)
    (held : RowsHeldBut Mem (fun _ => False) one.host two.host) {at_ : Usize} {es : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {next : Option sockets.TcpEntry}
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut one.entries = ok (es, back))
    (wrote : two.entries = back (es.set_opt at_ next))
    (left : ∀ new, next = some new → new.state = .Named →
      (∃ old, es[at_]? = some old ∧ old.state = .Named ∧ new.opened = old.opened) ∨
        ∀ row, SlotSome Mem two.host at_ row → HeldFor new.opened row) :
    TcpNamedNumbered tcp two := by
  intro es' read' i e' row here' inUse slot
  obtain ⟨esRef, back0, read, lent0, view⟩ := tcpEntries one.entries
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (lent0.symm.trans lent))
  have again := view (esRef.set_opt at_ next) (by simp [Slice.length])
  rw [← wrote] at again
  obtain rfl := Library.ok_inj (again.symm.trans read')
  have rest (e : sockets.TcpEntry) (here : esRef[i]? = some e) (was : e.state = .Named)
      (same : e'.opened = e.opened) : HeldFor e'.opened row := by
    obtain ⟨old, prior, same_⟩ := held i row slot id
    rw [same]
    exact (named esRef read i e old here was prior).kept same_
  cases next with
  | none =>
    rw [slice_set_opt_none_getElem?] at here'
    exact rest e' here' inUse rfl
  | some new =>
    by_cases eq : i = at_
    · subst eq
      have lt : i.val < esRef.val.length := by
        have : i.val < (esRef.set_opt i (some new)).val.length := (List.getElem?_eq_some_iff.mp here').1
        simpa using this
      rw [slice_set_opt_some_getElem?_self esRef i new lt] at here'
      cases Option.some.inj here'
      rcases left e' rfl inUse with ⟨old, here, was, same⟩ | number
      · exact rest old here was same
      · exact number row slot
    · rw [slice_set_opt_some_getElem?_ne esRef at_ i new (Ne.symm eq)] at here'
      exact rest e' here' inUse rfl

end

end StackGlue.Poll
