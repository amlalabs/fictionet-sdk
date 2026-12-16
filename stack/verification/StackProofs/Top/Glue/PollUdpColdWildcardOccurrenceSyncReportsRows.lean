import StackProofs.Top.Glue.PollUdpColdWildcardManySizeDrops

/-! # The drops of each row are fixed by the rows before and after

Two lists of native head drops between the same tables can differ only in the
order between rows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardDropsRows

variable {UM U P Rows Addr : Type}
private abbrev uRowsDr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

open scoped Classical in
/-- Drop number `k` of row `i`, whose entry is `m`, from a row that waits as
`wait` and trackers `tracked`. -/
private noncomputable def rowDrop (i : Usize) (wait : WaitV6) (tracked : List ColdWildcardTracked) (m : Meta) (k : Nat) :
    ColdWildcardManyDrop :=
  ⟨i, m, coldWildcardOccAt tracked i k,
    if k = 0 ∧ wait = .Failed then .IpResult (some i) (.Refused .AddressUnreachable6)
    else .Sent (.Refused .DoesNotFit)⟩

/-- A row that lost an entry had a socket and a readable queue. -/
private theorem ColdWildcardDrops.row_read {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked') {i : Usize}
    (some_ : coldWildcardDropsAt drops i ≠ []) :
    ∃ sock es met pay, (uRowsDr mem).row rows i = ok (some sock) ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay := by
  induction gone with
  | nil => exact (some_ rfl).elim
  | cons first _ ih =>
    rw [coldWildcardDropsAt_cons] at some_
    split at some_
    · rename_i slot
      subst slot
      obtain ⟨sock, _, es, met, pay, read, _, _, view, _⟩ := first.head
      exact ⟨sock, _, met, pay, read, view⟩
    · rename_i slot
      obtain ⟨sock, es, met, pay, read, view⟩ := ih some_
      exact ⟨sock, es, met, pay, (first.other i (Ne.symm slot)).symm.trans read, view⟩

/-- The drops of a row are its first entries, with the owner and the report that
the trackers and the wait of the row before them give. -/
private theorem ColdWildcardDrops.row_exact {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked')
    {i : Usize} {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (read : (uRowsDr mem).row rows i = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    {k : Nat} {d : ColdWildcardManyDrop} (here : (coldWildcardDropsAt drops i)[k]? = some d) :
    ∃ m, es[k]? = some m ∧ d = rowDrop i sock.wait_v6 tracked m k := by
  induction gone generalizing sock es k with
  | nil => simp [coldWildcardDropsAt] at here
  | @cons _ _ _ _ _ _ e _ first _ ih =>
    rw [coldWildcardDropsAt_cons] at here
    split at here
    · rename_i slot
      subst slot
      obtain ⟨old, tx', rest, met₁, pay₁, hOld, hNew, cause, vOld, vNew, _⟩ := first.head
      obtain rfl := Option.some.inj (Library.ok_inj (hOld.symm.trans read))
      obtain ⟨rfl, rfl, rfl⟩ := coldWildcard_view_unique vOld view
      cases k with
      | zero =>
        obtain rfl := Option.some.inj here
        refine ⟨e.entry, rfl, ?_⟩
        have owner := first.occ
        cases cause with
        | unfit notFailed _ report =>
          obtain ⟨_, _, _, _⟩ := e
          simp_all [rowDrop]
        | unresolved failed _ report =>
          obtain ⟨_, _, _, _⟩ := e
          simp_all [rowDrop]
      | succ k =>
        obtain ⟨m, at_, eq⟩ := ih hNew vNew (by simpa using here)
        refine ⟨m, by simpa using at_, ?_⟩
        rw [eq, rowDrop, rowDrop, first.trackers, coldWildcardOccAt_afterDrops]
        simp [Nat.add_comm 1 k]
    · rename_i slot
      obtain ⟨m, at_, eq⟩ := ih ((first.other i (Ne.symm slot)).trans read) view here
      refine ⟨m, at_, ?_⟩
      rw [eq, rowDrop, rowDrop, first.trackers, coldWildcardOccAt_afterDrops]
      simp [Ne.symm slot]

/-- Two lists of drops between the same tables have the same drops on each row, in
the same order. -/
theorem ColdWildcardDrops.row_unique {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked₁ tracked₂ : List ColdWildcardTracked}
    {drops drops' : List ColdWildcardManyDrop}
    (one : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked₁)
    (two : ColdWildcardDrops mem z4 z6 rows tracked drops' rows' tracked₂) (i : Usize) :
    coldWildcardDropsAt drops i = coldWildcardDropsAt drops' i := by
  by_cases quiet : coldWildcardDropsAt drops i = [] ∧ coldWildcardDropsAt drops' i = []
  · rw [quiet.1, quiet.2]
  have : ∃ sock es met pay, (uRowsDr mem).row rows i = ok (some sock) ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay := by
    by_cases none_ : coldWildcardDropsAt drops i = []
    · exact two.row_read fun h => quiet ⟨none_, h⟩
    · exact one.row_read none_
  obtain ⟨sock, es, met, pay, read, view⟩ := this
  obtain ⟨sock₁, left₁, read₁, split₁, view₁, _⟩ := one.row read view
  obtain ⟨sock₂, left₂, read₂, split₂, view₂, _⟩ := two.row read view
  obtain rfl := Option.some.inj (Library.ok_inj (read₁.symm.trans read₂))
  obtain ⟨rfl, _, _⟩ := coldWildcard_view_unique view₁ view₂
  have count : (coldWildcardDropsAt drops i).length = (coldWildcardDropsAt drops' i).length := by
    have := congrArg List.length (split₁.symm.trans split₂)
    simpa using this
  refine List.ext_getElem count fun k lt lt' => ?_
  obtain ⟨m, at_, eq⟩ := one.row_exact read view (List.getElem?_eq_getElem lt)
  obtain ⟨m', at', eq'⟩ := two.row_exact read view (List.getElem?_eq_getElem lt')
  rw [eq, eq', Option.some.inj (at_.symm.trans at')]

end ColdWildcardDropsRows

#print axioms ColdWildcardDrops.row_unique

end StackGlue.Poll
