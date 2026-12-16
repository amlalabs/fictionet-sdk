import StackProofs.Top.Glue.PollActiveUdpSocketRetainedOps

/-! Row tables determined by their count and row reads, and the owned and
borrowed UDP storage dictionaries as checked instances. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Two tables with the same count and the same row at every index are the
same table. -/
def RowsReadInjective {S T : Type} (rows : layer.Rows S T) : Prop :=
  ∀ before after : S, rows.count after = rows.count before →
    (∀ i, rows.row after i = rows.row before i) → after = before

/-- A library row table is determined by its reads when its storage is
determined by the slice it shows. -/
theorem rowsReadInjective_blanket {S T : Type} {r : core.convert.AsRef S (Slice T)}
    {m : core.convert.AsMut S (Slice T)} (lawful : SliceLawful r m)
    (injective : ∀ a b s, r.as_ref a = ok s → r.as_ref b = ok s → a = b) :
    RowsReadInjective (layer.Rows.Blanket r m) := by
  intro before after _ rowEq
  obtain ⟨s, _, readBefore, _⟩ := lawful before
  obtain ⟨s', _, readAfter, _⟩ := lawful after
  have same : s' = s := by
    apply Slice.ext
    apply List.ext_getElem?
    intro i
    by_cases bound : i ≤ Usize.max
    · have read := rowEq (Usize.ofNatCore i (by scalar_tac))
      simpa [layer.Rows.Blanket.row, readBefore, readAfter, core.slice.Slice.get] using read
    · rw [List.getElem?_eq_none (by have := s'.length_ineq; omega),
        List.getElem?_eq_none (by have := s.length_ineq; omega)]
  exact injective after before s (same ▸ readAfter) readBefore

/-- Writing back the row just read returns the same physical table. -/
theorem RowsReadInjective.writeSame {S T : Type} {rows : layer.Rows S T}
    (injective : RowsReadInjective rows) (lawful : RowsLawful rows)
    {table : S} {i : Usize} {row : T} {back : Option T → S}
    (read : rows.row_mut table i = ok (some row, back)) : back (some row) = table := by
  obtain ⟨countEq, rowEq⟩ := lawful.2.1 table i row back read row
  refine injective _ _ countEq fun j => ?_
  rw [rowEq j]
  split
  · next equal =>
    obtain ⟨_, _, shown, shownMut⟩ := lawful.1 table i
    rw [read] at shownMut
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj shownMut)
    rw [equal, shown]
  · rfl

/-- Equal non-row fields and row reads give physical UDP equality on storage
determined by its reads. -/
theorem UdpRowsExtEq.eq_of_readInjective {UM U P Rows Addr : Type}
    {mem : memory.Memory UM U P Rows Addr}
    (injective : RowsReadInjective mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {before after : Udp UM U P Rows Addr} (same : UdpRowsExtEq mem before after) :
    after = before := by
  rw [same.sameFields, injective _ _ same.countEq same.rowEq]

theorem vecUdp_rowsReadInjective (boot : Bootstrap) :
    RowsReadInjective (vecUdpMemory boot).fictionet_corelayerRowsSelf_RowsSocketInst := by
  refine rowsReadInjective_blanket (sliceLawful_vec _) ?_
  rintro ⟨a⟩ ⟨b⟩ s ha hb
  obtain rfl := Library.ok_inj ha
  obtain rfl := Library.ok_inj hb
  rfl

theorem borrowUdp_rowsReadInjective (boot : Bootstrap) :
    RowsReadInjective (borrowUdpMemory boot).fictionet_corelayerRowsSelf_RowsSocketInst :=
  rowsReadInjective_blanket (sliceLawful_mutSlice _) fun _ _ _ ha hb =>
    (Library.ok_inj ha).trans (Library.ok_inj hb).symm

/-- Equal reads of two owned UDP states are physical equality. -/
theorem udpRowsExtEq_eq_vec {boot : Bootstrap}
    {before after : Udp Unit (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
      (alloc.vec.Vec (Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8))) UdpAddresses}
    (same : UdpRowsExtEq (vecUdpMemory boot) before after) : after = before :=
  same.eq_of_readInjective (vecUdp_rowsReadInjective boot)

/-- Equal reads of two borrowed UDP states are physical equality. -/
theorem udpRowsExtEq_eq_borrow {boot : Bootstrap}
    {before after : Udp Unit (Slice Meta) (Slice U8)
      (Slice (Socket (Slice Meta) (Slice U8))) UdpAddresses}
    (same : UdpRowsExtEq (borrowUdpMemory boot) before after) : after = before :=
  same.eq_of_readInjective (borrowUdp_rowsReadInjective boot)

#print axioms rowsReadInjective_blanket
#print axioms RowsReadInjective.writeSame
#print axioms UdpRowsExtEq.eq_of_readInjective
#print axioms udpRowsExtEq_eq_vec
#print axioms udpRowsExtEq_eq_borrow

end StackGlue.Poll
