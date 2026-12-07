import Library
import TcpLayer.Effect.Tcp.QuotedEndsLoop

/-! A complete IPv6 quote backs every byte read by the address copy. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerQuotedEnds

private def Prefix (original : Slice U8) (offset length : Nat) (bytes : Array U8 16#usize) : Prop :=
  ∀ j, j < length → bytes.val[j]? = original.val[offset + j]?

private theorem copyQuotedByte (original : Slice U8) (offset i : Usize)
    (bytes : Array U8 16#usize) (capacity : offset.val + 16 ≤ original.val.length)
    (inside : i.val < 16) :
    ∃ index byte copied, offset + i = ok index ∧ Slice.index_usize original index = ok byte ∧
      Array.update bytes i byte = ok copied ∧
      (Prefix original offset.val i.val bytes → Prefix original offset.val (i.val + 1) copied) := by
  have limit := Slice.length_ineq original
  obtain ⟨index, indexOk, indexValue⟩ := Library.usize_add_ok offset i (by omega)
  obtain ⟨byte, read, byteValue⟩ := Library.ok_of_spec
    (Slice.index_usize_spec original index (by simp [Slice.length]; omega))
  obtain ⟨copied, update, copiedValue⟩ := Library.ok_of_spec
    (Array.update_spec bytes i byte (by simpa using inside))
  refine ⟨index, byte, copied, indexOk, read, update, ?_⟩
  intro prior j before
  by_cases same : j = i.val
  · subst j
    have bytesLength : bytes.val.length = 16 := by simp
    rw [copiedValue, Array.set_val_eq, List.getElem?_set_self (by omega), byteValue]
    simp only [indexValue, List.getElem?_eq_getElem (by omega : offset.val + i.val < original.val.length)]
  · rw [copiedValue, Array.set_val_eq, List.getElem?_set_ne (Ne.symm same)]
    exact prior j (by omega)

/-- The loop copies both address ranges, extending any prefix already copied
at the index where the loop starts. -/
theorem quoted_ends_loop_readback (original : Slice U8) (capacity : 40 ≤ original.val.length)
    (s d : Array U8 16#usize) (at_ : Usize) :
    ∃ s' d', quoted_ends_loop original s d at_ = ok (s', d') ∧
      (Prefix original 8 at_.val s → Prefix original 8 16 s') ∧
      (Prefix original 24 at_.val d → Prefix original 24 16 d') := by
  let inv (i : Usize) (current : TcpEffect.QuotedAddresses) :=
    (Prefix original 8 at_.val s → Prefix original 8 i.val current.fst) ∧
    (Prefix original 24 at_.val d → Prefix original 24 i.val current.snd)
  let post (out : TcpEffect.QuotedAddresses) :=
    (Prefix original 8 at_.val s → Prefix original 8 16 out.fst) ∧
    (Prefix original 24 at_.val d → Prefix original 24 16 out.snd)
  obtain ⟨⟨s', d'⟩, run, source, destination⟩ :=
    Loop.LoopFold.exists_of_invariant (Step := TcpEffect.QuotedEndsStep original)
      (n := 16#usize) inv post (i := at_) (s := (s, d)) ⟨id, id⟩
      (fun i next current below inc before => by
        have inside : i.val < 16 := by simpa using below
        have advance : next.val = i.val + 1 := by simpa using Library.add_val inc
        obtain ⟨_, _, source, sourceIndex, sourceRead, sourceCopy, sourcePrefix⟩ :=
          copyQuotedByte original 8#usize i current.fst (by simpa using Nat.le_trans (by decide : 24 ≤ 40) capacity) inside
        obtain ⟨_, _, destination, destinationIndex, destinationRead, destinationCopy, destinationPrefix⟩ :=
          copyQuotedByte original 24#usize i current.snd (by simpa using capacity) inside
        refine ⟨(source, destination), .copy (source_index := sourceIndex)
          (source_read := sourceRead) (source_copy := sourceCopy) (destination_index := destinationIndex)
          (destination_read := destinationRead) (destination_copy := destinationCopy), ?_⟩
        exact ⟨fun initialPrefix => advance.symm ▸ sourcePrefix (before.left initialPrefix),
          fun initialPrefix => advance.symm ▸ destinationPrefix (before.right initialPrefix)⟩)
      (fun i current past before => by
        have complete : 16 ≤ i.val := by simpa using Nat.le_of_not_gt past
        exact ⟨fun initialPrefix j bound => before.left initialPrefix j (by omega),
          fun initialPrefix j bound => before.right initialPrefix j (by omega)⟩)
  exact ⟨s', d', (TcpEffect.quoted_ends_loop_effect original at_ (s, d) (s', d')).mpr run,
    source, destination⟩

theorem quoted_ends_loop_total (original : Slice U8) (capacity : 40 ≤ original.val.length)
    (s d : Array U8 16#usize) (at_ : Usize) :
    ∃ out, quoted_ends_loop original s d at_ = ok out := by
  obtain ⟨s', d', run, _, _⟩ := quoted_ends_loop_readback original capacity s d at_
  exact ⟨(s', d'), run⟩

end TcpLayerQuotedEnds
