import IpRustLinksRemove
import IpRustTick

/-! # Freeing a held reassembly

`reassembly::Ip::free_slot` on the row of a reassembly the table holds: it
takes the row out of the slot chain (`remove_chain`), frees the
reassembly's fragment chain (`free_chain_spec`, the fragments table holds
one chain per reassembly) and releases the reassembly's charge
(`slot_storage`). The tick frees every due reassembly this way, and a
receive that needs room frees one (`whole4`'s release, `fragment4`'s
finish).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

section FreeSlot

variable {B : Type}

/-- The chains of `xs` are those before position `p`, `p`'s, and those
after it. -/
theorem map_split {α β : Type} (f : α → β) (xs : List α) (p : Nat) (hp : p < xs.length) :
    xs.map f = (xs.take p).map f ++ f xs[p] :: (xs.drop (p + 1)).map f := by
  have e : xs = xs.take p ++ xs[p] :: xs.drop (p + 1) := by
    rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]
  conv_lhs => rw [e]
  simp only [List.map_append, List.map_cons]

theorem map_eraseIdx_split {α β : Type} (f : α → β) (xs : List α) (p : Nat) :
    (xs.eraseIdx p).map f = (xs.take p).map f ++ (xs.drop (p + 1)).map f := by
  rw [List.eraseIdx_eq_take_drop_succ, List.map_append]

/-- Every other position's chain is among those before or after `p`. -/
theorem other_mem {α β : Type} (f : α → β) (xs : List α) (p q : Nat) (hq : q < xs.length)
    (ne : q ≠ p) : f xs[q] ∈ (xs.take p).map f ++ (xs.drop (p + 1)).map f := by
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · refine List.mem_append_left _ (List.mem_map.mpr ⟨xs[q], ?_, rfl⟩)
    have : (xs.take p)[q]'(by simp; omega) = xs[q] := List.getElem_take
    rw [← this]; exact List.getElem_mem _
  · refine List.mem_append_right _ (List.mem_map.mpr ⟨xs[q], ?_, rfl⟩)
    have : (xs.drop (p + 1))[q - (p + 1)]'(by simp; omega) = xs[q] := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← this]; exact List.getElem_mem _

/-- `free_slot` on the row holding the reassembly at position `p` of the
slot chain, whose fragment chain holds `fs`, with its charge `c` within the
storage: the slot chain holds the other reassemblies, in order, and so does
the fragments table (each other reassembly's chain unchanged); `c` is
released; nothing else changes. -/
theorem free_slot_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (xs : List (engine.Reassembly B)) (p : Nat) (hp : p < xs.length)
    (okS : LinksOk s.slots [s.slot_chain]) (holdS : ChainHolds s.slots s.slot_chain xs)
    (okF : LinksOk s.fragments (xs.map (fun r => r.fragments)))
    (fs : List (engine.Fragment B)) (holdF : ChainHolds s.fragments xs[p].fragments fs)
    (row : Usize) (hrow : (rowsOf s.slots s.slot_chain)[p]? = some row.val)
    (c : U64) (charge : engine.slot_storage inst.coreconvertAsRefSelfSliceU8Inst xs[p] = ok c)
    (le : c.val ≤ s.storage.val) :
    ∃ l ch f v, reassembly.Ip.free_slot inst s row =
        ok { s with slots := l, slot_chain := ch, fragments := f, storage := v } ∧
      LinksOk l [ch] ∧ ChainHolds l ch (xs.eraseIdx p) ∧
      rowsOf l ch = (rowsOf s.slots s.slot_chain).eraseIdx p ∧
      LinksOk f ((xs.eraseIdx p).map (fun r => r.fragments)) ∧
      (∀ q (hq : q < xs.length), q ≠ p → ∀ ys, ChainHolds s.fragments xs[q].fragments ys →
        ChainHolds f xs[q].fragments ys) ∧
      v.val = s.storage.val - c.val := by
  -- The row holds `xs[p]`.
  obtain ⟨r, hr, hv⟩ := holdS.items p hp
  rw [hrow] at hr
  cases hr
  have rows1 : [s.slot_chain].flatMap (rowsOf s.slots) = rowsOf s.slots s.slot_chain := by simp
  have rS : row.val < S.val := by
    have := okS.below row.val (by rw [rows1]; exact List.mem_of_getElem? hrow)
    have := okS.fresh; omega
  have pos : 0 < s.slot_chain.len.val := by rw [holdS.length]; omega
  have llen : 0 < s.slots.len.val := by have := okS.count; simp at this; omega
  -- The charge.
  have slotCharge : engine.Ip.slot_charge inst s row = ok c := by
    unfold engine.Ip.slot_charge
    rw [links_get_some s.slots row rS xs[p] hv, bind_ok]
    exact charge
  -- The slot chain without the row.
  obtain ⟨l, ch, hrem, rem, head, tail, clen⟩ := remove_spec s.slots s.slot_chain row xs[p] rS hv pos llen
  obtain ⟨okL, holdL, rowsL⟩ := remove_chain s.slots l s.slot_chain ch xs p okS holdS hp row.val hrow
    rem head tail clen
  -- The fragment chain freed.
  have splitF := map_split (fun r : engine.Reassembly B => r.fragments) xs p hp
  rw [splitF] at okF
  obtain ⟨f, hf, okF', others⟩ := free_chain_spec _ _ fs s.fragments xs[p].fragments okF holdF
  obtain ⟨v, hrel, hvv⟩ := release_storage_spec inst
    { s with slots := l, slot_chain := ch, fragments := f } c le
  refine ⟨l, ch, f, v, ?_, okL, holdL, rowsL, ?_, ?_, hvv⟩
  · unfold reassembly.Ip.free_slot
    rw [slotCharge, bind_ok, hrem, bind_ok]
    simp [hf, hrel]
  · rw [map_eraseIdx_split]; exact okF'
  · intro q hq ne ys h
    exact (others _ (other_mem (fun r : engine.Reassembly B => r.fragments) xs p q hq ne)).2 ys h

end FreeSlot

end IpRust

#print axioms IpRust.free_slot_spec
