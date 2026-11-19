import TcpEngineRefines.Send.Lookup

/-! # SACK reporting: the list of blocks (`add_block`)

Step 5 of the TCP completion plan (the trunk), the first piece of
`decorate_sack`. RFC 2018 section 4: the receiver reports the triggering
block, then the blocks it reported last time, then the rest, each once and
at most as many as fit (`TcpSpec.reportBlocks` is `(first ++ recent ++
blocks).eraseDups.take count`). The engine builds the list one block at a
time with `rules::add_block` into four places.

- `addBlock`: one block added to the list, unless the list is full or holds
  it already.
- `addBlock_fold`: adding blocks one at a time is `eraseDups` then `take`,
  for a count of at most four.
- `add_block_loop_spec`, `add_block_spec`: the translated `add_block` is
  `addBlock` on the first `len` places.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

/-- One block added to the reported list: kept as it is when the list
holds `count` blocks, or four, or this block already. -/
def addBlock {α : Type} [DecidableEq α] (count : Nat) (l : List α) (b : α) : List α :=
  if count ≤ l.length ∨ 4 ≤ l.length ∨ b ∈ l then l else l ++ [b]

theorem eraseDups_snoc {α : Type} [DecidableEq α] (ys : List α) (x : α) :
    (ys ++ [x]).eraseDups = if x ∈ ys then ys.eraseDups else ys.eraseDups ++ [x] := by
  rw [List.eraseDups_append]
  by_cases h : x ∈ ys
  · have : [x].removeAll ys = [] := by
      simp [List.removeAll, h]
    simp [this, h]
  · have : [x].removeAll ys = [x] := by
      simp [List.removeAll, h]
    simp [this, h, List.eraseDups_cons]

/-- RFC 2018 section 4: adding blocks one at a time, each unless the list is
full or holds it, is `eraseDups` then `take count`. -/
theorem addBlock_fold {α : Type} [DecidableEq α] (c : Nat) (hc : c ≤ 4) :
    ∀ (xs ys : List α),
      xs.foldl (addBlock c) ((ys.eraseDups).take c) = ((ys ++ xs).eraseDups).take c := by
  intro xs
  induction xs with
  | nil => intro ys; simp
  | cons x xs ih =>
    intro ys
    rw [List.foldl_cons]
    have step : addBlock c ((ys.eraseDups).take c) x = ((ys ++ [x]).eraseDups).take c := by
      rw [eraseDups_snoc]
      unfold addBlock
      by_cases full : c ≤ ys.eraseDups.length
      · have hl : ((ys.eraseDups).take c).length = c := by simp [full]
        have e1 : (ys.eraseDups ++ [x]).take c = (ys.eraseDups).take c := by
          rw [List.take_append_of_le_length full]
        simp only [hl, le_refl, true_or, ↓reduceIte]
        split <;> simp [e1]
      · have lt : ys.eraseDups.length < c := by omega
        have ht : (ys.eraseDups).take c = ys.eraseDups := List.take_of_length_le (by omega)
        rw [ht]
        have n1 : ¬ c ≤ ys.eraseDups.length := full
        have n2 : ¬ 4 ≤ ys.eraseDups.length := by omega
        by_cases hx : x ∈ ys
        · have hx' : x ∈ ys.eraseDups := List.mem_eraseDups.mpr hx
          simp [hx, hx']
          omega
        · have hx' : x ∉ ys.eraseDups := fun h => hx (List.mem_eraseDups.mp h)
          simp only [n1, n2, hx', or_self, ↓reduceIte, hx]
          rw [List.take_of_length_le (by simp; omega)]
    rw [step, ih (ys ++ [x])]
    simp

/-! ## `add_block` -/

/-- The first `len` places of `out`. -/
def listed (out : Array (U64 × U64) 4#usize) (len : Usize) : List (U64 × U64) :=
  out.val.take len.val

/-- `add_block`'s loop from place `i`, no earlier place holding the block:
the block is added at `len` unless a later place holds it. -/
theorem add_block_loop_spec (out : Array (U64 × U64) 4#usize) (len : Usize) (hl : len.val < 4)
    (block : U64 × U64) :
    ∀ (d : Nat) (i : Usize), len.val - i.val = d → i.val ≤ len.val →
      (∀ k < i.val, out.val[k]? ≠ some block) →
      ∃ len' out', rules.add_block_loop out len block i = ok (len', out') ∧
        listed out' len' = (if block ∈ listed out len then listed out len
          else listed out len ++ [block]) ∧
        len'.val ≤ len.val + 1 := by
  have size : out.val.length = 4 := out.property
  intro d
  induction d with
  | zero =>
    intro i hd hle before
    have hi : i.val = len.val := by omega
    unfold rules.add_block_loop
    have : ¬ i < len := by intro h; have : i.val < len.val := h; omega
    simp only [this, ↓reduceIte]
    obtain ⟨len1, h1, h1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := len) (y := 1#usize) (by scalar_tac))
    have l1 : len1.val = len.val + 1 := by rw [h1v]; rfl
    obtain ⟨o1, ho1, ho1v⟩ := TableProofs.ok_of_spec
      (Array.update_spec out len block (by show len.val < out.val.length; omega))
    simp only [ho1, h1, bind_ok]
    refine ⟨len1, o1, rfl, ?_, by omega⟩
    · rw [ho1v]
      have notin : block ∉ listed out len := by
        intro hm
        obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hm
        have kl : k < len.val := by
          simp only [listed, List.length_take] at hk; omega
        apply before k (by omega)
        rw [← hkv]
        simp only [listed, List.getElem_take]
        exact (List.getElem?_eq_getElem (by omega)).trans rfl
      simp only [notin, ↓reduceIte]
      simp only [listed, l1]
      rw [Array.set_val_eq]
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_take]
      by_cases hj : j < len.val + 1
      · simp only [hj, ↓reduceIte]
        by_cases hjl : j = len.val
        · subst hjl
          rw [List.getElem?_set_self (by omega), List.getElem?_append_right (by simp)]
          simp [show min len.val 4 = len.val by omega]
        · rw [List.getElem?_set_ne (fun h => hjl h.symm), List.getElem?_append_left
            (by simp; omega), List.getElem?_take]
          simp only [show j < len.val by omega, ↓reduceIte]
      · simp only [hj, ↓reduceIte]
        rw [List.getElem?_eq_none (by simp; omega)]
  | succ d ih =>
    intro i hd hle before
    have hi : i.val < len.val := by omega
    have hlt : i < len := hi
    unfold rules.add_block_loop
    simp only [hlt, ↓reduceIte]
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
      (Array.index_usize_spec out i (by show i.val < out.val.length; omega))
    simp only [hx, bind_ok]
    obtain ⟨a1, a2⟩ := x
    obtain ⟨b1, b2⟩ := block
    by_cases same : a1 = b1 ∧ a2 = b2
    · obtain ⟨rfl, rfl⟩ := same
      show ∃ len' out', (if (decide (a1 = a1) && decide (a2 = a2)) = true then ok (len, out)
          else do
            let i5 ← i + 1#usize
            rules.add_block_loop out len (a1, a2) i5) = ok (len', out') ∧
          (listed out' len' = if (a1, a2) ∈ listed out len then listed out len
            else listed out len ++ [(a1, a2)]) ∧ len'.val ≤ len.val + 1
      simp only [decide_true, Bool.and_self, ↓reduceIte]
      refine ⟨len, out, rfl, ?_, by omega⟩
      have mem : (a1, a2) ∈ listed out len := by
        simp only [listed]
        rw [List.mem_iff_getElem?]
        refine ⟨i.val, ?_⟩
        rw [List.getElem?_take]
        simp only [hi, ↓reduceIte]
        rw [List.getElem?_eq_getElem (by omega), hxv]
      simp [mem]
    · have nb : (decide (a1 = b1) && decide (a2 = b2)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : a1 = b1
        · exact Or.inr (fun h2 => same ⟨h1, h2⟩)
        · exact Or.inl h1
      show ∃ len' out', (if (decide (a1 = b1) && decide (a2 = b2)) = true then ok (len, out)
          else do
            let i5 ← i + 1#usize
            rules.add_block_loop out len (b1, b2) i5) = ok (len', out') ∧
          (listed out' len' = if (b1, b2) ∈ listed out len then listed out len
            else listed out len ++ [(b1, b2)]) ∧ len'.val ≤ len.val + 1
      simp only [nb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i1, h1, h1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have l1 : i1.val = i.val + 1 := by rw [h1v]; rfl
      simp only [h1, bind_ok]
      refine ih i1 (by omega) (by omega) (fun k hk => ?_)
      by_cases hki : k = i.val
      · subst hki
        rw [List.getElem?_eq_getElem (by omega), ← hxv]
        intro e
        apply same
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        exact e
      · exact before k (by omega)

/-- RFC 2018 section 4: the translated `add_block` is `addBlock count` on
the first `len` places, for at most four places listed. -/
theorem add_block_spec (out : Array (U64 × U64) 4#usize) (len count : Usize)
    (hl : len.val ≤ 4) (block : U64 × U64) :
    ∃ len' out', rules.add_block out len count block = ok (len', out') ∧
      listed out' len' = addBlock count.val (listed out len) block ∧ len'.val ≤ 4 := by
  have size : out.val.length = 4 := out.property
  have llen : (listed out len).length = len.val := by simp [listed, size, hl]
  unfold rules.add_block addBlock
  rw [llen]
  by_cases full : count.val ≤ len.val
  · have h : len ≥ count := full
    simp only [h, ↓reduceIte, full, true_or]
    exact ⟨len, out, rfl, rfl, hl⟩
  · have h : ¬ len ≥ count := full
    simp only [h, ↓reduceIte, full, false_or]
    by_cases four : 4 ≤ len.val
    · have h4 : len ≥ 4#usize := four
      simp only [h4, ↓reduceIte, four, true_or]
      exact ⟨len, out, rfl, rfl, hl⟩
    · have h4 : ¬ len ≥ 4#usize := four
      simp only [h4, ↓reduceIte, four, false_or]
      obtain ⟨len', out', hr, hv, hle⟩ := add_block_loop_spec out len (by omega) block _ 0#usize
        rfl (Nat.zero_le _) (fun k hk => absurd hk (Nat.not_lt_zero _))
      exact ⟨len', out', hr, hv, by omega⟩

#print axioms addBlock_fold
#print axioms add_block_spec

end TcpEngineRefines
