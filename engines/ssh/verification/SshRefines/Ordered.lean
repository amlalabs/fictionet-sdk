import SshRefines.View

/-! # The engine's ordered lists

Theorems about the Aeneas translation of `Ordered` in
`engines/ssh/src/ring.rs`, one per translated function, for every input. An
ordered list `o` holds `xs` (`OrdHolds`) when its first `xs.length` slots hold
`xs` in order and the rest are empty.

* `get pos` returns `xs[pos]?`;
* `push item` holds `xs ++ [item]`, growing the slots when they are full;
* `remove pos` returns `xs[pos]` and holds `xs.eraseIdx pos`, the later
  items one place earlier (`remove_loop_spec` is the moving loop). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

namespace OrderedProofs

variable {T : Type}

theorem get_spec {o : ring.Ordered T} {xs : List T} (h : OrdHolds o xs) (pos : Usize) :
    ring.Ordered.get o pos = ok xs[pos.val]? := by
  obtain ⟨hl, hle, hslots, vacant⟩ := h
  unfold ring.Ordered.get
  by_cases hp : pos.val < xs.length
  · have hn : ¬ pos ≥ o.len := by scalar_tac
    have hs := hslots _ hp
    simp only [hn, ↓reduceIte, core.slice.Slice.get, alloc.vec.Vec.deref,
      core.slice.index.Usize.get, bind_ok]
    simp_all [Slice.getElem?_Usize_eq, alloc.vec.Vec.val]
  · have hn : pos ≥ o.len := by scalar_tac
    simp only [hn, ↓reduceIte]
    rw [List.getElem?_eq_none (by omega)]

/-- `push` puts the item after the last, growing the slots when full. -/
theorem push_spec {o : ring.Ordered T} {xs : List T} (h : OrdHolds o xs) (item : T)
    (room : xs.length < Usize.max) :
    ∃ o', ring.Ordered.push o item = ok o' ∧ OrdHolds o' (xs ++ [item]) := by
  obtain ⟨hl, hle, hslots, vacant⟩ := h
  unfold ring.Ordered.push
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := o.len) (y := 1#usize) (by scalar_tac))
  have one : (1#usize).val = 1 := rfl
  rw [one] at hi1v
  have hcap : (alloc.vec.Vec.len o.slots).val = o.slots.val.length := by simp
  by_cases hfree : xs.length < o.slots.val.length
  · have hc : o.len < alloc.vec.Vec.len o.slots := by
      have : o.len.val < (alloc.vec.Vec.len o.slots).val := by rw [hcap, hl]; exact hfree
      scalar_tac
    have hat : o.len.val < o.slots.val.length := by omega
    have hidx : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option T)) o.slots
        o.len = ok (o.slots.val[o.len.val], alloc.vec.Vec.set o.slots o.len) := by
      rw [alloc.vec.Vec.index_mut_slice_index]
      obtain ⟨⟨x, back⟩, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_mut_usize_spec o.slots o.len hat)
      rw [hx, hxv.1, hxv.2]
    refine ⟨{ slots := alloc.vec.Vec.set o.slots o.len (some item), len := i1 }, ?_, ?_⟩
    · simp [hc, hidx, hi1]
    refine ⟨by simp [hi1v, hl], by simp; omega, fun k hk => ?_, fun k lower upper => ?_⟩
    · simp only [List.length_append, List.length_singleton] at hk
      simp only [alloc.vec.Vec.set_val_eq]
      by_cases e : k = xs.length
      · subst e
        simp [hl, hfree]
      · have hk' : k < xs.length := by omega
        rw [List.getElem?_set_ne (by omega), hslots k hk', List.getElem_append_left hk']
    · simp only [List.length_append, List.length_singleton] at lower
      simp only [alloc.vec.Vec.set_val_eq, List.length_set] at upper ⊢
      rw [List.getElem?_set_ne (by omega), vacant k (by omega) upper]
  · have hc : ¬ o.len < alloc.vec.Vec.len o.slots := by
      have : ¬ o.len.val < (alloc.vec.Vec.len o.slots).val := by rw [hcap, hl]; exact hfree
      scalar_tac
    have full : o.slots.val.length = xs.length := by omega
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (alloc.vec.Vec.push_spec o.slots (some item) (by omega))
    refine ⟨{ slots := v, len := i1 }, ?_, ?_⟩
    · simp only [hc, ↓reduceIte, hv, bind_ok, hi1]
    refine ⟨by simp [hi1v, hl], by simp [hvv]; omega, fun k hk => ?_, fun k lower upper => ?_⟩
    · simp only [List.length_append, List.length_singleton] at hk
      simp only [hvv]
      by_cases e : k = xs.length
      · subst e
        rw [List.getElem?_append_right (by omega)]
        simp [full]
      · have hk' : k < xs.length := by omega
        rw [List.getElem?_append_left (by omega), hslots k hk', List.getElem_append_left hk']
    · simp only [List.length_append, List.length_singleton] at lower
      simp only [hvv, List.length_append, List.length_singleton] at upper
      omega

/-- The moving loop of `remove`: the slot at `dest` moves to place
`len - 1` and the slots between move one place earlier. -/
theorem remove_loop_spec (v : alloc.vec.Vec (Option T)) (len dest : Usize)
    (hd : dest.val < len.val) (hl : len.val ≤ v.val.length) :
    ∃ v', ring.Ordered.remove_loop v len dest = ok v' ∧ v'.val.length = v.val.length ∧
      ∀ k, v'.val[k]? = if k < dest.val then v.val[k]?
        else if k + 1 < len.val then v.val[k + 1]?
        else if k + 1 = len.val then v.val[dest.val]?
        else v.val[k]? := by
  generalize hn : len.val - dest.val = n
  induction n generalizing v dest with
  | zero => omega
  | succ n ih =>
    rw [ring.Ordered.remove_loop]
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := dest) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hi1v
    by_cases hlt : dest.val + 1 < len.val
    · have hc : i1 < len := by scalar_tac
      have hlen : (alloc.vec.Vec.deref_mut v).1.length = v.val.length := rfl
      obtain ⟨s1, hs1, hlen1, ha, hb, hrest⟩ := ok_of_spec (core.slice.Slice.swap_spec
        (alloc.vec.Vec.deref_mut v).1 dest i1 (by rw [hlen]; omega) (by rw [hlen]; omega))
      let v1 : alloc.vec.Vec (Option T) := (alloc.vec.Vec.deref_mut v).2 s1
      have v1val : v1.val = s1.val := rfl
      have v1len : v1.val.length = v.val.length := by rw [v1val]; exact hlen1
      obtain ⟨v', hv', hv'len, hv'k⟩ := ih v1 i1 (by omega) (by rw [v1len]; exact hl) (by omega)
      refine ⟨v', ?_, by rw [hv'len, v1len], fun k => ?_⟩
      · simp only [hi1, bind_ok, hc, ↓reduceIte, lift]
        change (do
          let s1 ← core.slice.Slice.swap (alloc.vec.Vec.deref_mut v).1 dest i1
          ring.Ordered.remove_loop ((alloc.vec.Vec.deref_mut v).2 s1) len i1) = ok v'
        rw [hs1, bind_ok]
        exact hv'
      rw [hv'k k]
      -- The slots of `v1` are those of `v` with `dest` and `dest + 1` swapped.
      have dv : (alloc.vec.Vec.deref_mut v).1.val = v.val := rfl
      have at_ : ∀ j, j < v.val.length → v1.val[j]? = some (s1.val[j]!) := fun j hj => by
        have h' : j < s1.val.length := by rw [← v1val, v1len]; exact hj
        rw [v1val, getElem!_pos s1.val j h', List.getElem?_eq_getElem h']
      have orig : ∀ j, j < v.val.length → v.val[j]? = some ((alloc.vec.Vec.deref_mut v).1.val[j]!) :=
        fun j hj => by
          have h' : j < (alloc.vec.Vec.deref_mut v).1.val.length := by rw [dv]; exact hj
          rw [getElem!_pos _ j h', List.getElem?_eq_getElem hj]
          rfl
      have out : ∀ j, v.val.length ≤ j → v1.val[j]? = v.val[j]? := fun j hj => by
        rw [List.getElem?_eq_none (by rw [v1len]; exact hj), List.getElem?_eq_none hj]
      by_cases k1 : k < dest.val
      · have k2 : k < i1.val := by omega
        simp only [k1, k2, ↓reduceIte]
        rw [at_ k (by omega), orig k (by omega), hrest k (by omega) (by omega)]
      · by_cases k2 : k < i1.val
        · have e : k = dest.val := by omega
          subst e
          simp only [k1, k2, ↓reduceIte, show dest.val + 1 < len.val from hlt]
          rw [at_ _ (by omega), ha, orig _ (by omega), hi1v]
        · simp only [k1, k2, ↓reduceIte]
          by_cases k3 : k + 1 < len.val
          · simp only [k3, ↓reduceIte]
            rw [at_ _ (by omega), orig _ (by omega), hrest _ (by omega) (by omega)]
          · simp only [k3, ↓reduceIte]
            by_cases k4 : k + 1 = len.val
            · simp only [k4, ↓reduceIte]
              rw [at_ _ (by omega), hb, orig _ (by omega)]
            · simp only [k4, ↓reduceIte]
              by_cases k5 : k < v.val.length
              · rw [at_ _ k5, orig _ k5, hrest _ (by omega) (by omega)]
              · exact out k (by omega)
    · have hc : ¬ i1 < len := by scalar_tac
      refine ⟨v, by simp only [hi1, bind_ok, hc, ↓reduceIte], rfl, fun k => ?_⟩
      have e : dest.val + 1 = len.val := by omega
      by_cases k1 : k < dest.val
      · simp [k1]
      · have k2 : ¬ k + 1 < len.val := by omega
        simp only [k1, k2, ↓reduceIte]
        by_cases k3 : k + 1 = len.val
        · have : k = dest.val := by omega
          simp [this]
        · simp [k3]

/-- `remove pos` takes the item at place `pos` out; the later items move one
place earlier. -/
theorem remove_spec {o : ring.Ordered T} {xs : List T} (h : OrdHolds o xs) (pos : Usize)
    (inside : pos.val < xs.length) :
    ∃ o', ring.Ordered.remove o pos = ok (some xs[pos.val], o') ∧ OrdHolds o' (xs.eraseIdx pos.val) := by
  obtain ⟨hl, hle, hslots, vacant⟩ := h
  unfold ring.Ordered.remove
  have hn : ¬ pos ≥ o.len := by scalar_tac
  have hat : pos.val < o.slots.val.length := by omega
  have hidx : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option T)) o.slots
      pos = ok (o.slots.val[pos.val], alloc.vec.Vec.set o.slots pos) := by
    rw [alloc.vec.Vec.index_mut_slice_index]
    obtain ⟨⟨x, back⟩, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_mut_usize_spec o.slots pos hat)
    rw [hx, hxv.1, hxv.2]
  have hx : o.slots.val[pos.val] = some xs[pos.val] := by
    have := hslots _ inside
    rw [List.getElem?_eq_getElem hat] at this
    exact Option.some.inj this
  let v := alloc.vec.Vec.set o.slots pos none
  have vlen : v.val.length = o.slots.val.length := by simp [v]
  obtain ⟨v1, hv1, hv1len, hv1k⟩ := remove_loop_spec v o.len pos (by omega) (by rw [vlen]; omega)
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.sub_spec (x := o.len) (y := 1#usize) (by scalar_tac))
  have one : (1#usize).val = 1 := rfl
  rw [one] at hiv
  refine ⟨{ slots := v1, len := i }, ?_, ?_⟩
  · simp only [hn, ↓reduceIte, hidx, bind_ok, hx, core.option.Option.take]
    simp only [v] at hv1
    simp [hv1, hi]
  have hvk : ∀ k, v.val[k]? = if k = pos.val then some none else o.slots.val[k]? := fun k => by
    simp only [v, alloc.vec.Vec.set_val_eq]
    by_cases e : k = pos.val
    · subst e; simp [List.getElem?_set_self hat]
    · rw [List.getElem?_set_ne (Ne.symm e)]; simp [e]
  refine ⟨?_, ?_, fun k hk => ?_, fun k lower upper => ?_⟩
  · change i.val = (xs.eraseIdx pos.val).length
    rw [List.length_eraseIdx_of_lt inside, hiv.1, hl]
  · change (xs.eraseIdx pos.val).length ≤ v1.val.length
    rw [List.length_eraseIdx_of_lt inside, hv1len, vlen]; omega
  · rw [List.length_eraseIdx_of_lt inside] at hk
    rw [hv1k k, List.getElem_eraseIdx]
    by_cases k1 : k < pos.val
    · simp only [k1, ↓reduceIte, ↓reduceDIte, hvk, show k ≠ pos.val by omega, hslots k (by omega)]
    · have k2 : k + 1 < o.len.val := by omega
      simp only [k1, k2, ↓reduceIte, ↓reduceDIte, hvk, show k + 1 ≠ pos.val by omega,
        hslots (k + 1) (by omega)]
  · rw [List.length_eraseIdx_of_lt inside] at lower
    rw [hv1len, vlen] at upper
    rw [hv1k k]
    by_cases k1 : k + 1 = o.len.val
    · simp only [show ¬ k < pos.val by omega, k1, ↓reduceIte, hvk]
      simp
    · simp only [show ¬ k < pos.val by omega, show ¬ k + 1 < o.len.val by omega, k1, ↓reduceIte, hvk,
        show k ≠ pos.val by omega]
      exact vacant k (by omega) upper

/-- `remove pos` past the last item refuses and leaves the list. -/
theorem remove_outside {o : ring.Ordered T} {xs : List T} (h : OrdHolds o xs) (pos : Usize)
    (outside : xs.length ≤ pos.val) : ring.Ordered.remove o pos = ok (none, o) := by
  have hn : pos ≥ o.len := by have := h.1; scalar_tac
  unfold ring.Ordered.remove
  simp only [hn, ↓reduceIte]

/-- `remove pos`, for every `pos`: the result is `xs[pos]?` and the list held
is `xs.eraseIdx pos` (the same list when `pos` is past the last item). -/
theorem remove_any {o : ring.Ordered T} {xs : List T} (h : OrdHolds o xs) (pos : Usize) :
    ∃ o', ring.Ordered.remove o pos = ok (xs[pos.val]?, o') ∧ OrdHolds o' (xs.eraseIdx pos.val) := by
  by_cases inside : pos.val < xs.length
  · obtain ⟨o', ho', hh⟩ := remove_spec h pos inside
    exact ⟨o', by rw [List.getElem?_eq_getElem inside]; exact ho', hh⟩
  · have outside : xs.length ≤ pos.val := by omega
    refine ⟨o, ?_, ?_⟩
    · rw [remove_outside h pos outside, List.getElem?_eq_none outside]
    · rw [List.eraseIdx_of_length_le outside]; exact h

end OrderedProofs

end SshRefines

#print axioms SshRefines.OrderedProofs.remove_spec
#print axioms SshRefines.OrderedProofs.push_spec
#print axioms SshRefines.OrderedProofs.get_spec
#print axioms SshRefines.OrderedProofs.remove_outside
#print axioms SshRefines.OrderedProofs.remove_any
