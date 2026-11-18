module

public import FictionetEngineSsh

@[expose] public section

/-! # The engine's queues and lists

Theorems about the Aeneas translation of `engines/ssh/src/ring.rs`, one per
translated function, for every input. A ring `r` holds the list `xs` when
`Holds r xs`: its count is `xs.length`, at most its slots, and item `k` of
`xs` sits in slot `pos cap r.head k`, counting on from the head slot and
wrapping at the end. Slots past the count are empty. A push onto a full ring
grows its slots (`Vec.push` or `Vec.insert`) and still holds the list with
the item appended. An ordered list `o` holds `xs` when slot `k` holds item
`k` and the slots after the count are empty. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

namespace RingProofs

variable {T : Type}

/-- The slot `k` places after `head`, wrapping once at `N`. -/
def pos (N head k : Nat) : Nat := if head + k < N then head + k else head + k - N

/-- The ring `r` holds `xs`, oldest first. -/
def Holds (r : ring.Ring T) (xs : List T) : Prop :=
  r.len.val = xs.length ∧ xs.length ≤ r.slots.val.length ∧
    (r.head.val < r.slots.val.length ∨ (r.slots.val.length = 0 ∧ r.head.val = 0)) ∧
    (∀ k, xs.length ≤ k → k < r.slots.val.length →
      r.slots.val[pos r.slots.val.length r.head.val k]? = some none) ∧
    ∀ k (hk : k < xs.length),
      r.slots.val[pos r.slots.val.length r.head.val k]? = some (some xs[k])

theorem slots_loop_spec (count : Usize) :
    ∀ (n : Nat) (slots : alloc.vec.Vec (Option T)) (made : Usize),
      slots.val = List.replicate made.val none → made.val ≤ count.val →
      count.val - made.val = n →
      ∃ v, ring.slots_loop count slots made = ok v ∧ v.val = List.replicate count.val none := by
  intro n
  induction n with
  | zero =>
    intro slots made hs hle hn
    have heq : made.val = count.val := by omega
    refine ⟨slots, ?_, by rw [hs, heq]⟩
    rw [ring.slots_loop]
    have : ¬ made < count := by scalar_tac
    simp [this]
  | succ n ih =>
    intro slots made hs hle hn
    have hlt : made < count := by scalar_tac
    have hlen : slots.val.length < Usize.max := by
      rw [hs, List.length_replicate]; scalar_tac
    obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec slots none hlen)
    obtain ⟨m1, hm1, hm1v⟩ := ok_of_spec (Usize.add_spec (x := made) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hm1v
    obtain ⟨v, hv, hvv⟩ := ih v1 m1 (by rw [hv1v, hs, hm1v, List.replicate_succ']) (by omega)
      (by omega)
    refine ⟨v, ?_, hvv⟩
    rw [ring.slots_loop]
    simp only [hlt, ↓reduceIte, hv1, hm1, bind_ok]
    exact hv

theorem slots_spec (count : Usize) :
    ∃ v, ring.slots T count = ok v ∧ v.val = List.replicate count.val none := by
  unfold ring.slots
  exact slots_loop_spec count count.val _ 0#usize (by simp [alloc.vec.Vec.with_capacity])
    (by scalar_tac) (by scalar_tac)

theorem new_spec (T : Type) (count : Usize) :
    ∃ r, ring.Ring.new T count = ok r ∧ Holds r [] ∧ r.slots.val.length = count.val := by
  obtain ⟨v, hv, hvv⟩ := slots_spec (T := T) count
  refine ⟨{ slots := v, head := 0#usize, len := 0#usize }, by simp [ring.Ring.new, hv], ?_,
    by simp [hvv]⟩
  refine ⟨rfl, by simp, ?_, ?_, fun k hk => by simp at hk⟩
  · by_cases h : 0 < v.val.length
    · exact Or.inl h
    · exact Or.inr ⟨by show v.val.length = 0; omega, rfl⟩
  · intro k _ hk
    have hp : pos v.val.length (0#usize).val k = k := by
      simp [pos, show (0#usize).val = 0 from rfl, hk]
    rw [hp, hvv]
    rw [hvv] at hk
    simp [show k < count.val by simpa using hk]

theorem len_spec (r : ring.Ring T) (xs : List T) (h : Holds r xs) :
    ∃ n, ring.Ring.impl.len r = ok n ∧ n.val = xs.length :=
  ⟨r.len, rfl, h.1⟩

theorem is_empty_spec (r : ring.Ring T) (xs : List T) (h : Holds r xs) :
    ring.Ring.is_empty r = ok (decide (xs = [])) := by
  unfold ring.Ring.is_empty
  have hl := h.1
  cases xs with
  | nil =>
    have hz : r.len = 0#usize := by simp at hl; scalar_tac
    simp [hz]
  | cons x rest =>
    have hz : r.len ≠ 0#usize := by
      intro he
      have : r.len.val = 0 := by rw [he]; rfl
      simp at hl
      omega
    simp [hz]

/-- A slot outside the occupied window holds no item. -/
theorem vacant_slot (r : ring.Ring T) (xs : List T) (held : Holds r xs)
    (i : Nat) (inside : i < r.slots.val.length)
    (outside : ∀ k, k < xs.length → pos r.slots.val.length r.head.val k ≠ i) :
    r.slots.val[i]? = some none := by
  have head : r.head.val < r.slots.val.length := by
    rcases held.2.2.1 with h | ⟨h, _⟩
    · exact h
    · omega
  let k := if r.head.val ≤ i then i - r.head.val else r.slots.val.length - r.head.val + i
  have offset : k < r.slots.val.length := by dsimp [k]; split <;> omega
  have address : pos r.slots.val.length r.head.val k = i := by
    unfold pos
    dsimp [k]
    split <;> rename_i order <;> split <;> omega
  have lower : xs.length ≤ k := by
    by_contra! occupied
    exact outside k occupied address
  rw [← address]
  exact held.2.2.2.1 k lower offset

/-- `push` with a free slot puts the item after the newest and keeps the storage. -/
theorem push_spec (r : ring.Ring T) (xs : List T) (h : Holds r xs) (item : T)
    (free : xs.length < r.slots.val.length) :
    ∃ r', ring.Ring.push r item = ok (true, r') ∧ Holds r' (xs ++ [item]) ∧
      r'.slots.val.length = r.slots.val.length := by
  obtain ⟨hl, hle, hhead, vacant, hslots⟩ := h
  unfold ring.Ring.push
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := r.len) (y := 1#usize) (by scalar_tac))
  have one : (1#usize).val = 1 := rfl
  rw [one] at hi1v
  have hcap : (alloc.vec.Vec.len r.slots).val = r.slots.val.length := by simp
  have hc : ¬ r.len >= alloc.vec.Vec.len r.slots := by
    have : r.len.val < (alloc.vec.Vec.len r.slots).val := by rw [hcap, hl]; exact free
    scalar_tac
  have hh : r.head.val < r.slots.val.length := by
    rcases hhead with h | ⟨h, _⟩
    · exact h
    · omega
  obtain ⟨room1, hroom, hroomv⟩ := ok_of_spec
    (Usize.sub_spec (x := alloc.vec.Vec.len r.slots) (y := r.head) (by rw [hcap]; omega))
  rw [hcap] at hroomv
  have hat : ∃ slot : Usize, (if r.len < room1 then r.head + r.len else r.len - room1) = ok slot ∧
      slot.val = pos r.slots.val.length r.head.val xs.length := by
    by_cases hr : r.len < room1
    · have hrv : r.len.val < room1.val := by scalar_tac
      obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.add_spec (x := r.head) (y := r.len) (by scalar_tac))
      refine ⟨s, by simp [hr, hs], ?_⟩
      rw [hsv]; unfold pos; split <;> omega
    · have hrv : ¬ r.len.val < room1.val := by scalar_tac
      obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.sub_spec (x := r.len) (y := room1) (by omega))
      refine ⟨s, by simp [hr, hs], ?_⟩
      rw [hsv.1]; unfold pos; split <;> omega
  obtain ⟨slot, hat, hatv⟩ := hat
  have hatl : slot.val < r.slots.val.length := by rw [hatv, pos]; split <;> omega
  have hidx : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option T)) r.slots
      slot = ok (r.slots.val[slot.val], alloc.vec.Vec.set r.slots slot) := by
    rw [alloc.vec.Vec.index_mut_slice_index]
    obtain ⟨⟨x, back⟩, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_mut_usize_spec r.slots slot hatl)
    rw [hx]
    rw [hxv.1, hxv.2]
  refine ⟨{ r with slots := alloc.vec.Vec.set r.slots slot (some item), len := i1 }, ?_, ?_,
    by simp⟩
  · simp only [hc, ↓reduceIte, hroom, bind_ok, hat, hidx, hi1]
    rfl
  refine ⟨by simp [hi1v, hl], ?_, Or.inl ?_, ?_, fun k hk => ?_⟩
  · simp; omega
  · simpa using hh
  · intro k lower upper
    simp only [List.length_append, List.length_singleton] at lower
    simp only [alloc.vec.Vec.set_val_eq, List.length_set] at upper ⊢
    have different : slot.val ≠ pos r.slots.val.length r.head.val k := by
      rw [hatv]; unfold pos; split <;> split <;> omega
    rw [List.getElem?_set_ne different, vacant k (by omega) upper]
  · simp only [List.length_append, List.length_singleton] at hk
    simp only [alloc.vec.Vec.set_val_eq, List.length_set]
    by_cases hkl : k = xs.length
    · subst hkl
      rw [← hatv, List.getElem?_set_self hatl]
      simp
    · have hk' : k < xs.length := by omega
      have hne : slot.val ≠ pos r.slots.val.length r.head.val k := by
        rw [hatv]; unfold pos; split <;> split <;> omega
      rw [List.getElem?_set_ne hne, hslots k hk', List.getElem_append_left hk']

/-- `push_growing` puts the item after the newest, growing the slots when full. -/
theorem push_growing_spec (r : ring.Ring T) (xs : List T) (h : Holds r xs) (item : T)
    (room : xs.length < Usize.max) :
    ∃ r', ring.Ring.push_growing r item = ok r' ∧ Holds r' (xs ++ [item]) := by
  obtain ⟨hl, hle, hhead, vacant, hslots⟩ := h
  unfold ring.Ring.push_growing
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := r.len) (y := 1#usize) (by scalar_tac))
  have one : (1#usize).val = 1 := rfl
  rw [one] at hi1v
  have hcap : (alloc.vec.Vec.len r.slots).val = r.slots.val.length := by simp
  by_cases hfree : xs.length < r.slots.val.length
  · -- Room in place: the slot after the newest.
    have hc : r.len < alloc.vec.Vec.len r.slots := by
      have : r.len.val < (alloc.vec.Vec.len r.slots).val := by rw [hcap, hl]; exact hfree
      scalar_tac
    have hh : r.head.val < r.slots.val.length := by
      rcases hhead with h | ⟨h, _⟩
      · exact h
      · omega
    obtain ⟨room1, hroom, hroomv⟩ := ok_of_spec
      (Usize.sub_spec (x := alloc.vec.Vec.len r.slots) (y := r.head) (by rw [hcap]; omega))
    rw [hcap] at hroomv
    have hat : ∃ slot : Usize, (if r.len.val < room1.val then r.head + r.len else r.len - room1) = ok slot ∧
        slot.val = pos r.slots.val.length r.head.val xs.length := by
      by_cases hr : r.len < room1
      · have hrv : r.len.val < room1.val := by scalar_tac
        obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.add_spec (x := r.head) (y := r.len) (by scalar_tac))
        refine ⟨s, by simp [hrv, hs], ?_⟩
        rw [hsv]; unfold pos; split <;> omega
      · have hrv : ¬ r.len.val < room1.val := by scalar_tac
        obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.sub_spec (x := r.len) (y := room1) (by omega))
        refine ⟨s, by simp [hrv, hs], ?_⟩
        rw [hsv.1]; unfold pos; split <;> omega
    obtain ⟨slot, hat, hatv⟩ := hat
    have hatl : slot.val < r.slots.val.length := by rw [hatv, pos]; split <;> omega
    have hidxu : r.slots.index_mut_usize slot = ok (r.slots.val[slot.val], r.slots.set slot) := by
      obtain ⟨⟨x, back⟩, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_mut_usize_spec r.slots slot hatl)
      rw [hx, hxv.1, hxv.2]
    have hidx : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option T)) r.slots
        slot = ok (r.slots.val[slot.val], alloc.vec.Vec.set r.slots slot) := by
      rw [alloc.vec.Vec.index_mut_slice_index]
      obtain ⟨⟨x, back⟩, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_mut_usize_spec r.slots slot hatl)
      rw [hx]
      rw [hxv.1, hxv.2]
    refine ⟨{ slots := alloc.vec.Vec.set r.slots slot (some item), head := r.head, len := i1 }, ?_, ?_⟩
    · simp [hc, hroom, hat, hidxu, hi1]
    refine ⟨by simp [hi1v, hl], ?_, Or.inl ?_, ?_, fun k hk => ?_⟩
    · simp; omega
    · simpa using hh
    · intro k lower upper
      simp only [List.length_append, List.length_singleton] at lower
      simp only [alloc.vec.Vec.set_val_eq, List.length_set] at upper ⊢
      have different : slot.val ≠ pos r.slots.val.length r.head.val k := by
        rw [hatv]; unfold pos; split <;> split <;> omega
      rw [List.getElem?_set_ne different, vacant k (by omega) upper]
    · simp only [List.length_append, List.length_singleton] at hk
      simp only [alloc.vec.Vec.set_val_eq, List.length_set]
      by_cases hkl : k = xs.length
      · subst hkl
        rw [← hatv, List.getElem?_set_self hatl]
        simp
      · have hk' : k < xs.length := by omega
        have hne : slot.val ≠ pos r.slots.val.length r.head.val k := by
          rw [hatv]; unfold pos; split <;> split <;> omega
        rw [List.getElem?_set_ne hne, hslots k hk', List.getElem_append_left hk']
  · have hfull : xs.length = r.slots.val.length := by omega
    have hc : ¬ r.len < alloc.vec.Vec.len r.slots := by
      have : ¬ r.len.val < (alloc.vec.Vec.len r.slots).val := by rw [hcap, hl]; omega
      scalar_tac
    have hsize : r.slots.val.length < Usize.max := by omega
    by_cases hz : r.head = 0#usize
    · -- Full and in order from slot 0: append.
      have hz' : r.head.val = 0 := by rw [hz]; rfl
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (alloc.vec.Vec.push_spec r.slots (some item) hsize)
      refine ⟨{ slots := v, head := r.head, len := i1 }, ?_, ?_⟩
      · simp [hc, hz, hv, hi1]
      refine ⟨by simp [hi1v, hl], by simp [hvv]; omega, Or.inl (by simp [hvv, hz']), ?_, ?_⟩
      · intro k lower upper
        simp [hvv] at upper lower
        omega
      · intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        have hp : pos v.val.length r.head.val k = k := by
          simp [pos, hz', hvv]; omega
        rw [hp, hvv]
        by_cases hkl : k = xs.length
        · subst hkl
          rw [List.getElem?_append_right (by omega)]
          simp [hfull]
        · have hk' : k < xs.length := by omega
          have old := hslots k hk'
          have hp0 : pos r.slots.val.length r.head.val k = k := by
            simp [pos, hz']; omega
          rw [hp0] at old
          rw [List.getElem?_append_left (by omega), old, List.getElem_append_left hk']
    · -- Full and wrapped: insert before the oldest.
      have hpos : 0 < r.head.val := by
        have : r.head.val ≠ 0 := by intro h0; exact hz (by scalar_tac)
        omega
      have hh : r.head.val < r.slots.val.length := by
        rcases hhead with h | ⟨_, h⟩
        · exact h
        · omega
      obtain ⟨v, hv, hvv⟩ := ok_of_spec
        (alloc.vec.Vec.insert_spec r.slots r.head (some item) hh hsize)
      obtain ⟨h1, hh1, hh1v⟩ := ok_of_spec (Usize.add_spec (x := r.head) (y := 1#usize)
        (by scalar_tac))
      rw [one] at hh1v
      have hvl : v.val.length = r.slots.val.length + 1 := by
        rw [hvv, List.length_insertIdx_of_le_length (by omega)]
      refine ⟨{ slots := v, head := h1, len := i1 }, ?_, ?_⟩
      · simp [hc, hz, hv, hh1, hi1]
      refine ⟨by simp [hi1v, hl], by simp [hvl]; omega, Or.inl (by rw [hvl, hh1v]; omega), ?_, ?_⟩
      · intro k lower upper
        simp at upper lower
        omega
      · intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        rw [hvl, hh1v, hvv]
        by_cases hkl : k = xs.length
        · subst hkl
          have hp : pos (r.slots.val.length + 1) (r.head.val + 1) xs.length = r.head.val := by
            unfold pos; split <;> omega
          rw [hp, List.getElem?_insertIdx_self]
          simp only [show r.head.val ≤ r.slots.val.length by omega, ↓reduceIte]
          simp
        · have hk' : k < xs.length := by omega
          have old := hslots k hk'
          rw [List.getElem_append_left hk']
          by_cases wrap : r.head.val + k < r.slots.val.length
          · have hp : pos (r.slots.val.length + 1) (r.head.val + 1) k = r.head.val + k + 1 := by
              unfold pos; split <;> omega
            have hp0 : pos r.slots.val.length r.head.val k = r.head.val + k := by
              unfold pos; split <;> omega
            rw [hp0] at old
            rw [hp, List.getElem?_insertIdx_of_gt (by omega), Nat.add_sub_cancel, old]
          · have hp : pos (r.slots.val.length + 1) (r.head.val + 1) k =
                r.head.val + k - r.slots.val.length := by
              unfold pos; split <;> omega
            have hp0 : pos r.slots.val.length r.head.val k = r.head.val + k - r.slots.val.length := by
              unfold pos; split <;> omega
            rw [hp0] at old
            rw [hp, List.getElem?_insertIdx_of_lt (by omega), old]

/-- `pop` takes out the oldest item, or nothing from an empty ring. -/
theorem pop_spec (r : ring.Ring T) (xs : List T) (h : Holds r xs) :
    ∃ r', ring.Ring.pop r = ok (xs.head?, r') ∧ Holds r' xs.tail ∧
      r'.slots.val.length = r.slots.val.length := by
  cases xs with
  | nil =>
    have hl := h.1
    have hz : r.len = 0#usize := by simp at hl; scalar_tac
    unfold ring.Ring.pop
    simp only [hz, ↓reduceIte]
    exact ⟨r, rfl, h, rfl⟩
  | cons x rest =>
    obtain ⟨hl, hle, hhead, vacant, hslots⟩ := h
    simp only [List.length_cons] at hl hle
    have hN : 0 < r.slots.val.length := by omega
    have hh : r.head.val < r.slots.val.length := by
      rcases hhead with h | ⟨h, _⟩
      · exact h
      · omega
    have hnz : ¬ r.len = 0#usize := by
      intro hz
      have : r.len.val = 0 := by rw [hz]; rfl
      omega
    have hcap : (alloc.vec.Vec.len r.slots).val = r.slots.val.length := by simp
    have hng : ¬ r.head ≥ alloc.vec.Vec.len r.slots := by
      have : ¬ r.head.val ≥ (alloc.vec.Vec.len r.slots).val := by rw [hcap]; omega
      scalar_tac
    have hidx : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option T)) r.slots
        r.head = ok (r.slots.val[r.head.val], alloc.vec.Vec.set r.slots r.head) := by
      rw [alloc.vec.Vec.index_mut_slice_index]
      obtain ⟨⟨y, back⟩, hy, hyv⟩ := ok_of_spec (alloc.vec.Vec.index_mut_usize_spec r.slots r.head hh)
      rw [hy]
      rw [hyv.1, hyv.2]
    have hfirst : r.slots.val[r.head.val] = some x := by
      have := hslots 0 (by simp)
      have hp0 : pos r.slots.val.length r.head.val 0 = r.head.val := by unfold pos; split <;> omega
      rw [hp0, List.getElem?_eq_getElem hh] at this
      simpa using this
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := r.head) (y := 1#usize) (by scalar_tac))
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := r.len) (y := 1#usize) (by scalar_tac))
    have h1v : (1#usize).val = 1 := rfl
    rw [h1v] at hiv
    have hdv' : d.val = r.len.val - 1 := by rw [hdv.1, h1v]
    have hnew : ∃ h1 : Usize, ring.Ring.pop r = ok (some x,
          { slots := alloc.vec.Vec.set r.slots r.head none, head := h1, len := d }) ∧
        h1.val = pos r.slots.val.length r.head.val 1 := by
      by_cases hw : i ≥ alloc.vec.Vec.len r.slots
      · have hwv : r.slots.val.length ≤ i.val := by
          have : (alloc.vec.Vec.len r.slots).val ≤ i.val := by scalar_tac
          rwa [hcap] at this
        refine ⟨0#usize, by simp [ring.Ring.pop, hnz, hng, hidx, hfirst, hi, hd, hwv,
          core.option.Option.take], ?_⟩
        have h0 : (0#usize).val = 0 := rfl
        rw [h0]; unfold pos; split <;> omega
      · have hwv : ¬ r.slots.val.length ≤ i.val := by
          have : ¬ (alloc.vec.Vec.len r.slots).val ≤ i.val := by scalar_tac
          rwa [hcap] at this
        refine ⟨i, by simp [ring.Ring.pop, hnz, hng, hidx, hfirst, hi, hd, hwv,
          core.option.Option.take], ?_⟩
        unfold pos; split <;> omega
    obtain ⟨h1, hh1, hh1v⟩ := hnew
    rw [hh1]
    simp only [List.head?_cons, List.tail_cons]
    refine ⟨_, rfl, ⟨by show d.val = rest.length; omega, ?_, ?_, ?_, ?_⟩, by simp⟩
    · simp; omega
    · left
      simp only [alloc.vec.Vec.set_val_eq, List.length_set]
      rw [hh1v]; unfold pos; split <;> omega
    · intro k lower upper
      simp only [alloc.vec.Vec.set_val_eq, List.length_set] at upper ⊢
      by_cases last : k + 1 = r.slots.val.length
      · have atOldHead : pos r.slots.val.length h1.val k = r.head.val := by
          rw [hh1v]; unfold pos; split <;> split <;> omega
        rw [atOldHead, List.getElem?_set_self hh]
      · have atNext : pos r.slots.val.length h1.val k = pos r.slots.val.length r.head.val (k + 1) := by
          rw [hh1v]; unfold pos; split <;> split <;> split <;> omega
        have different : r.head.val ≠ pos r.slots.val.length r.head.val (k + 1) := by
          unfold pos; split <;> omega
        rw [atNext, List.getElem?_set_ne different, vacant (k + 1) (by simp; omega) (by omega)]
    · intro k hk
      simp only [alloc.vec.Vec.set_val_eq, List.length_set]
      have hk' : k + 1 < (x :: rest).length := by simp; omega
      have hp : pos r.slots.val.length h1.val k = pos r.slots.val.length r.head.val (k + 1) := by
        rw [hh1v]; unfold pos; split <;> split <;> split <;> omega
      have hne : r.head.val ≠ pos r.slots.val.length r.head.val (k + 1) := by
        unfold pos; split <;> omega
      rw [hp, List.getElem?_set_ne hne, hslots (k + 1) hk']
      simp

/-- `clear` empties the ring and starts it again at slot 0. -/
theorem clear_spec (r : ring.Ring T) (xs : List T) (h : Holds r xs) :
    ∃ r', ring.Ring.clear r = ok r' ∧ Holds r' [] ∧
      r'.slots.val.length = r.slots.val.length := by
  have loop : ∀ (ys : List T) (q : ring.Ring T), Holds q ys →
      ∃ q', ring.Ring.clear_loop q = ok (q'.slots, q'.len) ∧ Holds q' [] ∧
        q'.slots.val.length = q.slots.val.length := by
    intro ys
    induction ys with
    | nil =>
      intro q hq
      refine ⟨q, ?_, hq, rfl⟩
      rw [ring.Ring.clear_loop]
      have hz : ¬ q.len > 0#usize := by have := hq.1; simp at this; scalar_tac
      simp [hz]
    | cons y rest ih =>
      intro q hq
      have hpos : q.len > 0#usize := by have := hq.1; simp at this; scalar_tac
      obtain ⟨q1, hpop, hq1, hq1l⟩ := pop_spec q (y :: rest) hq
      obtain ⟨q', hloop, hq', hq'l⟩ := ih q1 hq1
      refine ⟨q', ?_, hq', by rw [hq'l, hq1l]⟩
      rw [ring.Ring.clear_loop]
      simp only [hpos, ↓reduceIte, hpop, bind_ok]
      exact hloop
  obtain ⟨q', hloop, hq', hq'l⟩ := loop xs r h
  refine ⟨{ slots := q'.slots, head := 0#usize, len := q'.len }, ?_, ?_, hq'l⟩
  · simp [ring.Ring.clear, hloop]
  · refine ⟨hq'.1, by simp, ?_, ?_, fun k hk => by simp at hk⟩
    · by_cases hc : 0 < q'.slots.val.length
      · exact Or.inl (by simpa using hc)
      · exact Or.inr ⟨by show q'.slots.val.length = 0; omega, rfl⟩
    · intro k _ hk
      have hp : pos q'.slots.val.length (0#usize).val k = k := by
        simp [pos, show (0#usize).val = 0 from rfl, hk]
      simp only at hk ⊢
      rw [hp]
      exact vacant_slot q' [] hq' k hk (fun k' hk' => by simp at hk')

end RingProofs

end SshRefines
