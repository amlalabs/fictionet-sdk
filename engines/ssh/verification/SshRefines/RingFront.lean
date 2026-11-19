import SshRefines.Slab

/-! # The oldest item of a ring

Theorems about the Aeneas translation of `Ring::front` and `Ring::front_mut`
in `engines/ssh/src/ring.rs`, for every input. `front` returns the oldest
item, or nothing from an empty ring. `front_mut` returns it with a write-back
that replaces the oldest item and keeps the rest of the queue, its order and
its slots. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

namespace RingProofs

variable {T : Type}

/-- The head slot of a nonempty ring holds its oldest item. -/
theorem head_slot {r : ring.Ring T} {x : T} {rest : List T} (h : Holds r (x :: rest)) :
    r.head.val < r.slots.val.length ∧ r.slots.val[r.head.val]? = some (some x) ∧
      ¬ r.len = 0#usize := by
  obtain ⟨hl, hle, hhead, _, hslots⟩ := h
  simp only [List.length_cons] at hl hle
  have hh : r.head.val < r.slots.val.length := by
    rcases hhead with h | ⟨h, _⟩
    · exact h
    · omega
  refine ⟨hh, ?_, ?_⟩
  · have := hslots 0 (by simp)
    have hp0 : pos r.slots.val.length r.head.val 0 = r.head.val := by unfold pos; split <;> omega
    rw [hp0] at this
    simpa using this
  · intro hz
    have : r.len.val = 0 := by rw [hz]; rfl
    omega

/-- `front` returns the oldest item, or nothing from an empty ring. -/
theorem front_spec (r : ring.Ring T) (xs : List T) (h : Holds r xs) :
    ring.Ring.front r = ok xs.head? := by
  cases xs with
  | nil =>
    have hl := h.1
    have hz : r.len = 0#usize := by simp at hl; scalar_tac
    simp [ring.Ring.front, hz]
  | cons x rest =>
    obtain ⟨hh, slot, hnz⟩ := head_slot h
    simp [ring.Ring.front, hnz, core.slice.Slice.get, alloc.vec.Vec.deref,
      Slice.getElem?_Usize_eq, slot]

/-- `front_mut` on a nonempty ring returns the oldest item; writing `y` back
holds `y` before the rest, in slots of the same number. -/
theorem front_mut_spec (r : ring.Ring T) (x : T) (rest : List T) (h : Holds r (x :: rest)) :
    ∃ back, ring.Ring.front_mut r = ok (some x, back) ∧ ∀ y,
      Holds (back (some y)) (y :: rest) ∧
        (back (some y)).slots.val.length = r.slots.val.length := by
  obtain ⟨hh, slot, hnz⟩ := head_slot h
  obtain ⟨hl, hle, hhead, vacant, hslots⟩ := h
  have written : ∃ back, ring.Ring.front_mut r = ok (some x, back) ∧ ∀ y,
      (back (some y)).slots.val = r.slots.val.set r.head.val (some y) ∧
        (back (some y)).head = r.head ∧ (back (some y)).len = r.len := by
    unfold ring.Ring.front_mut
    simp only [hnz, ↓reduceIte, alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut,
      core.slice.index.Usize.get_mut, lift, bind_ok]
    simp_all [Slice.getElem?_Usize_eq, alloc.vec.Vec.val, SlabProofs.set_opt_some]
  obtain ⟨back, hf, hb⟩ := written
  refine ⟨back, hf, fun y => ?_⟩
  obtain ⟨bs, bh, bl⟩ := hb y
  have N : (back (some y)).slots.val.length = r.slots.val.length := by rw [bs, List.length_set]
  refine ⟨⟨by rw [bl]; simpa using hl, by rw [N]; simpa using hle, by rw [N, bh]; exact hhead,
    ?_, ?_⟩, N⟩
  · intro k lower upper
    rw [N] at upper
    rw [bs, bh, List.length_set]
    simp only [List.length_cons] at lower
    have different : r.head.val ≠ pos r.slots.val.length r.head.val k := by
      unfold pos; split <;> omega
    rw [List.getElem?_set_ne different, vacant k (by simp; omega) upper]
  · intro k hk
    rw [bs, bh, List.length_set]
    cases k with
    | zero =>
      have hp0 : pos r.slots.val.length r.head.val 0 = r.head.val := by unfold pos; split <;> omega
      rw [hp0, List.getElem?_set_self hh]
      rfl
    | succ k =>
      have hk' : k + 1 < (x :: rest).length := by simpa using hk
      have different : r.head.val ≠ pos r.slots.val.length r.head.val (k + 1) := by
        have : k + 1 < r.slots.val.length := by simp at hk' hle; omega
        unfold pos; split <;> omega
      rw [List.getElem?_set_ne different, hslots (k + 1) hk']
      simp

end RingProofs

end SshRefines
