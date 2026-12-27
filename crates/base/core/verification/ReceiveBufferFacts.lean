module

public import ByteStream

@[expose] public section

/-! # Facts about the spec's receive buffer

What the proofs of `crates/base/core/src/byte_stream.rs` need about
`ByteStream.ReceiveBuffer`, stated over the spec alone: nothing here reads a
translation. The code keeps its slots in a ring; `pos` is the slot that holds
the byte `j` places after the first one. `overlapOf` is the part of a segment
that has slots. -/

namespace ReceiveBufferFacts

open ByteStream ByteStream.ReceiveBuffer

variable {α : Type}

/-! ## Ring positions -/

/-- The slot `j` places after `head` among `n` slots, wrapping once. -/
def pos (n head j : Nat) : Nat := if j < n - head then head + j else j - (n - head)

/-- A head the ring can have. -/
def HeadOk (n head : Nat) : Prop := head < n ∨ head = 0

theorem pos_lt {n head j : Nat} (hj : j < n) : pos n head j < n := by
  unfold pos at *; split <;> omega

theorem pos_inj {n head i j : Nat} (hi : i < n) (hj : j < n)
    (h : pos n head i = pos n head j) : i = j := by
  unfold pos at *; split at h <;> split at h <;> omega

theorem headOk_pos {n head k : Nat} (hh : HeadOk n head) (hk : k ≤ n) : HeadOk n (pos n head k) := by
  unfold pos HeadOk at *; split <;> omega

/-- Moving the head `k` slots on. -/
theorem pos_pos {n head k j : Nat} (hh : HeadOk n head) (hk : k ≤ n) (hj : j < n) :
    pos n (pos n head k) j = pos n head (if k + j < n then k + j else k + j - n) := by
  unfold pos HeadOk at *
  rcases hh with hh | hh <;> (repeat' split) <;> omega

/-- Slots after `r` that do not reach the end of the ring follow its slot. -/
theorem pos_add {n head r i : Nat} (hp : pos n head r + i < n) :
    pos n head (r + i) = pos n head r + i := by
  unfold pos at *
  by_cases h1 : r < n - head
  · rw [ite_eq_left h1] at hp; rw [ite_eq_left h1, ite_eq_left (by omega)]; omega
  · rw [ite_eq_right h1] at hp; rw [ite_eq_right h1, ite_eq_right (by omega)]; omega

/-- The slots from `first` on: up to the end of the ring, then from its start. -/
theorem pos_wrap {n head first i : Nat} (hh : HeadOk n head) (hf : first + i < n) :
    pos n head (first + i) =
      if i < n - pos n head first then pos n head first + i else i - (n - pos n head first) := by
  unfold pos HeadOk at *
  rcases hh with hh | hh <;> (repeat' split) <;> omega

/-! ## The leading run -/

/-- The leading run is `r` long when the first `r` slots are filled and the
next is empty or past the end. -/
theorem leadingRun_length_eq : ∀ (l : List (Option α)) (r : Nat), r ≤ l.length →
    (∀ j, j < r → ∃ x, l[j]? = some (some x)) → (r < l.length → l[r]? = some none) →
    (leadingRun l).length = r
  | [], r, hr, _, _ => by simp at hr; simp [leadingRun, hr]
  | o :: rest, 0, _, _, hstop => by
    have := hstop (by simp)
    simp at this
    simp [leadingRun, this]
  | o :: rest, r + 1, hr, hsome, hstop => by
    obtain ⟨x, hx⟩ := hsome 0 (by omega)
    simp at hx
    subst hx
    simp only [leadingRun, List.length_cons, Nat.add_right_cancel_iff]
    exact leadingRun_length_eq rest r (by simp at hr; omega)
      (fun j hj => by simpa using hsome (j + 1) (by omega))
      (fun h => by simpa using hstop (by simp; omega))

/-- Every slot before the end of the leading run is filled, with the run's
byte. -/
theorem getElem?_of_lt_leadingRun (l : List (Option α)) (j : Nat) (h : j < (leadingRun l).length) :
    l[j]? = some (some (leadingRun l)[j]) := by
  rw [getElem?_leadingRun l j h, List.getElem?_eq_getElem h]

/-! ## The part of a segment that has slots -/

/-- For a buffer at `base` with `n` slots and `len` bytes at `offset`: how
many bytes of the segment to skip, the first slot they go to (counted from
`base`), and how many go in. -/
def overlapOf (base n offset len : Nat) : Nat × Nat × Nat :=
  if base + n ≤ offset then (0, 0, 0)
  else if base ≤ offset then (0, offset - base, min len (n - (offset - base)))
  else if len ≤ base - offset then (0, 0, 0)
  else (base - offset, 0, min (len - (base - offset)) n)

theorem overlapOf_bounds (base n offset len : Nat) :
    (overlapOf base n offset len).2.1 + (overlapOf base n offset len).2.2 ≤ n ∧
      (overlapOf base n offset len).1 + (overlapOf base n offset len).2.2 ≤ len := by
  unfold overlapOf
  (repeat' split) <;> simp <;> omega

/-- The segment's byte at the offset of slot `j` is the one the overlap puts
there, and there is none outside the overlap. -/
theorem get_overlapOf (s : OffsetData α) (base n j : Nat) (hj : j < n) :
    s.get (base + j) =
      if (overlapOf base n s.offset s.data.length).2.1 ≤ j ∧
          j < (overlapOf base n s.offset s.data.length).2.1 + (overlapOf base n s.offset s.data.length).2.2 then
        s.data[(overlapOf base n s.offset s.data.length).1 + (j - (overlapOf base n s.offset s.data.length).2.1)]?
      else none := by
  unfold OffsetData.get overlapOf
  by_cases h1 : base + n ≤ s.offset
  · simp only [h1, ↓reduceIte]
    rw [ite_eq_right (by omega)]
    simp
  · simp only [h1, ↓reduceIte]
    by_cases h2 : base ≤ s.offset
    · simp only [h2, ↓reduceIte, Nat.zero_add]
      by_cases h3 : s.offset ≤ base + j
      · rw [ite_eq_left h3]
        have he : base + j - s.offset = j - (s.offset - base) := by omega
        rw [he]
        by_cases h4 : j - (s.offset - base) < s.data.length
        · rw [ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega), List.getElem?_eq_none (by omega)]
      · rw [ite_eq_right h3, ite_eq_right (by omega)]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : s.data.length ≤ base - s.offset
      · simp only [h3, ↓reduceIte]
        rw [ite_eq_left (by omega), List.getElem?_eq_none (by omega)]
        simp
      · simp only [h3, ↓reduceIte, Nat.zero_le, true_and, Nat.sub_zero, Nat.zero_add]
        rw [ite_eq_left (by omega)]
        have he : base + j - s.offset = base - s.offset + j := by omega
        rw [he]
        by_cases h4 : j < min (s.data.length - (base - s.offset)) n
        · rw [ite_eq_left h4]
        · rw [ite_eq_right h4, List.getElem?_eq_none (by omega)]

/-! ## The buffer's operations, slot by slot -/

theorem get_eq (b : ReceiveBuffer α) (p : Nat) :
    b.get p = if b.base ≤ p then (b.slots[p - b.base]?).getD none else none := rfl

/-- `Conflicts` looks only at the slots. -/
theorem conflicts_iff_slots (b : ReceiveBuffer α) (s : OffsetData α) :
    b.Conflicts s ↔ ∃ j x y, b.slots[j]? = some (some x) ∧ s.get (b.base + j) = some y ∧ x ≠ y := by
  unfold Conflicts
  constructor
  · rintro ⟨p, x, y, hb, hs, hne⟩
    rw [get_eq] at hb
    split at hb
    · rename_i hp
      refine ⟨p - b.base, x, y, ?_, by rw [Nat.add_sub_cancel' hp]; exact hs, hne⟩
      cases hj : b.slots[p - b.base]? with
      | none => rw [hj] at hb; cases hb
      | some o => rw [hj] at hb; simp at hb; rw [hb]
    · cases hb
  · rintro ⟨j, x, y, hj, hs, hne⟩
    refine ⟨b.base + j, x, y, ?_, hs, hne⟩
    rw [get_eq, ite_eq_left (by omega), Nat.add_sub_cancel_left, hj]
    rfl

theorem readableLength_eq (b : ReceiveBuffer α) : b.readableLength = (leadingRun b.slots).length := rfl

theorem take_fst (b : ReceiveBuffer α) (n : Nat) :
    (b.take n).1 = (leadingRun b.slots).take (min n b.readableLength) := rfl

theorem take_snd (b : ReceiveBuffer α) (n : Nat) :
    (b.take n).2 = ⟨b.base + min n b.readableLength,
      b.slots.drop (min n b.readableLength) ++ List.replicate (min n b.readableLength) none⟩ := rfl

/-- After a take, the frontier is where it was: the new leading run is the old
one less the bytes taken. -/
theorem readableLength_take (b : ReceiveBuffer α) (n : Nat) :
    (b.take n).2.readableLength = b.readableLength - min n b.readableLength := by
  have h := b.frontier_take n
  unfold frontier at h
  rw [base_take] at h
  omega

/-! ## The CRYPTO reading is untouched by these facts; the overflow check -/

theorem overflows_iff_length (b : ReceiveBuffer α) (s : OffsetData α) :
    b.Overflows s ↔ s.data.length ≠ 0 ∧ b.base + b.capacity < s.offset + s.data.length := by
  unfold Overflows rightEdge OffsetData.stop
  simp [List.length_eq_zero_iff]

end ReceiveBufferFacts
