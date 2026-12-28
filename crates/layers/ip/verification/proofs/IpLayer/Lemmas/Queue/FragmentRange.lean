import IpLayer.Lemmas.Queue.FragmentOctets

/-! # The fragments of a message, counted

A message with `left` octets to go leaves in `count` fragments, the one at place `i` with the octets from
`gone + i * piece` on. -/

open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerQueue.OwedMessage

variable {m : OwedMessage}

/-- How many fragments of `piece` octets hold `left` octets. -/
def count (left piece : Nat) : Nat := (left + piece - 1) / piece

theorem lt_count {left piece i : Nat} (some_ : piece ≠ 0) : i < count left piece ↔ i * piece < left := by
  unfold count
  rw [Nat.lt_div_iff_mul_lt (by omega)]
  omega

/-- The message once `i` more of its fragments left. -/
def later (m : OwedMessage) (i : Nat) : OwedMessage := { m with gone := m.gone + i * m.piece }

theorem frames_range (m : OwedMessage) (some_ : m.piece ≠ 0) (more : m.left ≠ 0) :
    m.frames = (List.range (count m.left m.piece)).map fun i => (m.later i).fragment := by
  rw [frames_fragmented some_]
  by_cases last : m.left ≤ m.piece
  · have one : count m.left m.piece = 1 := by
      have := (lt_count (i := 0) (left := m.left) some_).mpr (by omega)
      have := (lt_count (i := 1) (left := m.left) some_).not.mpr (by omega)
      omega
    simp [last, one, later]
  · have next : count m.left m.piece = count m.rest.left m.rest.piece + 1 := by
      rw [rest_left]
      show (m.left + m.piece - 1) / m.piece = (m.left - m.piece + m.piece - 1) / m.piece + 1
      rw [← Nat.add_div_right _ (by omega)]
      congr 1
      omega
    rw [ite_eq_right last, next, List.range_succ_eq_map, List.map_cons, List.map_map,
      frames_range m.rest some_ (by rw [rest_left]; omega)]
    refine congrArg₂ List.cons (by simp [later]) (List.map_congr_left fun i _ => ?_)
    show fragment { m with gone := m.gone + m.piece + i * m.piece } =
        fragment { m with gone := m.gone + (i + 1) * m.piece }
    rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm m.piece]
termination_by m.left
decreasing_by rw [rest_left]; omega

/-- The first `k` pieces of `left` octets from `start` on, one after the other. -/
theorem pieces_joined (b : List UInt8) (start piece left k : Nat) :
    ((List.range k).map fun i => slice b (start + i * piece) (min (left - i * piece) piece)).foldr (· ++ ·) [] =
      slice b start (min (k * piece) left) := by
  have flat : ∀ parts : List (List UInt8), parts.foldr (· ++ ·) [] = parts.flatten := fun parts => by
    induction parts <;> simp_all
  rw [flat]
  induction k with
  | zero => simp [slice]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, slice, Nat.succ_mul]
    by_cases inside : k * piece ≤ left
    · rw [Nat.min_eq_left inside, ← List.drop_drop, ← List.take_add]
      congr 1; omega
    · rw [show left - k * piece = 0 by omega, Nat.zero_min, List.take_zero, List.append_nil]
      congr 1; omega

end IpLayerQueue.OwedMessage
