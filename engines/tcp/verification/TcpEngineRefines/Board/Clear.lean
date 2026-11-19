import TcpEngineRefines.View.Board

/-! # Clearing the scoreboard (`Scoreboard::clear`)

RFC 6675 section 3 (and RFC 2018 section 8): when the connection's
sequence space is given up (`flush`, `return_to_listen`) or a new one
starts (`start_syn`), no SACK information survives: the spec sets
`peerSacks := []`. The engine clears its bitmap.

- `clear_loop_spec`: the translated loop zeroes the words from `i` on and
  keeps the ones before.
- `board_clear_spec`: from a bitmap whose count is its number of set bits
  (`BoardView.count`), `clear` leaves `W` words, every bit clear, and a
  count of zero. With a zero count it does nothing, which is the same
  bitmap because no bit was set.
- `board_clear_view`: the cleared scoreboard is the `BoardView` of every spec
  TCB with no current range whose positions in flight fit the bitmap.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

theorem board_clear_loop_spec (W : Usize) :
    ∀ (d : Nat) (v : alloc.vec.Vec U64) (i : Usize), W.val - i.val = d →
      v.val.length = W.val → i.val ≤ W.val →
      ∃ v', send.Scoreboard.clear_loop W v i = ok v' ∧ v'.val.length = W.val ∧
        (∀ j, j < i.val → v'.val.getD j 0#u64 = v.val.getD j 0#u64) ∧
        (∀ j, i.val ≤ j → v'.val.getD j 0#u64 = 0#u64) := by
  intro d
  induction d with
  | zero =>
    intro v i hd hl hi
    unfold send.Scoreboard.clear_loop
    have : ¬ i < W := by intro h; have : i.val < W.val := h; omega
    simp only [this, ↓reduceIte]
    refine ⟨v, rfl, hl, fun _ _ => rfl, fun j hj => ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  | succ d ih =>
    intro v i hd hl hi
    unfold send.Scoreboard.clear_loop
    have hlt : i < W := by show i.val < W.val; omega
    simp only [hlt, ↓reduceIte, alloc.vec.Vec.index_mut_slice_index]
    obtain ⟨p, hp, _, hp2⟩ := TableProofs.ok_of_spec
      (alloc.vec.Vec.index_mut_usize_spec v i (by show i.val < v.val.length; omega))
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
      (by have := W.hBounds; scalar_tac))
    simp only [hp, hi1, bind_ok]
    have i1v : i1.val = i.val + 1 := by rw [hi1v]; rfl
    have setv : (p.2 0#u64).val = v.val.set i.val 0#u64 := by rw [hp2, alloc.vec.Vec.set_val_eq]
    obtain ⟨v', hv', hlen, hpre, hzero⟩ := ih (p.2 0#u64) i1 (by omega)
      (by rw [setv]; simp [hl]) (by omega)
    refine ⟨v', hv', hlen, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hpre j (by omega), setv, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (by omega)]
    · by_cases hji : j = i.val
      · rw [hpre j (by omega), setv, List.getD_eq_getElem?_getD, hji,
          List.getElem?_set_self (by omega)]
        rfl
      · exact hzero j (by omega)

/-- A bit past the words is clear. -/
theorem bitOf_past (l : List U64) (i : Nat) (h : l.length ≤ i / 64) : bitOf l i = false := by
  unfold bitOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  simp

/-- `Scoreboard::clear`: every bit clear, the count zero, the words kept. -/
theorem board_clear_spec {W : Usize} (b : send.Scoreboard W) (words : b.words.val.length = W.val)
    (count : b.count.val = ((List.range (64 * W.val)).filter fun i => bitOf b.words.val i).length) :
    ∃ b', send.Scoreboard.clear b = ok b' ∧ b'.words.val.length = W.val ∧ b'.count.val = 0 ∧
      ∀ i, bitOf b'.words.val i = false := by
  unfold send.Scoreboard.clear
  by_cases hc : b.count > 0#u64
  · simp only [hc, ↓reduceIte]
    obtain ⟨v, hv, hlen, _, hzero⟩ := board_clear_loop_spec W W.val b.words 0#usize (by simp)
      words (by simp)
    rw [hv]
    simp only [bind_ok]
    refine ⟨_, rfl, hlen, rfl, fun i => ?_⟩
    unfold bitOf
    rw [hzero (i / 64) (by simp)]
    simp
  · simp only [hc, ↓reduceIte]
    refine ⟨b, rfl, words, ?_, fun i => ?_⟩
    · have : ¬ 0 < b.count.val := hc
      omega
    · have z : b.count.val = 0 := by have : ¬ 0 < b.count.val := hc; omega
      rw [z, eq_comm, List.length_eq_zero_iff, List.filter_eq_nil_iff] at count
      by_cases hi : i < 64 * W.val
      · simpa using count i (List.mem_range.mpr hi)
      · exact bitOf_past _ _ (by rw [words]; omega)

/-- A scoreboard with no bit set is the view of a spec TCB with no current
range, when the positions in flight fit. -/
theorem board_clear_view {W : Usize} {b : send.Scoreboard W} {t : TcpSpec.Tcb}
    (words : b.words.val.length = W.val) (count : b.count.val = 0)
    (clear : ∀ i, bitOf b.words.val i = false)
    (span : t.sndNext - t.sndUna ≤ 64 * W.val) (una : 0 ≤ t.sndUna)
    (none : TcpSpec.currentBoard t = []) : BoardView b t where
  words := words
  span := span
  una := una
  marked := fun p _ _ => by
    simp only [boardBit, clear, Bool.false_eq_true, false_iff, none, covered]
    simp
  clear := fun i _ h => by rw [clear] at h; cases h
  count := by rw [count]; simp [clear]

#print axioms board_clear_loop_spec
#print axioms board_clear_spec
#print axioms board_clear_view

end TcpEngineRefines
