import TcpEngineRefines.Retain
import TcpEngineRefines.WindowOps

/-! # A window the translated code builds, with two held runs, then drained

`Window::new` with 64 slots, `retain` of positions `[0, 2)` and of `[4,
6)`, then `drain` with fuel 10, each step through its theorem
(`new_spec`, `retain_spec`, `drain_spec`): the window holds two runs and
four octets, and the drain takes the run at the next position, two
octets, and stops at the free position 2, leaving one run. This replaces
the earlier hand-built window literal.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- Eight octets of segment text. -/
def text : Slice U8 := Slice.from (List.replicate 8 7#u8) (by simp; scalar_tac)

theorem text_length : text.length = 8 := by
  rfl

/-- Every position of `[a, b)` free: the count of free positions is `b - a`. -/
theorem freeIn_free (n : Nat) (l : List U64) (a b : Nat)
    (h : ∀ p, a ≤ p → p < b → bitOf l (p % n) = false) : freeIn n l a b = b - a := by
  unfold freeIn
  calc ∑ p ∈ Finset.Ico a b, (!bitOf l (p % n)).toNat = ∑ p ∈ Finset.Ico a b, 1 :=
        Finset.sum_congr rfl (fun p hp => by rw [Finset.mem_Ico] at hp; simp [h p hp.1 hp.2])
    _ = b - a := by simp

/-- A one-word bitmap is the word whose bits it shows. -/
theorem word_of_bits (l : List U64) (hl : l.length = 1) (v : U64)
    (h : ∀ s, s < 64 → bitOf l s = v.val.testBit s) : l = [v] := by
  match l, hl with
  | [x], _ =>
    congr 1
    apply UScalar.eq_of_val_eq
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 64
    · have := h i hi
      unfold bitOf at this
      rw [show i / 64 = 0 by omega, show i % 64 = i by omega] at this
      simpa using this
    · have x64 : x.val < 2 ^ 64 := by scalar_tac
      have v64 : v.val < 2 ^ 64 := by scalar_tac
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x64 (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le v64 (Nat.pow_le_pow_right (by norm_num) (by omega)))]

set_option maxRecDepth 100000 in
theorem runs_51 : startsIn 64 [51#u64] 0 64 = 2 := by decide

set_option maxRecDepth 100000 in
theorem runs_48 : startsIn 64 [48#u64] 0 64 = 1 := by decide

theorem retain_retain_drain :
    ∃ (w0 w1 w2 w3 : receive.Window 64#usize 1#usize) (t : U64),
      receive.Window.new 64#usize 1#usize = ok w0 ∧
      receive.Window.retain w0 text 0#u64 0#u64 2#u64 2#u64 = ok w1 ∧
      receive.Window.retain w1 text 0#u64 4#u64 6#u64 2#u64 = ok w2 ∧
      heldRuns w2 = 2 ∧ Shape w2 ∧ RunsExact w2 ∧
      receive.Window.drain w2 10#u64 = ok (t, w3) ∧
      t.val = 2 ∧ w3.ready.val = 2 ∧ heldRuns w3 = 1 ∧ Shape w3 ∧ RunsExact w3 ∧
      w3.start.val = 0 ∧ w3.held.val = [48#u64] := by
  have N64 : (64#usize : Usize).val = 64 := rfl
  obtain ⟨w0, h0, sh0, re0, s0, r0, c0⟩ := new_spec 64#usize 1#usize rfl (by decide)
    (by simp [U64.max_eq])
  have clear0 : ∀ s, s < 64 → bitOf w0.held.val s = false := fun s hs =>
    clear_of_count w0 sh0 c0 s (by rw [N64]; exact hs)
  -- First retain: positions 0 and 1.
  obtain ⟨w1, h1, sh1, re1, s1, r1, b1, _⟩ := retain_spec w0 sh0 re0 text 0#u64 0#u64 2#u64 2#u64
    (by rw [s0, r0]; rfl) (by decide) (by rw [s0, N64]; decide) (by decide)
    (by rw [text_length]; decide)
  have bits1 : ∀ s, s < 64 → bitOf w1.held.val s = decide (s < 2) := by
    intro s hs
    have := b1 s (by rw [s0]; omega) (by rw [s0, N64]; omega)
    rw [N64, Nat.mod_eq_of_lt hs] at this
    rw [this, clear0 s hs]
    unfold NewPos
    rw [freeIn_free 64 w0.held.val _ _ (fun p _ hp => clear0 _ (Nat.mod_lt _ (by norm_num))),
      Nat.mod_eq_of_lt hs, clear0 s hs]
    simp only [show (0#u64 : U64).val = 0 from rfl, show (2#u64 : U64).val = 2 from rfl]
    by_cases h : s < 2 <;> simp [h]
  -- Second retain: positions 4 and 5.
  obtain ⟨w2, h2, sh2, re2, s2, r2, b2, _⟩ := retain_spec w1 sh1 re1 text 0#u64 4#u64 6#u64 2#u64
    (by rw [s1, r1, s0, r0]; decide) (by decide) (by rw [s1, s0, N64]; decide) (by decide)
    (by rw [text_length]; decide)
  have bits2 : ∀ s, s < 64 → bitOf w2.held.val s = decide (s < 2 ∨ (4 ≤ s ∧ s < 6)) := by
    intro s hs
    have := b2 s (by rw [s1, s0]; omega) (by rw [s1, s0, N64]; omega)
    rw [N64, Nat.mod_eq_of_lt hs] at this
    rw [this, bits1 s hs]
    unfold NewPos
    simp only [show (4#u64 : U64).val = 4 from rfl, show (6#u64 : U64).val = 6 from rfl,
      show (2#u64 : U64).val = 2 from rfl]
    rw [freeIn_free 64 w1.held.val 4 s (fun p h1 h2 => by
        rw [Nat.mod_eq_of_lt (by omega), bits1 p (by omega)]; simp; omega),
      Nat.mod_eq_of_lt hs, bits1 s hs]
    by_cases h : s < 2
    · simp [h]
    · by_cases h' : 4 ≤ s ∧ s < 6
      · simp [h, h']; omega
      · simp [h, h']
  have held2 : w2.held.val = [51#u64] :=
    word_of_bits _ (by have := sh2.held_len; exact this) _ (fun s hs => by
      rw [bits2 s hs]; revert s; decide)
  have runs2 : heldRuns w2 = 2 := by unfold heldRuns; rw [held2, N64]; exact runs_51
  -- The drain.
  obtain ⟨t, w3', r, hd, tle, tk, stop, sh3, re3⟩ := drain_spec w2 sh2 re2 10#u64
  have st2 : w2.start.val = 0 := by rw [s2, s1, s0]
  have rd2 : w2.ready.val = 0 := by rw [r2, r1, r0]
  have tset := tk.set
  have tbits := tk.bits
  rw [st2, rd2, N64] at tset tbits stop
  have t_le2 : t.val ≤ 2 := by
    by_contra h
    have := tset 2 (by omega) (by omega)
    rw [bits2 2 (by omega)] at this
    simp at this
  have t2 : t.val = 2 := by
    by_contra h
    have := stop (by simp at tle ⊢; omega)
    rw [tbits (0 + 0 + t.val) (by omega) (by omega), Nat.mod_eq_of_lt (by omega),
      bits2 _ (by omega)] at this
    simp at this
    omega
  have bits3 : ∀ s, s < 64 → bitOf w3'.held.val s = decide (4 ≤ s ∧ s < 6) := by
    intro s hs
    have := tbits s (by omega) (by omega)
    rw [Nat.mod_eq_of_lt hs, bits2 s hs, t2] at this
    rw [this]
    by_cases h : s < 2
    · rw [Bool.eq_iff_iff]; simp; omega
    · simp [h]; omega
  have held3 : w3'.held.val = [48#u64] :=
    word_of_bits _ (by rw [tk.len, held2]; rfl) _ (fun s hs => by
      rw [bits3 s hs]; revert s; decide)
  refine ⟨w0, w1, w2, { w3' with runs := r }, t, h0, h1, h2, runs2, sh2, re2, hd, t2, ?_, ?_, sh3, re3,
    ?_, held3⟩
  · show w3'.ready.val = 2; rw [tk.ready, rd2, t2]
  · show startsIn 64 w3'.held.val 0 64 = 1
    rw [held3]; exact runs_48
  · show w3'.start.val = 0; rw [tk.start, st2]

#print axioms retain_retain_drain

end TcpEngineRefines
