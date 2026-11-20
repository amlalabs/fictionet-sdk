import TcpEngineRefines.Retain
import TcpEngineRefines.WindowOps

/-! # A window the translated code builds, with two held runs, then drained

`Window::new` with 64 slots, `reset` to `RECEIVE_BASE` (2^32, as `TcpConnection::new`
does), `retain` of positions `[2^32, 2^32 + 2)` and of `[2^32 + 4, 2^32 +
6)`, then `drain` with fuel 10, each step through its theorem (`new_spec`,
`reset_spec`, `retain_spec`, `drain_spec`): the window holds two runs and
four octets, and the drain takes the run at the next position, two octets,
and stops at the free position 2^32 + 2, leaving one run. The positions are
the engine's, the spec's plus 2^32: the spec's RCV.NXT is 2, its held
positions 4 and 5.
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


/-- A position of the window's first 64 lies in slot `s`. -/
theorem base_slot (s : Nat) (hs : s < 64) : (4294967296 + s) % 64 = s := by
  omega

theorem retain_retain_drain :
    ∃ (w0 wr w1 w2 w3 : receive.Window 64#usize 1#usize) (t : U64),
      receive.Window.new 64#usize 1#usize = ok w0 ∧
      receive.Window.reset w0 4294967296#u64 = ok wr ∧
      receive.Window.retain wr text 4294967296#u64 4294967296#u64 4294967298#u64 2#u64 = ok w1 ∧
      receive.Window.retain w1 text 4294967296#u64 4294967300#u64 4294967302#u64 2#u64 = ok w2 ∧
      heldRuns w2 = 2 ∧ Shape w2 ∧ RunsExact w2 ∧
      receive.Window.drain w2 10#u64 = ok (t, w3) ∧
      t.val = 2 ∧ w3.ready.val = 2 ∧ heldRuns w3 = 1 ∧ Shape w3 ∧ RunsExact w3 ∧
      w3.start.val = 4294967296 ∧ w3.held.val = [48#u64] := by
  have N64 : (64#usize : Usize).val = 64 := rfl
  have B : (4294967296#u64 : U64).val = 4294967296 := rfl
  obtain ⟨w0, h0, sh0, re0, -, -, -⟩ := new_spec 64#usize 1#usize rfl (by decide)
    (by simp [U64.max_eq])
  -- The reset to the receive base.
  obtain ⟨wr, hr, shr, rer, sr, rr, cr⟩ := reset_spec w0 sh0 re0 4294967296#u64
    (by rw [B, N64, U64.max_eq]; decide)
  have sr' : wr.start.val = 4294967296 := by rw [sr, B]
  have clear0 : ∀ s, s < 64 → bitOf wr.held.val s = false := fun s hs =>
    clear_of_count wr shr cr s (by rw [N64]; exact hs)
  -- First retain: positions 2^32 and 2^32 + 1.
  obtain ⟨w1, h1, sh1, re1, s1, r1, b1, _⟩ := retain_spec wr shr rer text 4294967296#u64
    4294967296#u64 4294967298#u64 2#u64
    (by rw [sr', rr]; rfl) (by decide) (by rw [sr', N64]; decide) (by decide)
    (by rw [text_length]; decide)
  have bits1 : ∀ s, s < 64 → bitOf w1.held.val s = decide (s < 2) := by
    intro s hs
    have := b1 (4294967296 + s) (by rw [sr']; omega) (by rw [sr', N64]; omega)
    rw [N64, base_slot s hs] at this
    rw [this, clear0 s hs]
    unfold NewPos
    rw [freeIn_free 64 wr.held.val _ _ (fun p _ hp => clear0 _ (Nat.mod_lt _ (by norm_num))),
      base_slot s hs, clear0 s hs]
    simp only [B, show (4294967298#u64 : U64).val = 4294967296 + 2 from rfl,
      show (2#u64 : U64).val = 2 from rfl]
    by_cases h : s < 2 <;> simp [h]
    omega
  -- Second retain: positions 2^32 + 4 and 2^32 + 5.
  obtain ⟨w2, h2, sh2, re2, s2, r2, b2, _⟩ := retain_spec w1 sh1 re1 text 4294967296#u64
    4294967300#u64 4294967302#u64 2#u64
    (by rw [s1, r1, sr', rr]; decide) (by decide) (by rw [s1, sr', N64]; decide) (by decide)
    (by rw [text_length]; decide)
  have bits2 : ∀ s, s < 64 → bitOf w2.held.val s = decide (s < 2 ∨ (4 ≤ s ∧ s < 6)) := by
    intro s hs
    have := b2 (4294967296 + s) (by rw [s1, sr']; omega) (by rw [s1, sr', N64]; omega)
    rw [N64, base_slot s hs] at this
    rw [this, bits1 s hs]
    unfold NewPos
    simp only [show (4294967300#u64 : U64).val = 4294967296 + 4 from rfl,
      show (4294967302#u64 : U64).val = 4294967296 + 6 from rfl, show (2#u64 : U64).val = 2 from rfl]
    rw [freeIn_free 64 w1.held.val (4294967296 + 4) (4294967296 + s) (fun p h1 h2 => by
        rw [show p % 64 = p - 4294967296 by omega, bits1 (p - 4294967296) (by omega)]; simp; omega),
      base_slot s hs, bits1 s hs]
    by_cases h : s < 2
    · simp [h]
    · by_cases h' : 4 ≤ s ∧ s < 6
      · simp [h, h']; omega
      · have out : ¬ (4294967296 + 4 ≤ 4294967296 + s ∧ 4294967296 + s < 4294967296 + 6) := by
          omega
        simp [h, h', out]
  have held2 : w2.held.val = [51#u64] :=
    word_of_bits _ (by have := sh2.held_len; exact this) _ (fun s hs => by
      rw [bits2 s hs]; revert s; decide)
  have runs2 : heldRuns w2 = 2 := by unfold heldRuns; rw [held2, N64]; exact runs_51
  -- The drain.
  obtain ⟨t, w3', r, hd, tle, tk, stop, sh3, re3⟩ := drain_spec w2 sh2 re2 10#u64
  have st2 : w2.start.val = 4294967296 := by rw [s2, s1, sr']
  have rd2 : w2.ready.val = 0 := by rw [r2, r1, rr]
  have tset := tk.set
  have tbits := tk.bits
  rw [st2, rd2, N64] at tset tbits stop
  have t_le2 : t.val ≤ 2 := by
    by_contra h
    have := tset (4294967296 + 2) (by omega) (by omega)
    rw [base_slot 2 (by omega), bits2 2 (by omega)] at this
    simp at this
  have t2 : t.val = 2 := by
    by_contra h
    have := stop (by simp at tle ⊢; omega)
    rw [tbits (4294967296 + 0 + t.val) (by omega) (by omega),
      show (4294967296 + 0 + t.val) % 64 = t.val by omega, bits2 _ (by omega)] at this
    simp at this
    omega
  have bits3 : ∀ s, s < 64 → bitOf w3'.held.val s = decide (4 ≤ s ∧ s < 6) := by
    intro s hs
    have := tbits (4294967296 + s) (by omega) (by omega)
    rw [base_slot s hs, bits2 s hs, t2] at this
    rw [this]
    by_cases h : s < 2
    · rw [Bool.eq_iff_iff]; simp; omega
    · simp [h]; omega
  have held3 : w3'.held.val = [48#u64] :=
    word_of_bits _ (by rw [tk.len, held2]; rfl) _ (fun s hs => by
      rw [bits3 s hs]; revert s; decide)
  refine ⟨w0, wr, w1, w2, { w3' with runs := r }, t, h0, hr, h1, h2, runs2, sh2, re2, hd, t2, ?_,
    ?_, sh3, re3, ?_, held3⟩
  · show w3'.ready.val = 2; rw [tk.ready, rd2, t2]
  · show startsIn 64 w3'.held.val 0 64 = 1
    rw [held3]; exact runs_48
  · show w3'.start.val = 4294967296; rw [tk.start, st2]

#print axioms retain_retain_drain

end TcpEngineRefines
