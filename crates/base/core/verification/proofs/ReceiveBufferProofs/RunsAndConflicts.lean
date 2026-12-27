module

public import ReceiveBufferProofs.Core
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_conflicts
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_conflicts_run_loop_body
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_differs_loop_body
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_full_run
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_held_bits
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_mark
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_matches_loop_body
import all FictionetCore.Groups.byte_stream_full_words_loop_body
import all FictionetCore.Groups.byte_stream_or_words_loop_body

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open ReceiveBufferFacts (pos HeadOk overlapOf)

namespace ReceiveBufferProofs

variable {N W : Usize}

/-! ## Runs of whole words

A run of slots `[start, start + len)` covers the words from `start / 64` to
`(start + len - 1) / 64`: the code treats the partial words at its ends
through masks and the words between whole. -/

theorem max_bits (i : Nat) : (UScalar.bv core.num.U64.MAX).getLsbD i = decide (i < 64) := by
  have hv : core.num.U64.MAX.val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax]
  rw [getLsbD_val, hv, Nat.testBit_two_pow_sub_one]

theorem zero_bits (i : Nat) : (UScalar.bv (0#u64)).getLsbD i = false := by
  rw [getLsbD_val]; simp

theorem or_eq_zero (x y : U64) : x ||| y = 0#u64 ↔ x = 0#u64 ∧ y = 0#u64 := by
  rw [eq_zero_iff_bits, eq_zero_iff_bits, eq_zero_iff_bits]
  simp only [bv_or, BitVec.getLsbD_or, Bool.or_eq_false_iff]
  constructor
  · intro h; exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
  · intro h i hi; exact ⟨h.1 i hi, h.2 i hi⟩

theorem slice_index_ok {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (h : i.val < s.length) (d : α) :
    Slice.index_usize s i = ok (s.val.getD i.val d) := by
  rw [getD_eq _ _ _ h]
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

/-- A word under a mask is zero exactly when none of the masked slots is held. -/
theorem masked_zero (h : Array U64 W) (w : Nat) (mask : U64) {lo n : Nat} (hn : lo + n ≤ 64)
    (hm : ∀ i, (UScalar.bv mask).getLsbD i = decide (lo ≤ i ∧ i < lo + n)) :
    (h.val.getD w 0#u64 &&& mask = 0#u64) ↔
      ∀ p, 64 * w + lo ≤ p → p < 64 * w + lo + n → heldAt h p = false := by
  rw [eq_zero_iff_bits]
  constructor
  · intro H p h1 h2
    have := H (p - 64 * w) (by omega)
    rw [bv_and, BitVec.getLsbD_and, hm] at this
    unfold heldAt
    rw [show p / 64 = w by omega, show p % 64 = p - 64 * w by omega]
    simpa [show lo ≤ p - 64 * w ∧ p - 64 * w < lo + n by omega] using this
  · intro H i hi
    rw [bv_and, BitVec.getLsbD_and, hm]
    by_cases hin : lo ≤ i ∧ i < lo + n
    · have := H (64 * w + i) (by omega) (by omega)
      unfold heldAt at this
      rw [show (64 * w + i) / 64 = w by omega, show (64 * w + i) % 64 = i by omega] at this
      rw [this, Bool.false_and]
    · simp [hin]

/-- A word is zero exactly when none of its slots is held. -/
theorem word_zero (h : Array U64 W) (w : Nat) :
    h.val.getD w 0#u64 = 0#u64 ↔ ∀ p, 64 * w ≤ p → p < 64 * w + 64 → heldAt h p = false := by
  rw [eq_zero_iff_bits]
  constructor
  · intro H p h1 h2
    unfold heldAt
    rw [show p / 64 = w by omega]
    exact H _ (Nat.mod_lt _ (by omega))
  · intro H i hi
    have := H (64 * w + i) (by omega) (by omega)
    unfold heldAt at this
    rwa [show (64 * w + i) / 64 = w by omega, show (64 * w + i) % 64 = i by omega] at this

/-- Every slot of a word with every bit set is held. -/
theorem word_full (h : Array U64 W) (w : Nat) (hw : h.val.getD w 0#u64 = core.num.U64.MAX) (p : Nat)
    (h1 : 64 * w ≤ p) (h2 : p < 64 * w + 64) : heldAt h p = true := by
  unfold heldAt
  rw [show p / 64 = w by omega, hw, max_bits]
  exact decide_eq_true (Nat.mod_lt _ (by omega))

/-- Words `[i, i + k)` all set to `v`. -/
theorem heldAt_fill (h a : Array U64 W) (i k : Nat) (v : U64) (hik : i + k ≤ W.val)
    (ha : a.val = h.val.setSlice! i (List.replicate k v)) (p : Nat) :
    heldAt a p = if i ≤ p / 64 ∧ p / 64 < i + k then (UScalar.bv v).getLsbD (p % 64) else heldAt h p := by
  have hl : h.val.length = W.val := h.property
  unfold heldAt
  rw [ha, List.getD_eq_getElem?_getD]
  split
  · rename_i hin
    rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨hin.1, by simp; omega, by omega⟩]
    simp [show p / 64 - i < k by omega]
  · rename_i hout
    rw [List.setSlice!_getElem?_same _ _ _ _ (by simp; omega), ← List.getD_eq_getElem?_getD]

/-- The first steps of a function over a run: its end, its first and last
words, and its first bit. -/
structure Span (start len e first last lo : Usize) : Prop where
  e_eq : e.val = start.val + len.val
  first_eq : first.val = start.val / 64
  last_eq : last.val = (start.val + len.val - 1) / 64
  lo_eq : lo.val = start.val % 64

theorem span_steps (start len : Usize) (hl : 0 < len.val) (hb : start.val + len.val ≤ N.val) :
    ∃ e, start + len = ok e ∧ ∃ first, start / byte_stream.WORD_BITS = ok first ∧
      ∃ i, e - 1#usize = ok i ∧ ∃ last, i / byte_stream.WORD_BITS = ok last ∧
        ∃ lo, start % byte_stream.WORD_BITS = ok lo ∧ Span start len e first last lo := by
  obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := start) (y := len) (by scalar_tac))
  obtain ⟨first, hf, hfv⟩ := ok_of_spec (Usize.div_spec start (y := byte_stream.WORD_BITS)
    (by rw [word_bits_val]; omega))
  obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (Usize.sub_spec (x := e) (y := 1#usize) (by rw [one_val]; omega))
  obtain ⟨last, hla, hlav⟩ := ok_of_spec (Usize.div_spec i (y := byte_stream.WORD_BITS)
    (by rw [word_bits_val]; omega))
  obtain ⟨lo, hlo, hlov⟩ := ok_of_spec (Usize.rem_spec start (y := byte_stream.WORD_BITS)
    (by rw [word_bits_val]; omega))
  rw [word_bits_val] at hfv hlav hlov
  rw [one_val] at hiv
  exact ⟨e, he, first, hf, i, hi, last, hla, lo, hlo, ⟨hev, hfv, by rw [hlav, hiv, hev], hlov⟩⟩

theorem or_words_loop_spec (s : Slice U64) :
    ∀ (m : Nat) (seen : U64) (i : Usize), s.length - i.val = m → i.val ≤ s.length →
      ∃ r, byte_stream.or_words_loop s seen i = ok r ∧
        (r = 0#u64 ↔ seen = 0#u64 ∧ ∀ j, i.val ≤ j → j < s.length → s.val.getD j 0#u64 = 0#u64) := by
  intro m
  induction m with
  | zero =>
    intro seen i hm hle
    unfold byte_stream.or_words_loop
    rw [loop]
    simp only [byte_stream.or_words_loop.body, not_lt_of_val_le (show (Slice.len s).val ≤ i.val by
      rw [Slice.len_val]; omega), ↓reduceIte, bind_ok]
    exact ⟨seen, rfl, fun h => ⟨h, fun j h1 h2 => absurd h2 (by omega)⟩, fun h => h.1⟩
  | succ m ih =>
    intro seen i hm hle
    have hlt : i.val < s.length := by omega
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hi1v
    unfold byte_stream.or_words_loop at ih ⊢
    rw [loop]
    have hbody : byte_stream.or_words_loop.body s seen i =
        ok (ControlFlow.cont (seen ||| s.val.getD i.val 0#u64, i1)) := by
      simp only [byte_stream.or_words_loop.body, lt_of_val_lt (show i.val < (Slice.len s).val by
        rw [Slice.len_val]; exact hlt), ↓reduceIte, slice_index_ok s i hlt 0#u64, lift, bind_ok, hi1]
    simp only [hbody, bind_ok]
    obtain ⟨r, hr, hrz⟩ := ih (seen ||| s.val.getD i.val 0#u64) i1 (by omega) (by omega)
    refine ⟨r, hr, ?_⟩
    rw [hrz, or_eq_zero]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun j hj1 hj2 => ?_⟩
      by_cases hji : j = i.val
      · rw [hji]; exact h2
      · exact h3 j (by omega) hj2
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 i.val (le_refl _) hlt⟩, fun j hj1 hj2 => h2 j (by omega) hj2⟩

theorem or_words_spec (s : Slice U64) :
    ∃ r, byte_stream.or_words s = ok r ∧
      (r = 0#u64 ↔ ∀ j, j < s.length → s.val.getD j 0#u64 = 0#u64) := by
  obtain ⟨r, hr, hrz⟩ := or_words_loop_spec s _ 0#u64 0#usize rfl (by simp)
  refine ⟨r, hr, ?_⟩
  rw [hrz]
  simp only [zero_val, Nat.zero_le, true_implies, true_and]

theorem full_words_loop_spec (s : Slice U64) :
    ∀ (m : Nat) (i : Usize), s.length - i.val = m → i.val ≤ s.length →
      (∀ j, j < i.val → s.val.getD j 0#u64 = core.num.U64.MAX) →
      ∃ c : Usize, byte_stream.full_words_loop s i = ok c ∧ c.val ≤ s.length ∧
        ∀ j, j < c.val → s.val.getD j 0#u64 = core.num.U64.MAX := by
  intro m
  induction m with
  | zero =>
    intro i hm hle hfull
    unfold byte_stream.full_words_loop
    rw [loop]
    simp only [byte_stream.full_words_loop.body, not_lt_of_val_le (show (Slice.len s).val ≤ i.val by
      rw [Slice.len_val]; omega), ↓reduceIte, bind_ok]
    exact ⟨i, rfl, hle, hfull⟩
  | succ m ih =>
    intro i hm hle hfull
    have hlt : i.val < s.length := by omega
    have hlt' : i < Slice.len s := lt_of_val_lt (by rw [Slice.len_val]; exact hlt)
    unfold byte_stream.full_words_loop at ih ⊢
    rw [loop]
    by_cases hx : s.val.getD i.val 0#u64 = core.num.U64.MAX
    · obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [one_val] at hi1v
      have hbody : byte_stream.full_words_loop.body s i = ok (ControlFlow.cont i1) := by
        simp only [byte_stream.full_words_loop.body, hlt', ↓reduceIte, slice_index_ok s i hlt 0#u64, hx,
          bne_self_eq_false, Bool.false_eq_true, bind_ok, hi1]
      simp only [hbody, bind_ok]
      exact ih i1 (by omega) (by omega) (fun j hj => by
        by_cases hji : j = i.val
        · rw [hji]; exact hx
        · exact hfull j (by omega))
    · have hbody : byte_stream.full_words_loop.body s i = ok (ControlFlow.done i) := by
        simp only [byte_stream.full_words_loop.body, hlt', ↓reduceIte, slice_index_ok s i hlt 0#u64,
          bne_iff_ne.mpr hx, bind_ok]
      simp only [hbody, bind_ok]
      exact ⟨i, rfl, hle, hfull⟩

theorem full_words_spec (s : Slice U64) :
    ∃ c : Usize, byte_stream.full_words s = ok c ∧ c.val ≤ s.length ∧
      ∀ j, j < c.val → s.val.getD j 0#u64 = core.num.U64.MAX :=
  full_words_loop_spec s _ 0#usize rfl (by simp) (fun j hj => by simp at hj)

/-- `held_bits` is zero exactly when no slot of the run is held. -/
theorem held_bits_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (start len : Usize)
    (hl : 0 < len.val) (hb : start.val + len.val ≤ N.val) :
    ∃ x, byte_stream.ReceiveBuffer.held_bits b start len = ok x ∧
      (x = 0#u64 ↔ ∀ p, start.val ≤ p → p < start.val + len.val → heldAt b.held p = false) := by
  obtain ⟨e, he, first, hf, i, hi, last, hla, lo, hlo, ⟨hsE, hsF, hsL, hsO⟩⟩ := span_steps start len hl hb
  have hfl : first.val ≤ last.val := by omega
  have hlW : last.val < W.val := by omega
  have hfW : first.val < W.val := by omega
  have hlo64 : lo.val < 64 := by omega
  unfold byte_stream.ReceiveBuffer.held_bits
  simp only [he, hf, hi, hla, hlo, bind_ok]
  split
  · rename_i heq
    have hsame : first.val = last.val := by rw [heq]
    obtain ⟨m, hm, hmb⟩ := bits_spec lo len hlo64 (by omega)
    refine ⟨b.held.val.getD first.val 0#u64 &&& m, by simp only [index_ok b.held first hfW 0#u64, hm, bind_ok], ?_⟩
    rw [masked_zero b.held first.val m (lo := lo.val) (n := len.val)
      (by omega) hmb]
    have h64 : 64 * first.val + lo.val = start.val := by omega
    rw [h64]
  · rename_i hne
    have hlt : first.val < last.val := by
      have : first.val ≠ last.val := fun h => hne (UScalar.eq_of_val_eq h)
      omega
    obtain ⟨r1, hr1, hr1v, _⟩ := ok_of_spec (Usize.sub_spec (x := byte_stream.WORD_BITS) (y := lo)
      (by rw [word_bits_val]; omega))
    rw [word_bits_val] at hr1v
    obtain ⟨m1, hm1, hm1b⟩ := bits_spec lo r1 hlo64 (by omega)
    obtain ⟨t, ht, htv⟩ := ok_of_spec (Usize.mul_spec (x := last) (y := byte_stream.WORD_BITS)
      (by rw [word_bits_val]; have : N.val ≤ Usize.max := by scalar_tac
          omega))
    rw [word_bits_val] at htv
    obtain ⟨u, hu, huv, _⟩ := ok_of_spec (Usize.sub_spec (x := e) (y := t)
      (by omega))
    obtain ⟨m3, hm3, hm3b⟩ := bits_spec 0#usize u (by simp)
      (by simp only [zero_val]; omega)
    obtain ⟨f1, hf1, hf1v⟩ := ok_of_spec (Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hf1v
    obtain ⟨sl, hsl, hslv, hsll⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step
      b.held { start := f1, «end» := last } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
      ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
    simp only at hslv hsll
    obtain ⟨o, ho, hoz⟩ := or_words_spec sl
    refine ⟨((b.held.val.getD first.val 0#u64 &&& m1) ||| (b.held.val.getD last.val 0#u64 &&& m3)) ||| o,
      by simp only [index_ok b.held first hfW 0#u64, hr1, hm1, lift, bind_ok,
      index_ok b.held last hlW 0#u64, ht, hu, hm3, hf1, hsl, ho], ?_⟩
    rw [or_eq_zero, or_eq_zero, hoz,
      masked_zero b.held first.val m1 (lo := lo.val) (n := r1.val) (by omega) hm1b,
      masked_zero b.held last.val m3 (lo := 0) (n := u.val) (by omega) (by intro i; rw [hm3b, zero_val])]
    have hl : b.held.val.length = W.val := b.held.property
    have hmid : ∀ j, j < sl.length → sl.val.getD j 0#u64 = b.held.val.getD (f1.val + j) 0#u64 := by
      intro j hj
      rw [List.getD_eq_getElem?_getD, hslv, List.getElem?_slice _ _ _ _ ⟨by omega, by omega⟩,
        ← List.getD_eq_getElem?_getD]
    constructor
    · rintro ⟨⟨hA, hB⟩, hC⟩ p h1 h2
      by_cases hp1 : p < 64 * first.val + 64
      · exact hA p (by omega) (by omega)
      · by_cases hp3 : 64 * last.val ≤ p
        · exact hB p (by omega) (by omega)
        · have hj : p / 64 - f1.val < sl.length := by rw [hsll]; omega
          have := hC _ hj
          rw [hmid _ hj, word_zero] at this
          exact this p (by omega) (by omega)
    · intro H
      refine ⟨⟨fun p h1 h2 => H p (by omega) (by omega),
        fun p h1 h2 => H p (by omega) (by omega)⟩,
        fun j hj => ?_⟩
      rw [hmid _ hj, word_zero]
      intro p h1 h2
      exact H p (by omega) (by rw [hsll] at hj; omega)

/-- `mark` sets the run's bits and keeps the others. -/
theorem mark_spec (s : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (start len : Usize)
    (hl : 0 < len.val) (hb : start.val + len.val ≤ N.val) :
    ∃ h', byte_stream.ReceiveBuffer.mark s start len = ok { s with held := h' } ∧
      ∀ p, heldAt h' p = (heldAt s.held p || decide (start.val ≤ p ∧ p < start.val + len.val)) := by
  obtain ⟨e, he, first, hf, i, hi, last, hla, lo, hlo, ⟨hsE, hsF, hsL, hsO⟩⟩ := span_steps start len hl hb
  have hfl : first.val ≤ last.val := by omega
  have hlW : last.val < W.val := by omega
  have hfW : first.val < W.val := by omega
  have hlo64 : lo.val < 64 := by omega
  unfold byte_stream.ReceiveBuffer.mark
  simp only [he, hf, hi, hla, hlo, bind_ok]
  split
  · rename_i heq
    have hsame : first.val = last.val := by rw [heq]
    obtain ⟨m, hm, hmb⟩ := bits_spec lo len hlo64 (by omega)
    refine ⟨s.held.set first (s.held.val.getD first.val 0#u64 ||| m),
      by simp only [hm, index_ok s.held first hfW 0#u64, lift, bind_ok, update_ok s.held first hfW],
      fun p => ?_⟩
    exact heldAt_or s.held first hfW (a := start.val) (n := len.val) hsF
      (by omega) m (by intro i; rw [hmb, hsO]) p
  · rename_i hne
    have hlt : first.val < last.val := by
      have : first.val ≠ last.val := fun h => hne (UScalar.eq_of_val_eq h)
      omega
    obtain ⟨r1, hr1, hr1v, _⟩ := ok_of_spec (Usize.sub_spec (x := byte_stream.WORD_BITS) (y := lo)
      (by rw [word_bits_val]; omega))
    rw [word_bits_val] at hr1v
    obtain ⟨m1, hm1, hm1b⟩ := bits_spec lo r1 hlo64 (by omega)
    obtain ⟨f1, hf1, hf1v⟩ := ok_of_spec (Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hf1v
    obtain ⟨h1, hh1⟩ : ∃ h1, h1 = s.held.set first (s.held.val.getD first.val 0#u64 ||| m1) := ⟨_, rfl⟩
    obtain ⟨⟨sl, back⟩, hsl, hslv, hsll, hback⟩ := ok_of_spec (Array.index_mut_SliceIndexRangeUsizeSlice.step
      h1 { start := f1, «end» := last } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
      ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
    simp only at hslv hsll hback
    obtain ⟨sl2, hsl2, hsl2l, hsl2v⟩ := ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU64 sl
      core.num.U64.MAX (by simp))
    obtain ⟨t, ht, htv⟩ := ok_of_spec (Usize.mul_spec (x := last) (y := byte_stream.WORD_BITS)
      (by rw [word_bits_val]; have : N.val ≤ Usize.max := by scalar_tac
          omega))
    rw [word_bits_val] at htv
    obtain ⟨u, hu, huv, _⟩ := ok_of_spec (Usize.sub_spec (x := e) (y := t)
      (by omega))
    obtain ⟨m3, hm3, hm3b⟩ := bits_spec 0#usize u (by simp)
      (by simp only [zero_val]; omega)
    refine ⟨(back sl2).set last ((back sl2).val.getD last.val 0#u64 ||| m3), ?_, fun p => ?_⟩
    · simp only [hr1, hm1, index_ok s.held first hfW 0#u64, lift, bind_ok, update_ok s.held first hfW, ← hh1, hf1,
        hsl, uncurry_apply_pair, hsl2, ht, hu, hm3, index_ok (back sl2) last hlW 0#u64,
        update_ok (back sl2) last hlW]
    · have hl1 : sl.length = last.val - f1.val := hsll
      rw [heldAt_or (back sl2) last hlW (a := t.val) (n := u.val) (by rw [htv]; omega)
        (by omega) m3
        (by intro i; rw [hm3b, zero_val, show t.val % 64 = 0 by rw [htv]; omega]) p]
      rw [heldAt_fill h1 (back sl2) f1.val sl.length core.num.U64.MAX (by omega)
        (by rw [hback, hsl2v]) p]
      rw [hh1, heldAt_or s.held first hfW (a := start.val) (n := r1.val) hsF
        (by omega) m1 (by intro i; rw [hm1b, hsO]) p]
      rw [max_bits]
      by_cases hmid : f1.val ≤ p / 64 ∧ p / 64 < f1.val + sl.length
      · rw [ite_eq_left hmid]
        have hin : start.val ≤ p ∧ p < start.val + len.val := by
          omega
        simp [hin, Nat.mod_lt p (show 0 < 64 by omega)]
      · rw [ite_eq_right hmid, Bool.or_assoc]
        congr 1
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rw [hl1] at hmid
        constructor
        · intro h; omega
        · intro h; omega

/-- `full_run` from a slot at the start of a word: a number of slots no more
than `left` and the room left in the ring, all held. -/
theorem full_run_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (at' left : Usize)
    (hat : at'.val < N.val) (hal : at'.val % 64 = 0) :
    ∃ c : Usize, byte_stream.ReceiveBuffer.full_run b at' left = ok c ∧ c.val ≤ left.val ∧
      c.val ≤ N.val - at'.val ∧ ∀ p, at'.val ≤ p → p < at'.val + c.val → heldAt b.held p = true := by
  unfold byte_stream.ReceiveBuffer.full_run
  obtain ⟨room, hr, hrv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := at') (by omega))
  obtain ⟨span, hspan, hsv⟩ : ∃ span : Usize, (if left < room then ok left else ok room) = ok span ∧
      span.val = min left.val room.val := by
    split
    · rename_i h; have := (UScalar.lt_equiv _ _).mp h; exact ⟨left, rfl, by omega⟩
    · rename_i h
      have : ¬ left.val < room.val := fun h2 => h ((UScalar.lt_equiv _ _).mpr h2)
      exact ⟨room, rfl, by omega⟩
  obtain ⟨first, hf, hfv⟩ := ok_of_spec (Usize.div_spec at' (y := byte_stream.WORD_BITS)
    (by rw [word_bits_val]; omega))
  obtain ⟨k, hk, hkv⟩ := ok_of_spec (Usize.div_spec span (y := byte_stream.WORD_BITS)
    (by rw [word_bits_val]; omega))
  rw [word_bits_val] at hfv hkv
  obtain ⟨f2, hf2, hf2v⟩ := ok_of_spec (Usize.add_spec (x := first) (y := k) (by scalar_tac))
  have hfk : f2.val ≤ W.val := by rw [hf2v, hfv, hkv]; omega
  obtain ⟨sl, hsl, hslv, hsll⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step
    b.held { start := first, «end» := f2 } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
    ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
  simp only at hslv hsll
  obtain ⟨c, hc, hcl, hcf⟩ := full_words_spec sl
  have hckl : c.val ≤ k.val := by rw [hsll] at hcl; omega
  obtain ⟨c64, hc64, hc64v⟩ := ok_of_spec (Usize.mul_spec (x := c) (y := byte_stream.WORD_BITS)
    (by rw [word_bits_val]; have : N.val ≤ Usize.max := by scalar_tac
        omega))
  rw [word_bits_val] at hc64v
  refine ⟨c64, by simp only [hr, hspan, hf, hk, hf2, hsl, hc, hc64, bind_ok], by omega, by omega,
    fun p h1 h2 => ?_⟩
  have hl : b.held.val.length = W.val := b.held.property
  have hj : p / 64 - first.val < c.val := by omega
  have := hcf _ hj
  rw [List.getD_eq_getElem?_getD, hslv, List.getElem?_slice _ _ _ _ ⟨by omega, by omega⟩,
    ← List.getD_eq_getElem?_getD, show first.val + (p / 64 - first.val) = p / 64 by omega] at this
  exact word_full b.held (p / 64) this p (by omega) (by omega)

/-! ## Conflicts -/

open Classical in
theorem differs_loop_spec (b : byte_stream.ReceiveBuffer N W) (data : Slice U8) (fr a n : Usize) (held : U64)
    (hb : a.val + n.val ≤ N.val) (hd : fr.val + n.val ≤ data.length) (hn : n.val ≤ 64) :
    ∀ (m : Nat) (i : Usize), n.val - i.val = m → i.val ≤ n.val →
      byte_stream.ReceiveBuffer.differs_loop b data fr a n held i =
        ok (decide (∃ j, i.val ≤ j ∧ j < n.val ∧ (UScalar.bv held).getLsbD j = true ∧
          b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (fr.val + j) 0#u8)) := by
  intro m
  induction m with
  | zero =>
    intro i hm hle
    unfold byte_stream.ReceiveBuffer.differs_loop
    rw [loop]
    simp only [byte_stream.ReceiveBuffer.differs_loop.body, not_lt_of_val_le (show n.val ≤ i.val by omega), ↓reduceIte,
      bind_ok]
    congr 1; symm
    rw [decide_eq_false_iff_not]
    rintro ⟨j, h1, h2, _⟩
    omega
  | succ m ih =>
    intro i hm hle
    have hlt : i.val < n.val := by omega
    obtain ⟨s, hs, _, hsb⟩ := ok_of_spec (U64.ShiftRight_spec held i (by omega))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hi1v
    have hrest := ih i1 (by omega) (by omega)
    unfold byte_stream.ReceiveBuffer.differs_loop at hrest ⊢
    rw [loop]
    have hlater : ∀ (hit : Prop), ¬ hit → (hit ∨ ∃ j, i1.val ≤ j ∧ j < n.val ∧ (UScalar.bv held).getLsbD j = true ∧
          b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (fr.val + j) 0#u8) →
        (∃ j, i1.val ≤ j ∧ j < n.val ∧ (UScalar.bv held).getLsbD j = true ∧
          b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (fr.val + j) 0#u8) := by
      intro hit hn' h
      rcases h with h | h
      · exact absurd h hn'
      · exact h
    have hstep : ∀ (now : Prop), (now ↔ ((UScalar.bv held).getLsbD i.val = true ∧
          b.bytes.val.getD (a.val + i.val) 0#u8 ≠ data.val.getD (fr.val + i.val) 0#u8)) →
        ((∃ j, i.val ≤ j ∧ j < n.val ∧ (UScalar.bv held).getLsbD j = true ∧
          b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (fr.val + j) 0#u8) ↔
        (now ∨ ∃ j, i1.val ≤ j ∧ j < n.val ∧ (UScalar.bv held).getLsbD j = true ∧
          b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (fr.val + j) 0#u8)) := by
      intro now hnow
      constructor
      · rintro ⟨j, h1, h2, h3, h4⟩
        by_cases hji : j = i.val
        · subst hji; exact Or.inl (hnow.mpr ⟨h3, h4⟩)
        · exact Or.inr ⟨j, by omega, h2, h3, h4⟩
      · rintro (h | ⟨j, h1, h2, h3, h4⟩)
        · exact ⟨i.val, le_refl _, hlt, (hnow.mp h).1, (hnow.mp h).2⟩
        · exact ⟨j, by omega, h2, h3, h4⟩
    have hbit : (s &&& 1#u64 = 1#u64) ↔ (UScalar.bv held).getLsbD i.val = true := by
      rw [and_one_eq_one, hsb, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    by_cases hh : (UScalar.bv held).getLsbD i.val = true
    · obtain ⟨p, hp, hpv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := i) (by scalar_tac))
      obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := i) (by scalar_tac))
      have hpl : p.val < N.val := by omega
      have hql : q.val < data.length := by omega
      by_cases hne : b.bytes.val.getD p.val 0#u8 = data.val.getD q.val 0#u8
      · have hbody : byte_stream.ReceiveBuffer.differs_loop.body b data fr a n held i = ok (ControlFlow.cont i1) := by
          simp only [byte_stream.ReceiveBuffer.differs_loop.body, lt_of_val_lt hlt, ↓reduceIte, hs, lift, bind_ok,
            hbit.mpr hh, hp, index_ok b.bytes p hpl 0#u8, hq, slice_ok data q hql 0#u8, hne, bne_self_eq_false,
            Bool.false_eq_true, hi1]
        simp only [hbody, bind_ok]
        rw [hrest]
        congr 1
        apply decide_eq_decide.mpr
        rw [hstep False ⟨fun h => h.elim, fun h => h.2 (by rw [← hpv, ← hqv]; exact hne)⟩]
        simp
      · have hb' : (b.bytes.val.getD p.val 0#u8 != data.val.getD q.val 0#u8) = true := bne_iff_ne.mpr hne
        have hbody : byte_stream.ReceiveBuffer.differs_loop.body b data fr a n held i = ok (ControlFlow.done true) := by
          simp only [byte_stream.ReceiveBuffer.differs_loop.body, lt_of_val_lt hlt, ↓reduceIte, hs, lift, bind_ok,
            hbit.mpr hh, hp, index_ok b.bytes p hpl 0#u8, hq, slice_ok data q hql 0#u8, hb']
        simp only [hbody, bind_ok]
        congr 1; symm
        rw [decide_eq_true_iff]
        exact ⟨i.val, le_refl _, hlt, hh, by rw [← hpv, ← hqv]; exact hne⟩
    · have hne : ¬ (s &&& 1#u64 = 1#u64) := fun h => hh (hbit.mp h)
      have hbody : byte_stream.ReceiveBuffer.differs_loop.body b data fr a n held i = ok (ControlFlow.cont i1) := by
        simp only [byte_stream.ReceiveBuffer.differs_loop.body, lt_of_val_lt hlt, ↓reduceIte, hs, lift, bind_ok, hne,
          hi1]
      simp only [hbody, bind_ok]
      rw [hrest]
      congr 1
      apply decide_eq_decide.mpr
      rw [hstep False (by simp [hh])]
      simp

open Classical in
theorem differs_spec (b : byte_stream.ReceiveBuffer N W) (data : Slice U8) (fr a n : Usize) (held : U64)
    (hb : a.val + n.val ≤ N.val) (hd : fr.val + n.val ≤ data.length) (hn : n.val ≤ 64) :
    byte_stream.ReceiveBuffer.differs b data fr a n held =
      ok (decide (∃ j, j < n.val ∧ (UScalar.bv held).getLsbD j = true ∧
        b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (fr.val + j) 0#u8)) := by
  unfold byte_stream.ReceiveBuffer.differs
  rw [differs_loop_spec b data fr a n held hb hd hn _ 0#usize rfl (by simp)]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j, _, h2, h3⟩; exact ⟨j, h2, h3⟩
  · rintro ⟨j, h2, h3⟩; exact ⟨j, by simp, h2, h3⟩

theorem matches_loop_spec (n : Usize) (kept sent : Slice U8) (hh : n.val ≤ kept.length)
    (hg : n.val ≤ sent.length) :
    ∀ (m : Nat) (same : Bool) (i : Usize), n.val - i.val = m → i.val ≤ n.val →
      byte_stream.ReceiveBuffer.matches_loop n kept sent same i =
        ok (same && decide (∀ j, i.val ≤ j → j < n.val → kept.val.getD j 0#u8 = sent.val.getD j 0#u8)) := by
  intro m
  induction m with
  | zero =>
    intro same i hm hle
    unfold byte_stream.ReceiveBuffer.matches_loop
    rw [loop]
    simp only [byte_stream.ReceiveBuffer.matches_loop.body, not_lt_of_val_le (show n.val ≤ i.val by omega),
      ↓reduceIte, bind_ok]
    have hall : ∀ j, i.val ≤ j → j < n.val → kept.val.getD j 0#u8 = sent.val.getD j 0#u8 := by
      intro j h1 h2; omega
    rw [decide_eq_true hall, Bool.and_true]
  | succ m ih =>
    intro same i hm hle
    have hlt : i.val < n.val := by omega
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hi1v
    have hrest := ih (same && decide (kept.val.getD i.val 0#u8 = sent.val.getD i.val 0#u8)) i1 (by omega) (by omega)
    unfold byte_stream.ReceiveBuffer.matches_loop at hrest ⊢
    rw [loop]
    have hbody : byte_stream.ReceiveBuffer.matches_loop.body n kept sent same i =
        ok (ControlFlow.cont (same && decide (kept.val.getD i.val 0#u8 = sent.val.getD i.val 0#u8), i1)) := by
      simp only [byte_stream.ReceiveBuffer.matches_loop.body, lt_of_val_lt hlt, ↓reduceIte,
        slice_ok kept i (by omega) 0#u8, slice_ok sent i (by omega) 0#u8, hi1, bind_ok]
    simp only [hbody, bind_ok]
    rw [hrest, Bool.and_assoc, ← Bool.decide_and]
    congr 2
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨h0, h⟩ j h1 h2
      by_cases hji : j = i.val
      · subst hji; exact h0
      · exact h j (by omega) h2
    · intro h
      exact ⟨h i.val (le_refl _) hlt, fun j h1 h2 => h j (by omega) h2⟩

theorem matches_spec (b : byte_stream.ReceiveBuffer N W) (data : Slice U8) (fr a n : Usize)
    (hb : a.val + n.val ≤ N.val) (hd : fr.val + n.val ≤ data.length) :
    byte_stream.ReceiveBuffer.matches b data fr a n =
      ok (decide (∀ j, j < n.val → b.bytes.val.getD (a.val + j) 0#u8 = data.val.getD (fr.val + j) 0#u8)) := by
  unfold byte_stream.ReceiveBuffer.matches
  obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := a) (y := n) (by scalar_tac))
  obtain ⟨x, hx, hxv, hxl⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
    { start := a, «end» := e } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
    ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
  obtain ⟨f, hf, hfv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := n) (by scalar_tac))
  obtain ⟨y, hy, hyv, hyl⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := fr, «end» := f } data ((UScalar.le_equiv _ _).mpr (show fr.val ≤ f.val by omega))
    (show f.val ≤ data.length by omega))
  simp only at hxv hxl hyv hyl
  have hbl : b.bytes.val.length = N.val := b.bytes.property
  simp only [he, hx, hf, bind_ok]
  rw [show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
    { start := fr, «end» := f } = core.slice.index.SliceIndexRangeUsizeSlice.index { start := fr, «end» := f } data
    from rfl, hy, bind_ok, matches_loop_spec n x y (by rw [hxl]; omega) (by rw [hyl]; omega) _ true 0#usize rfl
    (by simp), Bool.true_and]
  have hdl : data.val.length = data.length := rfl
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro h j hj
    have := h j (by simp) hj
    rwa [hxv, hyv, getD_slice _ _ _ _ (by omega) (by omega), getD_slice _ _ _ _ (by omega) (by omega)] at this
  · intro h j _ hj
    rw [hxv, hyv, getD_slice _ _ _ _ (by omega) (by omega), getD_slice _ _ _ _ (by omega) (by omega)]
    exact h j hj

/-- Physical slot `p` holds a byte other than `x`. -/
def DiffersAt (b : byte_stream.ReceiveBuffer N W) (p : Nat) (x : U8) : Prop :=
  heldAt b.held p = true ∧ b.bytes.val.getD p 0#u8 ≠ x

open Classical in
theorem conflicts_run_loop_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (data : Slice U8)
    (fr start len : Usize) (hb : start.val + len.val ≤ N.val) (hd : fr.val + len.val ≤ data.length) :
    ∀ (m : Nat) (k : Usize), len.val - k.val = m → k.val ≤ len.val →
      byte_stream.ReceiveBuffer.conflicts_run_loop b data fr start len k =
        ok (decide (∃ j, k.val ≤ j ∧ j < len.val ∧
          DiffersAt b (start.val + j) (data.val.getD (fr.val + j) 0#u8))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k hm hle
  unfold byte_stream.ReceiveBuffer.conflicts_run_loop
  rw [loop]
  by_cases hk : k.val < len.val
  · obtain ⟨a, ha, i, hi, n, hn, bit, hbit, wi, hwi, c⟩ := chunk_steps start len k hk hb
    obtain ⟨hn0, hnk, hnw⟩ := chunk_bounds c hk
    have hwl : wi.val < W.val := by rw [c.word_eq]; exact word_lt (by rw [c.at_eq]; omega) hw
    obtain ⟨mask, hmask, hmb⟩ := bits_spec bit n (by rw [c.bit_eq]; omega) (by rw [c.bit_eq]; omega)
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := n) (by scalar_tac))
    have hrest := ih (len.val - k1.val) (by omega) k1 rfl (by omega)
    unfold byte_stream.ReceiveBuffer.conflicts_run_loop at hrest
    set word := b.held.val.getD wi.val 0#u64 with hword
    /- The chunk's slots and the word's bits. -/
    have hheld : ∀ j, j < n.val → heldAt b.held (a.val + j) = (UScalar.bv word).getLsbD (bit.val + j) := by
      intro j hj; rw [heldAt_chunk b.held hnw j hj, c.bit_eq, hword, c.word_eq]
    have hsplit : ∀ (now : Prop), (now ↔ ∃ j, j < n.val ∧ DiffersAt b (a.val + j) (data.val.getD (fr.val + k.val + j) 0#u8)) →
        ((∃ j, k.val ≤ j ∧ j < len.val ∧ DiffersAt b (start.val + j) (data.val.getD (fr.val + j) 0#u8)) ↔
          (now ∨ ∃ j, k1.val ≤ j ∧ j < len.val ∧ DiffersAt b (start.val + j) (data.val.getD (fr.val + j) 0#u8))) := by
      intro now hnow
      rw [hnow]
      constructor
      · rintro ⟨j, h1, h2, h3⟩
        by_cases hjn : j < k1.val
        · refine Or.inl ⟨j - k.val, by omega, ?_⟩
          rw [show a.val + (j - k.val) = start.val + j by rw [c.at_eq]; omega,
            show fr.val + k.val + (j - k.val) = fr.val + j by omega]
          exact h3
        · exact Or.inr ⟨j, by omega, h2, h3⟩
      · rintro (⟨j, h1, h3⟩ | ⟨j, h1, h2, h3⟩)
        · refine ⟨k.val + j, by omega, by omega, ?_⟩
          rw [show start.val + (k.val + j) = a.val + j by rw [c.at_eq]; omega,
            show fr.val + (k.val + j) = fr.val + k.val + j by omega]
          exact h3
        · exact ⟨j, by omega, h2, h3⟩
    by_cases hA : (word &&& mask) = mask
    · /- Every slot of the chunk is held: the chunk is compared whole. -/
      have hall : ∀ j, j < n.val → heldAt b.held (a.val + j) = true := by
        intro j hj
        have := (eq_iff_bits _ _).mp hA (bit.val + j) (by rw [c.bit_eq]; omega)
        rw [bv_and, BitVec.getLsbD_and, hmb] at this
        rw [hheld j hj]
        simpa [show bit.val ≤ bit.val + j ∧ bit.val + j < bit.val + n.val by omega] using this
      obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := k) (by scalar_tac))
      have hmatch := matches_spec b data q a n (by rw [c.at_eq]; omega) (by rw [hqv]; omega)
      have hnow : (¬ ∀ j, j < n.val → b.bytes.val.getD (a.val + j) 0#u8 = data.val.getD (q.val + j) 0#u8) ↔
          ∃ j, j < n.val ∧ DiffersAt b (a.val + j) (data.val.getD (fr.val + k.val + j) 0#u8) := by
        rw [hqv]
        constructor
        · intro h
          obtain ⟨j, hj⟩ := Classical.not_forall.mp h
          obtain ⟨hjn, hne⟩ := Classical.not_imp.mp hj
          exact ⟨j, hjn, hall j hjn, hne⟩
        · rintro ⟨j, hj, _, hne⟩ h
          exact hne (h j hj)
      by_cases hm : ∀ j, j < n.val → b.bytes.val.getD (a.val + j) 0#u8 = data.val.getD (q.val + j) 0#u8
      · have hbody : byte_stream.ReceiveBuffer.conflicts_run_loop.body b data fr start len k =
            ok (ControlFlow.cont k1) := by
          simp only [byte_stream.ReceiveBuffer.conflicts_run_loop.body, lt_of_val_lt hk, ↓reduceIte, ha, hi, hn, hbit,
            hmask, hwi, index_ok b.held wi hwl 0#u64, ← hword, lift, bind_ok, hA, hq, hmatch, decide_eq_true hm, ↓reduceIte, hk1]
        simp only [hbody, bind_ok]
        rw [hrest]
        congr 1
        apply decide_eq_decide.mpr
        rw [hsplit False (by simp only [false_iff]; exact fun h => (hnow.mpr h) hm)]
        simp
      · have hbody : byte_stream.ReceiveBuffer.conflicts_run_loop.body b data fr start len k =
            ok (ControlFlow.done true) := by
          simp only [byte_stream.ReceiveBuffer.conflicts_run_loop.body, lt_of_val_lt hk, ↓reduceIte, ha, hi, hn, hbit,
            hmask, hwi, index_ok b.held wi hwl 0#u64, ← hword, lift, bind_ok, hA, hq, hmatch, decide_eq_false hm, Bool.false_eq_true, ↓reduceIte]
        simp only [hbody, bind_ok]
        congr 1; symm
        rw [decide_eq_true_iff, hsplit _ hnow]
        exact Or.inl hm
    · by_cases hz : (word &&& mask) = 0#u64
      · have hnone : ¬ ∃ j, j < n.val ∧ DiffersAt b (a.val + j) (data.val.getD (fr.val + k.val + j) 0#u8) := by
          rintro ⟨j, hj, hj1, _⟩
          have := (eq_zero_iff_bits _).mp hz (bit.val + j) (by rw [c.bit_eq]; omega)
          rw [bv_and, BitVec.getLsbD_and, hmb, ← hheld j hj, hj1] at this
          simp at this; omega
        have hA0 : ¬ (0#u64 = mask) := fun h => hA (by rw [hz]; exact h)
        have hbody : byte_stream.ReceiveBuffer.conflicts_run_loop.body b data fr start len k =
            ok (ControlFlow.cont k1) := by
          simp only [byte_stream.ReceiveBuffer.conflicts_run_loop.body, lt_of_val_lt hk, ↓reduceIte, ha, hi, hn, hbit,
            hmask, hwi, index_ok b.held wi hwl 0#u64, ← hword, lift, bind_ok, hz, hA0, bne_self_eq_false,
            Bool.false_eq_true, hk1]
        simp only [hbody, bind_ok]
        rw [hrest]
        congr 1
        apply decide_eq_decide.mpr
        rw [hsplit False (by simp only [false_iff]; exact hnone)]
        simp
      · obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := k) (by scalar_tac))
        obtain ⟨t, ht, _, htb⟩ := ok_of_spec (U64.ShiftRight_spec (word &&& mask) bit (by rw [c.bit_eq]; omega))
        have hdiff := differs_spec b data q a n t (by rw [c.at_eq]; omega) (by rw [hqv]; omega) (by omega)
        have hnow : (∃ j, j < n.val ∧ (UScalar.bv t).getLsbD j = true ∧
              b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (q.val + j) 0#u8) ↔
            ∃ j, j < n.val ∧ DiffersAt b (a.val + j) (data.val.getD (fr.val + k.val + j) 0#u8) := by
          constructor
          · rintro ⟨j, hj, h1, h2⟩
            refine ⟨j, hj, ?_, by rw [← hqv]; exact h2⟩
            rw [htb, show U64.bv (word &&& mask) = UScalar.bv word &&& UScalar.bv mask from rfl, masked_shift word mask (a := bit.val) (n := n.val) hmb j hj] at h1
            rw [hheld j hj]; exact h1
          · rintro ⟨j, hj, h1, h2⟩
            refine ⟨j, hj, ?_, by rw [hqv]; exact h2⟩
            rw [htb, show U64.bv (word &&& mask) = UScalar.bv word &&& UScalar.bv mask from rfl, masked_shift word mask (a := bit.val) (n := n.val) hmb j hj, ← hheld j hj]; exact h1
        by_cases hd' : ∃ j, j < n.val ∧ (UScalar.bv t).getLsbD j = true ∧
            b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (q.val + j) 0#u8
        · have hbody : byte_stream.ReceiveBuffer.conflicts_run_loop.body b data fr start len k =
              ok (ControlFlow.done true) := by
            simp only [byte_stream.ReceiveBuffer.conflicts_run_loop.body, lt_of_val_lt hk, ↓reduceIte, ha, hi, hn, hbit,
              hmask, hwi, index_ok b.held wi hwl 0#u64, ← hword, lift, bind_ok, hA, hq, ht, hdiff, hd', decide_true]
            simp [hz]
          simp only [hbody, bind_ok]
          congr 1; symm
          rw [decide_eq_true_iff, hsplit _ hnow]
          exact Or.inl hd'
        · have hbody : byte_stream.ReceiveBuffer.conflicts_run_loop.body b data fr start len k =
              ok (ControlFlow.cont k1) := by
            simp only [byte_stream.ReceiveBuffer.conflicts_run_loop.body, lt_of_val_lt hk, ↓reduceIte, ha, hi, hn, hbit,
              hmask, hwi, index_ok b.held wi hwl 0#u64, ← hword, lift, bind_ok, hA, hq, ht, hdiff, hd', decide_false,
              Bool.false_eq_true, hk1]
            simp [hz]
          simp only [hbody, bind_ok]
          rw [hrest]
          congr 1
          apply decide_eq_decide.mpr
          rw [hsplit _ hnow]
          exact ⟨Or.inr, fun h => h.resolve_left hd'⟩
  · simp only [byte_stream.ReceiveBuffer.conflicts_run_loop.body, not_lt_of_val_le (show len.val ≤ k.val by omega),
      ↓reduceIte, bind_ok]
    congr 1; symm
    rw [decide_eq_false_iff_not]
    rintro ⟨j, h1, h2, _⟩
    omega

open Classical in
theorem conflicts_run_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (data : Slice U8)
    (fr start len : Usize) (hb : start.val + len.val ≤ N.val) (hd : fr.val + len.val ≤ data.length) :
    byte_stream.ReceiveBuffer.conflicts_run b data fr start len =
      ok (decide (∃ j, j < len.val ∧ DiffersAt b (start.val + j) (data.val.getD (fr.val + j) 0#u8))) := by
  unfold byte_stream.ReceiveBuffer.conflicts_run
  rw [conflicts_run_loop_spec b hw data fr start len hb hd _ 0#usize rfl (by simp)]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j, _, h2, h3⟩; exact ⟨j, h2, h3⟩
  · rintro ⟨j, h2, h3⟩; exact ⟨j, by simp, h2, h3⟩

/-- The segment's byte for slot `first + i`, at `skip + i` in `data`, differs
from the byte held in that slot. -/
def Differs (b : byte_stream.ReceiveBuffer N W) (data : List U8) (skip first i : Nat) : Prop :=
  ∃ x, cell b (first + i) = some x ∧ x ≠ conv (data.getD (skip + i) 0#u8)

theorem differs_iff_differsAt (b : byte_stream.ReceiveBuffer N W) (data : List U8) (skip first i : Nat) :
    Differs b data skip first i ↔ DiffersAt b (pos N.val b.head.val (first + i)) (data.getD (skip + i) 0#u8) := by
  unfold Differs DiffersAt cell
  constructor
  · rintro ⟨x, hx, hne⟩
    split at hx
    · rename_i hh
      simp only [Option.some.injEq] at hx
      exact ⟨hh, fun h => hne (by rw [← hx, h])⟩
    · cases hx
  · rintro ⟨hh, hne⟩
    rw [ite_eq_left hh]
    exact ⟨_, rfl, fun h => hne (conv_inj h)⟩

open Classical in
theorem conflicts_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (data : Slice U8)
    (skip first count : Usize) (hb : first.val + count.val ≤ N.val) (hd : skip.val + count.val ≤ data.length) :
    byte_stream.ReceiveBuffer.conflicts b data skip first count =
      ok (decide (∃ i, i < count.val ∧ Differs b data.val skip.val first.val i)) := by
  unfold byte_stream.ReceiveBuffer.conflicts
  obtain ⟨start, hs, hsv⟩ := slot_spec b (head_le b hv) first
  have hsl : start.val ≤ N.val := by
    have := head_le b hv; rw [hsv]; unfold pos; split <;> omega
  obtain ⟨room, hr, hrv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := start) (by omega))
  have hpos : ∀ i, i < count.val → pos N.val b.head.val (first.val + i) =
      if i < room.val then start.val + i else i - room.val := by
    intro i hi
    rw [ReceiveBufferFacts.pos_wrap hv.head (by omega), ← hsv, ← hrv]
  simp only [hs, hr, bind_ok]
  split
  · rename_i hle
    have hcr : count.val ≤ room.val := (UScalar.le_equiv _ _).mp hle
    rw [conflicts_run_spec b hv.words data skip start count (by omega) hd]
    congr 1
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨j, hj, h⟩; exact ⟨j, hj, by rw [differs_iff_differsAt, hpos j hj, ite_eq_left (by omega)]; exact h⟩
    · rintro ⟨j, hj, h⟩; rw [differs_iff_differsAt, hpos j hj, ite_eq_left (by omega)] at h; exact ⟨j, hj, h⟩
  · rename_i hle
    have hcr : room.val < count.val := by
      have : ¬ count.val ≤ room.val := fun h2 => hle ((UScalar.le_equiv _ _).mpr h2)
      omega
    rw [conflicts_run_spec b hv.words data skip start room (by omega) (by omega)]
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := skip) (y := room) (by scalar_tac))
    obtain ⟨d, hdd, hdv, _⟩ := ok_of_spec (Usize.sub_spec (x := count) (y := room) (by omega))
    have h2 := conflicts_run_spec b hv.words data q 0#usize d (by simp; omega) (by omega)
    have hiff : (∃ i, i < count.val ∧ Differs b data.val skip.val first.val i) ↔
        ((∃ j, j < room.val ∧ DiffersAt b (start.val + j) (data.val.getD (skip.val + j) 0#u8)) ∨
          ∃ j, j < d.val ∧ DiffersAt b ((0#usize).val + j) (data.val.getD (q.val + j) 0#u8)) := by
      constructor
      · rintro ⟨i, hi, h⟩
        rw [differs_iff_differsAt, hpos i hi] at h
        by_cases hir : i < room.val
        · rw [ite_eq_left hir] at h; exact Or.inl ⟨i, hir, h⟩
        · rw [ite_eq_right hir] at h
          refine Or.inr ⟨i - room.val, by omega, ?_⟩
          rw [zero_val, Nat.zero_add, show q.val + (i - room.val) = skip.val + i by omega]
          exact h
      · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
        · exact ⟨j, by omega, by rw [differs_iff_differsAt, hpos j (by omega), ite_eq_left hj]; exact h⟩
        · refine ⟨room.val + j, by omega, ?_⟩
          rw [differs_iff_differsAt, hpos _ (by omega), ite_eq_right (by omega), show room.val + j - room.val = j by omega,
            show skip.val + (room.val + j) = q.val + j by omega]
          rw [zero_val, Nat.zero_add] at h
          exact h
    by_cases h1 : ∃ j, j < room.val ∧ DiffersAt b (start.val + j) (data.val.getD (skip.val + j) 0#u8)
    · simp only [h1, decide_true, bind_ok, ↓reduceIte]
      congr 1
      symm
      rw [decide_eq_true_iff, hiff]; exact Or.inl h1
    · simp only [h1, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte, hq, hdd, h2]
      congr 1
      apply decide_eq_decide.mpr
      rw [hiff]
      exact ⟨Or.inr, fun h => h.resolve_left h1⟩


end ReceiveBufferProofs
