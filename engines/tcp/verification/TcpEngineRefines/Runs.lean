import TcpEngineRefines.Bits
import TcpEngineRefines.Popcount

/-! # The receive window's count of held runs

`receive::Window` keeps `runs`, the number of runs of held positions,
so that SACK reporting reads it in constant time (RFC 2018 section 4).
`RunsExact` says the field equals the count: the positions `p` of the
window whose bit is set while the bit of `p - 1` is clear. Slots wrap,
so the position before the window's first is its last.

These operations that change held bits are proved to return normally and
keep `RunsExact` with the shape facts they need (`Shape`): `retain`
(Retain.lean, the only one that sets bits), `drain` (Drain.lean),
`clear_held` and `reset` (WindowOps.lean). `drop_from` is not proved yet:
DropFrom.lean is outside the build. `report_count_spec` says the number of
SACK blocks is the least of the budget and the held runs.
`retain_retain_drain` (WindowWitness.lean) builds a window with two held
runs through `new` and `retain` and drains one.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-! ## The bitmap view -/

/-- Bit `s` of a list of words. -/
def bitOf (l : List U64) (s : Nat) : Bool := (l.getD (s / 64) 0#u64).val.testBit (s % 64)

/-- Position `p` begins a run in a window of `n` slots: its slot is held
and the slot of `p - 1` (wrapping) is not. -/
def runStart (n : Nat) (l : List U64) (p : Nat) : Bool :=
  bitOf l (p % n) && !bitOf l ((p + n - 1) % n)

/-- How many positions of `[a, b)` begin a run. -/
def startsIn (n : Nat) (l : List U64) (a b : Nat) : Nat :=
  ∑ p ∈ Finset.Ico a b, (runStart n l p).toNat

/-- How many runs of held positions the window has. -/
def heldRuns {N WORDS : Usize} (w : receive.Window N WORDS) : Nat :=
  startsIn N.val w.held.val 0 N.val

/-- How many positions the window holds above a gap. -/
def heldBits {N WORDS : Usize} (w : receive.Window N WORDS) : Nat :=
  ∑ s ∈ Finset.range N.val, (bitOf w.held.val s).toNat

/-- The cached count of runs is the count. -/
def RunsExact {N WORDS : Usize} (w : receive.Window N WORDS) : Prop :=
  w.runs.val = heldRuns w

/-- The window's layout: one bit per slot, `N = 64 WORDS`; the octet and
word vectors have their sizes; `held_count` counts the held bits; the
slots of the ready text hold no bit; the positions, and one window past
them, fit in a word. -/
structure Shape {N WORDS : Usize} (w : receive.Window N WORDS) : Prop where
  words : N.val = 64 * WORDS.val
  some_words : 0 < WORDS.val
  bytes_len : w.bytes.length = N.val
  held_len : w.held.length = WORDS.val
  count : w.held_count.val = heldBits w
  ready_le : w.ready.val ≤ N.val
  ready_clear : ∀ p, w.start.val ≤ p → p < w.start.val + w.ready.val → bitOf w.held.val (p % N.val) = false
  room : w.start.val + 2 * N.val < U64.max

/-! ## Sums over a window of positions -/

/-- Any `n` consecutive positions cover the `n` slots once. -/
theorem sum_rotate (n : Nat) (f : Nat → Nat) (a : Nat) :
    ∑ p ∈ Finset.Ico a (a + n), f (p % n) = ∑ s ∈ Finset.range n, f s := by
  induction a with
  | zero =>
    rw [Nat.zero_add, ← Finset.range_eq_Ico]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hs)]
  | succ a ih =>
    by_cases hn : n = 0
    · subst hn; simp
    rw [← ih, show a + 1 + n = a + n + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : a + 1 ≤ a + n),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : a < a + n)]
    have : (a + n) % n = a % n := by simp
    rw [this]
    ring

theorem runStart_mod (n : Nat) (l : List U64) (p : Nat) (hn : 0 < n) :
    runStart n l (p % n) = runStart n l p := by
  unfold runStart
  rw [Nat.mod_mod]
  congr 3
  rw [show p % n + n - 1 = p % n + (n - 1) by omega, show p + n - 1 = p + (n - 1) by omega]
  conv_lhs => rw [Nat.add_mod, Nat.mod_mod]
  conv_rhs => rw [Nat.add_mod]

/-- The runs counted over any `N` consecutive positions. -/
theorem heldRuns_from {N WORDS : Usize} (w : receive.Window N WORDS) (hN : 0 < N.val) (a : Nat) :
    heldRuns w = startsIn N.val w.held.val a (a + N.val) := by
  unfold heldRuns startsIn
  have := sum_rotate N.val (fun p => (runStart N.val w.held.val p).toNat) a
  simp only [runStart_mod _ _ _ hN] at this
  rw [this, Finset.range_eq_Ico]

theorem startsIn_split (n : Nat) (l : List U64) (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    startsIn n l a c = startsIn n l a b + startsIn n l b c := by
  unfold startsIn
  rw [Finset.sum_Ico_consecutive _ h1 h2]

theorem startsIn_le (n : Nat) (l : List U64) (a b : Nat) : startsIn n l a b ≤ b - a := by
  unfold startsIn
  calc ∑ p ∈ Finset.Ico a b, (runStart n l p).toNat ≤ ∑ p ∈ Finset.Ico a b, 1 :=
        Finset.sum_le_sum (fun p _ => Bool.toNat_le _)
    _ = b - a := by simp

theorem startsIn_congr (n : Nat) (l l' : List U64) (a b : Nat)
    (h : ∀ p, a ≤ p → p < b → runStart n l p = runStart n l' p) :
    startsIn n l a b = startsIn n l' a b := by
  unfold startsIn
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_Ico] at hp
  rw [h p hp.1 hp.2]

/-! ## One word's run starts -/

/-- The set bits of a word that lie in `[o, o + n)` and satisfy `P`. -/
theorem popcount_window (z o n : Nat) (P : Nat → Bool) (fits : o + n ≤ 64)
    (hz : ∀ i, z.testBit i = (decide (o ≤ i ∧ i < o + n) && P i)) :
    popcount z = ∑ k ∈ Finset.range n, (P (o + k)).toNat := by
  unfold popcount
  have e : ∀ i ∈ Finset.range 64, (z.testBit i).toNat =
      if i ∈ Finset.Ico o (o + n) then (P i).toNat else 0 := by
    intro i _
    by_cases h : o ≤ i ∧ i < o + n <;> simp [hz, Finset.mem_Ico, h]
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
  have : Finset.filter (fun i => i ∈ Finset.Ico o (o + n)) (Finset.range 64) = Finset.Ico o (o + n) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem bitOf_getElem (l : List U64) (s : Nat) (h : s / 64 < l.length) :
    bitOf l s = (l[s / 64]'h).val.testBit (s % 64) := by
  unfold bitOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The count of run starts one iteration of `starts` adds: the bits of
the word at `[offset, offset + n)` that are set with the bit before them
clear, where the bit before bit 0 is the top bit of the word before. -/
theorem word_starts (l : List U64) (N W : Nat) (hN : N = 64 * W) (hW : 0 < W)
    (hl : l.length = W) (at' n : Nat) (hn : at' % N % 64 + n ≤ 64)
    (z : Nat)
    (hz : ∀ i, z.testBit i = (decide (at' % N % 64 ≤ i ∧ i < at' % N % 64 + n) &&
      ((l.getD (at' % N / 64) 0#u64).val.testBit i &&
        !(i ≠ 0 && (l.getD (at' % N / 64) 0#u64).val.testBit (i - 1) ||
          i == 0 && (l.getD (if at' % N / 64 = 0 then W - 1 else at' % N / 64 - 1) 0#u64).val.testBit 63)))) :
    popcount z = startsIn N l at' (at' + n) := by
  have hNpos : 0 < N := by omega
  rw [popcount_window z (at' % N % 64) n _ hn hz]
  unfold startsIn
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have slot_lt : at' % N < N := Nat.mod_lt _ hNpos
  have within : at' % N + k < N := by omega
  have pmod : (at' + k) % N = at' % N + k := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show k < N by omega), Nat.mod_eq_of_lt within]
  unfold runStart
  rw [pmod]
  unfold bitOf
  have d1 : (at' % N + k) / 64 = at' % N / 64 := by omega
  have m1 : (at' % N + k) % 64 = at' % N % 64 + k := by omega
  rw [d1, m1]
  congr 2
  -- The bit before.
  by_cases hk0 : at' % N % 64 + k = 0
  · have k0 : k = 0 := by omega
    subst k0
    have o0 : at' % N % 64 = 0 := by omega
    simp only [hk0, ne_eq, not_true_eq_false, decide_false, Bool.false_and, beq_self_eq_true,
      Bool.true_and, Bool.false_or, Nat.add_zero]
    by_cases hw : at' % N / 64 = 0
    · have s0 : at' % N = 0 := by omega
      simp only [hw, ↓reduceIte]
      have : (at' + N - 1) % N = N - 1 := by
        have : at' + N - 1 = (N - 1) + N * (at' / N) := by
          have := Nat.mod_add_div at' N; omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [this, show (N - 1) / 64 = W - 1 by omega, show (N - 1) % 64 = 63 by omega]
    · simp only [hw, ↓reduceIte]
      have : (at' + N - 1) % N = at' % N - 1 := by
        have : at' + N - 1 = (at' % N - 1) + N * (at' / N + 1) := by
          have := Nat.mod_add_div at' N
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [this, show (at' % N - 1) / 64 = at' % N / 64 - 1 by omega,
        show (at' % N - 1) % 64 = 63 by omega]
  · have : (at' + k + N - 1) % N = at' % N + k - 1 := by
      have : at' + k + N - 1 = (at' % N + k - 1) + N * (at' / N + 1) := by
        have := Nat.mod_add_div at' N
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [this, show (at' % N + k - 1) / 64 = at' % N / 64 by omega,
      show (at' % N + k - 1) % 64 = at' % N % 64 + k - 1 by omega]
    have A : (decide (at' % N % 64 = 0) && decide (k = 0)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have E : (at' % N % 64 + k == 0) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp [A, E]

/-! ## Machine facts -/

theorem wide (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp_all

theorem narrow (x : U64) (h : x.val ≤ Usize.max) : (UScalar.cast .Usize x).val = x.val := by
  have hs := UScalar.cast_inBounds_spec .Usize x (by rw [UScalar.max_USize_eq]; exact h)
  simpa [lift] using hs

theorem usize_le (x : Usize) : x.val ≤ U64.max := by
  have := x.hBounds
  rcases Usize.bounds_eq with h | h <;> scalar_tac

theorem getD_eq {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The bits of a shift up by one, within the word. -/
theorem shl1_bit (x : Nat) (i : Nat) :
    ((x <<< 1) % 2 ^ 64).testBit i = (decide (i < 64) && (i ≠ 0 && x.testBit (i - 1))) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h : i < 64
  · by_cases h0 : i = 0
    · simp [h0]
    · simp [h, h0]; omega
  · simp [h]

/-- The bits of the top bit moved to the bottom. -/
theorem top_bit (x : Nat) (hx : x < 2 ^ 64) (i : Nat) :
    (x >>> 63).testBit i = (i == 0 && x.testBit 63) := by
  rw [Nat.testBit_shiftRight]
  by_cases h0 : i = 0
  · subst h0; simp
  · have : x.testBit (63 + i) = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [h0, this]

/-! ## `starts` -/

theorem starts_loop_spec {N WORDS : Usize} (w : receive.Window N WORDS)
    (hN : N.val = 64 * WORDS.val) (hW : 0 < WORDS.val) (hl : w.held.length = WORDS.val)
    (to' : U64) :
    ∀ (d : Nat) (count at' : U64), to'.val - at'.val = d → to'.val ≤ at'.val + N.val →
      count.val + (to'.val - at'.val) ≤ U64.max →
      ∃ r, receive.Window.starts_loop w to' count at' = ok r ∧
        r.val = count.val + startsIn N.val w.held.val at'.val to'.val := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro count at' hd hto hcount
  have hlv : w.held.val.length = WORDS.val := hl
  unfold receive.Window.starts_loop
  by_cases hlt : at' < to'
  · have hltv : at'.val < to'.val := hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok]
    have hNv : (UScalar.cast .U64 N).val = N.val := wide N
    have hNpos : 0 < N.val := by omega
    obtain ⟨slot, hslot, hslotv⟩ := TableProofs.ok_of_spec
      (U64.rem_spec at' (y := UScalar.cast .U64 N) (by rw [hNv]; omega))
    rw [hNv] at hslotv
    have slot_lt : slot.val < N.val := by rw [hslotv]; exact Nat.mod_lt _ hNpos
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
      (U64.div_spec slot (y := 64#u64) (by simp))
    have word_lt : i1.val < WORDS.val := by
      rw [hi1v, show (64#u64 : U64).val = 64 from rfl]; omega
    have wordv : (UScalar.cast .Usize i1).val = i1.val :=
      narrow i1 (by have := usize_le WORDS; have := WORDS.hBounds; scalar_tac)
    obtain ⟨offset, hoff, hoffv⟩ := TableProofs.ok_of_spec
      (U64.rem_spec slot (y := 64#u64) (by simp))
    have off_lt : offset.val < 64 := by
      rw [hoffv, show (64#u64 : U64).val = 64 from rfl]; exact Nat.mod_lt _ (by norm_num)
    obtain ⟨i2, hi2, hi2v, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := 64#u64) (y := offset) (by simp; omega))
    obtain ⟨i3, hi3, hi3v, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := to') (y := at') (by omega))
    obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec (min64_spec i2 i3)
    rw [hi2v, hi3v, show (64#u64 : U64).val = 64 from rfl] at hnv
    have hidx : (UScalar.cast .Usize i1).val < w.held.length := by rw [wordv, hl]; exact word_lt
    obtain ⟨bits, hbits, hbitsv⟩ := TableProofs.ok_of_spec
      (alloc.vec.Vec.index_usize_spec w.held (UScalar.cast .Usize i1) hidx)
    obtain ⟨i4, hi4, hi4v, _⟩ := TableProofs.ok_of_spec
      (U64.ShiftLeft_IScalar_spec bits 1#i32 (by decide) (by decide))
    -- The word before.
    have prev_idx : (if i1.val = 0 then WORDS.val - 1 else i1.val - 1) < w.held.length := by
      rw [hl]; split <;> omega
    obtain ⟨i5, hi5, hi5v⟩ : ∃ r, receive.Window.bit_before w (UScalar.cast .Usize i1) = ok r ∧
        r.val = (w.held.val.getD (if i1.val = 0 then WORDS.val - 1 else i1.val - 1) 0#u64).val >>> 63 := by
      unfold receive.Window.bit_before
      by_cases h0 : UScalar.cast .Usize i1 = 0#usize
      · have : i1.val = 0 := by rw [← wordv, h0]; rfl
        simp only [h0, ↓reduceIte, this]
        obtain ⟨b4, hb4, hb4v, _⟩ := TableProofs.ok_of_spec
          (Usize.sub_spec (x := WORDS) (y := 1#usize) (by simp; omega))
        have hb4i : b4.val < w.held.length := by rw [hl, hb4v]; simp; omega
        obtain ⟨e, he, hev⟩ := TableProofs.ok_of_spec
          (alloc.vec.Vec.index_usize_spec w.held b4 hb4i)
        obtain ⟨r, hr, hrv, _⟩ := TableProofs.ok_of_spec
          (U64.ShiftRight_IScalar_spec e 63#i32 (by decide) (by decide))
        simp only [hb4, bind_ok, alloc.vec.Vec.index_slice_index, he, hr]
        refine ⟨r, rfl, ?_⟩
        rw [hrv, hev, getD_eq _ _ _ (by rw [hlv]; omega)]
        simp only [hb4v]
        rfl
      · have : i1.val ≠ 0 := by
          intro h; apply h0; apply UScalar.eq_of_val_eq; rw [wordv, h]; rfl
        simp only [h0, ↓reduceIte, this]
        obtain ⟨b4, hb4, hb4v, _⟩ := TableProofs.ok_of_spec
          (Usize.sub_spec (x := UScalar.cast .Usize i1) (y := 1#usize) (by rw [wordv]; simp; omega))
        have hb4i : b4.val < w.held.length := by rw [hl, hb4v, wordv]; simp; omega
        obtain ⟨e, he, hev⟩ := TableProofs.ok_of_spec
          (alloc.vec.Vec.index_usize_spec w.held b4 hb4i)
        obtain ⟨r, hr, hrv, _⟩ := TableProofs.ok_of_spec
          (U64.ShiftRight_IScalar_spec e 63#i32 (by decide) (by decide))
        simp only [hb4, bind_ok, alloc.vec.Vec.index_slice_index, he, hr]
        refine ⟨r, rfl, ?_⟩
        rw [hrv, hev, getD_eq _ _ _ (by rw [hlv]; omega)]
        simp only [hb4v, wordv]
        rfl
    obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (mask_spec offset n off_lt (by omega))
    obtain ⟨c, hc, hcv⟩ := TableProofs.ok_of_spec
      (ones_spec (bits &&& ~~~(i4 ||| i5) &&& m))
    -- The word's count.
    have hcount_word : c.val = startsIn N.val w.held.val at'.val (at'.val + n.val) := by
      rw [hcv]
      apply word_starts w.held.val N.val WORDS.val hN hW hl at'.val n.val
        (by rw [← hslotv]; simp only [show (64#u64 : U64).val = 64 from rfl] at hoffv; omega)
      intro i
      have bitsv : bits.val = (w.held.val.getD (at'.val % N.val / 64) 0#u64).val := by
        rw [hbitsv, getD_eq _ _ _ (by rw [hlv]; rw [← hslotv]; omega)]
        congr 3
        rw [wordv, hi1v, hslotv]; rfl
      have offv : offset.val = at'.val % N.val % 64 := by
        rw [hoffv, hslotv]; rfl
      have i1v : i1.val = at'.val % N.val / 64 := by
        rw [hi1v, hslotv]; rfl
      have e1 : (1#i32 : I32).toNat = 1 := rfl
      have e2 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      have prev64 : (w.held.val.getD (if at'.val % N.val / 64 = 0 then WORDS.val - 1
          else at'.val % N.val / 64 - 1) 0#u64).val < 2 ^ 64 := by
        generalize (w.held.val.getD _ 0#u64) = y; scalar_tac
      rw [UScalar.val_and, UScalar.val_and, Nat.testBit_and, Nat.testBit_and, not_val,
        Nat.testBit_two_pow_sub_succ (by generalize i4 ||| i5 = y; scalar_tac), UScalar.val_or,
        Nat.testBit_or, hi4v, hi5v, hmv, e1, e2, shl1_bit, i1v, top_bit _ prev64, bitsv, offv]
      by_cases hi : at'.val % N.val % 64 ≤ i ∧ i < at'.val % N.val % 64 + n.val
      · have i64 : i < 64 := by omega
        simp only [hi, i64, and_self, decide_true, Bool.true_and, Bool.and_true]
      · simp [hi]
    have n_pos : 0 < n.val := by omega
    have c_le : c.val ≤ n.val := by
      rw [hcount_word]; have := startsIn_le N.val w.held.val at'.val (at'.val + n.val); omega
    have to_le : to'.val ≤ U64.max := by scalar_tac
    obtain ⟨count1, hc1, hc1v⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := count) (y := c) (by omega))
    obtain ⟨at1, ha1, ha1v⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := at') (y := n) (by omega))
    obtain ⟨r, hr, hrv⟩ := ih (to'.val - at1.val) (by omega) count1 at1 rfl (by omega)
      (by rw [hc1v]; omega)
    refine ⟨r, ?_, ?_⟩
    · simp only [hslot, hi1, hoff, hi2, hi3, hn, alloc.vec.Vec.index_slice_index, hbits, hi4,
        hi5, hm, hc, hc1, ha1, bind_ok, hr]
    · rw [hrv, hc1v, hcount_word, ha1v,
        startsIn_split N.val w.held.val at'.val (at'.val + n.val) to'.val (by omega) (by omega)]
      omega
  · have hge : to'.val ≤ at'.val := by
      have := hlt; simp only [UScalar.lt_equiv] at this ⊢; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨count, rfl, ?_⟩
    unfold startsIn
    rw [Finset.Ico_eq_empty (by omega)]
    simp

end TcpEngineRefines
