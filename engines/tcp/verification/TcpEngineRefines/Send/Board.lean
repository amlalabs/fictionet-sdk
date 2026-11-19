import TcpEngineRefines.Drain
import TcpEngineRefines.View.Board

/-! # The SACK scoreboard's bitmap operations

`send::Scoreboard` keeps one bit per position in flight, position `p` at
bit `p mod 64 W`, and a count of its set bits (RFC 6675 section 3, the
scoreboard; RFC 2018 for the blocks it records). Its three operations
are one loop, `walk`, over the words a range `[left, right)` touches:
`covers` (op 0) tests that every bit of the range is set, `add` (op 1)
sets them, `remove` (op 2) clears them.

`walk_spec`: `walk` returns normally; the bits of the range's positions
become set (add), clear (remove) or stay (covers); every other bit is
unchanged; the count stays the number of set bits; and covers answers
whether every position of the range was marked. Ranges may be longer
than the bitmap: a position then shares its bit with another, and the
statement still holds, since setting and clearing are idempotent. `add`
needs the count plus the range's length to fit in a word.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

theorem u64_lt (x : U64) : x.val < 2 ^ 64 := by scalar_tac

theorem u64_le_max (x : U64) : x.val ≤ U64.max := by scalar_tac

theorem le_max_of_lt (k : Nat) (h : k < 2 ^ 64) : k ≤ U64.max := by scalar_tac

/-! ## Counting set bits -/

/-- The number of set bits among the first `N` of the bitmap. -/
def setBits (ws : List U64) (N : Nat) : Nat := ((List.range N).filter fun i => bitOf ws i).length

/-- What `walk` makes of the bit of a position in its range. -/
def walkBit (op : Nat) (b : Bool) : Bool :=
  if op = 1 then true else if op = 2 then false else b

theorem walkBit_idem (op : Nat) (b : Bool) : walkBit op (walkBit op b) = walkBit op b := by
  unfold walkBit; split_ifs <;> rfl

theorem setBits_succ (ws : List U64) (N : Nat) :
    setBits ws (N + 1) = setBits ws N + (bitOf ws N).toNat := by
  unfold setBits
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : bitOf ws N <;> simp [h]

theorem setBits_range (ws : List U64) (N : Nat) :
    setBits ws N = ∑ i ∈ Finset.range N, (bitOf ws i).toNat := by
  induction N with
  | zero => simp [setBits]
  | succ N ih => rw [setBits_succ, ih, Finset.sum_range_succ]

theorem setBits_le (ws : List U64) (N : Nat) : setBits ws N ≤ N := by
  unfold setBits
  calc _ ≤ (List.range N).length := List.length_filter_le _ _
    _ = N := List.length_range

/-- The set bits, word by word. -/
theorem setBits_words (ws : List U64) (W : Nat) :
    setBits ws (64 * W) = ∑ w ∈ Finset.range W, popcount (ws.getD w 0#u64).val := by
  rw [setBits_range]
  induction W with
  | zero => simp
  | succ W ih =>
    have last : ∑ k ∈ Finset.range 64, (bitOf ws (64 * W + k)).toNat =
        popcount (ws.getD W 0#u64).val := by
      unfold popcount
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      unfold bitOf
      rw [show (64 * W + k) / 64 = W by omega, show (64 * W + k) % 64 = k by omega]
    rw [show 64 * (W + 1) = 64 * W + 64 by ring, Finset.sum_range_add, ih, last,
      Finset.sum_range_succ (fun w => popcount (ws.getD w 0#u64).val) W]

/-- Replacing one word changes the count by that word's set bits. -/
theorem setBits_set (ws : List U64) (W w : Nat) (hw : w < W) (hl : w < ws.length) (x : U64) :
    setBits (ws.set w x) (64 * W) + popcount (ws.getD w 0#u64).val =
      setBits ws (64 * W) + popcount x.val := by
  rw [setBits_words, setBits_words]
  have mem : w ∈ Finset.range W := Finset.mem_range.mpr hw
  rw [← Finset.add_sum_erase _ _ mem, ← Finset.add_sum_erase _ _ mem]
  have same : ∀ y ∈ (Finset.range W).erase w,
      popcount ((ws.set w x).getD y 0#u64).val = popcount (ws.getD y 0#u64).val := by
    intro y hy
    have ne : y ≠ w := Finset.ne_of_mem_erase hy
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ne)]
  rw [Finset.sum_congr rfl same]
  have self : (ws.set w x).getD w 0#u64 = x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hl, Option.getD_some]
  rw [self]
  ring

/-- One word's set bits are among the bitmap's. -/
theorem popcount_le_setBits (ws : List U64) (W w : Nat) (hw : w < W) :
    popcount (ws.getD w 0#u64).val ≤ setBits ws (64 * W) := by
  rw [setBits_words]
  exact Finset.single_le_sum (f := fun w => popcount (ws.getD w 0#u64).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hw)

theorem popcount_or_and (a b : Nat) :
    popcount (a ||| b) + popcount (a &&& b) = popcount a + popcount b := by
  unfold popcount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_or, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem popcount_andNot_and (a b : U64) :
    popcount (a &&& ~~~b).val + popcount (a &&& b).val = popcount a.val := by
  unfold popcount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [UScalar.val_and, UScalar.val_and, Nat.testBit_and, Nat.testBit_and, not_val,
    Nat.testBit_two_pow_sub_succ (by scalar_tac)]
  simp only [hi, decide_true, Bool.true_and]
  cases a.val.testBit i <;> cases b.val.testBit i <;> rfl

/-- A mask of `n` bits has `n` set. -/
theorem popcount_mask (m : Nat) (o n : Nat) (fits : o + n ≤ 64)
    (hm : ∀ i, m.testBit i = decide (o ≤ i ∧ i < o + n)) : popcount m = n := by
  rw [popcount_window m o n (fun _ => true) fits (fun i => by rw [hm]; simp)]
  simp

/-- A count of zero means no bit is set, inside the bitmap or past it. -/
theorem bit_of_zero (ws : List U64) (W : Nat) (hl : ws.length = W) (h : setBits ws (64 * W) = 0)
    (j : Nat) : bitOf ws j = false := by
  by_cases hj : j < 64 * W
  · rw [setBits_range] at h
    have := (Finset.sum_eq_zero_iff.mp h) j (Finset.mem_range.mpr hj)
    cases hb : bitOf ws j
    · rfl
    · rw [hb] at this; simp at this
  · unfold bitOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

theorem popcount_and_le_left (a b : Nat) : popcount (a &&& b) ≤ popcount a := by
  unfold popcount
  apply Finset.sum_le_sum
  intro i _
  rw [Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> simp

theorem popcount_and_le_right (a b : Nat) : popcount (a &&& b) ≤ popcount b := by
  rw [Nat.land_comm]; exact popcount_and_le_left b a

/-! ## One word -/

/-- Replacing the word of a block of `n` slots from `bit` by one that
applies `walkBit op` inside the block and keeps the rest. -/
theorem bitOf_set_word (v : List U64) (word o n bit : Nat) (hbit : bit = 64 * word + o)
    (fits : o + n ≤ 64) (hl : word < v.length) (op : Nat) (x : U64)
    (hx : ∀ k, x.val.testBit k = if o ≤ k ∧ k < o + n then
      walkBit op ((v.getD word 0#u64).val.testBit k) else (v.getD word 0#u64).val.testBit k)
    (j : Nat) :
    bitOf (v.set word x) j = if bit ≤ j ∧ j < bit + n then walkBit op (bitOf v j) else bitOf v j := by
  unfold bitOf
  by_cases hw : j / 64 = word
  · rw [hw, List.getD_eq_getElem?_getD, List.getElem?_set_self hl, Option.getD_some, hx]
    have e : (o ≤ j % 64 ∧ j % 64 < o + n) ↔ (bit ≤ j ∧ j < bit + n) := by
      constructor <;> intro h <;> omega
    by_cases hb : bit ≤ j ∧ j < bit + n
    · simp only [e.mpr hb, hb, and_self, ↓reduceIte]
    · have : ¬ (o ≤ j % 64 ∧ j % 64 < o + n) := fun h => hb (e.mp h)
      simp only [this, hb, ↓reduceIte]
  · have hb : ¬ (bit ≤ j ∧ j < bit + n) := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hw), ← List.getD_eq_getElem?_getD]
    simp only [hb, ↓reduceIte]

/-- What `walk` leaves after the range `[lo, hi)`: positions of the range
take `walkBit op`, other slots keep their bit, and the test (op 0) answers
whether every position of the range was marked. -/
structure Walked (N op : Nat) (v : List U64) (lo hi : Nat) (all all' : Bool) (v' : List U64) :
    Prop where
  same : ∀ j, (∀ p, lo ≤ p → p < hi → p % N ≠ j) → bitOf v' j = bitOf v j
  hit : ∀ p, lo ≤ p → p < hi → bitOf v' (p % N) = walkBit op (bitOf v (p % N))
  test : op = 0 → (all' = true ↔ all = true ∧ ∀ p, lo ≤ p → p < hi → bitOf v (p % N) = true)

theorem walked_empty (N op : Nat) (v : List U64) (lo hi : Nat) (h : hi ≤ lo) (all : Bool) :
    Walked N op v lo hi all all v :=
  ⟨fun _ _ => rfl, fun p h1 h2 => by omega, fun _ => by
    constructor
    · intro h'; exact ⟨h', fun p h1 h2 => by omega⟩
    · intro h'; exact h'.1⟩

/-- One block of positions `[lo, lo + n)` at slots `[bit, bit + n)`, then the
rest of the range. -/
theorem walked_step (N op : Nat) (v v1 v' : List U64) (lo n hi bit : Nat) (all all1 all' : Bool)
    (hn : lo + n ≤ hi) (slots : ∀ k, k < n → (lo + k) % N = bit + k)
    (hv1 : ∀ j, bitOf v1 j = if bit ≤ j ∧ j < bit + n then walkBit op (bitOf v j) else bitOf v j)
    (rest : Walked N op v1 (lo + n) hi all1 all' v')
    (first : op = 0 → v1 = v ∧
      (all1 = true ↔ all = true ∧ ∀ p, lo ≤ p → p < lo + n → bitOf v (p % N) = true)) :
    Walked N op v lo hi all all' v' := by
  have block : ∀ p, lo ≤ p → p < lo + n → bitOf v1 (p % N) = walkBit op (bitOf v (p % N)) := by
    intro p h1 h2
    have e := slots (p - lo) (by omega)
    rw [show lo + (p - lo) = p by omega] at e
    rw [hv1, e]
    simp only [show bit ≤ bit + (p - lo) ∧ bit + (p - lo) < bit + n by omega, and_self, ↓reduceIte]
  refine ⟨fun j hj => ?_, fun p h1 h2 => ?_, fun h0 => ?_⟩
  · rw [rest.same j (fun p h1 h2 => hj p (by omega) h2), hv1]
    have : ¬ (bit ≤ j ∧ j < bit + n) := by
      intro hb
      have e := slots (j - bit) (by omega)
      exact hj (lo + (j - bit)) (by omega) (by omega) (by rw [e]; omega)
    simp only [this, ↓reduceIte]
  · by_cases later : ∃ q, lo + n ≤ q ∧ q < hi ∧ q % N = p % N
    · obtain ⟨q, q1, q2, q3⟩ := later
      rw [← q3, rest.hit q q1 q2, q3, hv1]
      split_ifs <;> simp only [walkBit_idem]
    · have early : p < lo + n := by
        by_contra hp
        exact later ⟨p, by omega, h2, rfl⟩
      rw [rest.same (p % N) (fun q q1 q2 hq => later ⟨q, q1, q2, hq⟩)]
      exact block p h1 early
  · obtain ⟨hv, hall⟩ := first h0
    rw [rest.test h0, hall, hv]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      exact ⟨ha, fun p h1 h2 => if hp : p < lo + n then hb p h1 hp else hc p (by omega) h2⟩
    · rintro ⟨ha, hb⟩
      exact ⟨⟨ha, fun p h1 h2 => hb p h1 (by omega)⟩, fun p h1 h2 => hb p (by omega) h2⟩

/-! ## The loop -/

set_option maxHeartbeats 2000000 in
/-- `Scoreboard::walk`'s loop from position `at'`: it returns normally, the
count stays the number of set bits, and the bitmap is `Walked` over
`[at', right)`. -/
theorem walk_loop_spec (W : Nat) (hW : 0 < W) (op : U8) (hop : op.val ≤ 2)
    (words right : U64) (hwords : words.val = W) :
    ∀ (d : Nat) (v : alloc.vec.Vec U64) (i : U64) (all : Bool) (at' : U64),
      right.val - at'.val = d → v.val.length = W → i.val = setBits v.val (64 * W) →
      (op.val = 1 → i.val + (right.val - at'.val) < 2 ^ 64) →
      ∃ all' v' i', send.Scoreboard.walk_loop v i right op words all at' = ok (all', v', i') ∧
        v'.val.length = W ∧ i'.val = setBits v'.val (64 * W) ∧
        (op.val = 0 → v' = v ∧ i' = i) ∧ Walked (64 * W) op.val v.val at'.val right.val all all' v'.val := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro v i all at' hd hl hi room
  unfold send.Scoreboard.walk_loop
  by_cases hlt : at' < right
  swap
  · have hle : right.val ≤ at'.val := by have : ¬ at'.val < right.val := hlt; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨all, v, i, rfl, hl, hi, fun _ => ⟨rfl, rfl⟩, walked_empty _ _ _ _ _ hle all⟩
  have hltv : at'.val < right.val := hlt
  have vmax : v.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨q, hq, hqv⟩ := TableProofs.ok_of_spec (U64.div_spec at' (y := 64#u64) (by simp))
  rw [show (64#u64 : U64).val = 64 from rfl] at hqv
  obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
    (U64.rem_spec q (y := words) (by rw [hwords]; omega))
  rw [hwords] at hi1v
  have word_lt : i1.val < W := by rw [hi1v]; exact Nat.mod_lt _ hW
  have wordv : (UScalar.cast .Usize i1).val = i1.val := narrow i1 (by omega)
  obtain ⟨offset, hoff, hoffv⟩ := TableProofs.ok_of_spec (U64.rem_spec at' (y := 64#u64) (by simp))
  rw [show (64#u64 : U64).val = 64 from rfl] at hoffv
  have off_lt : offset.val < 64 := by rw [hoffv]; exact Nat.mod_lt _ (by norm_num)
  -- Position `at'` is bit `at' mod 64 W`, word `(at' / 64) mod W`, offset `at' mod 64`.
  obtain ⟨bit, bit_eq⟩ : ∃ bit : Nat, bit = 64 * i1.val + offset.val := ⟨_, rfl⟩
  have hbitv : bit = at'.val % (64 * W) := by
    rw [bit_eq, hi1v, hqv, hoffv, Nat.mod_mul]; ring
  obtain ⟨room', hroom, hroomv, _⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := 64#u64) (y := offset) (by simp; omega))
  obtain ⟨i2, hi2, hi2v, _⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := right) (y := at') (by omega))
  obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec (min64_spec room' i2)
  rw [hroomv, hi2v, show (64#u64 : U64).val = 64 from rfl] at hnv
  have n_pos : 0 < n.val := by omega
  have fits : offset.val + n.val ≤ 64 := by omega
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (mask_spec offset n off_lt fits)
  have hidx : (UScalar.cast .Usize i1).val < v.length := by
    rw [wordv]; show i1.val < v.val.length; omega
  obtain ⟨old, hold, holdv⟩ := TableProofs.ok_of_spec
    (alloc.vec.Vec.index_usize_spec v (UScalar.cast .Usize i1) hidx)
  have og : v.val.getD i1.val 0#u64 = old := by
    rw [holdv, getD_eq _ _ _ (by rw [hl]; exact word_lt)]
    simp only [wordv]
  obtain ⟨at1, hat1, hat1v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := at') (y := n) (by have := u64_le_max right; omega))
  have slots : ∀ k, k < n.val → (at'.val + k) % (64 * W) = bit + k := by
    intro k hk
    rw [hbitv]; exact mod_add_small _ _ _ (by rw [← hbitv]; omega)
  -- The block's bits in the old word.
  have oldBit : ∀ k, k < n.val → bitOf v.val (bit + k) = old.val.testBit (offset.val + k) := by
    intro k hk
    unfold bitOf
    rw [show (bit + k) / 64 = i1.val by omega, show (bit + k) % 64 = offset.val + k by omega, og]
  have pm : popcount m.val = n.val := popcount_mask m.val offset.val n.val fits hmv
  have rest := fun (v1 : alloc.vec.Vec U64) (i4 : U64) (all1 : Bool) (hl1 : v1.val.length = W)
      (hi4 : i4.val = setBits v1.val (64 * W))
      (room1 : op.val = 1 → i4.val + (right.val - at1.val) < 2 ^ 64) =>
    ih (right.val - at1.val) (by omega) v1 i4 all1 at1 rfl hl1 hi4 room1
  have e0 : (0#u8 : U8).val = 0 := rfl
  have e1 : (1#u8 : U8).val = 1 := rfl
  have e2 : (2#u8 : U8).val = 2 := rfl
  rcases (show op.val = 0 ∨ op.val = 1 ∨ op.val = 2 by omega) with h | h | h
  · -- op 0: test only.
    have h0 : op = 0#u8 := UScalar.eq_of_val_eq (by rw [h, e0])
    have h1 : ¬ op = 1#u8 := fun h' => by rw [h', e1] at h; omega
    have h2 : ¬ op = 2#u8 := fun h' => by rw [h', e2] at h; omega
    by_cases heq : old &&& m = m
    · obtain ⟨all', v', i', hloop, hl', hi', same, wk⟩ := rest v i all hl hi (fun h' => by omega)
      refine ⟨all', v', i', ?_, hl', hi', fun _ => same h, ?_⟩
      · simp only [hq, hi1, hoff, hroom, hi2, hn, hm, alloc.vec.Vec.index_slice_index, hold, lift, hlt,
          bind_ok, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h1, h2, hat1]
        exact hloop
      · rw [hat1v] at wk
        refine walked_step _ _ v.val v.val v'.val at'.val n.val right.val bit all all all'
          (by omega) slots (fun j => by rw [h]; simp [walkBit]) wk (fun _ => ⟨rfl, ?_⟩)
        constructor
        · intro ha
          refine ⟨ha, fun p h1 h2 => ?_⟩
          have e := slots (p - at'.val) (by omega)
          rw [show at'.val + (p - at'.val) = p by omega] at e
          rw [e, oldBit _ (by omega)]
          have := congrArg (fun x : U64 => x.val.testBit (offset.val + (p - at'.val))) heq
          simp only [UScalar.val_and, Nat.testBit_and, hmv] at this
          simpa [show offset.val ≤ offset.val + (p - at'.val) ∧
            offset.val + (p - at'.val) < offset.val + n.val by omega] using this
        · exact fun hb => hb.1
    · -- An unmarked position: the test answers false at once.
      have hne : (old &&& m != m) = true := bne_iff_ne.mpr heq
      refine ⟨false, v, i, ?_, hl, hi, fun _ => ⟨rfl, rfl⟩, ?_⟩
      · simp only [hq, hi1, hoff, hroom, hi2, hn, hm, alloc.vec.Vec.index_slice_index, hold, lift, hlt,
          bind_ok, hne, ↓reduceIte, h0]
      · obtain ⟨k, hk⟩ : ∃ k, (old &&& m).val.testBit k ≠ m.val.testBit k := by
          by_contra hall
          exact heq (UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun k =>
            Classical.byContradiction fun hk => hall ⟨k, hk⟩))
        rw [UScalar.val_and, Nat.testBit_and] at hk
        have hmk : m.val.testBit k = true := by
          cases hb : m.val.testBit k
          · rw [hb] at hk; simp at hk
          · rfl
        have hin := hmv k
        rw [hmk] at hin hk
        have hk' : old.val.testBit k = false := by simpa using hk
        have kin : offset.val ≤ k ∧ k < offset.val + n.val := by simpa using hin.symm
        refine ⟨fun _ _ => rfl, fun p _ _ => by rw [h]; simp [walkBit], fun _ => ?_⟩
        simp only [Bool.false_eq_true, false_iff, not_and]
        intro _ hall
        have e := slots (k - offset.val) (by omega)
        have := hall (at'.val + (k - offset.val)) (by omega) (by omega)
        rw [e, oldBit _ (by omega), show offset.val + (k - offset.val) = k by omega, hk'] at this
        exact absurd this (by simp)
  · -- op 1: set the block.
    have h1 : op = 1#u8 := UScalar.eq_of_val_eq (by rw [h, e1])
    have h0 : ¬ op = 0#u8 := fun h' => by rw [h', e0] at h; omega
    obtain ⟨c, hc, hcv⟩ := TableProofs.ok_of_spec (ones_spec (old &&& m))
    rw [UScalar.val_and] at hcv
    have cle : c.val ≤ n.val := by rw [hcv, ← pm]; exact popcount_and_le_right _ _
    obtain ⟨i7, hi7, hi7v, _⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := n) (y := c) cle)
    have hset := setBits_set v.val W i1.val word_lt (by omega) (old ||| m)
    rw [og, UScalar.val_or] at hset
    have por := popcount_or_and old.val m.val
    have sle := setBits_le (v.val.set i1.val (old ||| m)) (64 * W)
    obtain ⟨i8, hi8, hi8v⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := i) (y := i7) (by apply le_max_of_lt; have := room h; rw [hi7v]; omega))
    obtain ⟨⟨xm, back⟩, hxm, hxm1, hback⟩ : ∃ p,
        alloc.vec.Vec.index_mut_usize v (UScalar.cast .Usize i1) = ok p ∧
          p.1 = old ∧ p.2 = v.set (UScalar.cast .Usize i1) := by
      obtain ⟨p, hp, e1', e2'⟩ := TableProofs.ok_of_spec
        (alloc.vec.Vec.index_mut_usize_spec v (UScalar.cast .Usize i1) hidx)
      exact ⟨p, hp, by rw [e1', ← holdv], e2'⟩
    simp only at hxm1 hback
    subst hxm1 hback
    have v1val : (v.set (UScalar.cast .Usize i1) (xm ||| m)).val = v.val.set i1.val (xm ||| m) := by
      rw [alloc.vec.Vec.set_val_eq, wordv]
    have hl1 : (v.set (UScalar.cast .Usize i1) (xm ||| m)).val.length = W := by
      rw [v1val, List.length_set, hl]
    have hi8' : i8.val = setBits (v.set (UScalar.cast .Usize i1) (xm ||| m)).val (64 * W) := by
      rw [v1val, hi8v, hi, hi7v, hcv]; omega
    have hv1 : ∀ j, bitOf (v.set (UScalar.cast .Usize i1) (xm ||| m)).val j =
        if bit ≤ j ∧ j < bit + n.val then walkBit op.val (bitOf v.val j) else bitOf v.val j := by
      intro j
      rw [v1val]
      refine bitOf_set_word v.val i1.val offset.val n.val bit bit_eq fits (by omega) op.val _
        (fun k => ?_) j
      rw [og, UScalar.val_or, Nat.testBit_or, hmv, h]
      by_cases hk : offset.val ≤ k ∧ k < offset.val + n.val <;> simp [hk, walkBit]
    have finish : ∀ all1 : Bool, ∃ all' v' i',
        send.Scoreboard.walk_loop (v.set (UScalar.cast .Usize i1) (xm ||| m)) i8 right op words all1
          at1 = ok (all', v', i') ∧ v'.val.length = W ∧ i'.val = setBits v'.val (64 * W) ∧
          (op.val = 0 → v' = v ∧ i' = i) ∧ Walked (64 * W) op.val v.val at'.val right.val all all' v'.val := by
      intro all1
      obtain ⟨all', v', i', hloop, hl', hi', -, wk⟩ := rest _ i8 all1 hl1 hi8'
        (fun _ => by have := room h; rw [hi8v, hi7v, hat1v]; omega)
      rw [hat1v] at wk
      exact ⟨all', v', i', hloop, hl', hi', fun h0' => absurd (UScalar.eq_of_val_eq (by rw [h0', e0])) h0,
        walked_step _ _ v.val _ v'.val at'.val n.val right.val bit all all1 all' (by omega) slots
          hv1 wk (fun h0' => absurd (UScalar.eq_of_val_eq (by rw [h0', e0])) h0)⟩
    by_cases heq : xm &&& m = m
    · have hbne : (xm &&& m != m) = false := by rw [heq]; exact bne_self_eq_false m
      obtain ⟨all', v', i', hloop, rest'⟩ := finish all
      refine ⟨all', v', i', ?_, rest'⟩
      simp only [hq, hi1, hoff, hroom, hi2, hn, hm, alloc.vec.Vec.index_slice_index, hold, lift, hlt,
        bind_ok, hbne, Bool.false_eq_true, ↓reduceIte, h1, hc, hi7, hi8,
        alloc.vec.Vec.index_mut_slice_index, hxm, hat1]
      simpa [h1] using hloop
    · have hne : (xm &&& m != m) = true := bne_iff_ne.mpr heq
      obtain ⟨all', v', i', hloop, rest'⟩ := finish false
      refine ⟨all', v', i', ?_, rest'⟩
      simp only [hq, hi1, hoff, hroom, hi2, hn, hm, alloc.vec.Vec.index_slice_index, hold, lift, hlt,
        bind_ok, hne, ↓reduceIte, h1, hc, hi7, hi8, alloc.vec.Vec.index_mut_slice_index, hxm,
        hat1]
      simpa [h1] using hloop
  · -- op 2: clear the block.
    have h2 : op = 2#u8 := UScalar.eq_of_val_eq (by rw [h, e2])
    have h0 : ¬ op = 0#u8 := fun h' => by rw [h', e0] at h; omega
    have h1 : ¬ op = 1#u8 := fun h' => by rw [h', e1] at h; omega
    obtain ⟨c, hc, hcv⟩ := TableProofs.ok_of_spec (ones_spec (old &&& m))
    have pnot := popcount_andNot_and old m
    rw [UScalar.val_and] at hcv
    rw [UScalar.val_and (x := old) (y := m)] at pnot
    have cold : c.val ≤ popcount old.val := by rw [hcv]; exact popcount_and_le_left _ _
    have ple := popcount_le_setBits v.val W i1.val word_lt
    rw [og] at ple
    obtain ⟨i7, hi7, hi7v, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := i) (y := c) (by rw [hi]; omega))
    obtain ⟨nm, hnm, hnmv⟩ : ∃ nm, lift (~~~m) = ok nm ∧ nm = ~~~m := ⟨_, rfl, rfl⟩
    have hset := setBits_set v.val W i1.val word_lt (by omega) (old &&& ~~~m)
    rw [og] at hset
    obtain ⟨⟨xm, back⟩, hxm, hxm1, hback⟩ : ∃ p,
        alloc.vec.Vec.index_mut_usize v (UScalar.cast .Usize i1) = ok p ∧
          p.1 = old ∧ p.2 = v.set (UScalar.cast .Usize i1) := by
      obtain ⟨p, hp, e1', e2'⟩ := TableProofs.ok_of_spec
        (alloc.vec.Vec.index_mut_usize_spec v (UScalar.cast .Usize i1) hidx)
      exact ⟨p, hp, by rw [e1', ← holdv], e2'⟩
    simp only at hxm1 hback
    subst hxm1 hback
    have v1val : (v.set (UScalar.cast .Usize i1) (xm &&& ~~~m)).val =
        v.val.set i1.val (xm &&& ~~~m) := by
      rw [alloc.vec.Vec.set_val_eq, wordv]
    have hl1 : (v.set (UScalar.cast .Usize i1) (xm &&& ~~~m)).val.length = W := by
      rw [v1val, List.length_set, hl]
    have hi7' : i7.val = setBits (v.set (UScalar.cast .Usize i1) (xm &&& ~~~m)).val (64 * W) := by
      rw [v1val, hi7v, hi, hcv]; omega
    have hv1 : ∀ j, bitOf (v.set (UScalar.cast .Usize i1) (xm &&& ~~~m)).val j =
        if bit ≤ j ∧ j < bit + n.val then walkBit op.val (bitOf v.val j) else bitOf v.val j := by
      intro j
      rw [v1val]
      refine bitOf_set_word v.val i1.val offset.val n.val bit bit_eq fits (by omega) op.val _
        (fun k => ?_) j
      rw [og, UScalar.val_and, Nat.testBit_and, not_val, h]
      by_cases hk64 : k < 64
      · rw [Nat.testBit_two_pow_sub_succ (u64_lt m), hmv]
        by_cases hk : offset.val ≤ k ∧ k < offset.val + n.val <;> simp [hk, hk64, walkBit]
      · have hz : xm.val.testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (u64_lt xm) (Nat.pow_le_pow_right (by norm_num)
            (by omega : 64 ≤ k)))
        have hk : ¬ (offset.val ≤ k ∧ k < offset.val + n.val) := by omega
        simp [hz, hk]
    have finish : ∀ all1 : Bool, ∃ all' v' i',
        send.Scoreboard.walk_loop (v.set (UScalar.cast .Usize i1) (xm &&& ~~~m)) i7 right op words
          all1 at1 = ok (all', v', i') ∧ v'.val.length = W ∧ i'.val = setBits v'.val (64 * W) ∧
          (op.val = 0 → v' = v ∧ i' = i) ∧ Walked (64 * W) op.val v.val at'.val right.val all all' v'.val := by
      intro all1
      obtain ⟨all', v', i', hloop, hl', hi', -, wk⟩ := rest _ i7 all1 hl1 hi7' (fun h' => by omega)
      rw [hat1v] at wk
      exact ⟨all', v', i', hloop, hl', hi', fun h0' => absurd (UScalar.eq_of_val_eq (by rw [h0', e0])) h0,
        walked_step _ _ v.val _ v'.val at'.val n.val right.val bit all all1 all' (by omega) slots
          hv1 wk (fun h0' => absurd (UScalar.eq_of_val_eq (by rw [h0', e0])) h0)⟩
    by_cases heq : xm &&& m = m
    · have hbne : (xm &&& m != m) = false := by rw [heq]; exact bne_self_eq_false m
      obtain ⟨all', v', i', hloop, rest'⟩ := finish all
      refine ⟨all', v', i', ?_, rest'⟩
      simp only [hq, hi1, hoff, hroom, hi2, hn, hm, alloc.vec.Vec.index_slice_index, hold, lift, hlt,
        bind_ok, hbne, Bool.false_eq_true, ↓reduceIte, h2, hc, hi7,
        alloc.vec.Vec.index_mut_slice_index, hxm, hat1]
      simpa [h2] using hloop
    · have hne : (xm &&& m != m) = true := bne_iff_ne.mpr heq
      obtain ⟨all', v', i', hloop, rest'⟩ := finish false
      refine ⟨all', v', i', ?_, rest'⟩
      simp only [hq, hi1, hoff, hroom, hi2, hn, hm, alloc.vec.Vec.index_slice_index, hold, lift, hlt,
        bind_ok, hne, ↓reduceIte, h2, hc, hi7, alloc.vec.Vec.index_mut_slice_index, hxm,
        hat1]
      simpa [h2] using hloop

/-! ## `walk`, `covers`, `add`, `remove` -/

/-- The scoreboard's own facts: one word per 64 positions, and the count of
set bits. -/
structure BoardOk {W : Usize} (b : send.Scoreboard W) : Prop where
  words : b.words.val.length = W.val
  some : 0 < W.val
  count : b.count.val = setBits b.words.val (64 * W.val)

/-- `Scoreboard::walk` from `left`. With nothing marked and an op that does
not set, it answers at once (nothing to clear, and only an empty range is
covered); otherwise it runs its loop. Setting needs the count plus the
range's length to fit in a word, since the count grows by at most that. -/
theorem walk_spec {W : Usize} (b : send.Scoreboard W) (ok' : BoardOk b) (left right : U64) (op : U8)
    (hop : op.val ≤ 2) (room : op.val = 1 → b.count.val + (right.val - left.val) < 2 ^ 64) :
    ∃ all' b', send.Scoreboard.walk b left right op = ok (all', b') ∧ BoardOk b' ∧
      (op.val = 0 → b' = b) ∧
      Walked (64 * W.val) op.val b.words.val left.val right.val true all' b'.words.val := by
  have e1 : (1#u8 : U8).val = 1 := rfl
  unfold send.Scoreboard.walk
  by_cases early : b.count = 0#u64 ∧ ¬ op = 1#u8
  · obtain ⟨hc0, h1⟩ := early
    have cond : ((b.count = 0#u64) && (op != 1#u8)) = true := by simp [hc0, h1]
    simp only [cond, ↓reduceIte]
    have zero : setBits b.words.val (64 * W.val) = 0 := by rw [← ok'.count, hc0]; rfl
    have off := bit_of_zero b.words.val W.val ok'.words zero
    refine ⟨decide (left ≥ right), b, rfl, ok', fun _ => rfl, fun _ _ => rfl, fun p _ _ => ?_,
      fun _ => ?_⟩
    · rw [off]
      have : op.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h, e1]))
      unfold walkBit; split_ifs <;> simp_all
    · simp only [off, Bool.false_eq_true, true_and, decide_eq_true_eq]
      constructor
      · intro h p h1 h2; exact absurd (show right.val ≤ left.val from h) (by omega)
      · intro h
        show right.val ≤ left.val
        by_contra hlt
        exact h left.val le_rfl (by omega)
  · have cond : ((b.count = 0#u64) && (op != 1#u8)) = false := by
      by_cases hc0 : b.count = 0#u64
      · have h1 : op = 1#u8 := by by_contra h1; exact early ⟨hc0, h1⟩
        simp [h1]
      · simp [hc0]
    simp only [cond, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    have hWv : (UScalar.cast .U64 W).val = W.val := wide W
    obtain ⟨all', v', i', hloop, hl', hi', same, wk⟩ :=
      walk_loop_spec W.val ok'.some op hop (UScalar.cast .U64 W) right hWv _ b.words b.count true left
        rfl ok'.words ok'.count room
    refine ⟨all', { words := v', count := i' }, ?_, ⟨hl', ok'.some, hi'⟩, fun h0 => ?_, wk⟩
    · simp only [hloop, bind_ok]; rfl
    · obtain ⟨e1', e2'⟩ := same h0
      rw [e1', e2']

/-- `Scoreboard::covers` (RFC 6675 section 3, whether a block is already
on the scoreboard): every position of `[left, right)` is marked. The
scoreboard is unchanged. -/
theorem covers_spec {W : Usize} (b : send.Scoreboard W) (ok' : BoardOk b) (left right : U64) :
    ∃ r, send.Scoreboard.covers b left right = ok (r, b) ∧
      (r = true ↔ ∀ p, left.val ≤ p → p < right.val → bitOf b.words.val (p % (64 * W.val)) = true) := by
  obtain ⟨all', b', h, -, same, wk⟩ := walk_spec b ok' left right 0#u8 (by decide) (fun h => absurd h (by decide))
  have e : b' = b := same rfl
  subst e
  refine ⟨all', by unfold send.Scoreboard.covers; exact h, ?_⟩
  rw [wk.test rfl]
  simp

/-- `Scoreboard::add` (RFC 6675 section 3, recording a SACK block): every
position of `[left, right)` becomes marked, every other slot keeps its bit. -/
theorem add_spec {W : Usize} (b : send.Scoreboard W) (ok' : BoardOk b) (left right : U64)
    (room : b.count.val + (right.val - left.val) < 2 ^ 64) :
    ∃ b', send.Scoreboard.add b left right = ok b' ∧ BoardOk b' ∧
      (∀ j, (∀ p, left.val ≤ p → p < right.val → p % (64 * W.val) ≠ j) →
        bitOf b'.words.val j = bitOf b.words.val j) ∧
      (∀ p, left.val ≤ p → p < right.val → bitOf b'.words.val (p % (64 * W.val)) = true) := by
  obtain ⟨all', b', h, ok1, -, wk⟩ := walk_spec b ok' left right 1#u8 (by decide) (fun _ => room)
  refine ⟨b', by unfold send.Scoreboard.add; simp only [h, bind_ok]; rfl, ok1, wk.same, fun p h1 h2 => ?_⟩
  rw [wk.hit p h1 h2]; rfl

/-- `Scoreboard::remove` (RFC 6675 section 3, the cumulative ACK takes the
range off the scoreboard): every position of `[left, right)` becomes
unmarked, every other slot keeps its bit. -/
theorem remove_spec {W : Usize} (b : send.Scoreboard W) (ok' : BoardOk b) (left right : U64) :
    ∃ b', send.Scoreboard.remove b left right = ok b' ∧ BoardOk b' ∧
      (∀ j, (∀ p, left.val ≤ p → p < right.val → p % (64 * W.val) ≠ j) →
        bitOf b'.words.val j = bitOf b.words.val j) ∧
      (∀ p, left.val ≤ p → p < right.val → bitOf b'.words.val (p % (64 * W.val)) = false) := by
  obtain ⟨all', b', h, ok1, -, wk⟩ := walk_spec b ok' left right 2#u8 (by decide) (fun h => absurd h (by decide))
  refine ⟨b', by unfold send.Scoreboard.remove; simp only [h, bind_ok]; rfl, ok1, wk.same,
    fun p h1 h2 => ?_⟩
  rw [wk.hit p h1 h2]; rfl

#print axioms walk_loop_spec
#print axioms walk_spec
#print axioms covers_spec
#print axioms add_spec
#print axioms remove_spec

end TcpEngineRefines
