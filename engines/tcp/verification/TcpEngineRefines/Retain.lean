import TcpEngineRefines.Drain

/-! # `retain`: the only operation that sets held bits

`receive::Window::retain` (RFC 9293 section 3.10.7.4, the bitmap step behind
`TcpSpec.retainText`; the statement against it comes with the receive path) keeps the octets of a segment at the positions
`[low, high)`, each unless that position is already held (the first copy
stays), the first `budget` new positions in order. `retain_spec` says it
returns normally, keeps `Shape` and `RunsExact`, sets exactly those bits and
writes exactly those octets, and changes nothing else.

The pieces: `lowest_spec` (the lowest `k` set bits of a word), the word
loop of `set_bits`, and the per-bit copy loop.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-! ## `lowest` -/

/-- How many of the bits of `x` below bit `i` are set. -/
def belowBits (x i : Nat) : Nat := ∑ j ∈ Finset.range i, (x.testBit j).toNat

theorem belowBits_succ (x i : Nat) : belowBits x (i + 1) = belowBits x i + (x.testBit i).toNat := by
  unfold belowBits; rw [Finset.sum_range_succ]

theorem belowBits_mono (x i j : Nat) (h : i ≤ j) : belowBits x i ≤ belowBits x j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ j ih =>
    by_cases hij : i = j + 1
    · subst hij; exact le_rfl
    · rw [belowBits_succ]; have := ih (by omega); omega

/-- Below a set bit with more than `c` set bits under it there is a set
bit with exactly `c` under it. -/
theorem belowBits_hit (x c : Nat) :
    ∀ i, c < belowBits x i → ∃ j, j < i ∧ x.testBit j = true ∧ belowBits x j = c := by
  intro i
  induction i with
  | zero => intro h; simp [belowBits] at h
  | succ i ih =>
    intro h
    rw [belowBits_succ] at h
    by_cases hc : c < belowBits x i
    · obtain ⟨j, hj, hx, hb⟩ := ih hc
      exact ⟨j, by omega, hx, hb⟩
    · cases hb : x.testBit i
      · rw [hb] at h; simp at h; omega
      · rw [hb] at h; simp at h
        exact ⟨i, by omega, hb, by omega⟩

/-- `r &&& (2^64 - r)` keeps only the lowest set bit of `r`. -/
theorem isolate_lowest (r : Nat) (r64 : r < 2 ^ 64) (k : Nat) (hk : r.testBit k = true)
    (low : ∀ j, j < k → r.testBit j = false) (i : Nat) :
    (r &&& (2 ^ 64 - r)).testBit i = decide (i = k) := by
  have k64 : k < 64 := by
    by_contra h
    have : r.testBit k = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le r64 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hk] at this; simp at this
  have hmod : r % 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hj : j < k
    · simp [hj, low j hj]
    · simp [hj]
  have div : r / 2 ^ k % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hk
    simpa using hk
  set q := r / 2 ^ (k + 1) with hq
  have split : r = 2 ^ k * (2 * q + 1) := by
    have m : r % 2 ^ (k + 1) = 2 ^ k := by
      rw [Nat.pow_succ, Nat.mod_mul, hmod, div]; simp
    have := Nat.div_add_mod r (2 ^ (k + 1))
    rw [m, Nat.pow_succ] at this
    rw [hq, Nat.pow_succ]
    nlinarith [this]
  have qlt : q < 2 ^ (63 - k) := by
    have h2 : 2 ^ 64 = 2 ^ k * (2 * 2 ^ (63 - k)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    have : 2 ^ k * (2 * q + 1) < 2 ^ k * (2 * 2 ^ (63 - k)) := by rw [← split, ← h2]; exact r64
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  set q' := 2 ^ (63 - k) - 1 - q with hq'
  have neg : 2 ^ 64 - r = 2 ^ k * (2 * q' + 1) := by
    have h2 : 2 ^ 64 = 2 ^ k * (2 * 2 ^ (63 - k)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    rw [h2, split, ← Nat.mul_sub, hq']
    congr 1; omega
  have bitsOf : ∀ a i, (2 ^ k * (2 * a + 1)).testBit i =
      (decide (k ≤ i) && (i = k || a.testBit (i - k - 1))) := by
    intro a i
    rw [Nat.testBit_two_pow_mul]
    by_cases hki : k ≤ i
    · simp only [hki, decide_true, Bool.true_and]
      by_cases e : i = k
      · subst e; simp
      · obtain ⟨m, hm⟩ : ∃ m, i - k = m + 1 := ⟨i - k - 1, by omega⟩
        rw [hm, show 2 * a + 1 = 1 + 2 * a by ring, Nat.testBit_succ, Nat.add_mul_div_left _ _ (by norm_num)]
        simp [e]
    · simp [hki]
  rw [Nat.testBit_and, neg, split, bitsOf, bitsOf]
  by_cases hki : k ≤ i
  · by_cases e : i = k
    · simp [e]
    · simp only [hki, decide_true, Bool.true_and, e, decide_false, Bool.false_or]
      by_cases hj : i - k - 1 < 63 - k
      · rw [hq', show 2 ^ (63 - k) - 1 - q = 2 ^ (63 - k) - (q + 1) by omega, Nat.testBit_two_pow_sub_succ qlt]
        simp [hj]
      · have : q.testBit (i - k - 1) = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le qlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [this]
  · simp [hki]; omega

theorem lowest_loop_spec (x : U64) (k : U64) :
    ∀ (left : Nat) (out rest l : U64), l.val = left → left ≤ k.val →
      (∀ i, out.val.testBit i = (x.val.testBit i && decide (belowBits x.val i < k.val - left))) →
      (∀ i, rest.val.testBit i = (x.val.testBit i && decide (k.val - left ≤ belowBits x.val i))) →
      ∃ r, receive.lowest_loop out rest l = ok r ∧
        ∀ i, r.val.testBit i = (x.val.testBit i && decide (belowBits x.val i < k.val)) := by
  intro left
  induction left with
  | zero =>
    intro out rest l hl _ hout _
    unfold receive.lowest_loop
    have : ¬ (l > 0#u64) := by intro h; have : 0 < l.val := h; omega
    simp only [this, Bool.false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨out, rfl, fun i => by rw [hout i]; simp⟩
  | succ left ih =>
    intro out rest l hl hk hout hrest
    unfold receive.lowest_loop
    have lpos : l > 0#u64 := by show 0 < l.val; omega
    by_cases hr : rest = 0#u64
    · simp only [hr, bne_self_eq_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
      refine ⟨out, rfl, fun i => ?_⟩
      rw [hout i]
      have r0 := hrest i
      rw [hr] at r0
      simp only [show (0#u64 : U64).val = 0 from rfl, Nat.zero_testBit] at r0
      cases hx : x.val.testBit i
      · simp
      · rw [hx] at r0; simp at r0
        simp; omega
    · have rpos : rest.val ≠ 0 := by
        intro h; apply hr; apply UScalar.eq_of_val_eq; rw [h]; rfl
      have hne : (rest != 0#u64) = true := by simpa using hr
      simp only [lpos, hne, decide_true, Bool.and_self, ↓reduceIte, lift,
        bind_ok]
      have r64 : rest.val < 2 ^ 64 := by scalar_tac
      obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := ~~~rest) (y := 1#u64) (by rw [not_val]; scalar_tac))
      have i1v : i1.val = 2 ^ 64 - rest.val := by
        rw [hi1v, not_val, show (1#u64 : U64).val = 1 from rfl]; omega
      obtain ⟨l1, hl1, hl1v, _⟩ := TableProofs.ok_of_spec
        (U64.sub_spec (x := l) (y := 1#u64) (by simp; omega))
      -- The lowest set bit of `rest`.
      have ex : ∃ j, rest.val.testBit j = true := by
        by_contra none
        apply rpos
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.zero_testBit]
        cases h : rest.val.testBit j
        · rfl
        · exact absurd ⟨j, h⟩ none
      let m := Nat.find ex
      have hm : rest.val.testBit m = true := Nat.find_spec ex
      have hlow : ∀ j, j < m → rest.val.testBit j = false := fun j hj => by
        have := Nat.find_min ex hj; simpa using this
      have bitv : ∀ i, (rest &&& i1).val.testBit i = decide (i = m) := by
        intro i
        rw [UScalar.val_and, i1v]
        exact isolate_lowest rest.val r64 m hm hlow i
      -- That bit is the set bit of `x` with exactly `k - left - 1` below it.
      set c := k.val - (left + 1) with hc
      have hmx : x.val.testBit m = true ∧ belowBits x.val m = c := by
        have h1 := hrest m
        rw [hm] at h1
        simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at h1
        refine ⟨h1.1.symm ▸ rfl, ?_⟩
        by_contra hne
        obtain ⟨j, hj, hxj, hbj⟩ := belowBits_hit x.val c m (by omega)
        have := hrest j
        rw [hlow j hj, hxj, hbj] at this
        simp at this
      have bitx : ∀ i, decide (i = m) = (x.val.testBit i && decide (belowBits x.val i = c)) := by
        intro i
        by_cases e : i = m
        · subst e; simp [hmx.1, hmx.2]
        · simp only [e, decide_false]
          cases hx : x.val.testBit i
          · rfl
          · simp only [Bool.true_and]
            symm
            simp only [decide_eq_false_iff_not]
            intro hb
            rcases Nat.lt_or_gt_of_ne e with hlt | hgt
            · have := hrest i
              rw [hlow i hlt, hx, hb] at this; simp at this
            · have := belowBits_mono x.val (m + 1) i hgt
              rw [belowBits_succ, hmx.1, hmx.2] at this; simp at this; omega
      obtain ⟨r, hr', hrv⟩ := ih (out ||| (rest &&& i1)) (rest &&& ~~~(rest &&& i1)) l1
        (by rw [hl1v]; simp; omega) (by omega)
        (fun i => by
          rw [UScalar.val_or, Nat.testBit_or, hout i, bitv i, bitx i]
          have hkl : k.val - left = c + 1 := by omega
          rw [hkl]
          cases x.val.testBit i <;> simp
          rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
        (fun i => by
          rw [UScalar.val_and, Nat.testBit_and, hrest i, not_val,
            Nat.testBit_two_pow_sub_succ (by generalize rest &&& i1 = y; scalar_tac), bitv i, bitx i]
          by_cases i64 : i < 64
          · have hkl : k.val - left = c + 1 := by omega
            rw [hkl]
            cases x.val.testBit i <;> simp [i64]
            rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
              decide_eq_false_iff_not]; omega
          · have : x.val.testBit i = false := Nat.testBit_lt_two_pow
              (lt_of_lt_of_le (by scalar_tac : x.val < 2 ^ 64) (Nat.pow_le_pow_right (by norm_num) (by omega)))
            simp [this])
      exact ⟨r, by simp only [hi1, hl1, bind_ok, hr'], hrv⟩

/-- `lowest x k`: the set bits of `x` with fewer than `k` set bits below
them. -/
theorem lowest_spec (x k : U64) :
    ∃ r, receive.lowest x k = ok r ∧
      ∀ i, r.val.testBit i = (x.val.testBit i && decide (belowBits x.val i < k.val)) := by
  unfold receive.lowest
  exact lowest_loop_spec x k k.val 0#u64 x k rfl le_rfl
    (fun i => by simp)
    (fun i => by simp)

#print axioms lowest_spec

/-! ## Octet vectors -/

theorem vec_setSlice_val (v : alloc.vec.Vec U8) (i : Nat) (s : List U8) :
    (v.setSlice! i s).val = v.val.setSlice! i s := by
  simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val, Slice.setSlice!_val]

/-- A run of octets written into a vector. -/
theorem setSlice_getD (l s : List U8) (i j : Nat) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s).getD j 0#u8 =
      if i ≤ j ∧ j < i + s.length then s.getD (j - i) 0#u8 else l.getD j 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split
  · rename_i hj
    rw [List.setSlice!_getElem?_middle l s i j ⟨hj.1, by omega, by omega⟩]
  · rename_i hj
    rw [List.setSlice!_getElem?_same l s i j (by omega), List.getD_eq_getElem?_getD]

/-- An octet of a sub-slice. -/
theorem slice_getD (l : List U8) (a b k : Nat) (h : b ≤ l.length) (hk : a + k < b) :
    (l.slice a b).getD k 0#u8 = l.getD (a + k) 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_slice a b k l ⟨h, hk⟩]

/-- One octet written into a vector. -/
theorem set_getD (l : List U8) (i j : Nat) (x : U8) (h : i < l.length) :
    (l.set i x).getD j 0#u8 = if j = i then x else l.getD j 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split
  · rename_i e; subst e; rw [List.getElem?_set_self h]; rfl
  · rename_i e; rw [List.getElem?_set_ne (Ne.symm e)]

/-! ## `set_bits`'s per-bit copy -/

/-- Bit `i` of `x >>> s` and one. -/
theorem shift_and_one (x s : U64) (r : U64) (hr : r.val = x.val >>> s.val) :
    (r &&& 1#u64).val = (x.val.testBit s.val).toNat := by
  rw [UScalar.val_and, show (1#u64 : U64).val = 1 from rfl, Nat.and_one_is_mod, hr,
    Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ s.val) with h | h <;> simp [h]

theorem copy_bits_loop_spec (data : Slice U8) (slot offset n new : U64) («from» : Usize)
    (hfit : offset.val + n.val ≤ 64) (hd : «from».val + n.val ≤ data.length) :
    ∀ (d : Nat) (v : alloc.vec.Vec U8) (b : U64), n.val - b.val = d → b.val ≤ n.val →
      slot.val + n.val ≤ v.length →
      ∃ v', receive.Window.set_bits_loop0_loop0 v data slot offset n new «from» b = ok v' ∧
        v'.val.length = v.val.length ∧
        ∀ j, v'.val.getD j 0#u8 =
          if slot.val + b.val ≤ j ∧ j < slot.val + n.val ∧ new.val.testBit (offset.val + (j - slot.val))
          then data.val.getD («from».val + (j - slot.val)) 0#u8 else v.val.getD j 0#u8 := by
  intro d
  induction d with
  | zero =>
    intro v b hd' hb hv
    unfold receive.Window.set_bits_loop0_loop0
    have : ¬ b < n := by intro h; have : b.val < n.val := h; omega
    simp only [this, ↓reduceIte]
    refine ⟨v, rfl, rfl, fun j => ?_⟩
    split
    · omega
    · rfl
  | succ d ih =>
    intro v b hd' hb hv
    unfold receive.Window.set_bits_loop0_loop0
    have hlt : b < n := by show b.val < n.val; omega
    simp only [hlt, ↓reduceIte, lift, bind_ok]
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (U64.add_spec (x := offset) (y := b) (by scalar_tac))
    obtain ⟨i1, hi1, hi1v, _⟩ := TableProofs.ok_of_spec (U64.ShiftRight_spec new i (by scalar_tac))
    have hbit := shift_and_one new i i1 hi1v
    rw [hiv] at hbit
    obtain ⟨b1, hb1, hb1v⟩ := TableProofs.ok_of_spec (U64.add_spec (x := b) (y := 1#u64) (by scalar_tac))
    have b1v : b1.val = b.val + 1 := by rw [hb1v]; rfl
    by_cases hset : new.val.testBit (offset.val + b.val) = true
    · have e1 : (i1 &&& 1#u64) = 1#u64 := by
        apply UScalar.eq_of_val_eq; rw [hbit, hset]; rfl
      have vmax : v.length ≤ Usize.max := by scalar_tac
      have umax : Usize.max ≤ U64.max := by
        rcases Usize.bounds_eq with h | h <;> scalar_tac
      have bv : (UScalar.cast .Usize b).val = b.val := narrow b (by scalar_tac)
      obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := «from») (y := UScalar.cast .Usize b) (by rw [bv]; scalar_tac))
      have i4v : i4.val = «from».val + b.val := by rw [hi4v, bv]
      obtain ⟨i5, hi5, hi5v⟩ := TableProofs.ok_of_spec
        (Slice.index_usize_spec data i4 (by rw [i4v]; omega))
      have e5 : data.val.getD («from».val + b.val) 0#u8 = i5 := by
        have h4 : i4.val < data.val.length := by rw [i4v]; have : data.length = data.val.length := rfl; omega
        rw [List.getD_eq_getElem?_getD, ← i4v, List.getElem?_eq_getElem h4, Option.getD_some, hi5v]
      have hvv : slot.val + n.val ≤ v.val.length := hv
      obtain ⟨i6, hi6, hi6v⟩ := TableProofs.ok_of_spec
        (U64.add_spec (x := slot) (y := b) (by omega))
      have i7v : (UScalar.cast .Usize i6).val = slot.val + b.val := by
        rw [narrow i6 (by rw [hi6v]; omega), hi6v]
      obtain ⟨⟨px, back⟩, hp, _, hp2⟩ := TableProofs.ok_of_spec
        (alloc.vec.Vec.index_mut_usize_spec v (UScalar.cast .Usize i6) (by rw [i7v]; omega))
      subst hp2
      have setlen : (v.set (UScalar.cast .Usize i6) i5).val.length = v.val.length := by
        rw [alloc.vec.Vec.set_val_eq, List.length_set]
      obtain ⟨v', hv', hlen, hget⟩ := ih (v.set (UScalar.cast .Usize i6) i5) b1 (by omega) (by omega)
        (by show slot.val + n.val ≤ (v.set _ _).val.length; rw [setlen]; exact hv)
      refine ⟨v', ?_, by rw [hlen, setlen], fun j => ?_⟩
      · simp only [hi, hi1, e1, ↓reduceIte, alloc.vec.Vec.index_mut_slice_index, hi4, hi5, hi6, hp,
          bind_ok, hb1]
        simpa using hv'
      · rw [hget j, alloc.vec.Vec.set_val_eq, set_getD _ _ _ _ (by rw [i7v]; omega), i7v, b1v]
        by_cases hj : j = slot.val + b.val
        · subst hj
          have c1 : (slot.val + (b.val + 1) ≤ slot.val + b.val ∧ slot.val + b.val < slot.val + n.val ∧
              new.val.testBit (offset.val + b.val) = true) = False :=
            eq_false (fun h => by omega)
          have c2 : (slot.val + b.val ≤ slot.val + b.val ∧ slot.val + b.val < slot.val + n.val ∧
              new.val.testBit (offset.val + b.val) = true) = True :=
            eq_true ⟨le_rfl, by omega, hset⟩
          simp only [Nat.add_sub_cancel_left, c1, c2, ↓reduceIte, e5]
        · by_cases hr : slot.val + b.val ≤ j ∧ j < slot.val + n.val ∧
              new.val.testBit (offset.val + (j - slot.val)) = true
          · have c1 : slot.val + (b.val + 1) ≤ j ∧ j < slot.val + n.val ∧
                new.val.testBit (offset.val + (j - slot.val)) = true := ⟨by omega, hr.2.1, hr.2.2⟩
            simp only [c1, hr, and_self, ↓reduceIte]
          · have c1 : ¬ (slot.val + (b.val + 1) ≤ j ∧ j < slot.val + n.val ∧
                new.val.testBit (offset.val + (j - slot.val)) = true) :=
              fun h => hr ⟨by omega, h.2.1, h.2.2⟩
            simp only [c1, hr, hj, ↓reduceIte]
    · have e1 : ¬ (i1 &&& 1#u64) = 1#u64 := by
        intro h; have := congrArg UScalar.val h; rw [hbit] at this
        simp at hset; rw [hset] at this; simp at this
      obtain ⟨v', hv', hlen, hget⟩ := ih v b1 (by omega) (by omega) hv
      refine ⟨v', ?_, hlen, fun j => ?_⟩
      · simp only [hi, hi1, e1, ↓reduceIte, bind_ok, hb1, hv']
      · rw [hget j, b1v]
        by_cases hj : j = slot.val + b.val
        · subst hj
          have c1 : ¬ (slot.val + (b.val + 1) ≤ slot.val + b.val ∧ slot.val + b.val < slot.val + n.val ∧
              new.val.testBit (offset.val + (slot.val + b.val - slot.val)) = true) := fun h => by omega
          have c2 : ¬ (slot.val + b.val ≤ slot.val + b.val ∧ slot.val + b.val < slot.val + n.val ∧
              new.val.testBit (offset.val + (slot.val + b.val - slot.val)) = true) := fun h => by
            rw [Nat.add_sub_cancel_left] at h; exact hset h.2.2
          simp only [c1, c2, ↓reduceIte]
        · by_cases hr : slot.val + b.val ≤ j ∧ j < slot.val + n.val ∧
              new.val.testBit (offset.val + (j - slot.val)) = true
          · have c1 : slot.val + (b.val + 1) ≤ j ∧ j < slot.val + n.val ∧
                new.val.testBit (offset.val + (j - slot.val)) = true := ⟨by omega, hr.2.1, hr.2.2⟩
            simp only [c1, hr]
          · have c1 : ¬ (slot.val + (b.val + 1) ≤ j ∧ j < slot.val + n.val ∧
                new.val.testBit (offset.val + (j - slot.val)) = true) :=
              fun h => hr ⟨by omega, h.2.1, h.2.2⟩
            simp only [c1, hr, ↓reduceIte]


#print axioms copy_bits_loop_spec
/-! ## Choosing the new bits of one word -/

/-- The free places taken while fewer than `B - c` have been taken. -/
theorem capped_count (g : Nat → Bool) (c B : Nat) :
    ∀ n, ∑ k ∈ Finset.range n, (g k && decide (c + ∑ i ∈ Finset.range k, (g i).toNat < B)).toNat =
      min (∑ k ∈ Finset.range n, (g k).toNat) (B - c) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    cases g n
    · simp
    · by_cases hb : c + ∑ i ∈ Finset.range n, (g i).toNat < B
      · simp [hb]; omega
      · simp [hb]; omega

/-- The bits below `o + j` of a word whose bits are those of `[o, o + n)`
satisfying `P`. -/
theorem belowBits_window (z o n : Nat) (P : Nat → Bool)
    (hz : ∀ i, z.testBit i = (decide (o ≤ i ∧ i < o + n) && P i)) :
    ∀ j, j ≤ n → belowBits z (o + j) = ∑ k ∈ Finset.range j, (P (o + k)).toNat := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty]
    unfold belowBits
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hz i]; simp; omega
  | succ j ih =>
    intro hj
    rw [show o + (j + 1) = o + j + 1 by omega, belowBits_succ, ih (by omega), Finset.sum_range_succ,
      hz (o + j)]
    rw [show decide (o ≤ o + j ∧ o + j < o + n) = true by simp; omega, Bool.true_and]

theorem partial_le (g : Nat → Nat) (j n : Nat) (h : j ≤ n) :
    ∑ k ∈ Finset.range j, g k ≤ ∑ k ∈ Finset.range n, g k :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- `set_bits`' choice for one word: the free places of `[offset, offset +
n)` (clear in `x`), all of them if the budget left allows, else the
lowest `left`. A place is taken exactly when it is free and fewer than
`B` places were free before it, counting `c` from earlier words. -/
theorem choose_new (x m left count : U64) (offset n c B : Nat)
    (hm : ∀ i, m.val.testBit i = decide (offset ≤ i ∧ i < offset + n)) (fits : offset + n ≤ 64)
    (hc : count.val = popcount (m &&& ~~~x).val) (hleft : left.val = B - c) (lpos : 0 < left.val) :
    ∃ new count1 : U64,
      (if count > left then (do let new1 ← receive.lowest (m &&& ~~~x) left; ok (new1, left))
        else ok (m &&& ~~~x, count)) = ok (new, count1) ∧
      (∀ j, j < n → new.val.testBit (offset + j) = (!x.val.testBit (offset + j) &&
        decide (c + ∑ k ∈ Finset.range j, (!x.val.testBit (offset + k)).toNat < B))) ∧
      (∀ i, ¬ (offset ≤ i ∧ i < offset + n) → new.val.testBit i = false) ∧
      count1.val = ∑ k ∈ Finset.range n, (!x.val.testBit (offset + k) &&
        decide (c + ∑ i ∈ Finset.range k, (!x.val.testBit (offset + i)).toNat < B)).toNat ∧
      count1.val ≤ left.val ∧
      left.val - count1.val = B - (c + ∑ k ∈ Finset.range n, (!x.val.testBit (offset + k)).toNat) := by
  have fbits : ∀ i, (m &&& ~~~x).val.testBit i =
      (decide (offset ≤ i ∧ i < offset + n) && !x.val.testBit i) := by
    intro i
    rw [UScalar.val_and, Nat.testBit_and, hm, not_val, Nat.testBit_two_pow_sub_succ (by scalar_tac)]
    by_cases h : offset ≤ i ∧ i < offset + n
    · simp [h, show i < 64 by omega]
    · simp [h]
  have pc : count.val = ∑ k ∈ Finset.range n, (!x.val.testBit (offset + k)).toNat := by
    rw [hc]; exact popcount_window _ offset n (fun i => !x.val.testBit i) fits fbits
  have below := belowBits_window (m &&& ~~~x).val offset n (fun i => !x.val.testBit i) fbits
  have cap := capped_count (fun k => !x.val.testBit (offset + k)) c B n
  simp only at cap
  by_cases hgt : count > left
  · have hgt' : left.val < count.val := hgt
    obtain ⟨r, hr, hrv⟩ := lowest_spec (m &&& ~~~x) left
    refine ⟨r, left, by simp only [hgt, ↓reduceIte, hr, bind_ok], fun j hj => ?_, fun i hi => ?_,
      ?_, le_rfl, ?_⟩
    · rw [hrv, fbits, below j (by omega)]
      rw [show decide (offset ≤ offset + j ∧ offset + j < offset + n) = true by simp; omega, Bool.true_and]
      congr 1
      simp only [decide_eq_decide]
      omega
    · rw [hrv, fbits]; simp [hi]
    · rw [cap, Nat.min_def]; split <;> omega
    · omega
  · have hle : count.val ≤ left.val := by have : ¬ left.val < count.val := hgt; omega
    refine ⟨m &&& ~~~x, count, by simp only [hgt, ↓reduceIte], fun j hj => ?_, fun i hi => ?_,
      ?_, hle, ?_⟩
    · rw [fbits]
      rw [show decide (offset ≤ offset + j ∧ offset + j < offset + n) = true by simp; omega, Bool.true_and]
      cases hx : x.val.testBit (offset + j)
      · have := partial_le (fun k => (!x.val.testBit (offset + k)).toNat) (j + 1) n (by omega)
        rw [Finset.sum_range_succ] at this
        simp only [hx, Bool.not_false, Bool.toNat_true] at this
        simp; omega
      · simp
    · rw [fbits]; simp [hi]
    · rw [cap, Nat.min_def]; split <;> omega
    · omega

#print axioms choose_new
/-! ## The word loop of `set_bits` -/

/-- How many positions of `[a, b)` are free (not held). -/
def freeIn (n : Nat) (l : List U64) (a b : Nat) : Nat :=
  ∑ p ∈ Finset.Ico a b, (!bitOf l (p % n)).toNat

/-- Position `q` is newly held by `retain`: inside `[low, high)`, free,
and fewer than `budget` positions of `[low, q)` were free. -/
def NewPos (n : Nat) (l : List U64) (low high budget q : Nat) : Bool :=
  decide (low ≤ q ∧ q < high) && !bitOf l (q % n) && decide (freeIn n l low q < budget)

theorem freeIn_split (n : Nat) (l : List U64) (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) :
    freeIn n l a c = freeIn n l a b + freeIn n l b c := by
  unfold freeIn; rw [Finset.sum_Ico_consecutive _ h1 h2]

/-- `w` is `w0` after `set_bits` has treated the positions before `at'`. -/
structure SetSoFar {N WORDS : Usize} (w0 w : receive.Window N WORDS) (data : List U8)
    (dataAt low high budget at' : Nat) : Prop where
  start : w.start = w0.start
  ready : w.ready = w0.ready
  runs : w.runs = w0.runs
  len : w.held.val.length = w0.held.val.length
  blen : w.bytes.val.length = w0.bytes.val.length
  count : w.held_count.val = heldBits w
  bits : ∀ q, w0.start.val ≤ q → q < w0.start.val + N.val →
    bitOf w.held.val (q % N.val) =
      (bitOf w0.held.val (q % N.val) || (decide (q < at') && NewPos N.val w0.held.val low high budget q))
  bytes : ∀ q, w0.start.val ≤ q → q < w0.start.val + N.val →
    w.bytes.val.getD (q % N.val) 0#u8 =
      if (decide (q < at') && NewPos N.val w0.held.val low high budget q) = true
      then data.getD (q - dataAt) 0#u8 else w0.bytes.val.getD (q % N.val) 0#u8

/-- A position of the window lies in `[at', at' + n)` exactly when its slot
lies in `[at' % N, at' % N + n)`. -/
theorem slot_iff (N s0 at' n q : Nat) (_hN : 0 < N) (hq1 : s0 ≤ q) (hq2 : q < s0 + N)
    (ha1 : s0 ≤ at') (ha2 : at' + n ≤ s0 + N) (hfit : at' % N + n ≤ N) :
    (at' ≤ q ∧ q < at' + n) ↔ (at' % N ≤ q % N ∧ q % N < at' % N + n) := by
  constructor
  · intro h
    have := mod_add_small N at' (q - at') (by omega)
    rw [show at' + (q - at') = q by omega] at this
    omega
  · intro h
    have e : q % N = (at' + (q % N - at' % N)) % N := by
      rw [mod_add_small N at' _ (by omega)]; omega
    have := eq_of_mod_eq N s0 q (at' + (q % N - at' % N)) hq1 hq2 (by omega) (by omega) e
    omega

/-- One word of `set_bits`: the bits of `new` set in word `i1`, `count1`
added to the count, and the octets `bytes'` written; the treated positions
move from `at'` to `at' + n`. -/
theorem word_step {N WORDS : Usize} (w0 w : receive.Window N WORDS) (sh : Shape w0) (data : List U8)
    (dataAt low high budget at' n : Nat)
    (inv : SetSoFar w0 w data dataAt low high budget at')
    (hla : low ≤ at') (hah : at' + n ≤ high) (hlow : w0.start.val ≤ low)
    (hhigh : high ≤ w0.start.val + N.val) (hda : dataAt ≤ at')
    (i1 : Usize) (hi1 : i1.val = at' % N.val / 64) (hfit : at' % N.val % 64 + n ≤ 64)
    (x new count1 i12 : U64) (hx : w.held.val.getD i1.val 0#u64 = x)
    (hnew : ∀ j, j < n → new.val.testBit (at' % N.val % 64 + j) =
      NewPos N.val w0.held.val low high budget (at' + j))
    (hout : ∀ i, ¬ (at' % N.val % 64 ≤ i ∧ i < at' % N.val % 64 + n) → new.val.testBit i = false)
    (hc1 : count1.val = ∑ k ∈ Finset.range n, (NewPos N.val w0.held.val low high budget (at' + k)).toNat)
    (hi12 : i12.val = w.held_count.val + count1.val)
    (bytes' : alloc.vec.Vec U8) (hblen : bytes'.val.length = w.bytes.val.length)
    (hb : ∀ i, bytes'.val.getD i 0#u8 =
      if at' % N.val ≤ i ∧ i < at' % N.val + n ∧ new.val.testBit (at' % N.val % 64 + (i - at' % N.val))
      then data.getD (at' - dataAt + (i - at' % N.val)) 0#u8 else w.bytes.val.getD i 0#u8) :
    SetSoFar w0 { w with bytes := bytes', held := w.held.set i1 (x ||| new), held_count := i12 }
      data dataAt low high budget (at' + n) := by
  have hN := sh.words
  have hW := sh.some_words
  have hNpos : 0 < N.val := by omega
  have hl : w.held.val.length = WORDS.val := by rw [inv.len]; exact sh.held_len
  set slot := at' % N.val with hslot
  set offset := at' % N.val % 64 with hoffset
  have slot_lt : slot < N.val := Nat.mod_lt _ hNpos
  have word_lt : i1.val < WORDS.val := by omega
  have slot_eq : slot = 64 * i1.val + offset := by omega
  have slot_fit : slot + n ≤ N.val := by omega
  have s0a : w0.start.val ≤ at' := by omega
  -- Slots outside `[slot, slot + n)` keep their bits; inside, the new bits are added.
  have frame : ∀ s, ¬ (slot ≤ s ∧ s < slot + n) →
      bitOf (w.held.set i1 (x ||| new)).val s = bitOf w.held.val s := by
    intro s hs
    rw [alloc.vec.Vec.set_val_eq, bitOf_set _ _ _ _ (by rw [hl]; exact word_lt)]
    split
    · rename_i hw
      rw [UScalar.val_or, Nat.testBit_or, hout (s % 64) (by omega), Bool.or_false]
      unfold bitOf; rw [hw, hx]
    · rfl
  have inside : ∀ j, j < n → bitOf (w.held.set i1 (x ||| new)).val (slot + j) =
      (bitOf w.held.val (slot + j) || new.val.testBit (offset + j)) := by
    intro j hj
    rw [alloc.vec.Vec.set_val_eq, bitOf_set _ _ _ _ (by rw [hl]; exact word_lt),
      show (slot + j) / 64 = i1.val by omega]
    simp only [↓reduceIte]
    unfold bitOf
    rw [UScalar.val_or, Nat.testBit_or, show (slot + j) / 64 = i1.val by omega, hx,
      show (slot + j) % 64 = offset + j by omega]
  -- The bits of `w` at the positions being treated are those of `w0`.
  have old : ∀ j, j < n → bitOf w.held.val (slot + j) = bitOf w0.held.val (slot + j) := by
    intro j hj
    have e : (at' + j) % N.val = slot + j := mod_add_small N.val at' j (by omega)
    have := inv.bits (at' + j) (by omega) (by omega)
    rw [e] at this
    rw [this]
    simp
  have newfree : ∀ j, j < n → new.val.testBit (offset + j) = true →
      bitOf w.held.val (slot + j) = false := by
    intro j hj hnj
    rw [hnew j hj] at hnj
    unfold NewPos at hnj
    rw [mod_add_small N.val at' j (by omega)] at hnj
    rw [old j hj]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnj
    exact hnj.1.2
  refine ⟨inv.start, inv.ready, inv.runs, ?_, ?_, ?_, fun q q1 q2 => ?_, fun q q1 q2 => ?_⟩
  · show (w.held.set _ _).val.length = _
    rw [alloc.vec.Vec.set_val_eq, List.length_set, inv.len]
  · show bytes'.val.length = _; rw [hblen, inv.blen]
  · -- The count: the new bits were clear.
    show i12.val = ∑ s ∈ Finset.range N.val, (bitOf (w.held.set i1 (x ||| new)).val s).toNat
    rw [hi12, inv.count]
    unfold heldBits
    have split3 : ∀ f : Nat → Nat, ∑ s ∈ Finset.range N.val, f s =
        ∑ s ∈ Finset.Ico 0 slot, f s + ∑ s ∈ Finset.Ico slot (slot + n), f s +
          ∑ s ∈ Finset.Ico (slot + n) N.val, f s := fun f => by
      rw [Finset.sum_Ico_consecutive _ (Nat.zero_le slot) (by omega : slot ≤ slot + n),
        Finset.sum_Ico_consecutive _ (by omega : 0 ≤ slot + n) (by omega : slot + n ≤ N.val),
        Finset.range_eq_Ico]
    have e1 : ∑ s ∈ Finset.Ico 0 slot, (bitOf (w.held.set i1 (x ||| new)).val s).toNat =
        ∑ s ∈ Finset.Ico 0 slot, (bitOf w.held.val s).toNat :=
      Finset.sum_congr rfl (fun s hs => by rw [Finset.mem_Ico] at hs; rw [frame s (by omega)])
    have e3 : ∑ s ∈ Finset.Ico (slot + n) N.val, (bitOf (w.held.set i1 (x ||| new)).val s).toNat =
        ∑ s ∈ Finset.Ico (slot + n) N.val, (bitOf w.held.val s).toNat :=
      Finset.sum_congr rfl (fun s hs => by rw [Finset.mem_Ico] at hs; rw [frame s (by omega)])
    have e2 : ∑ s ∈ Finset.Ico slot (slot + n), (bitOf (w.held.set i1 (x ||| new)).val s).toNat =
        ∑ s ∈ Finset.Ico slot (slot + n), (bitOf w.held.val s).toNat + count1.val := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, hc1,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [inside j hj, ← hnew j hj]
      cases hnb : new.val.testBit (offset + j)
      · simp
      · rw [newfree j hj hnb]; simp
    rw [split3 (fun s => (bitOf w.held.val s).toNat),
      split3 (fun s => (bitOf (w.held.set i1 (x ||| new)).val s).toNat), e1, e2, e3]
    ring
  · -- The bits.
    show bitOf (w.held.set i1 (x ||| new)).val (q % N.val) = _
    by_cases hin : at' ≤ q ∧ q < at' + n
    · have qs : q % N.val = slot + (q - at') := by
        have := mod_add_small N.val at' (q - at') (by omega)
        rw [show at' + (q - at') = q by omega] at this
        exact this
      rw [qs, inside (q - at') (by omega), hnew (q - at') (by omega), old (q - at') (by omega),
        show at' + (q - at') = q by omega, ← qs]
      simp [show q < at' + n by omega]
    · have hs := (slot_iff N.val w0.start.val at' n q hNpos q1 q2 s0a (by omega) (by omega)).not.mp hin
      rw [frame (q % N.val) hs, inv.bits q q1 q2]
      congr 2
      simp only [decide_eq_decide]
      omega
  · -- The octets.
    show bytes'.val.getD (q % N.val) 0#u8 = _
    rw [hb]
    by_cases hin : at' ≤ q ∧ q < at' + n
    · have qs : q % N.val = slot + (q - at') := by
        have := mod_add_small N.val at' (q - at') (by omega)
        rw [show at' + (q - at') = q by omega] at this
        exact this
      have nq := hnew (q - at') (by omega)
      rw [show at' + (q - at') = q by omega] at nq
      rw [qs, show slot + (q - at') - slot = q - at' by omega, nq,
        show at' - dataAt + (q - at') = q - dataAt by omega]
      cases hnp : NewPos N.val w0.held.val low high budget q
      · simp only [Bool.false_eq_true, and_false, ↓reduceIte, Bool.and_false]
        rw [← qs, inv.bytes q q1 q2, hnp]
        simp
      · have c : slot ≤ slot + (q - at') ∧ slot + (q - at') < slot + n ∧ true = true :=
          ⟨by omega, by omega, rfl⟩
        simp only [c, and_self, ↓reduceIte, show q < at' + n by omega, decide_true, Bool.and_self]
    · have hs := (slot_iff N.val w0.start.val at' n q hNpos q1 q2 s0a (by omega) (by omega)).not.mp hin
      have c : ¬ (slot ≤ q % N.val ∧ q % N.val < slot + n ∧
          new.val.testBit (offset + (q % N.val - slot)) = true) := fun h => hs ⟨h.1, h.2.1⟩
      simp only [c, ↓reduceIte]
      rw [inv.bytes q q1 q2]
      have : decide (q < at') = decide (q < at' + n) := by simp only [decide_eq_decide]; omega
      rw [this]

#print axioms word_step
/-- Once the budget is spent, no later position is new. -/
theorem setSoFar_extend {N WORDS : Usize} (w0 w : receive.Window N WORDS) (data : List U8)
    (dataAt low high budget at' : Nat) (hla : low ≤ at') (hah : at' ≤ high)
    (spent : at' = high ∨ budget ≤ freeIn N.val w0.held.val low at')
    (inv : SetSoFar w0 w data dataAt low high budget at') :
    SetSoFar w0 w data dataAt low high budget high := by
  have same : ∀ q, (decide (q < at') && NewPos N.val w0.held.val low high budget q) =
      (decide (q < high) && NewPos N.val w0.held.val low high budget q) := by
    intro q
    rcases spent with e | sp
    · rw [e]
    · by_cases hq : q < at'
      · simp [hq, show q < high by omega]
      · cases hn : NewPos N.val w0.held.val low high budget q
        · simp
        · exfalso
          unfold NewPos at hn
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
          have := freeIn_split N.val w0.held.val low at' q hla (by omega)
          omega
  exact ⟨inv.start, inv.ready, inv.runs, inv.len, inv.blen, inv.count,
    fun q q1 q2 => by rw [inv.bits q q1 q2, same q],
    fun q q1 q2 => by rw [inv.bytes q q1 q2, same q]⟩

set_option maxHeartbeats 1000000 in
theorem set_bits_loop_spec {N WORDS : Usize} (w0 : receive.Window N WORDS) (sh : Shape w0)
    (data : Slice U8) (data_at high : U64) (low budget : Nat)
    (h1 : w0.start.val + w0.ready.val ≤ low) (h3 : high.val ≤ w0.start.val + N.val)
    (h4 : data_at.val ≤ low) (h5 : high.val - data_at.val ≤ data.length) :
    ∀ (d : Nat) (w : receive.Window N WORDS) (at' left : U64), high.val - at'.val = d →
      low ≤ at'.val → at'.val ≤ high.val →
      left.val = budget - freeIn N.val w0.held.val low at'.val →
      SetSoFar w0 w data.val data_at.val low high.val budget at'.val →
      ∃ w', receive.Window.set_bits_loop0 w data data_at high at' left = ok w' ∧
        SetSoFar w0 w' data.val data_at.val low high.val budget high.val := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro w at' left hd hla hah hleft inv
  have hN := sh.words
  have hW := sh.some_words
  have hNpos : 0 < N.val := by omega
  have hl : w.held.val.length = WORDS.val := by rw [inv.len]; exact sh.held_len
  have hl' : w.held.length = WORDS.val := hl
  have hbl : w.bytes.val.length = N.val := by rw [inv.blen]; exact sh.bytes_len
  have room := sh.room
  have hdl : data.length = data.val.length := rfl
  have umax : Usize.max ≤ U64.max := by rcases Usize.bounds_eq with h | h <;> scalar_tac
  have dmax : data.val.length ≤ Usize.max := by scalar_tac
  unfold receive.Window.set_bits_loop0
  by_cases hgo : at' < high ∧ left > 0#u64
  · obtain ⟨hlt, hpos⟩ := hgo
    have hltv : at'.val < high.val := hlt
    have hposv : 0 < left.val := hpos
    simp only [hlt, hpos, decide_true, Bool.and_self, ↓reduceIte, lift, bind_ok]
    have hNv : (UScalar.cast .U64 N).val = N.val := wide N
    obtain ⟨slot, hslot, hslotv⟩ := TableProofs.ok_of_spec
      (U64.rem_spec at' (y := UScalar.cast .U64 N) (by rw [hNv]; omega))
    rw [hNv] at hslotv
    have slot_lt : slot.val < N.val := by rw [hslotv]; exact Nat.mod_lt _ hNpos
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec (U64.div_spec slot (y := 64#u64) (by simp))
    rw [show (64#u64 : U64).val = 64 from rfl] at hi1v
    have word_lt : i1.val < WORDS.val := by rw [hi1v]; omega
    have wordv : (UScalar.cast .Usize i1).val = i1.val :=
      narrow i1 (by have := usize_le WORDS; have := WORDS.hBounds; scalar_tac)
    obtain ⟨offset, hoff, hoffv⟩ := TableProofs.ok_of_spec
      (U64.rem_spec slot (y := 64#u64) (by simp))
    rw [show (64#u64 : U64).val = 64 from rfl] at hoffv
    have off_lt : offset.val < 64 := by rw [hoffv]; exact Nat.mod_lt _ (by norm_num)
    obtain ⟨i2, hi2, hi2v, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := 64#u64) (y := offset) (by simp; omega))
    obtain ⟨i3, hi3, hi3v, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := high) (y := at') (by omega))
    obtain ⟨n, hn, hnv⟩ := TableProofs.ok_of_spec (min64_spec i2 i3)
    rw [hi2v, hi3v, show (64#u64 : U64).val = 64 from rfl] at hnv
    have n_pos : 0 < n.val := by omega
    obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (mask_spec offset n off_lt (by omega))
    have hidx : (UScalar.cast .Usize i1).val < w.held.length := by rw [wordv, hl']; exact word_lt
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
      (alloc.vec.Vec.index_usize_spec w.held (UScalar.cast .Usize i1) hidx)
    obtain ⟨count, hcount, hcountv⟩ := TableProofs.ok_of_spec (ones_spec (m &&& ~~~x))
    have xg : w.held.val.getD i1.val 0#u64 = x := by
      rw [hxv, getD_eq _ _ _ (by rw [hl]; exact word_lt)]
      simp only [wordv]
    have slot_eq : slot.val = at'.val % N.val := hslotv
    have offv : offset.val = at'.val % N.val % 64 := by rw [hoffv, slot_eq]
    -- The word's bits at the positions of this step are those of `w0`.
    have xbit : ∀ j, j < n.val → x.val.testBit (offset.val + j) =
        bitOf w0.held.val ((at'.val + j) % N.val) := by
      intro j hj
      have e : (at'.val + j) % N.val = slot.val + j := by
        rw [slot_eq]; exact mod_add_small N.val at'.val j (by omega)
      have := inv.bits (at'.val + j) (by omega) (by omega)
      simp only [show ¬ (at'.val + j < at'.val) by omega, decide_false, Bool.false_and,
        Bool.or_false] at this
      rw [← this, e]
      unfold bitOf
      rw [show (slot.val + j) / 64 = i1.val by omega, show (slot.val + j) % 64 = offset.val + j by omega,
        xg]
    have freeSum : ∀ j, j ≤ n.val → ∑ k ∈ Finset.range j, (!x.val.testBit (offset.val + k)).toNat =
        freeIn N.val w0.held.val at'.val (at'.val + j) := by
      intro j hj
      unfold freeIn
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [xbit k (by omega)]
    obtain ⟨new, count1, hsel, hbits, hout, hc1, hc1le, hleft1⟩ :=
      choose_new x m left count offset.val n.val (freeIn N.val w0.held.val low at'.val) budget hmv
        (by omega) hcountv hleft hposv
    have newpos : ∀ j, j < n.val → new.val.testBit (offset.val + j) =
        NewPos N.val w0.held.val low high.val budget (at'.val + j) := by
      intro j hj
      rw [hbits j hj, freeSum j (by omega), xbit j hj]
      unfold NewPos
      rw [freeIn_split N.val w0.held.val low at'.val (at'.val + j) hla (by omega)]
      rw [show decide (low ≤ at'.val + j ∧ at'.val + j < high.val) = true by simp; omega, Bool.true_and]
    have hc1' : count1.val = ∑ k ∈ Finset.range n.val,
        (NewPos N.val w0.held.val low high.val budget (at'.val + k)).toNat := by
      rw [hc1]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [← newpos k hk, hbits k hk]
    have hleft' : left.val - count1.val =
        budget - freeIn N.val w0.held.val low (at'.val + n.val) := by
      rw [hleft1, freeSum n.val le_rfl,
        freeIn_split N.val w0.held.val low at'.val (at'.val + n.val) hla (by omega)]
    have count_le : w.held_count.val + count1.val ≤ U64.max := by
      have : w.held_count.val ≤ N.val := by
        rw [inv.count]; unfold heldBits
        calc ∑ s ∈ Finset.range N.val, (bitOf w.held.val s).toNat ≤ ∑ s ∈ Finset.range N.val, 1 :=
              Finset.sum_le_sum (fun s _ => Bool.toNat_le _)
          _ = N.val := by simp
      have c1n : count1.val ≤ n.val := by
        rw [hc1']
        calc ∑ k ∈ Finset.range n.val, (NewPos N.val w0.held.val low high.val budget (at'.val + k)).toNat
            ≤ ∑ k ∈ Finset.range n.val, 1 := Finset.sum_le_sum (fun k _ => Bool.toNat_le _)
          _ = n.val := by simp
      have := usize_le N
      omega
    obtain ⟨i7, hi7, hi7v, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := at') (y := data_at) (by omega))
    have fromv : (UScalar.cast .Usize i7).val = at'.val - data_at.val := by
      rw [narrow i7 (by rw [hi7v]; omega), hi7v]
    obtain ⟨i12, hi12, hi12v⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := w.held_count) (y := count1) count_le)
    obtain ⟨left1, hl1, hl1v, _⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := left) (y := count1) hc1le)
    obtain ⟨at1, hat1, hat1v⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := at') (y := n) (by omega))
    obtain ⟨⟨xm, back1⟩, hxm, hxm1, hback1⟩ : ∃ p,
        alloc.vec.Vec.index_mut_usize w.held (UScalar.cast .Usize i1) = ok p ∧
          p.1 = x ∧ p.2 = w.held.set (UScalar.cast .Usize i1) := by
      obtain ⟨p, hp, e1, e2⟩ := TableProofs.ok_of_spec
        (alloc.vec.Vec.index_mut_usize_spec w.held (UScalar.cast .Usize i1) hidx)
      exact ⟨p, hp, by rw [e1, ← hxv], e2⟩
    simp only at hxm1 hback1
    subst hxm1 hback1
    have hi1' : (UScalar.cast .Usize i1).val = at'.val % N.val / 64 := by rw [wordv, hi1v, slot_eq]
    -- The rest of the loop, from the window after this word.
    have finish : ∀ bytes' : alloc.vec.Vec U8, bytes'.val.length = w.bytes.val.length →
        (∀ i, bytes'.val.getD i 0#u8 =
          if at'.val % N.val ≤ i ∧ i < at'.val % N.val + n.val ∧
            new.val.testBit (at'.val % N.val % 64 + (i - at'.val % N.val))
          then data.val.getD (at'.val - data_at.val + (i - at'.val % N.val)) 0#u8
          else w.bytes.val.getD i 0#u8) →
        ∃ w', receive.Window.set_bits_loop0
          { w with bytes := bytes', held := w.held.set (UScalar.cast .Usize i1) (xm ||| new), held_count := i12 } data data_at high at1 left1 = ok w' ∧
          SetSoFar w0 w' data.val data_at.val low high.val budget high.val := by
      intro bytes' hblen hb
      have st := word_step w0 w sh data.val data_at.val low high.val budget at'.val n.val inv hla
        (by omega) (by omega) h3 (by omega) (UScalar.cast .Usize i1) hi1' (by omega) xm new count1 i12
        (by rw [wordv]; exact xg) (fun j hj => by rw [← offv]; exact newpos j hj)
        (fun i hi => hout i (by rw [offv]; exact hi)) hc1' hi12v bytes' hblen hb
      rw [← hat1v] at st
      exact ih (high.val - at1.val) (by omega) _ at1 left1 rfl (by omega) (by omega)
        (by rw [hl1v, hleft', hat1v]) st
    by_cases hfull : new = m
    · -- The whole run is new: one copy.
      subst hfull
      have sv : (UScalar.cast .Usize slot).val = slot.val := narrow slot (by
        have := usize_le N; have := N.hBounds; scalar_tac)
      have kv : (UScalar.cast .Usize n).val = n.val := narrow n (by
        have := usize_le N; have := N.hBounds; scalar_tac)
      obtain ⟨i8, hi8, hi8v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := UScalar.cast .Usize slot) (y := UScalar.cast .Usize n) (by
          rw [sv, kv]; have : w.bytes.val.length ≤ Usize.max := by scalar_tac
          omega))
      obtain ⟨⟨s1, back⟩, hs1, hs1v, hs1l, hback⟩ := TableProofs.ok_of_spec
        (alloc.vec.Vec.index_mut_Range_spec w.bytes
          { start := UScalar.cast .Usize slot, «end» := i8 }
          (by simp only; scalar_tac)
          (by simp only [alloc.vec.Vec.length]; scalar_tac))
      obtain ⟨i9, hi9, hi9v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := UScalar.cast .Usize i7) (y := UScalar.cast .Usize n) (by
          rw [fromv, kv]; omega))
      obtain ⟨s2, hs2, hs2v, hs2l⟩ := TableProofs.ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := UScalar.cast .Usize i7, «end» := i9 } data
          (by simp only; scalar_tac)
          (by simp only; scalar_tac))
      have copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2 = ok s2 := by
        unfold core.slice.Slice.copy_from_slice
        have : s1.len = s2.len := by
          apply UScalar.eq_of_val_eq
          simp only [Slice.len_val]
          rw [hs1l, hs2l]; simp only at *; rw [hi8v, hi9v]; omega
        simp [this]
      simp only at hback
      have s2len : s2.val.length = n.val := by
        have : s2.val.length = s2.length := rfl
        rw [this, hs2l]; simp only; rw [hi9v]; omega
      have dlen : data.val.length = data.length := rfl
      obtain ⟨w', hw', st⟩ := finish (alloc.vec.Vec.setSlice! w.bytes slot.val s2.val)
        (by rw [vec_setSlice_val, List.length_setSlice!])
        (fun i => by
          rw [vec_setSlice_val, setSlice_getD _ _ _ _ (by rw [s2len]; omega), s2len, ← offv, ← slot_eq]
          by_cases hi : slot.val ≤ i ∧ i < slot.val + n.val
          · have c : new.val.testBit (offset.val + (i - slot.val)) = true := by
              rw [hmv]; simp only [decide_eq_true_eq]; omega
            simp only [hi, c, and_self, ↓reduceIte]
            rw [hs2v, slice_getD _ _ _ _ (by simp only; rw [hi9v, fromv, kv]; omega)
              (by simp only; rw [hi9v, fromv, kv]; omega)]
            simp only [fromv]
          · have c : ¬ (slot.val ≤ i ∧ i < slot.val + n.val ∧
                new.val.testBit (offset.val + (i - slot.val)) = true) :=
              fun h => hi ⟨h.1, h.2.1⟩
            simp only [c, ↓reduceIte]
            simp only [hi, ↓reduceIte])
      refine ⟨w', ?_, st⟩
      simp only [hslot, hi1, hoff, hi2, hi3, hn, hm, alloc.vec.Vec.index_slice_index, hx, hcount, hsel,
        bind_ok, hi7, alloc.vec.Vec.index_mut_slice_index, hxm, hat1]
      simpa [hi8, hs1, hi9, hs2, copy, hi12, hl1, hback, sv] using hw'
    · -- Some places are taken: one octet at a time.
      obtain ⟨v, hv, hvlen, hvget⟩ := copy_bits_loop_spec data slot offset n new (UScalar.cast .Usize i7)
        (by omega) (by rw [fromv]; omega) n.val w.bytes 0#u64 (by simp) (by simp)
        (by show slot.val + n.val ≤ w.bytes.val.length; omega)
      obtain ⟨w', hw', st⟩ := finish v hvlen (fun i => by
        rw [hvget i, ← offv, ← slot_eq, fromv]
        simp only [show (0#u64 : U64).val = 0 from rfl, Nat.add_zero])
      refine ⟨w', ?_, st⟩
      simp only [hslot, hi1, hoff, hi2, hi3, hn, hm, alloc.vec.Vec.index_slice_index, hx, hcount, hsel,
        bind_ok, hi7, alloc.vec.Vec.index_mut_slice_index, hxm, hat1]
      simpa [hfull, hv, hi12, hl1] using hw'
  · -- The loop stops: everything treated, or the budget spent.
    have stop : ((decide (at' < high) && decide (left > 0#u64)) = true) = False := by
      apply eq_false; intro h; apply hgo; simpa using h
    simp only [stop, ↓reduceIte]
    refine ⟨w, rfl, setSoFar_extend w0 w data.val data_at.val low high.val budget at'.val hla hah ?_ inv⟩
    by_cases hlt : at'.val < high.val
    · right
      have : left.val = 0 := by
        by_contra h; apply hgo; exact ⟨hlt, show 0 < left.val by omega⟩
      omega
    · left; omega

#print axioms set_bits_loop_spec
/-! ## `retain` -/

theorem affected_spec (N WORDS : Usize) (low high : U64) (h1 : high.val + 1 ≤ U64.max)
    (h2 : low.val + N.val ≤ U64.max) :
    ∃ r, receive.Window.affected N WORDS low high = ok r ∧
      r.val = min (high.val + 1) (low.val + N.val) := by
  have hNv : (UScalar.cast .U64 N).val = N.val := wide N
  unfold receive.Window.affected
  obtain ⟨a, ha, hav⟩ := TableProofs.ok_of_spec (U64.add_spec (x := high) (y := 1#u64) (by simp; omega))
  obtain ⟨b, hb, hbv⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := low) (y := UScalar.cast .U64 N) (by rw [hNv]; omega))
  obtain ⟨r, hr, hrv⟩ := TableProofs.ok_of_spec (min64_spec a b)
  refine ⟨r, by simp only [ha, lift, hb, bind_ok, hr], ?_⟩
  rw [hrv, hav, hbv, hNv]; rfl

/-- RFC 9293 section 3.10.7.4, the bitmap step behind `TcpSpec.retainText`:
`retain` returns normally on every window with its shape, for positions
`[low, high)` inside the window above the ready text and data that covers
them. It sets exactly the bits of the positions `NewPos` names (free, in
`[low, high)`, among the first `budget` free ones in order), writes exactly
their octets, from the data at `q - data_at`, changes no other bit or octet,
and keeps the shape and the count of runs. -/
theorem retain_spec {N WORDS : Usize} (w : receive.Window N WORDS) (sh : Shape w) (re : RunsExact w)
    (data : Slice U8) (data_at low high budget : U64)
    (h1 : w.start.val + w.ready.val ≤ low.val) (h2 : low.val ≤ high.val)
    (h3 : high.val ≤ w.start.val + N.val) (h4 : data_at.val ≤ low.val)
    (h5 : high.val - data_at.val ≤ data.length) :
    ∃ w', receive.Window.retain w data data_at low high budget = ok w' ∧ Shape w' ∧ RunsExact w' ∧
      w'.start = w.start ∧ w'.ready = w.ready ∧
      (∀ q, w.start.val ≤ q → q < w.start.val + N.val →
        bitOf w'.held.val (q % N.val) =
          (bitOf w.held.val (q % N.val) || NewPos N.val w.held.val low.val high.val budget.val q)) ∧
      (∀ q, w.start.val ≤ q → q < w.start.val + N.val →
        w'.bytes.val.getD (q % N.val) 0#u8 =
          if NewPos N.val w.held.val low.val high.val budget.val q = true
          then data.val.getD (q - data_at.val) 0#u8 else w.bytes.val.getD (q % N.val) 0#u8) := by
  have hN := sh.words
  have hW := sh.some_words
  have hNpos : 0 < N.val := by omega
  have room := sh.room
  have hl : w.held.val.length = WORDS.val := sh.held_len
  have nmax := usize_le N
  -- `NewPos` holds only inside `[low, high)`.
  have inside : ∀ q, NewPos N.val w.held.val low.val high.val budget.val q = true →
      low.val ≤ q ∧ q < high.val := by
    intro q h
    unfold NewPos at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1
  have drop_high : ∀ q, (decide (q < high.val) && NewPos N.val w.held.val low.val high.val budget.val q) =
      NewPos N.val w.held.val low.val high.val budget.val q := by
    intro q
    cases hq : NewPos N.val w.held.val low.val high.val budget.val q
    · simp
    · simp [(inside q hq).2]
  obtain ⟨to', hto, htov⟩ := affected_spec N WORDS low high (by omega) (by omega)
  obtain ⟨before, hbe, hbev⟩ := starts_loop_spec w hN hW hl to' (to'.val - low.val) 0#u64 low rfl
    (by omega) (by simp; omega)
  -- Nothing is set before `set_bits` starts.
  have start : SetSoFar w w data.val data_at.val low.val high.val budget.val low.val := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, sh.count, fun q _ _ => ?_, fun q _ _ => ?_⟩
    · cases hq : NewPos N.val w.held.val low.val high.val budget.val q
      · simp
      · simp [show ¬ q < low.val by have := (inside q hq).1; omega]
    · cases hq : NewPos N.val w.held.val low.val high.val budget.val q
      · simp
      · simp [show ¬ q < low.val by have := (inside q hq).1; omega]
  obtain ⟨w1, hw1, st⟩ := set_bits_loop_spec w sh data data_at high low.val budget.val h1 h3 h4 h5
    (high.val - low.val) w low budget rfl le_rfl h2
    (by unfold freeIn; simp) start
  have hl1 : w1.held.val.length = WORDS.val := by rw [st.len]; exact hl
  obtain ⟨after, haf, hafv⟩ := starts_loop_spec w1 hN hW hl1 to' (to'.val - low.val) 0#u64 low rfl
    (by omega) (by simp; omega)
  -- Only the positions of `[low, high)` changed.
  have frame : ∀ q, high.val ≤ q → q < low.val + N.val →
      bitOf w1.held.val (q % N.val) = bitOf w.held.val (q % N.val) := by
    intro q q1 q2
    by_cases hq : q < w.start.val + N.val
    · rw [st.bits q (by omega) hq]
      simp [show ¬ q < high.val by omega]
    · have e : q % N.val = (q - N.val) % N.val := by
        rw [show q = (q - N.val) + N.val by omega, Nat.add_mod_right]; congr 1; omega
      rw [e, st.bits (q - N.val) (by omega) (by omega)]
      cases hn : NewPos N.val w.held.val low.val high.val budget.val (q - N.val)
      · simp
      · have := (inside _ hn).1; omega
  have loc := runs_local N.val hNpos w.held.val w1.held.val low.val high.val h2 frame
  rw [← htov] at loc
  have z0 : (0#u64 : U64).val = 0 := rfl
  rw [z0, Nat.zero_add] at hbev hafv
  have hbound : before.val ≤ w1.runs.val := by
    rw [st.runs, re, heldRuns_from w hNpos low.val, hbev,
      startsIn_split N.val w.held.val low.val to'.val (low.val + N.val) (by omega) (by omega)]
    omega
  obtain ⟨i2, hi2, hi2v, _⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := w1.runs) (y := before) hbound)
  obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := i2) (y := after) (by
      rw [hi2v, hafv]
      have := startsIn_le N.val w1.held.val low.val to'.val
      have rn : w1.runs.val ≤ N.val := by
        rw [st.runs, re]; unfold heldRuns; have := startsIn_le N.val w.held.val 0 N.val; omega
      omega))
  refine ⟨{ w1 with runs := i3 }, ?_, ?_, ?_, st.start, st.ready, fun q q1 q2 => ?_,
    fun q q1 q2 => ?_⟩
  · unfold receive.Window.retain
    simp only [hto, receive.Window.starts, hbe, receive.Window.set_bits, hw1, haf, hi2, hi3, bind_ok]
  · refine ⟨hN, hW, by show w1.bytes.val.length = _; rw [st.blen]; exact sh.bytes_len, hl1,
      st.count, by rw [st.ready]; exact sh.ready_le, fun p p1 p2 => ?_, by rw [st.start]; exact room⟩
    show bitOf w1.held.val (p % N.val) = false
    rw [st.start, st.ready] at *
    rw [st.bits p p1 (by omega), sh.ready_clear p p1 p2]
    cases hn : NewPos N.val w.held.val low.val high.val budget.val p
    · simp
    · have := (inside p hn).1; omega
  · unfold RunsExact
    show i3.val = heldRuns w1
    have re' : w.runs.val = heldRuns w := re
    unfold heldRuns at re' ⊢
    have hb2 : before.val ≤ w.runs.val := by rw [← st.runs]; exact hbound
    rw [hi3v, hi2v, st.runs, hafv]
    rw [hbev] at hb2
    omega
  · show bitOf w1.held.val (q % N.val) = _
    rw [st.bits q q1 q2, drop_high]
  · show w1.bytes.val.getD (q % N.val) 0#u8 = _
    rw [st.bytes q q1 q2, drop_high]

#print axioms retain_spec

end TcpEngineRefines
