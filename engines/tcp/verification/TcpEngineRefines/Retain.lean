import TcpEngineRefines.Drain

/-! # `retain`: the only operation that sets held bits

`receive::Window::retain` (RFC 9293 section 3.10.7.4, `TcpSpec.retainText`
over one segment) keeps the octets of a segment at the positions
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

end TcpEngineRefines
