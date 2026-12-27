import Http1BridgeClass.Core

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)

namespace Http1Bridge

/-! ### Masked lanes -/

/-- A lane's mask as a number: bit `j` is set when octet `j` is in the
class. -/
def maskL (pc : U8 → Bool) : List U8 → Nat
  | [] => 0
  | b :: t => (if pc b then 1 else 0) + 2 * maskL pc t

theorem maskL_lt (pc : U8 → Bool) (l : List U8) : maskL pc l < 2 ^ l.length := by
  induction l with
  | nil => simp [maskL]
  | cons b t ih =>
    simp only [maskL, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- The mask's bits up to the first octet not in the class: the leading
ones, then a clear bit. -/
theorem maskL_mod (pc : U8 → Bool) (l : List U8) :
    maskL pc l % 2 ^ (cnt pc l + 1) = 2 ^ cnt pc l - 1 := by
  induction l with
  | nil => simp [maskL, cnt_nil]
  | cons b t ih =>
    rw [cnt_cons]
    by_cases hb : pc b = true
    · simp only [maskL, hb, ↓reduceIte]
      generalize hc : cnt pc t = c at ih
      generalize hm : maskL pc t = m at ih
      have hpos : 0 < 2 ^ (c + 1) := Nat.two_pow_pos _
      have hdm := Nat.div_add_mod m (2 ^ (c + 1))
      have hk : 2 ^ (c + 1 + 1) = 2 * 2 ^ (c + 1) := by
        rw [Nat.pow_succ]
        omega
      have hone := Nat.one_le_two_pow (n := c)
      have hc1 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [Nat.pow_succ]; omega
      rw [hk]
      have hsplit : 1 + 2 * m = (1 + 2 * (m % 2 ^ (c + 1))) +
          (2 * 2 ^ (c + 1)) * (m / 2 ^ (c + 1)) := by
        rw [Nat.mul_assoc]
        omega
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [ih]; omega), ih]
      omega
    · simp only [maskL, hb, Bool.false_eq_true, ↓reduceIte]
      simp

/-- With the leading ones of `x` below bit `c` and bit `c` clear, the run
of ones below the lowest clear bit, `x & !(x + 1)`, is `2^c - 1`. -/
theorem below_lowest_clear (x c : Nat) (x32 : x + 1 < 2 ^ 32) (c32 : c < 32)
    (low : x % 2 ^ (c + 1) = 2 ^ c - 1) :
    x &&& (2 ^ 32 - ((x + 1) + 1)) = 2 ^ c - 1 := by
  have split : x = 2 ^ (c + 1) * (x / 2 ^ (c + 1)) + (2 ^ c - 1) := by
    have := Nat.div_add_mod x (2 ^ (c + 1))
    omega
  generalize x / 2 ^ (c + 1) = q at split
  have hpos := Nat.one_le_two_pow (n := c)
  have kpos : 2 ^ c - 1 < 2 ^ (c + 1) := by
    rw [Nat.pow_succ]; omega
  have kone : 2 ^ c < 2 ^ (c + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have succ : x + 1 = 2 ^ (c + 1) * q + 2 ^ c := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  have xbit : x.testBit i = if i < c + 1 then decide (i < c) else q.testBit (i - (c + 1)) := by
    rw [split, Nat.testBit_two_pow_mul_add q kpos, Nat.testBit_two_pow_sub_one]
  have sbit : (x + 1).testBit i =
      if i < c + 1 then decide (i = c) else q.testBit (i - (c + 1)) := by
    rw [succ, Nat.testBit_two_pow_mul_add q kone, Nat.testBit_two_pow]
    split <;> simp [eq_comm]
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_succ x32, Nat.testBit_two_pow_sub_one, xbit, sbit]
  by_cases hi : i < c
  · simp [hi, show i < c + 1 by omega, show i ≠ c by omega, show i < 32 by omega]
  · by_cases hk : i = c
    · subst hk; simp
    · simp only [show ¬ i < c + 1 by omega, hi, ↓reduceIte, decide_false]
      cases q.testBit (i - (c + 1)) <;> simp

/-- A word of `k` low ones has `32 - k` leading zeros. -/
theorem leading_zeros_low_ones32 (y : U32) (k : Nat) (k32 : k ≤ 32) (hy : y.val = 2 ^ k - 1) :
    (core.num.U32.leading_zeros y).val = 32 - k := by
  have lz : (core.num.U32.leading_zeros y).val = BitVec.leadingZeros y.bv % 2 ^ 32 := by
    unfold core.num.U32.leading_zeros
    simp only [UScalar.val]
    rfl
  have v : y.bv.toNat = 2 ^ k - 1 := hy
  have lzle : BitVec.leadingZeros y.bv ≤ 32 := by
    unfold BitVec.leadingZeros
    split <;> omega
  rw [lz, Nat.mod_eq_of_lt (by omega)]
  unfold BitVec.leadingZeros
  by_cases k0 : k = 0
  · subst k0
    have : y.bv = 0 := by apply BitVec.eq_of_toNat_eq; simpa using v
    simp [this]
  · have ne : y.bv ≠ 0 := by
      intro e
      rw [e] at v
      have := Nat.one_lt_two_pow k0
      simp at v
      omega
    have log : Nat.log 2 y.bv.toNat = k - 1 := by
      rw [v]
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · have : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
        have := Nat.two_pow_pos (k - 1)
        omega
      · rw [show k - 1 + 1 = k by omega]
        have := Nat.two_pow_pos k
        omega
    simp only [ne, ↓reduceIte, log]
    omega

/-- `class::lane`'s masked loop: from `i`, the mask of the octets from `i`
moved up to bit `i`, added to the bits below. -/
theorem lane_mask_loop_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (window : Array U8 16#usize) (ins : U32) (i : Usize)
    (hi : i.val ≤ 16) (hins : ins.val < 2 ^ i.val) :
    ∃ r, http1.class.lane_loop0 CI window ins i = ok r ∧
      r.val = ins.val + 2 ^ i.val * maskL pc (window.val.drop i.val) := by
  generalize hk : 16 - i.val = k
  induction k using Nat.strong_induction_on generalizing i ins with
  | _ k ih =>
    have hlen : window.val.length = 16 := by simp
    have size : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
    rw [http1.class.lane_loop0]
    by_cases hlt : i.val < 16
    · have hlt' : i < http1.class.LANE := by
        have : i.val < http1.class.LANE.val := by rw [lane_const]; simpa using hlt
        exact this
      have hdrop : window.val.drop i.val =
          (window.val[i.val]'(by omega)) :: window.val.drop (i.val + 1) := by
        simp
      simp only [hlt', ↓reduceIte, in_lane_lt CI pc hC window i hlt, bind_ok, lift]
      generalize hb : pc (window.val[i.val]'(by simp; omega)) = b
      have hbit : (core.convert.num.FromU32Bool.from b).val = if b then 1 else 0 := by
        cases b <;> rfl
      have hp : 2 ^ i.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) hi
      obtain ⟨z, hz, hzv, _⟩ := Library.ok_of_spec (U32.ShiftLeft_spec
        (core.convert.num.FromU32Bool.from b) i (by scalar_tac))
      have hzv' : z.val = (if b then 1 else 0) * 2 ^ i.val := by
        rw [hzv, hbit, Nat.shiftLeft_eq, size]
        apply Nat.mod_eq_of_lt
        split <;> omega
      rw [hz]
      simp only [bind_ok]
      have hor : (ins ||| z).val = ins.val + (if b then 1 else 0) * 2 ^ i.val := by
        rw [UScalar.val_or, hzv']
        cases b
        · simp
        · simp only [↓reduceIte, Nat.one_mul]
          exact Nat.or_two_pow_eq_add_of_lt hins
      have hv : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [wadd_val i 1#usize (by scalar_tac)]
        simp
      have hins' : (ins ||| z).val < 2 ^ (i.val + 1) := by
        rw [hor, Nat.pow_succ]
        split <;> omega
      obtain ⟨r, hr, hrv⟩ := ih (16 - (i.val + 1)) (by omega) (ins ||| z)
        (core.num.Usize.wrapping_add i 1#usize) (by omega) (by rw [hv]; exact hins') (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, hor, hv, hdrop]
      simp only [maskL, hb, Nat.pow_succ]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mul_add, Nat.mul_assoc]
        omega
      · simp only [↓reduceIte]
        rw [Nat.mul_add, Nat.mul_assoc]
        omega
    · have hge : ¬ i < http1.class.LANE := by
        have : ¬ i.val < http1.class.LANE.val := by rw [lane_const]; simpa using hlt
        exact this
      simp only [hge, ↓reduceIte]
      have : window.val.drop i.val = [] := by
        simp only [List.drop_eq_nil_iff, hlen]
        omega
      refine ⟨ins, rfl, ?_⟩
      simp [this, maskL]

/-- The count a masked lane reads off its mask: the leading ones. -/
theorem lane_mask_count (ins : U32) (l : List U8) (pc : U8 → Bool) (hl : l.length = 16)
    (hins : ins.val = maskL pc l) :
    ∃ c, (do
        let i4 ← 32#u32 - core.num.U32.leading_zeros
          (ins &&& ~~~core.num.U32.wrapping_add ins 1#u32)
        ok (UScalar.cast .Usize i4) : Result Usize) = ok c ∧ c.val = cnt pc l := by
  have hlt := maskL_lt pc l
  rw [hl] at hlt
  have hc := cnt_le pc l
  rw [hl] at hc
  have h1 : (core.num.U32.wrapping_add ins 1#u32).val = ins.val + 1 := by
    rw [core.num.U32.wrapping_add_val_eq]
    simp only [UScalar.ofNatCore_val_eq, UScalar.size_def, UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by omega)
  have hnot : (~~~ (core.num.U32.wrapping_add ins 1#u32)).val = 2 ^ 32 - ((ins.val + 1) + 1) := by
    have h : (~~~ (core.num.U32.wrapping_add ins 1#u32)).bv.toNat =
        2 ^ 32 - 1 - (core.num.U32.wrapping_add ins 1#u32).bv.toNat := by
      simp [UScalar.bv_not, BitVec.toNat_not]
    change (~~~ (core.num.U32.wrapping_add ins 1#u32)).bv.toNat = _
    rw [h]
    change 2 ^ 32 - 1 - (core.num.U32.wrapping_add ins 1#u32).val = _
    rw [h1]
    omega
  have hbelow : (ins &&& ~~~ (core.num.U32.wrapping_add ins 1#u32)).val = 2 ^ cnt pc l - 1 := by
    rw [UScalar.val_and, hnot, hins]
    exact below_lowest_clear _ _ (by omega) (by omega) (maskL_mod pc l)
  have hlz := leading_zeros_low_ones32 _ (cnt pc l) (by omega) hbelow
  obtain ⟨z, hz, hzv, _⟩ := Library.ok_of_spec (U32.sub_spec (x := 32#u32)
    (y := core.num.U32.leading_zeros (ins &&& ~~~ (core.num.U32.wrapping_add ins 1#u32)))
    (by rw [hlz]; simp))
  refine ⟨UScalar.cast .Usize z, ?_, ?_⟩
  · simp only [hz, bind_ok]
  · rw [U32.cast_Usize_val_eq, hzv, hlz]
    have h32 : (32#u32 : U32).val = 32 := by simp
    rw [h32]
    omega

/-- `class::lane`: the count of leading octets in the class among the 16
from `frm`, when there are 16, with either way of reading the lane. -/
theorem lane_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (frm : Usize)
    (lanes : http1.class.Lanes)
    (h : frm.val + 16 ≤ bytes.val.length) :
    ∃ c, http1.class.lane CI bytes frm lanes = ok c ∧
      c.val = cnt pc ((bytes.val.drop frm.val).take 16) := by
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  have he : (core.num.Usize.wrapping_add frm http1.class.LANE).val = frm.val + 16 := by
    rw [lane_const, wadd_val frm 16#usize (by simp; omega)]
    simp
  obtain ⟨part, hp, hpv⟩ := part_spec bytes frm (core.num.Usize.wrapping_add frm http1.class.LANE)
  have hpart : part.val = (bytes.val.drop frm.val).take 16 := by
    rw [hpv, he]
    simp only [range]
    rw [if_t (⟨by omega, h⟩ : frm.val ≤ frm.val + 16 ∧ frm.val + 16 ≤ bytes.val.length), List.drop_take]
    congr 1
    omega
  have hplen : part.val.length = 16 := by
    rw [hpart, List.length_take, List.length_drop]
    omega
  let window : Array U8 16#usize := Array.repeat 16#usize 0#u8
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.to_slice window) part
      = ok part := by
    obtain ⟨v, hv, hveq⟩ := Library.ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 (Array.to_slice window) part
        (by simp [Array.to_slice, Slice.length, hplen, window]))
    rw [hv, hveq]
  have hwin : (Array.from_slice window part).val = part.val :=
    Array.from_slice_val window part (by simp [hplen])
  cases lanes with
  | Listed =>
    obtain ⟨c, hc, hcv⟩ := lane_loop_spec CI pc hC (Array.from_slice window part) 0#usize (by simp)
    refine ⟨c, ?_, ?_⟩
    · unfold http1.class.lane
      simp only [lift, bind_ok, hp, Array.to_slice_mut]
      change (do
        let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.to_slice window) part
        http1.class.lane_loop1 CI (Array.from_slice window s1) 0#usize) = ok c
      simp [hcopy, hc]
    · rw [hcv, hwin, hpart]
      simp
  | Masked =>
    obtain ⟨ins, hins, hinsv⟩ := lane_mask_loop_spec CI pc hC (Array.from_slice window part)
      0#u32 0#usize (by simp) (by simp)
    have hinsv' : ins.val = maskL pc part.val := by
      rw [hinsv, hwin]
      simp
    obtain ⟨c, hc, hcv⟩ := lane_mask_count ins part.val pc hplen hinsv'
    refine ⟨c, ?_, ?_⟩
    · unfold http1.class.lane
      simp only [lift, bind_ok, hp, Array.to_slice_mut]
      change (do
        let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 (Array.to_slice window) part
        let ins ← http1.class.lane_loop0 CI (Array.from_slice window s1) 0#u32 0#usize
        let i4 ← 32#u32 - core.num.U32.leading_zeros
          (ins &&& ~~~core.num.U32.wrapping_add ins 1#u32)
        ok (UScalar.cast .Usize i4)) = ok c
      simp only [hcopy, bind_ok, hins]
      exact hc
    · rw [hcv, hpart]

/-- `class::in_lanes`'s loop: with `last + 16` octets in `rest` and the first
`n` of them known to be in the class, the count. -/
theorem scan_loop_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (lanes : http1.class.Lanes) (rest : Slice U8)
    (last n : Usize)
    (hlast : last.val + 16 = rest.val.length) (hn : n.val ≤ cnt pc rest.val) :
    ∃ m, http1.class.in_lanes_loop CI rest lanes last n = ok m ∧ m.val = cnt pc rest.val := by
  generalize hk : rest.val.length - n.val = k
  induction k using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    have hle := cnt_le pc rest.val
    have hmax : rest.val.length ≤ Usize.max := by scalar_tac
    rw [http1.class.in_lanes_loop]
    by_cases hlt : n < last
    · have hlt' : n.val < last.val := hlt
      obtain ⟨c, hc, hcv⟩ := lane_spec CI pc hC rest n lanes (by omega)
      rw [cnt_take] at hcv
      have hsplit := cnt_split pc rest.val n.val hn
      simp only [hlt, ↓reduceIte, hc, bind_ok]
      by_cases hcl : c < http1.class.LANE
      · have hcl' : c.val < 16 := by
          have : c.val < http1.class.LANE.val := hcl
          rw [lane_const] at this
          simpa using this
        simp only [hcl, ↓reduceIte, lift]
        refine ⟨_, rfl, ?_⟩
        rw [wadd_val n c (by omega)]
        omega
      · have hcl' : ¬ c.val < 16 := by
          have : ¬ c.val < http1.class.LANE.val := hcl
          rw [lane_const] at this
          simpa using this
        have hv : (core.num.Usize.wrapping_add n http1.class.LANE).val = n.val + 16 := by
          rw [lane_const, wadd_val n 16#usize (by simp; omega)]
          simp
        simp only [hcl, ↓reduceIte, lift, bind_ok]
        exact ih (rest.val.length - (n.val + 16)) (by omega)
          (core.num.Usize.wrapping_add n http1.class.LANE) (by omega) (by omega)
    · have hge : last.val ≤ n.val := by
        have : ¬ n.val < last.val := hlt
        omega
      obtain ⟨c, hc, hcv⟩ := lane_spec CI pc hC rest last lanes (by omega)
      rw [cnt_take] at hcv
      have hsplit := cnt_split pc rest.val last.val (by omega)
      have hdl : (rest.val.drop last.val).length = 16 := by
        simp only [List.length_drop]
        omega
      have hle2 := cnt_le pc (rest.val.drop last.val)
      simp only [hlt, ↓reduceIte, hc, bind_ok, lift]
      refine ⟨_, rfl, ?_⟩
      rw [wadd_val last c (by omega)]
      omega

/-- `class::in_lanes`: the count of leading octets of `rest`, which has at
least 16, in the class. -/
theorem in_lanes_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (rest : Slice U8) (lanes : http1.class.Lanes)
    (h16 : 16 ≤ rest.val.length) :
    ∃ m, http1.class.in_lanes CI rest lanes = ok m ∧ m.val = cnt pc rest.val := by
  have hlen : (Slice.len rest).val = rest.val.length := by simp [Slice.len]
  have hlast : (core.num.Usize.wrapping_sub (Slice.len rest) http1.class.LANE).val + 16 =
      rest.val.length := by
    rw [wsub_val _ _ (by rw [lane_const, hlen]; simp; omega), hlen, lane_const]
    simp
    omega
  unfold http1.class.in_lanes
  simp only [lift, bind_ok]
  exact scan_loop_spec CI pc hC lanes rest _ 0#usize hlast (by simp)

/-- `class::all`'s loop: the flag so far, and whether every octet from `i`
is in the class. -/
theorem all_loop_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (acc : Bool) (i : Usize)
    (hi : i.val ≤ bytes.val.length) :
    http1.class.all_loop CI bytes acc i =
      ok (acc && decide (cnt pc (bytes.val.drop i.val) = (bytes.val.drop i.val).length)) := by
  generalize hk : bytes.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i acc with
  | _ k ih =>
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have hlen : (Slice.len bytes).val = bytes.val.length := by simp [Slice.len]
    rw [http1.class.all_loop]
    by_cases hlt : i < Slice.len bytes
    · have hlt' : i.val < bytes.val.length := by
        have : i.val < (Slice.len bytes).val := hlt
        omega
      have hv : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [wadd_val i 1#usize (by scalar_tac)]
        simp
      have hdrop : bytes.val.drop i.val = bytes.val[i.val] :: bytes.val.drop (i.val + 1) := by
        simp
      simp only [hlt, ↓reduceIte, at_lt bytes i hlt', lift, bind_ok, cast8_cast16, hC,
        cast16_lt]
      rw [ih (bytes.val.length - (i.val + 1)) (by omega) _ _ (by omega) (by omega), hv, hdrop]
      have hfull := cnt_full_cons pc bytes.val[i.val] (bytes.val.drop (i.val + 1))
      cases acc <;> cases hb : pc bytes.val[i.val] <;> simp_all
    · have hge : bytes.val.length ≤ i.val := by
        have : ¬ i.val < (Slice.len bytes).val := hlt
        omega
      have hnil : bytes.val.drop i.val = [] := by
        simp only [List.drop_eq_nil_iff]
        omega
      simp only [hlt, ↓reduceIte, hnil, cnt_nil, List.length_nil, decide_true, Bool.and_true]

/-- `class::all`: whether every octet of `bytes` is in the class. -/
theorem all_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) :
    http1.class.all CI bytes = ok (decide (cnt pc bytes.val = bytes.val.length)) := by
  unfold http1.class.all
  rw [all_loop_spec CI pc hC bytes true 0#usize (by simp)]
  simp

/-! ## Scans -/

/-- `class::scan_by`: the count of leading octets of `bytes[from..]` in a
class, with either way of reading lanes. -/
theorem scan_by_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (frm : Usize)
    (lanes : http1.class.Lanes) :
    ∃ n, http1.class.scan_by CI bytes frm lanes = ok n ∧
      n.val = cnt pc (bytes.val.drop frm.val) := by
  unfold http1.class.scan_by
  obtain ⟨rest, hrest, hrv⟩ := tail_spec bytes frm
  simp only [hrest, bind_ok]
  rw [← hrv]
  have hlen : (Slice.len rest).val = rest.val.length := by simp [Slice.len]
  have hblock : http1.class.BLOCK = 64#usize := by
    unfold http1.class.BLOCK
    rfl
  by_cases hbig : Slice.len rest >= http1.class.BLOCK
  · simp only [hbig, ↓reduceIte]
    have hge : 64 ≤ rest.val.length := by
      have : http1.class.BLOCK.val ≤ (Slice.len rest).val := hbig
      rw [hblock, hlen] at this
      simpa using this
    have hmax : rest.val.length ≤ Usize.max := by scalar_tac
    cases lanes with
    | Listed =>
      simp only [bind_ok, ↓reduceIte]
      exact leading_spec CI pc hC rest
    | Masked =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s, hs, hsv⟩ := part_spec rest 0#usize http1.class.BLOCK
      have hsv' : s.val = rest.val.take 64 := by
        rw [hsv, hblock]
        unfold range
        split
        · simp
        · rename_i hc
          simp at hc
          omega
      have hs16 : 16 ≤ s.val.length := by
        rw [hsv']
        simp
        omega
      obtain ⟨first, hf, hfv⟩ := in_lanes_spec CI pc hC s .Masked hs16
      rw [hsv', cnt_take] at hfv
      simp only [hs, bind_ok, hf]
      by_cases hfl : first < http1.class.BLOCK
      · have hfl' : first.val < 64 := by
          have : first.val < http1.class.BLOCK.val := hfl
          rw [hblock] at this
          simpa using this
        simp only [hfl, ↓reduceIte]
        refine ⟨first, rfl, ?_⟩
        omega
      · have hfl' : ¬ first.val < 64 := by
          have : ¬ first.val < http1.class.BLOCK.val := hfl
          rw [hblock] at this
          simpa using this
        simp only [hfl, ↓reduceIte]
        obtain ⟨s1, hs1, hs1v⟩ := tail_spec rest http1.class.BLOCK
        have hs1v' : s1.val = rest.val.drop 64 := by
          rw [hs1v, hblock]
          simp
        obtain ⟨i1, hi1, hi1v⟩ := leading_spec CI pc hC s1
        simp only [hs1, bind_ok, hi1]
        refine ⟨_, rfl, ?_⟩
        have hsplit := cnt_split pc rest.val 64 (by omega)
        have hle := cnt_le pc (rest.val.drop 64)
        have hdl : (rest.val.drop 64).length = rest.val.length - 64 := by simp
        have hi1v' : i1.val = cnt pc (rest.val.drop 64) := by rw [hi1v, hs1v']
        rw [hblock, wadd_val 64#usize i1 (by simp; omega)]
        simp
        omega
  · simp only [hbig, ↓reduceIte]
    have hlt : rest.val.length < 64 := by
      have : ¬ (http1.class.BLOCK.val ≤ (Slice.len rest).val) := hbig
      rw [hblock, hlen] at this
      simpa using this
    by_cases hone : Slice.len rest <= 1#usize
    · simp only [hone, ↓reduceIte]
      have hl1 : rest.val.length ≤ 1 := by
        have : (Slice.len rest).val ≤ (1#usize : Usize).val := hone
        rw [hlen] at this
        simpa using this
      match hr : rest.val, hl1 with
      | [], _ =>
        rw [at_ge rest 0#usize (by simp [hr])]
        simp only [bind_ok]
        exact ⟨0#usize, by simp, by simp [cnt_nil]⟩
      | [x], _ =>
        have hx : rest.val[(0#usize : Usize).val]'(by simp [hr]) = x := by simp [hr]
        rw [at_lt rest 0#usize (by simp [hr])]
        simp only [bind_ok, lift, cast8_cast16, hx, hC]
        have hnot : ¬ (UScalar.cast .U16 x : U16) > 255#u16 := by
          have := cast16_val x
          have hb := Wire.val_lt x
          intro hgt
          have : (255#u16 : U16).val < (UScalar.cast .U16 x : U16).val := hgt
          simp at this
          omega
        simp only [hnot, ↓reduceIte]
        rw [cnt_cons, cnt_nil]
        cases pc x
        · exact ⟨0#usize, by simp, by simp⟩
        · exact ⟨1#usize, by simp, by simp⟩
    · simp only [hone, ↓reduceIte]
      by_cases hshort : Slice.len rest < http1.class.LANE
      · simp only [hshort, ↓reduceIte]
        exact leading_short_spec CI pc hC rest
      · have hl16 : 16 ≤ rest.val.length := by
          have : ¬ ((Slice.len rest).val < http1.class.LANE.val) := hshort
          rw [lane_const, hlen] at this
          simp at this
          omega
        simp only [hshort, ↓reduceIte]
        exact in_lanes_spec CI pc hC rest lanes hl16

/-- `class::scan`: the count of leading octets of `bytes[from..]` in a class. -/
theorem scan_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (frm : Usize) :
    ∃ n, http1.class.scan CI bytes frm = ok n ∧
      n.val = cnt pc (bytes.val.drop frm.val) := by
  unfold http1.class.scan
  exact scan_by_spec CI pc hC bytes frm _

/-- `class::scan_listed`: the same count as `scan`. -/
theorem scan_listed_spec {C : Type} (CI : ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (bytes : Slice U8) (frm : Usize) :
    ∃ n, http1.class.scan_listed CI bytes frm = ok n ∧
      n.val = cnt pc (bytes.val.drop frm.val) := by
  unfold http1.class.scan_listed
  exact scan_by_spec CI pc hC bytes frm _

theorem spaces_loop_stop (bytes : Slice U8) (frm n : Usize) :
    http1.class.spaces_loop bytes frm n false = ok n := by
  rw [http1.class.spaces_loop]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem spaces_loop_spec (bytes : Slice U8) (frm : Usize) :
    ∀ (k : Nat) (n : Usize), frm.val + n.val ≤ bytes.val.length →
      bytes.val.length - (frm.val + n.val) = k →
      ∃ m, http1.class.spaces_loop bytes frm n true = ok m ∧
        m.val = n.val + cnt wsByte (bytes.val.drop (frm.val + n.val)) := by
  intro k
  induction k with
  | zero =>
    intro n hle hk
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have hi : (core.num.Usize.wrapping_add frm n).val = frm.val + n.val := wadd_val _ _ (by omega)
    rw [http1.class.spaces_loop]
    simp only [↓reduceIte, lift, bind_ok, ws_at_spec]
    rw [hi, wsAt_ge _ _ (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, spaces_loop_stop]
    refine ⟨n, rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega), cnt_nil]
    rfl
  | succ k ih =>
    intro n hle hk
    have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
    have hi : (core.num.Usize.wrapping_add frm n).val = frm.val + n.val := wadd_val _ _ (by omega)
    have hlt : frm.val + n.val < bytes.val.length := by omega
    have hdrop : bytes.val.drop (frm.val + n.val) =
        bytes.val[frm.val + n.val] :: bytes.val.drop (frm.val + n.val + 1) :=
      (List.getElem_cons_drop hlt).symm
    rw [http1.class.spaces_loop]
    simp only [↓reduceIte, lift, bind_ok, ws_at_spec]
    rw [hi, wsAt_lt _ _ hlt, hdrop, cnt_cons]
    generalize wsByte bytes.val[frm.val + n.val] = g
    cases g with
    | true =>
      simp only [↓reduceIte]
      have hn1 : (core.num.Usize.wrapping_add n 1#usize).val = n.val + 1 :=
        wadd_val _ _ (by simp; omega)
      obtain ⟨m, hm, hmv⟩ := ih (core.num.Usize.wrapping_add n 1#usize)
        (by rw [hn1]; omega) (by rw [hn1]; omega)
      refine ⟨m, hm, ?_⟩
      rw [hmv, hn1]
      have : frm.val + (n.val + 1) = frm.val + n.val + 1 := by omega
      rw [this]
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spaces_loop_stop]
      exact ⟨n, rfl, rfl⟩

/-- `class::spaces`: the count of leading SP and HTAB octets of `bytes[from..]`. -/
theorem spaces_spec (bytes : Slice U8) (frm : Usize) :
    ∃ n, http1.class.spaces bytes frm = ok n ∧
      n.val = cnt wsByte (bytes.val.drop frm.val) := by
  unfold http1.class.spaces
  by_cases h : frm.val ≤ bytes.val.length
  · obtain ⟨m, hm, hmv⟩ := spaces_loop_spec bytes frm _ 0#usize (by simpa using h) rfl
    exact ⟨m, hm, by simpa using hmv⟩
  · have hi : (core.num.Usize.wrapping_add frm 0#usize).val = frm.val := by
      rw [wadd_val _ _ (by simp; scalar_tac)]
      simp
    rw [http1.class.spaces_loop]
    simp only [↓reduceIte, lift, bind_ok, ws_at_spec]
    rw [hi, wsAt_ge _ _ (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, spaces_loop_stop]
    refine ⟨0#usize, rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega), cnt_nil]
    rfl

/-- The end of `l[from..stop]` without its trailing SP and HTAB octets. -/
def trimEnd (l : List U8) (frm : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => if frm < e + 1 ∧ wsAt l e = true then trimEnd l frm e else e + 1

theorem trimmed_loop_stop (bytes : Slice U8) (frm e : Usize) :
    http1.class.trimmed_loop bytes frm e false = ok e := by
  rw [http1.class.trimmed_loop]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- `class::trimmed`: the end of `bytes[from..to]` without its trailing SP
and HTAB octets. -/
theorem trimmed_spec (bytes : Slice U8) (frm stop : Usize) :
    ∃ e, http1.class.trimmed bytes frm stop = ok e ∧
      e.val = trimEnd bytes.val frm.val stop.val := by
  unfold http1.class.trimmed
  suffices h : ∀ (k : Nat) (e : Usize), e.val = k →
      ∃ r, http1.class.trimmed_loop bytes frm e true = ok r ∧
        r.val = trimEnd bytes.val frm.val e.val from h stop.val stop rfl
  intro k
  induction k with
  | zero =>
    intro e he
    have hnot : decide (e > frm) = false := by
      rw [decide_eq_false_iff_not]
      intro hgt
      have : frm.val < e.val := hgt
      omega
    rw [http1.class.trimmed_loop]
    simp only [↓reduceIte, lift, bind_ok, ws_at_spec, hnot, Bool.false_and, Bool.false_eq_true,
      trimmed_loop_stop]
    exact ⟨e, rfl, by rw [he]; rfl⟩
  | succ k ih =>
    intro e he
    have h1 : (core.num.Usize.wrapping_sub e 1#usize).val = k := by
      rw [wsub_val _ _ (by simp; omega)]
      simp
      omega
    have hgt : decide (e > frm) = decide (frm.val < k + 1) := by
      congr 1
      change (frm.val < e.val) = _
      rw [he]
    rw [http1.class.trimmed_loop]
    simp only [↓reduceIte, lift, bind_ok, ws_at_spec]
    rw [h1, hgt, he]
    simp only [trimEnd]
    by_cases hc : frm.val < k + 1 ∧ wsAt bytes.val k = true
    · have hb : (decide (frm.val < k + 1) && wsAt bytes.val k) = true := by
        simp [hc.1, hc.2]
      rw [hb, if_t hc]
      simp only [↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := ih (core.num.Usize.wrapping_sub e 1#usize) h1
      exact ⟨r, hr, by rw [hrv, h1]⟩
    · have hb : (decide (frm.val < k + 1) && wsAt bytes.val k) = false := by
        rw [Bool.eq_false_iff]
        intro hh
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        exact hc hh
      rw [hb, if_f hc]
      simp only [Bool.false_eq_true, ↓reduceIte, trimmed_loop_stop]
      exact ⟨e, rfl, he⟩

/-! ## Comparisons -/

theorem exact_loop_stop (bytes word : Slice U8) (i : Usize) :
    http1.class.exact_loop bytes word i false = ok false := by
  rw [http1.class.exact_loop]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem exact_loop_spec (bytes word : Slice U8) (hl : bytes.val.length = word.val.length) :
    ∀ (k : Nat) (i : Usize), i.val ≤ word.val.length → word.val.length - i.val = k →
      http1.class.exact_loop bytes word i true =
        ok (decide (bytes.val.drop i.val = word.val.drop i.val)) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have hnot : decide (i < Slice.len word) = false := by
      rw [decide_eq_false_iff_not]
      intro hlt
      have : i.val < word.val.length := by simpa [Slice.len] using hlt
      omega
    rw [http1.class.exact_loop]
    simp only [hnot, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro i hi hk
    have hmax : word.val.length ≤ Usize.max := by scalar_tac
    have hiw : i.val < word.val.length := by omega
    have hib : i.val < bytes.val.length := by omega
    have hlt : decide (i < Slice.len word) = true := by
      rw [decide_eq_true_eq]
      change i.val < (Slice.len word).val
      simpa [Slice.len] using hiw
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      wadd_val _ _ (by simp; omega)
    rw [http1.class.exact_loop]
    simp only [hlt, Bool.and_self, ↓reduceIte, at_lt bytes i hib, at_lt word i hiw, bind_ok, lift]
    have hcons : (bytes.val.drop i.val = word.val.drop i.val) ↔
        (bytes.val[i.val] = word.val[i.val] ∧
          bytes.val.drop (i.val + 1) = word.val.drop (i.val + 1)) := by
      rw [List.drop_eq_getElem_cons hib, List.drop_eq_getElem_cons hiw, List.cons.injEq]
    by_cases heq : bytes.val[i.val] = word.val[i.val]
    · have hc : decide ((UScalar.cast .U16 bytes.val[i.val] : U16) =
          UScalar.cast .U16 word.val[i.val]) = true := by
        rw [heq]
        simp
      rw [hc, ih _ (by rw [hi1]; omega) (by rw [hi1]; omega), hi1]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hcons]
      exact ⟨fun h => ⟨heq, h⟩, fun h => h.2⟩
    · have hc : decide ((UScalar.cast .U16 bytes.val[i.val] : U16) =
          UScalar.cast .U16 word.val[i.val]) = false := by
        rw [decide_eq_false_iff_not]
        exact fun h => heq (cast16_inj h)
      rw [hc, exact_loop_stop]
      congr 1
      symm
      rw [decide_eq_false_iff_not, hcons]
      exact fun h => heq h.1
/-- `class::exact`: whether the octets of two slices are the same. -/
theorem exact_spec (bytes word : Slice U8) :
    http1.class.exact bytes word = ok (decide (bytes.val = word.val)) := by
  unfold http1.class.exact
  by_cases hl : bytes.val.length = word.val.length
  · have hne : ¬ (Slice.len bytes != Slice.len word) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      apply UScalar.eq_of_val_eq
      simpa [Slice.len] using hl
    simp only [hne]
    rw [exact_loop_spec bytes word hl _ 0#usize (by simp) rfl]
    simp
  · have hne : (Slice.len bytes != Slice.len word) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      have := congrArg UScalar.val h
      simp [Slice.len] at this
      exact hl this
    rw [if_t hne]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h
    exact hl (by rw [h])

theorem same_loop_stop (bytes word : Slice U8) (i : Usize) :
    http1.class.same_loop bytes word i false = ok false := by
  rw [http1.class.same_loop]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem same_loop_spec (bytes word : Slice U8) (hl : bytes.val.length = word.val.length) :
    ∀ (k : Nat) (i : Usize), i.val ≤ word.val.length → word.val.length - i.val = k →
      http1.class.same_loop bytes word i true =
        ok (decide (Http1Spec.lowerBytes (specBytes (bytes.val.drop i.val)) =
          specBytes (word.val.drop i.val))) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have hnot : decide (i < Slice.len word) = false := by
      rw [decide_eq_false_iff_not]
      intro hlt
      have : i.val < word.val.length := by simpa [Slice.len] using hlt
      omega
    rw [http1.class.same_loop]
    simp only [hnot, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro i hi hk
    have hmax : word.val.length ≤ Usize.max := by scalar_tac
    have hiw : i.val < word.val.length := by omega
    have hib : i.val < bytes.val.length := by omega
    have hlt : decide (i < Slice.len word) = true := by
      rw [decide_eq_true_eq]
      change i.val < (Slice.len word).val
      simpa [Slice.len] using hiw
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      wadd_val _ _ (by simp; omega)
    obtain ⟨lo, hlo, hlov⟩ := lower_spec bytes.val[i.val]
    rw [http1.class.same_loop]
    simp only [hlt, Bool.and_self, ↓reduceIte, at_lt bytes i hib, at_lt word i hiw, bind_ok, lift,
      cast8_cast16, hlo]
    rw [← List.getElem_cons_drop hib, ← List.getElem_cons_drop hiw]
    have hcons : ∀ (x y : U8) (a b : List U8),
        (Http1Spec.lowerBytes (specBytes (x :: a)) = specBytes (y :: b)) ↔
          (Http1Spec.lowerByte (specByte x) = specByte y ∧
            Http1Spec.lowerBytes (specBytes a) = specBytes b) := by
      intro x y a b
      simp [specBytes, Http1Spec.lowerBytes]
    by_cases heq : lo = word.val[i.val]
    · have hc : decide ((UScalar.cast .U16 lo : U16) = UScalar.cast .U16 word.val[i.val]) = true := by
        rw [heq]
        simp
      rw [hc, ih _ (by rw [hi1]; omega) (by rw [hi1]; omega), hi1]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hcons, ← hlov, heq]
      simp
    · have hc : decide ((UScalar.cast .U16 lo : U16) = UScalar.cast .U16 word.val[i.val]) =
          false := by
        rw [decide_eq_false_iff_not]
        exact fun h => heq (cast16_inj h)
      rw [hc, same_loop_stop]
      congr 1
      symm
      rw [decide_eq_false_iff_not, hcons, ← hlov]
      exact fun h => heq (Http1ChunkLine.specByte_inj h.1)
/-- `class::same`: whether the octets of `bytes`, in lower case, are those of
`word`. For a `word` given in lower case this is `ciEq`. -/
theorem same_spec (bytes word : Slice U8) :
    http1.class.same bytes word =
      ok (decide (Http1Spec.lowerBytes (sb bytes) = sb word)) := by
  unfold http1.class.same
  by_cases hl : bytes.val.length = word.val.length
  · have hne : ¬ (Slice.len bytes != Slice.len word) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      apply UScalar.eq_of_val_eq
      simpa [Slice.len] using hl
    simp only [hne]
    rw [same_loop_spec bytes word hl _ 0#usize (by simp) rfl]
    simp
  · have hne : (Slice.len bytes != Slice.len word) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      have := congrArg UScalar.val h
      simp [Slice.len] at this
      exact hl this
    rw [if_t hne]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h
    have := congrArg List.length h
    simp [Http1Spec.lowerBytes, specBytes] at this
    exact hl this

#print axioms at_spec
#print axioms is_hex_spec
#print axioms lower_spec
#print axioms is_name_byte_spec
#print axioms is_path_byte_spec
#print axioms part_spec
#print axioms keep_spec
#print axioms scan_spec
#print axioms scan_listed_spec
#print axioms spaces_spec
#print axioms trimmed_spec
#print axioms exact_spec
#print axioms same_spec

end Http1Bridge
