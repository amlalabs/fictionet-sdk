import Http2EngineClassify

/-! # The content-length a field list declares

RFC 9113 section 8.1.1: a content-length field carries one decimal number;
several content-length fields must all carry the same number. The spec's
`Interface.contentLength` reads the values of "content-length" with
`decimal` and answers `none` (malformed) unless every value is the same
number, `some none` without the field, and `some (some n)` with it.

The engine's `fields::content_length` keeps the first value's octets and
compares the others with `same_number` (digit strings less leading zeros),
then reads the number with `declared`, which gives `Exactly v` below 2^64
and `Beyond` from 2^64 on. `content_length_spec` proves it against
`contentLength` itself, through `DeclaredIs`.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineClassify

namespace Http2EngineLength

/-! ## Digit strings as numbers -/

/-- The number `decimal` reads from a digit string, started from `acc`
(the spec's own fold, on engine octets). -/
def num (acc : Nat) (l : List U8) : Nat := l.foldl (fun n x => n * 10 + x.val - 48) acc

theorem num_nil (acc : Nat) : num acc [] = acc := rfl

theorem num_cons (acc : Nat) (x : U8) (l : List U8) :
    num acc (x :: l) = num (acc * 10 + x.val - 48) l := by
  simp only [num, List.foldl_cons]

theorem digit_of (x : U8) (h : isDigit x = true) : 48 ≤ x.val ∧ x.val ≤ 57 := by
  simpa [isDigit] using h

theorem num_acc (l : List U8) (hl : l.all isDigit = true) :
    ∀ acc, num acc l = acc * 10 ^ l.length + num 0 l := by
  induction l with
  | nil => intro acc; simp [num_nil]
  | cons x l ih =>
    intro acc
    simp only [List.all_cons, Bool.and_eq_true] at hl
    have hx := digit_of x hl.1
    rw [num_cons, num_cons, ih hl.2, ih hl.2 (0 * 10 + x.val - 48)]
    have e1 : acc * 10 + x.val - 48 = acc * 10 + (x.val - 48) := by omega
    have e2 : 0 * 10 + x.val - 48 = x.val - 48 := by omega
    rw [e1, e2, List.length_cons, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ l.length), Nat.add_assoc]

theorem num_lt (l : List U8) (hl : l.all isDigit = true) : num 0 l < 10 ^ l.length := by
  induction l with
  | nil => simp [num_nil]
  | cons x l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    have hx := digit_of x hl.1
    rw [num_cons, num_acc l hl.2, List.length_cons, Nat.pow_succ]
    have := ih hl.2
    have h9 : 0 * 10 + x.val - 48 ≤ 9 := by omega
    calc (0 * 10 + x.val - 48) * 10 ^ l.length + num 0 l
        < (0 * 10 + x.val - 48) * 10 ^ l.length + 10 ^ l.length := by omega
      _ = (0 * 10 + x.val - 48 + 1) * 10 ^ l.length := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 10 * 10 ^ l.length := Nat.mul_le_mul_right _ (by omega)
      _ = 10 ^ l.length * 10 := Nat.mul_comm _ _

theorem num_ge (x : U8) (l : List U8) (hl : (x :: l).all isDigit = true) (hx0 : x.val ≠ 48) :
    10 ^ l.length ≤ num 0 (x :: l) := by
  simp only [List.all_cons, Bool.and_eq_true] at hl
  have hx := digit_of x hl.1
  rw [num_cons, num_acc l hl.2]
  have : 1 ≤ 0 * 10 + x.val - 48 := by omega
  calc 10 ^ l.length = 1 * 10 ^ l.length := (Nat.one_mul _).symm
    _ ≤ (0 * 10 + x.val - 48) * 10 ^ l.length := Nat.mul_le_mul_right _ this
    _ ≤ _ := Nat.le_add_right _ _

theorem div_parts {P Q r s N : Nat} (hr : r < N) (hs : s < N) (h : P * N + r = Q * N + s) :
    P = Q ∧ r = s := by
  have hN : 0 < N := by omega
  have hp : (r + P * N) / N = P := by rw [Nat.add_mul_div_right r P hN, Nat.div_eq_of_lt hr]; simp
  have hq : (s + Q * N) / N = Q := by rw [Nat.add_mul_div_right s Q hN, Nat.div_eq_of_lt hs]; simp
  have hpq : P = Q := by rw [← hp, ← hq, Nat.add_comm r, Nat.add_comm s, h]
  subst hpq
  exact ⟨rfl, Nat.add_left_cancel h⟩

/-- Digit strings of one length that stand for one number are equal. -/
theorem num_inj_len (a : List U8) (ha : a.all isDigit = true) :
    ∀ b : List U8, b.all isDigit = true → a.length = b.length → num 0 a = num 0 b → a = b := by
  induction a with
  | nil => intro b _ hl _; cases b <;> simp_all
  | cons x xs ih =>
    intro b hb hl he
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.all_cons, Bool.and_eq_true] at ha hb
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hx := digit_of x ha.1
      have hy := digit_of y hb.1
      rw [num_cons, num_cons, num_acc xs ha.2, num_acc ys hb.2, ← hl] at he
      obtain ⟨hxy, hr⟩ := div_parts (num_lt xs ha.2) (by rw [hl]; exact num_lt ys hb.2) he
      have hv : x = y := UScalar.eq_of_val_eq (by omega)
      rw [hv, ih ha.2 ys hb.2 hl hr]

/-- A digit string that does not start with the digit zero. -/
def NoLead (l : List U8) : Prop := ∀ x, l.head? = some x → x.val ≠ 48

/-- RFC 9113 section 8.1.1: digit strings without leading zeros that stand
for one number are equal. -/
theorem num_inj (a b : List U8) (ha : a.all isDigit = true) (hb : b.all isDigit = true)
    (na : NoLead a) (nb : NoLead b) (he : num 0 a = num 0 b) : a = b := by
  apply num_inj_len a ha b hb _ he
  have side : ∀ (u v : List U8), u.all isDigit = true → v.all isDigit = true → NoLead v →
      num 0 u = num 0 v → v.length ≤ u.length := by
    intro u v hu hv nv h
    cases v with
    | nil => simp
    | cons y ys =>
      have hy : y.val ≠ 48 := nv y rfl
      have h1 := num_ge y ys hv hy
      have h2 := num_lt u hu
      rw [← h] at h1
      have : 10 ^ ys.length < 10 ^ u.length := Nat.lt_of_le_of_lt h1 h2
      have := (Nat.pow_lt_pow_iff_right (by omega)).mp this
      simp only [List.length_cons]; omega
  have := side a b ha hb nb he
  have := side b a hb ha na he.symm
  omega

/-! ## `significant`: past the leading zeros -/

theorem significant_loop_spec (o : Slice U8) (b : Usize) (hb : b.val ≤ o.val.length) :
    ∀ (n : Nat) (at0 : Usize), b.val - at0.val ≤ n → at0.val ≤ b.val →
      ∃ s : Usize, fictionet_engine_http2.fields.significant_loop o b at0 = ok s ∧
        at0.val ≤ s.val ∧ s.val ≤ b.val ∧ num 0 (seg o at0.val b.val) = num 0 (seg o s.val b.val) ∧
        NoLead (seg o s.val b.val) ∧
        ((seg o at0.val b.val).all isDigit = true → (seg o s.val b.val).all isDigit = true) := by
  intro n
  induction n with
  | zero =>
    intro at0 hn hab
    rw [fictionet_engine_http2.fields.significant_loop]
    have hlt : ¬ at0 < b := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨b, rfl, hab, le_rfl, ?_, ?_, ?_⟩
    · rw [seg_nil o _ _ (by omega), seg_nil o _ _ le_rfl]
    · rw [seg_nil o _ _ le_rfl]; intro x hx; simp at hx
    · intro _; rw [seg_nil o _ _ le_rfl]; rfl
  | succ n ih =>
    intro at0 hn hab
    rw [fictionet_engine_http2.fields.significant_loop]
    by_cases hlt : at0 < b
    · have hltv : at0.val < b.val := (UScalar.lt_equiv _ _).mp hlt
      simp only [hlt, ↓reduceIte, sindex_ok o at0 (by omega), bind_ok]
      by_cases hz : o.val[at0.val]'(by omega) = 48#u8
      · have hne : (o.val[at0.val]'(by omega) != 48#u8) = false := by simp [hz]
        obtain ⟨a1, ha1, ha1v⟩ := usize_add at0 1#usize (by have := b.hBounds; scalar_tac)
        have ha1v' : a1.val = at0.val + 1 := by rw [ha1v]; simp
        simp only [hne, Bool.false_eq_true, ↓reduceIte, ha1, bind_ok]
        obtain ⟨s, hs, h1, h2, h3, h4, h5⟩ := ih a1 (by omega) (by omega)
        refine ⟨s, hs, by omega, h2, ?_, h4, ?_⟩
        · rw [seg_cons o _ _ hltv hb, num_cons, hz, ← h3, ha1v']; rfl
        · intro hd; rw [seg_cons o _ _ hltv hb, List.all_cons, Bool.and_eq_true] at hd
          rw [ha1v'] at h5; exact h5 hd.2
      · have hne : (o.val[at0.val]'(by omega) != 48#u8) = true := by simpa using hz
        simp only [hne, ↓reduceIte]
        refine ⟨at0, rfl, le_rfl, by omega, rfl, ?_, id⟩
        intro x hx
        rw [seg_cons o _ _ hltv hb] at hx
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        intro h; exact hz (UScalar.eq_of_val_eq (by rw [h]; rfl))
    · have hge : b.val ≤ at0.val := by have := (UScalar.lt_equiv at0 b).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      refine ⟨b, rfl, hab, le_rfl, ?_, ?_, ?_⟩
      · rw [seg_nil o _ _ hge, seg_nil o _ _ le_rfl]
      · rw [seg_nil o _ _ le_rfl]; intro x hx; simp at hx
      · intro _; rw [seg_nil o _ _ le_rfl]; rfl

theorem significant_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) :
    ∃ s : Usize, fictionet_engine_http2.fields.significant o a b = ok s ∧
      a.val ≤ s.val ∧ s.val ≤ b.val ∧ num 0 (seg o a.val b.val) = num 0 (seg o s.val b.val) ∧
      NoLead (seg o s.val b.val) ∧
      ((seg o a.val b.val).all isDigit = true → (seg o s.val b.val).all isDigit = true) := by
  unfold fictionet_engine_http2.fields.significant
  exact significant_loop_spec o b hb _ a le_rfl hab

/-! ## `same_octets` and `same_number` -/

theorem same_octets_loop_spec (o : Slice U8) (a0 a1 b0 : Usize) (h01 : a0.val ≤ a1.val)
    (ha : a1.val ≤ o.val.length) (hb : b0.val + (a1.val - a0.val) ≤ o.val.length) :
    ∀ (n : Nat) (k : Usize), (a1.val - a0.val) - k.val ≤ n → k.val ≤ a1.val - a0.val →
      fictionet_engine_http2.fields.same_octets_loop o a0 a1 b0 k =
        ok (decide (seg o (a0.val + k.val) a1.val =
          seg o (b0.val + k.val) (b0.val + (a1.val - a0.val)))) := by
  obtain ⟨d, hd, hdv⟩ := usize_sub a1 a0 h01
  intro n
  induction n with
  | zero =>
    intro k hn hk
    rw [fictionet_engine_http2.fields.same_octets_loop]
    have hlt : ¬ k < d := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hd, bind_ok, hlt, ↓reduceIte]
    rw [seg_nil o _ _ (by omega), seg_nil o _ _ (by omega)]
    simp
  | succ n ih =>
    intro k hn hk
    rw [fictionet_engine_http2.fields.same_octets_loop]
    simp only [hd, bind_ok]
    by_cases hlt : k < d
    · have hkv : k.val < a1.val - a0.val := by have := (UScalar.lt_equiv _ _).mp hlt; omega
      obtain ⟨i1, hi1, hi1v⟩ := usize_add a0 k (by have := o.property; scalar_tac)
      obtain ⟨i3, hi3, hi3v⟩ := usize_add b0 k (by have := o.property; scalar_tac)
      have hi1v' : i1.val = a0.val + k.val := by rw [hi1v]
      have hi3v' : i3.val = b0.val + k.val := by rw [hi3v]
      simp only [hlt, ↓reduceIte, hi1, bind_ok, sindex_ok o i1 (by omega), hi3,
        sindex_ok o i3 (by omega)]
      rw [seg_cons o (a0.val + k.val) a1.val (by omega) ha,
        seg_cons o (b0.val + k.val) _ (by omega) hb]
      have x1 : o.val[i1.val]'(by omega) = o.val[a0.val + k.val]'(by omega) := by
        simp only [hi1v']
      have x3 : o.val[i3.val]'(by omega) = o.val[b0.val + k.val]'(by omega) := by
        simp only [hi3v']
      rw [x1, x3]
      by_cases he : o.val[a0.val + k.val]'(by omega) = o.val[b0.val + k.val]'(by omega)
      · have hne : (o.val[a0.val + k.val]'(by omega) != o.val[b0.val + k.val]'(by omega)) =
            false := by simp [he]
        obtain ⟨k1, hk1, hk1v⟩ := usize_add k 1#usize (by have := o.property; scalar_tac)
        have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; simp
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hk1, bind_ok]
        rw [ih k1 (by omega) (by omega), hk1v', he]
        simp only [List.cons.injEq, true_and]
        congr 3
      · have hne : (o.val[a0.val + k.val]'(by omega) != o.val[b0.val + k.val]'(by omega)) =
            true := by simpa using he
        simp only [hne, ↓reduceIte, List.cons.injEq]
        simp [he]
    · have hkv : k.val = a1.val - a0.val := by
        have := (UScalar.lt_equiv k d).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      rw [seg_nil o _ _ (by omega), seg_nil o _ _ (by omega)]
      simp

/-- `same_octets` compares two ranges octet for octet. -/
theorem same_octets_spec (o : Slice U8) (a0 a1 b0 b1 : Usize) (ha : a0.val ≤ a1.val)
    (ha1 : a1.val ≤ o.val.length) (hb : b0.val ≤ b1.val) (hb1 : b1.val ≤ o.val.length) :
    fictionet_engine_http2.fields.same_octets o a0 a1 b0 b1 =
      ok (decide (seg o a0.val a1.val = seg o b0.val b1.val)) := by
  unfold fictionet_engine_http2.fields.same_octets
  obtain ⟨d, hd, hdv⟩ := usize_sub a1 a0 ha
  obtain ⟨e, he, hev⟩ := usize_sub b1 b0 hb
  simp only [hd, he, bind_ok]
  by_cases hl : a1.val - a0.val = b1.val - b0.val
  · have hde : d = e := UScalar.eq_of_val_eq (by rw [hdv, hev]; exact hl)
    simp only [hde, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [same_octets_loop_spec o a0 a1 b0 ha ha1 (by omega) _ 0#usize le_rfl (by simp)]
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero,
      show b0.val + (a1.val - a0.val) = b1.val by omega]
  · have hne : (d != e) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply hl; rw [← hdv, ← hev, h]
    simp only [hne, ↓reduceIte, ok.injEq]
    symm
    simp only [decide_eq_false_iff_not]
    intro h
    have := congrArg List.length h
    rw [seg_length o _ _ ha1, seg_length o _ _ hb1] at this
    exact hl this

/-- RFC 9113 section 8.1.1: `same_number` decides whether two digit ranges
stand for the same number (as `decimal` reads them), when the first has no
leading zero (`content_length` keeps the first value that way). -/
theorem same_number_spec (o : Slice U8) (a0 a1 b0 b1 : Usize) (ha : a0.val ≤ a1.val)
    (ha1 : a1.val ≤ o.val.length) (hb : b0.val ≤ b1.val) (hb1 : b1.val ≤ o.val.length)
    (da : (seg o a0.val a1.val).all isDigit = true) (na : NoLead (seg o a0.val a1.val))
    (db : (seg o b0.val b1.val).all isDigit = true) :
    fictionet_engine_http2.fields.same_number o (a0, a1) (b0, b1) =
      ok (decide (num 0 (seg o a0.val a1.val) = num 0 (seg o b0.val b1.val))) := by
  unfold fictionet_engine_http2.fields.same_number
  obtain ⟨t, ht, ht1, ht2, htn, htl, htd⟩ := significant_spec o b0 b1 hb hb1
  change (do let y ← fictionet_engine_http2.fields.significant o b0 b1
             fictionet_engine_http2.fields.same_octets o a0 a1 y b1) = _
  simp only [ht, bind_tc_ok, same_octets_spec o a0 a1 t b1 ha ha1 ht2 hb1, htn]
  congr 1
  simp only [decide_eq_decide]
  constructor
  · intro h; rw [h]
  · exact num_inj _ _ da (htd db) na htl

/-! ## `declared`: the number, or at least 2^64 -/

/-- RFC 9113 section 8.1.1: what the engine's `Declared` says about the
length the spec reads (the inner `Option Nat` of `contentLength`): none,
exactly that number, or a number of at least 2^64. -/
def DeclaredIs : fictionet_engine_http2.fields.Declared → Option Nat → Prop
  | .Absent, none => True
  | .Exactly v, some n => v.val = n
  | .Beyond, some n => 2 ^ 64 ≤ n
  | _, _ => False

theorem num_ge_acc (l : List U8) (hl : l.all isDigit = true) (acc : Nat) : acc ≤ num acc l := by
  rw [num_acc l hl acc]
  have : 1 ≤ 10 ^ l.length := Nat.one_le_pow _ _ (by omega)
  calc acc = acc * 1 := (Nat.mul_one _).symm
    _ ≤ acc * 10 ^ l.length := Nat.mul_le_mul_left _ this
    _ ≤ _ := Nat.le_add_right _ _

theorem cast_u8_u64 (p : U8) : (UScalar.cast .U64 p).val = p.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq; simp [UScalarTy.numBits]

theorem u64_max_val : core.num.U64.MAX.val = 18446744073709551615 := by
  simp [core.num.U64.MAX, U64.rMax]

theorem declared_loop_spec (o : Slice U8) (e : Usize) (he : e.val ≤ o.val.length) :
    ∀ (n : Nat) (value : U64) (at0 : Usize), e.val - at0.val ≤ n → at0.val ≤ e.val →
      (seg o at0.val e.val).all isDigit = true →
      ∃ d, fictionet_engine_http2.fields.declared_loop o e value at0 = ok d ∧
        DeclaredIs d (some (num value.val (seg o at0.val e.val))) := by
  intro n
  induction n with
  | zero =>
    intro value at0 hn hae _
    rw [fictionet_engine_http2.fields.declared_loop]
    have hlt : ¬ at0 < e := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [seg_nil o _ _ (by omega)]
    rfl
  | succ n ih =>
    intro value at0 hn hae hd
    rw [fictionet_engine_http2.fields.declared_loop]
    by_cases hlt : at0 < e
    · have hltv : at0.val < e.val := (UScalar.lt_equiv _ _).mp hlt
      rw [seg_cons o _ _ hltv he, List.all_cons, Bool.and_eq_true] at hd
      have hx := digit_of _ hd.1
      obtain ⟨i1, hi1, hi1v⟩ := scalar_sub (o.val[at0.val]'(by omega)) 48#u8 (by simpa using hx.1)
      have hc := cast_u8_u64 i1
      simp only [show (48#u8 : U8).val = 48 from rfl] at hi1v
      obtain ⟨i2, hi2, hi2v⟩ := scalar_sub core.num.U64.MAX (UScalar.cast .U64 i1)
        (by rw [hc, hi1v, u64_max_val]; omega)
      rw [hc, hi1v, u64_max_val] at hi2v
      obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec i2 (y := 10#u64) (by simp)
      simp only [show (10#u64 : U64).val = 10 from rfl] at hi3v
      simp only [hlt, ↓reduceIte, sindex_ok o at0 (by omega), bind_ok, hi1, lift, hi2, hi3]
      rw [seg_cons o _ _ hltv he, num_cons]
      by_cases hover : value > i3
      · have hov : i3.val < value.val := (UScalar.lt_equiv _ _).mp hover
        simp only [hover, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        show 2 ^ 64 ≤ _
        have := num_ge_acc _ hd.2 (value.val * 10 + (o.val[at0.val]'(by omega)).val - 48)
        rw [hi3v, hi2v] at hov
        omega
      · have hov : value.val ≤ i3.val := by
          have := (UScalar.lt_equiv i3 value).not.mp hover; omega
        rw [hi3v, hi2v] at hov
        simp only [hover, ↓reduceIte]
        obtain ⟨i4, hi4, hi4v⟩ := scalar_mul value 10#u64
          (by simp only [show (10#u64 : U64).val = 10 from rfl, UScalar.max_UScalarTy_U64_eq,
            U64.max_eq]; omega)
        simp only [show (10#u64 : U64).val = 10 from rfl] at hi4v
        obtain ⟨v1, hv1, hv1v⟩ := scalar_add i4 (UScalar.cast .U64 i1)
          (by rw [hi4v, hc, hi1v]; simp only [UScalar.max_UScalarTy_U64_eq, U64.max_eq]; omega)
        obtain ⟨a1, ha1, ha1v⟩ := usize_add at0 1#usize (by have := e.hBounds; scalar_tac)
        have ha1v' : a1.val = at0.val + 1 := by rw [ha1v]; simp
        simp only [hi4, bind_ok, hv1, ha1]
        obtain ⟨d, hdl, hdd⟩ := ih v1 a1 (by omega) (by omega) (by rw [ha1v']; exact hd.2)
        refine ⟨d, hdl, ?_⟩
        rw [hv1v, hi4v, hc, hi1v, ha1v'] at hdd
        have : value.val * 10 + (o.val[at0.val].val - 48) =
            value.val * 10 + o.val[at0.val].val - 48 := by omega
        rw [this] at hdd
        exact hdd
    · have hge : at0.val = e.val := by have := (UScalar.lt_equiv at0 e).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      rw [seg_nil o _ _ (by omega)]
      rfl

/-- RFC 9113 section 8.1.1: `declared` reads a digit range as the number
`decimal` reads, exactly below 2^64 and as `Beyond` from 2^64 on. -/
theorem declared_spec (o : Slice U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ o.val.length) (hd : (seg o a.val b.val).all isDigit = true) :
    ∃ d, fictionet_engine_http2.fields.declared o a b = ok d ∧
      DeclaredIs d (some (num 0 (seg o a.val b.val))) := by
  unfold fictionet_engine_http2.fields.declared
  obtain ⟨s, hs, hs1, hs2, hsn, hsl, hsd⟩ := significant_spec o a b hab hb
  obtain ⟨i, hi, hiv⟩ := usize_sub b s hs2
  simp only [hs, hi, bind_ok, hsn]
  by_cases h20 : i > 20#usize
  · have h20v : 20 < b.val - s.val := by
      have := (UScalar.lt_equiv _ _).mp h20; rw [hiv] at this; simpa using this
    simp only [h20, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    show 2 ^ 64 ≤ _
    have hsb : s.val < b.val := by omega
    have hcons := seg_cons o _ _ hsb hb
    have hdig := hsd hd
    rw [hcons] at hdig hsl ⊢
    have h1 := num_ge _ _ hdig (hsl _ rfl)
    have hlen : 20 ≤ (seg o (s.val + 1) b.val).length := by rw [seg_length o _ _ hb]; omega
    have h2 : 10 ^ 20 ≤ 10 ^ (seg o (s.val + 1) b.val).length :=
      Nat.pow_le_pow_right (by omega) hlen
    have h3 : (2 : Nat) ^ 64 ≤ 10 ^ 20 := by decide
    omega
  · simp only [h20, ↓reduceIte]
    obtain ⟨d, hdl, hdd⟩ := declared_loop_spec o b hb _ 0#u64 s le_rfl hs2 (hsd hd)
    exact ⟨d, hdl, hdd⟩

/-! ## `content_length` against the spec's `contentLength` -/

/-- `decimal` on engine octets: none for an empty or non-digit string,
else the number `num` reads. -/
theorem decimal_octets (l : List U8) :
    Http2Spec.Interface.decimal (l.map octet) =
      if l.isEmpty || !l.all isDigit then none else some (num 0 l) := by
  unfold Http2Spec.Interface.decimal num
  have h1 : (l.map octet).all (fun b => 48 ≤ b.toNat && b.toNat ≤ 57) = l.all isDigit := by
    rw [List.all_map]; congr 1; funext x; simp [isDigit_octet]
  rw [h1, List.foldl_map, List.isEmpty_map]
  simp only [octet_toNat]

/-- `contentLength` on the list of content-length values. -/
def lengthOf : List Http2Spec.Interface.Bytes → Option (Option Nat)
  | [] => some none
  | bs :: rest => match Http2Spec.Interface.decimal bs with
    | none => none
    | some n => if rest.all (fun v => Http2Spec.Interface.decimal v == some n) then some (some n)
      else none

theorem contentLength_eq (fs : List Http2Spec.Interface.Field) :
    Http2Spec.Interface.contentLength fs =
      lengthOf (Http2Spec.Interface.values fs "content-length") := by
  unfold Http2Spec.Interface.contentLength
  cases Http2Spec.Interface.values fs "content-length" <;> rfl

/-- What `content_length` returns, against what `contentLength` says. -/
def LengthIs : Option fictionet_engine_http2.fields.Declared → Option (Option Nat) → Prop
  | none, none => True
  | some d, some n => DeclaredIs d n
  | _, _ => False

/-- What the loop keeps: no content-length value yet, or the first one's
range past its leading zeros (digits, possibly empty when the value is all
zeros), a first value of that number, and every later value the same
number. -/
def SeenIs (o : Slice U8) : Bool → Usize → Usize → List Http2Spec.Interface.Bytes → Prop
  | false, _, _, vs => vs = []
  | true, a, b, vs => a.val ≤ b.val ∧ b.val ≤ o.val.length ∧
      (seg o a.val b.val).all isDigit = true ∧ NoLead (seg o a.val b.val) ∧
      ∃ v r, vs = v :: r ∧ Http2Spec.Interface.decimal v = some (num 0 (seg o a.val b.val)) ∧
        r.all (fun v => Http2Spec.Interface.decimal v == some (num 0 (seg o a.val b.val))) = true

theorem seg_ne_nil (o : Slice U8) (a b : Nat) (h : a < b) (hb : b ≤ o.val.length) :
    (seg o a b).isEmpty = false := by
  rw [seg_cons o a b h hb]; rfl

theorem decimal_seg (o : Slice U8) (a b : Nat) (h : a < b) (hb : b ≤ o.val.length)
    (hd : (seg o a b).all isDigit = true) :
    Http2Spec.Interface.decimal ((seg o a b).map octet) = some (num 0 (seg o a b)) := by
  rw [decimal_octets, seg_ne_nil o a b h hb, hd]; rfl

theorem length_end (o : Slice U8) (first last : Usize) (seen : Bool)
    (vs : List Http2Spec.Interface.Bytes) (hs : SeenIs o seen first last vs) :
    ∃ r, (if seen then do
            let d ← fictionet_engine_http2.fields.declared o first last
            ok (some d)
          else ok (some fictionet_engine_http2.fields.Declared.Absent)) = ok r ∧
      LengthIs r (lengthOf vs) := by
  cases seen with
  | false =>
    simp only [SeenIs] at hs
    subst hs
    exact ⟨_, rfl, trivial⟩
  | true =>
    obtain ⟨hab, hb, hd, _, v, r, hvs, hv, hr⟩ := hs
    obtain ⟨d, hdl, hdd⟩ := declared_spec o first last hab hb hd
    simp only [↓reduceIte, hdl, bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [hvs]
    simp only [lengthOf, hv, hr, ↓reduceIte]
    exact hdd

theorem content_length_loop_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    ∀ (n : Nat) (first last : Usize) (seen : Bool) (start i : Usize)
      (vs : List Http2Spec.Interface.Bytes),
      l.val.length - i.val ≤ n → start.val ≤ o.val.length → SeenIs o seen first last vs →
      ∃ r, fictionet_engine_http2.fields.content_length_loop o l first last seen start i = ok r ∧
        LengthIs r (lengthOf (vs ++ Http2Spec.Interface.values
          (decode ((o.val.map octet).drop start.val)
            ((l.val.drop i.val).map fun x => (x.name.val, x.value.val)))
          (wordText .ContentLength))) := by
  intro n
  induction n with
  | zero =>
    intro first last seen start i vs hn hs hseen
    rw [fictionet_engine_http2.fields.content_length_loop]
    have hlt : ¬ i < Slice.len l := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    simp only [hlt, ↓reduceIte, List.drop_of_length_le (show l.val.length ≤ i.val by omega),
      List.map_nil, decode, Http2Spec.Interface.values, List.filter_nil, List.append_nil]
    exact length_end o first last seen vs hseen
  | succ n ih =>
    intro first last seen start i vs hn hs hseen
    rw [fictionet_engine_http2.fields.content_length_loop]
    by_cases hlt : i < Slice.len l
    · have hi : i.val < l.val.length := by have := (UScalar.lt_equiv _ _).mp hlt; simpa using this
      obtain ⟨f, hf', hfs, hfn, hfv⟩ := bounds_spec o l start i hs hi
      have h1 : f.start.val ≤ f.name_end.val := by rw [hfn, hfs]; omega
      have h2 : f.name_end.val ≤ f.value_end.val := by rw [hfv]; omega
      have h3 : f.value_end.val ≤ o.val.length := by rw [hfv]; omega
      obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by have := l.property; scalar_tac)
      simp only [hlt, ↓reduceIte, hf', bind_ok,
        is_spec o f.start f.name_end .ContentLength h1 (by omega)]
      rw [List.drop_eq_getElem_cons hi, List.map_cons,
        decode_at o start.val f.name_end.val f.value_end.val _ _ _ hfn hfv, values_cons]
      have hname : (fieldAt o start.val f.name_end.val f.value_end.val).name =
          (seg o f.start.val f.name_end.val).map octet := by rw [hfs]; rfl
      have hvalue : (fieldAt o start.val f.name_end.val f.value_end.val).value =
          (seg o f.name_end.val f.value_end.val).map octet := rfl
      rw [hname, hvalue]
      have cont : ∀ (first1 last1 : Usize) (seen1 : Bool) (vs' : List Http2Spec.Interface.Bytes),
          SeenIs o seen1 first1 last1 vs' →
          ∃ r, fictionet_engine_http2.fields.content_length_loop o l first1 last1 seen1
              f.value_end i1 = ok r ∧
            LengthIs r (lengthOf (vs' ++ Http2Spec.Interface.values
              (decode (List.drop f.value_end.val (List.map octet o.val))
                (List.map (fun x => (x.name.val, x.value.val)) (List.drop (i.val + 1) l.val)))
              (wordText .ContentLength))) := by
        intro first1 last1 seen1 vs' hsi
        have := ih first1 last1 seen1 f.value_end i1 vs' (by rw [hi1v]; simp; omega) h3 hsi
        rw [hi1v] at this
        simpa using this
      by_cases hb : ((seg o f.start.val f.name_end.val).map octet ==
          Http2Spec.Interface.ascii (wordText .ContentLength)) = true
      · simp only [hb, ↓reduceIte, digits_spec o f.name_end f.value_end h3, bind_ok]
        -- the value of this content-length field
        by_cases hbad : f.name_end.val = f.value_end.val ∨
            (seg o f.name_end.val f.value_end.val).all isDigit = false
        · have hc : (decide (f.name_end = f.value_end) ||
              decide ¬((seg o f.name_end.val f.value_end.val).all isDigit = true)) = true := by
            rcases hbad with h | h
            · simp [UScalar.eq_of_val_eq h]
            · simp [h]
          simp only [hc, ↓reduceIte]
          refine ⟨_, rfl, ?_⟩
          have hnone : Http2Spec.Interface.decimal
              ((seg o f.name_end.val f.value_end.val).map octet) = none := by
            rw [decimal_octets]
            rcases hbad with h | h
            · rw [seg_nil o _ _ (by omega)]; rfl
            · simp [h]
          cases seen with
          | false =>
            simp only [SeenIs] at hseen; subst hseen
            simp only [List.nil_append, List.singleton_append, lengthOf, hnone]
            trivial
          | true =>
            obtain ⟨hab, hb', hd, _, v, r, hvs, hv, hr⟩ := hseen
            rw [hvs]
            simp only [List.cons_append, lengthOf, hv, List.all_append, List.all_cons, hnone]
            simp
            trivial
        · have hgood : f.name_end.val < f.value_end.val ∧
              (seg o f.name_end.val f.value_end.val).all isDigit = true := by
            simp only [not_or, Bool.not_eq_false] at hbad
            exact ⟨by omega, hbad.2⟩
          have hc : (decide (f.name_end = f.value_end) ||
              decide ¬((seg o f.name_end.val f.value_end.val).all isDigit = true)) = false := by
            have : f.name_end ≠ f.value_end := fun h => by rw [h] at hgood; omega
            simp [this, hgood.2]
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          have hdec := decimal_seg o _ _ hgood.1 h3 hgood.2
          cases seen with
          | false =>
            simp only [SeenIs] at hseen; subst hseen
            obtain ⟨s, hs, _, hs2, hsn, hsl, hsd⟩ := significant_spec o f.name_end f.value_end h2 h3
            simp only [hs, hi1, bind_ok]
            obtain ⟨r, hr, hri⟩ := cont s f.value_end true
              [(seg o f.name_end.val f.value_end.val).map octet]
              ⟨hs2, h3, hsd hgood.2, hsl, _, [], rfl, by rw [hdec, hsn], rfl⟩
            refine ⟨r, hr, ?_⟩
            simpa using hri
          | true =>
            obtain ⟨hab, hb', hd, hnl, v, r, hvs, hv, hr⟩ := hseen
            simp only [↓reduceIte, same_number_spec o first last f.name_end f.value_end hab
              hb' h2 h3 hd hnl hgood.2, bind_ok]
            by_cases heq : num 0 (seg o first.val last.val) =
                num 0 (seg o f.name_end.val f.value_end.val)
            · simp only [heq, decide_true, ↓reduceIte, hi1, bind_ok]
              obtain ⟨r', hr', hri'⟩ := cont first last true
                (vs ++ [(seg o f.name_end.val f.value_end.val).map octet])
                ⟨hab, hb', hd, hnl, v, r ++ [(seg o f.name_end.val f.value_end.val).map octet],
                  by rw [hvs]; rfl, hv,
                  by rw [List.all_append, hr, Bool.true_and]; simp [hdec, heq]⟩
              refine ⟨r', hr', ?_⟩
              simpa using hri'
            · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine ⟨_, rfl, ?_⟩
              rw [hvs]
              simp only [List.cons_append, lengthOf, hv, List.all_append, List.all_cons, hdec]
              have : (some (num 0 (seg o f.name_end.val f.value_end.val)) ==
                  some (num 0 (seg o first.val last.val))) = false := by
                simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
                exact fun h => heq h.symm
              simp [this]
              trivial
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
        obtain ⟨r, hr, hri⟩ := cont first last seen vs hseen
        refine ⟨r, hr, ?_⟩
        simpa using hri
    · have hge : l.val.length ≤ i.val := by
        have := (UScalar.lt_equiv i (Slice.len l)).not.mp hlt; simp at this; omega
      simp only [hlt, ↓reduceIte, List.drop_of_length_le hge, List.map_nil, decode,
        Http2Spec.Interface.values, List.filter_nil, List.map_nil, List.append_nil]
      exact length_end o first last seen vs hseen

/-- RFC 9113 section 8.1.1: `content_length` answers as the spec's
`contentLength` on the field list: `None` exactly where the spec says
malformed, `Absent` without the field, and otherwise the number every
content-length value carries (`Exactly` below 2^64, `Beyond` from 2^64). -/
theorem content_length_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    ∃ r, fictionet_engine_http2.fields.content_length o l = ok r ∧
      LengthIs r (Http2Spec.Interface.contentLength (Http2EngineClassify.fieldsOf o l)) := by
  unfold fictionet_engine_http2.fields.content_length
  obtain ⟨r, hr, hri⟩ := content_length_loop_spec o l _ 0#usize 0#usize false 0#usize 0#usize []
    le_rfl (by simp) rfl
  refine ⟨r, hr, ?_⟩
  rw [contentLength_eq]
  simpa [Http2EngineClassify.fieldsOf, wordText] using hri

#print axioms num_inj
#print axioms significant_spec
#print axioms same_number_spec
#print axioms declared_spec
#print axioms content_length_spec

end Http2EngineLength
