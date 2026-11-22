import Http1BridgeSendProtocol
import Http1BridgeFieldLength
import Http1BridgeIp
import Http1BridgeIpDecimal

/-! # Bridge: `send.rs`, `content_range` and `digits_less`

`send::digits_less` compares two runs of digits as the numbers they write,
of any size: leading zeros skipped, then the shorter run is the smaller
number, and runs of one length compare octet by octet (`digits_less_spec`).
`send::content_range` reads a Content-Range value as the reference's
`contentRangeB` does (`content_range_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Bridge.Range

/-! ## Decimal values -/

theorem foldl_dec (s : Bytes) (acc : Nat) :
    s.foldl (fun a x => a * 10 + digitVal x) acc = acc * 10 ^ s.length + decValue s := by
  induction s generalizing acc with
  | nil => simp [decValue]
  | cons x s ih =>
    simp only [List.foldl_cons, decValue, List.length_cons]
    rw [ih, ih (0 * 10 + digitVal x)]
    rw [Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10]
    omega

theorem decValue_cons (x : Http1Spec.Byte) (s : Bytes) :
    decValue (x :: s) = digitVal x * 10 ^ s.length + decValue s := by
  have := foldl_dec s (0 * 10 + digitVal x)
  simpa [decValue] using this

theorem digit_toNat {x : Http1Spec.Byte} (h : isDigit x = true) :
    48 ≤ x.toNat ∧ x.toNat ≤ 57 := by
  simpa [isDigit, UInt8.le_iff_toNat_le] using h

theorem digitVal_le {x : Http1Spec.Byte} (h : isDigit x = true) : digitVal x ≤ 9 := by
  have := digit_toNat h
  simp only [digitVal]
  omega

theorem decValue_lt : ∀ (s : Bytes), s.all isDigit = true → decValue s < 10 ^ s.length
  | [], _ => by simp [decValue]
  | x :: s, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [decValue_cons, List.length_cons, Nat.pow_succ]
    have h1 := digitVal_le h.1
    have h2 := decValue_lt s h.2
    have h3 : digitVal x * 10 ^ s.length ≤ 9 * 10 ^ s.length := Nat.mul_le_mul_right _ h1
    omega

theorem digitVal_pos {x : Http1Spec.Byte} (h : isDigit x = true) (hz : x ≠ bZero) :
    1 ≤ digitVal x := by
  have hd := digit_toNat h
  have : x.toNat ≠ 48 := by
    intro h48
    exact hz (UInt8.toNat_inj.mp (by rw [h48]; rfl))
  simp only [digitVal]
  omega

theorem decValue_ge (x : Http1Spec.Byte) (s : Bytes) (hx : isDigit x = true) (hz : x ≠ bZero) :
    10 ^ s.length ≤ decValue (x :: s) := by
  rw [decValue_cons]
  have := Nat.mul_le_mul_right (10 ^ s.length) (digitVal_pos hx hz)
  omega

/-- Two runs of digits of one length, compared octet by octet from the front. -/
def lexLess : Bytes → Bytes → Bool
  | x :: xs, y :: ys => if x = y then lexLess xs ys else decide (x < y)
  | _, _ => false

theorem digit_lt_iff {x y : Http1Spec.Byte} (hx : isDigit x = true) (hy : isDigit y = true) :
    x < y ↔ digitVal x < digitVal y := by
  have h1 := digit_toNat hx
  have h2 := digit_toNat hy
  rw [UInt8.lt_iff_toNat_lt]
  simp only [digitVal]
  omega

theorem lex_dec : ∀ (xs ys : Bytes), xs.all isDigit = true → ys.all isDigit = true →
    xs.length = ys.length → lexLess xs ys = decide (decValue xs < decValue ys)
  | [], [], _, _, _ => by simp [lexLess, decValue]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, hx, hy, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hx hy
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [decValue_cons, decValue_cons, ← hl]
    simp only [lexLess]
    have bx := decValue_lt xs hx.2
    have byy := decValue_lt ys hy.2
    rw [← hl] at byy
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, lex_dec xs ys hx.2 hy.2 hl]
      generalize digitVal x * 10 ^ xs.length = A
      simp only [decide_eq_decide]
      omega
    · rw [ite_eq_right hxy]
      generalize hP : 10 ^ xs.length = P at bx byy
      rcases Nat.lt_or_gt_of_ne (fun h => hxy (Http1Bridge.Field.digitVal_injective hx.1 hy.1 h)) with hlt | hgt
      · have hlt' := (digit_lt_iff hx.1 hy.1).mpr hlt
        have hm : (digitVal x + 1) * P ≤ digitVal y * P := Nat.mul_le_mul_right _ hlt
        rw [Nat.succ_mul] at hm
        rw [decide_eq_decide]
        exact ⟨fun _ => by omega, fun _ => hlt'⟩
      · have hn : ¬ x < y := fun h => absurd ((digit_lt_iff hx.1 hy.1).mp h) (by omega)
        have hm : (digitVal y + 1) * P ≤ digitVal x * P := Nat.mul_le_mul_right _ hgt
        rw [Nat.succ_mul] at hm
        rw [decide_eq_decide]
        exact ⟨fun h => absurd h hn, fun h => by omega⟩

/-- With no leading zero, the shorter run of digits is the smaller number. -/
theorem len_dec (xs ys : Bytes) (hx : xs.all isDigit = true) (hy : ys.all isDigit = true)
    (hzy : ys.head? ≠ some bZero) (hl : xs.length < ys.length) :
    decValue xs < decValue ys := by
  cases ys with
  | nil => simp at hl
  | cons y ys =>
    simp only [List.all_cons, Bool.and_eq_true] at hy
    have hy0 : y ≠ bZero := fun h => hzy (by rw [h]; rfl)
    have h1 := decValue_lt xs hx
    have h2 := decValue_ge y ys hy.1 hy0
    have h3 : 10 ^ xs.length ≤ 10 ^ ys.length :=
      Nat.pow_le_pow_right (by decide) (by simp only [List.length_cons] at hl; omega)
    omega

theorem dropWhile_head_ne (s : Bytes) :
    (s.dropWhile (· == bZero)).head? ≠ some bZero := by
  intro h
  cases hd : s.dropWhile (· == bZero) with
  | nil => rw [hd] at h; cases h
  | cons x r =>
    rw [hd] at h
    have := Http1Spec.Ref.dropWhile_head (· == bZero) s x r hd
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact absurd this (by decide)

theorem all_dropWhile (p q : Http1Spec.Byte → Bool) (s : Bytes) (h : s.all q = true) :
    (s.dropWhile p).all q = true := by
  rw [Http1Bridge.Field.dropWhile_eq_drop]
  exact List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_of_mem_drop hx)

/-! ## The translated loops -/

theorem len_le_max (bytes : Slice U8) : bytes.val.length ≤ Usize.max := by scalar_tac

theorem cast16_lt_iff (a b : U8) :
    ((UScalar.cast .U16 a : U16) < UScalar.cast .U16 b) ↔ specByte a < specByte b := by
  change (UScalar.cast .U16 a : U16).val < (UScalar.cast .U16 b : U16).val ↔ _
  rw [Http1Bridge.cast16_val, Http1Bridge.cast16_val, UInt8.lt_iff_toNat_lt,
    Http1Bridge.specByte_val, Http1Bridge.specByte_val]

theorem cast16_eq_spec (a b : U8) :
    ((UScalar.cast .U16 a : U16) = UScalar.cast .U16 b) ↔ specByte a = specByte b := by
  rw [Http1Bridge.cast16_eq_iff, Http1ChunkLine.specByte_eq_iff]

theorem spec_get (bytes : Slice U8) (i : Nat) (h : i < bytes.val.length) :
    (specBytes bytes.val)[i]'(by rw [Http1ChunkLine.specBytes_length]; exact h) =
      specByte (bytes.val[i]'h) := by
  simp [Http1ChunkLine.specBytes]

/-- `skip_zeros`' loop: the zeros at the front of `bytes[i..to]` skipped. -/
theorem skip_zeros_loop_spec (bytes : Slice U8) (stop : Usize)
    (hto : stop.val ≤ bytes.val.length) :
    ∀ (n : Nat) (i : Usize), stop.val - i.val = n → i.val ≤ stop.val →
      ∃ r : Usize, http1.send.skip_zeros_loop bytes stop i = ok r ∧
        r.val = i.val + ((((specBytes bytes.val).take stop.val).drop i.val).takeWhile
          (· == bZero)).length := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    have hie : i.val = stop.val := by omega
    have hc : ¬ (i < stop) := fun h => by
      have : i.val < stop.val := h
      omega
    rw [http1.send.skip_zeros_loop]
    simp only [Http1Bridge.at_eq, bind_ok, lift, hc, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨i, rfl, ?_⟩
    rw [hie, List.drop_of_length_le (by simp [Http1ChunkLine.specBytes_length])]
    simp
  | succ n ih =>
    intro i hn hi
    have hlt : i.val < bytes.val.length := by omega
    have hc : i < stop := by
      show i.val < stop.val
      omega
    have hmax := len_le_max bytes
    rw [http1.send.skip_zeros_loop]
    simp only [Http1Bridge.at_lt bytes i hlt, bind_ok, lift]
    have hS : ((specBytes bytes.val).take stop.val).drop i.val =
        specByte (bytes.val[i.val]'hlt) ::
          ((specBytes bytes.val).take stop.val).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [Http1ChunkLine.specBytes_length]; omega)]
      simp [Http1ChunkLine.specBytes]
    have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      Http1Bridge.wadd_val _ _ (by simp; omega)
    by_cases hz : specByte (bytes.val[i.val]'hlt) = bZero
    · have he : (UScalar.cast .U16 (bytes.val[i.val]'hlt) : U16) = UScalar.cast .U16 48#u8 :=
        (Http1Bridge.Field.decimal_zero _).mpr hz
      simp only [hc, he, decide_true, Bool.and_self, ↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := ih _ (by rw [hi1]; omega) (by rw [hi1]; omega)
      refine ⟨r, hr, ?_⟩
      rw [hrv, hi1, hS, List.takeWhile_cons]
      simp [hz]
      omega
    · have he : ¬ (UScalar.cast .U16 (bytes.val[i.val]'hlt) : U16) = UScalar.cast .U16 48#u8 :=
        fun h => hz ((Http1Bridge.Field.decimal_zero _).mp h)
      simp only [hc, he, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
      refine ⟨i, rfl, ?_⟩
      rw [hS, List.takeWhile_cons]
      simp [hz]

/-- `digits_less`' loop over two runs of one length `la`, from `a` and `c`:
while the octets so far are the same, the result is `lexLess` of the rest. -/
theorem digits_less_loop_spec (bytes : Slice U8) (a c la : Usize)
    (ha : a.val + la.val ≤ bytes.val.length) (hc : c.val + la.val ≤ bytes.val.length) :
    ∀ (n : Nat) (i : Usize) (less same : Bool), la.val - i.val = n → i.val ≤ la.val →
      (same = true → less = false) →
      ∃ r, http1.send.digits_less_loop bytes a c la i less same = ok r ∧
        r = (if same then lexLess (((specBytes bytes.val).drop (a.val + i.val)).take
          (la.val - i.val)) (((specBytes bytes.val).drop (c.val + i.val)).take
          (la.val - i.val)) else less) := by
  have hmax := len_le_max bytes
  intro n
  induction n with
  | zero =>
    intro i less same hn hi hinv
    have hie : la.val - i.val = 0 := by omega
    have hcnd : ¬ (i < la) := fun h => by
      have : i.val < la.val := h
      omega
    rw [http1.send.digits_less_loop]
    simp only [hcnd, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨less, rfl, ?_⟩
    rw [hie]
    cases same
    · rfl
    · simp [lexLess, hinv rfl]
  | succ n ih =>
    intro i less same hn hi hinv
    have hlt : i.val < la.val := by omega
    have hcnd : i < la := hlt
    cases same with
    | false =>
      rw [http1.send.digits_less_loop]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨less, rfl, rfl⟩
    | true =>
      have hai : (core.num.Usize.wrapping_add a i).val = a.val + i.val :=
        Http1Bridge.wadd_val _ _ (by omega)
      have hci : (core.num.Usize.wrapping_add c i).val = c.val + i.val :=
        Http1Bridge.wadd_val _ _ (by omega)
      have hi1 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        Http1Bridge.wadd_val _ _ (by simp; omega)
      have hxa : (core.num.Usize.wrapping_add a i).val < bytes.val.length := by omega
      have hyc : (core.num.Usize.wrapping_add c i).val < bytes.val.length := by omega
      rw [http1.send.digits_less_loop]
      simp only [hcnd, decide_true, Bool.and_self, ↓reduceIte, lift, bind_ok,
        Http1Bridge.at_lt bytes _ hxa, Http1Bridge.at_lt bytes _ hyc]
      obtain ⟨r, hr, hrv⟩ := ih (core.num.Usize.wrapping_add i 1#usize)
        (decide ((UScalar.cast .U16 (bytes.val[(core.num.Usize.wrapping_add a i).val]'hxa) : U16) <
          UScalar.cast .U16 (bytes.val[(core.num.Usize.wrapping_add c i).val]'hyc)))
        (decide ((UScalar.cast .U16 (bytes.val[(core.num.Usize.wrapping_add a i).val]'hxa) : U16) =
          UScalar.cast .U16 (bytes.val[(core.num.Usize.wrapping_add c i).val]'hyc)))
        (by rw [hi1]; omega) (by rw [hi1]; omega)
        (fun h => by
          have h1 := of_decide_eq_true h
          rw [cast16_eq_spec] at h1
          apply decide_eq_false
          rw [cast16_lt_iff, h1]
          exact UInt8.lt_irrefl _)
      refine ⟨r, hr, ?_⟩
      rw [hrv, hi1]
      simp only [hai, hci]
      have hX : ∀ (p : Nat) (hp : p < bytes.val.length) (m : Nat),
          ((specBytes bytes.val).drop p).take (m + 1) =
            specByte (bytes.val[p]'hp) :: ((specBytes bytes.val).drop (p + 1)).take m := by
        intro p hp m
        rw [List.drop_eq_getElem_cons (by rw [Http1ChunkLine.specBytes_length]; exact hp),
          spec_get bytes p hp]
        rfl
      rw [show la.val - i.val = (la.val - (i.val + 1)) + 1 by omega,
        hX (a.val + i.val) (by omega), hX (c.val + i.val) (by omega)]
      simp only [lexLess, cast16_eq_spec, cast16_lt_iff, decide_eq_true_eq, Nat.add_assoc]

/-- `digits_less` on two runs of digits `bytes[a..b]` and `bytes[c..d]`: whether
the first is the smaller number. -/
theorem digits_less_spec (bytes : Slice U8) (a b c d : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ bytes.val.length) (hcd : c.val ≤ d.val) (hd : d.val ≤ bytes.val.length)
    (hX : (((specBytes bytes.val).take b.val).drop a.val).all isDigit = true)
    (hY : (((specBytes bytes.val).take d.val).drop c.val).all isDigit = true) :
    http1.send.digits_less bytes a b c d =
      ok (decide (decValue (((specBytes bytes.val).take b.val).drop a.val) <
        decValue (((specBytes bytes.val).take d.val).drop c.val))) := by
  have hmax := len_le_max bytes
  generalize hXd : ((specBytes bytes.val).take b.val).drop a.val = X at hX
  generalize hYd : ((specBytes bytes.val).take d.val).drop c.val = Y at hY
  have hXl : X.length = b.val - a.val := by
    rw [← hXd]; simp [Http1ChunkLine.specBytes_length]; omega
  have hYl : Y.length = d.val - c.val := by
    rw [← hYd]; simp [Http1ChunkLine.specBytes_length]; omega
  obtain ⟨a1, ha1, ha1v⟩ := skip_zeros_loop_spec bytes b hb _ a rfl hab
  obtain ⟨c1, hc1, hc1v⟩ := skip_zeros_loop_spec bytes d hd _ c rfl hcd
  rw [hXd] at ha1v
  rw [hYd] at hc1v
  obtain ⟨zx, hzx⟩ : ∃ z, (X.takeWhile (· == bZero)).length = z := ⟨_, rfl⟩
  obtain ⟨zy, hzy⟩ : ∃ z, (Y.takeWhile (· == bZero)).length = z := ⟨_, rfl⟩
  rw [hzx] at ha1v
  rw [hzy] at hc1v
  have hzX := Http1Bridge.Field.takeWhile_length_le (· == bZero) X
  have hzY := Http1Bridge.Field.takeWhile_length_le (· == bZero) Y
  rw [hzx] at hzX
  rw [hzy] at hzY
  have ha1b : a1.val ≤ b.val := by omega
  have hc1d : c1.val ≤ d.val := by omega
  have hla : (core.num.Usize.wrapping_sub b a1).val = b.val - a1.val :=
    Http1Bridge.wsub_val _ _ ha1b
  have hlc : (core.num.Usize.wrapping_sub d c1).val = d.val - c1.val :=
    Http1Bridge.wsub_val _ _ hc1d
  -- the runs without their leading zeros
  have hX' : X.dropWhile (· == bZero) =
      ((specBytes bytes.val).drop a1.val).take (b.val - a1.val) := by
    rw [Http1Bridge.Field.dropWhile_eq_drop, hzx, ← hXd, List.drop_drop, List.drop_take]
    congr 2 <;> omega
  have hY' : Y.dropWhile (· == bZero) =
      ((specBytes bytes.val).drop c1.val).take (d.val - c1.val) := by
    rw [Http1Bridge.Field.dropWhile_eq_drop, hzy, ← hYd, List.drop_drop, List.drop_take]
    congr 2 <;> omega
  have hvX := Http1Bridge.Field.decValue_drop_zero X
  have hvY := Http1Bridge.Field.decValue_drop_zero Y
  have hdX := all_dropWhile (· == bZero) isDigit X hX
  have hdY := all_dropWhile (· == bZero) isDigit Y hY
  have hlX : (X.dropWhile (· == bZero)).length = b.val - a1.val := by
    rw [hX']; simp [Http1ChunkLine.specBytes_length]; omega
  have hlY : (Y.dropWhile (· == bZero)).length = d.val - c1.val := by
    rw [hY']; simp [Http1ChunkLine.specBytes_length]; omega
  unfold http1.send.digits_less http1.send.skip_zeros
  rw [ha1, bind_ok, hc1, bind_ok]
  simp only [lift, bind_ok]
  by_cases hne : core.num.Usize.wrapping_sub b a1 = core.num.Usize.wrapping_sub d c1
  · simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hlv : b.val - a1.val = d.val - c1.val := by
      rw [← hla, ← hlc, hne]
    obtain ⟨r, hr, hrv⟩ := digits_less_loop_spec bytes a1 c1 (core.num.Usize.wrapping_sub d c1)
      (by rw [hlc]; omega) (by rw [hlc]; omega) _ 0#usize false true rfl (by simp)
      (fun _ => rfl)
    rw [hr, hrv]
    simp only [↓reduceIte]
    have h0 : (0#usize : Usize).val = 0 := by simp
    rw [h0, Nat.add_zero, Nat.add_zero, Nat.sub_zero, hlc, ← hlv, ← hX', hlv, ← hY', ← hvX,
      ← hvY]
    rw [lex_dec _ _ hdX hdY (by rw [hlX, hlY, hlv])]
  · have hne' : (core.num.Usize.wrapping_sub b a1 != core.num.Usize.wrapping_sub d c1) = true := by
      simpa using hne
    simp only [hne', ↓reduceIte]
    have hlv : b.val - a1.val ≠ d.val - c1.val := by
      intro h
      exact hne (UScalar.eq_of_val_eq (by rw [hla, hlc, h]))
    have hlt_iff : (core.num.Usize.wrapping_sub b a1 < core.num.Usize.wrapping_sub d c1) ↔
        decValue (X.dropWhile (· == bZero)) < decValue (Y.dropWhile (· == bZero)) := by
      change (core.num.Usize.wrapping_sub b a1).val < (core.num.Usize.wrapping_sub d c1).val ↔ _
      rw [hla, hlc]
      constructor
      · intro h
        exact len_dec _ _ hdX hdY (dropWhile_head_ne Y) (by rw [hlX, hlY]; exact h)
      · intro h
        apply Classical.byContradiction
        intro hge
        have hgt : d.val - c1.val < b.val - a1.val := by omega
        have := len_dec _ _ hdY hdX (dropWhile_head_ne X) (by rw [hlX, hlY]; exact hgt)
        exact absurd h (Nat.not_lt.mpr (Nat.le_of_lt this))
    simp only [ok.injEq, decide_eq_decide]
    rw [← hvX, ← hvY]
    exact hlt_iff

/-! ## `content_range` -/

/-- What `content_range` computes, over the spec's octets and the positions
the Rust walks: the range unit up to its SP at `n`, then `*/` and a complete
length, or the first position (`f` digits), `-`, the last position (`l`
digits), `/`, and `*` or a complete length (`k` digits) from `t`. -/
def crR (s : Bytes) : Bool :=
  let n := (s.takeWhile isTchar).length
  if n = 0 ∨ s[n]? ≠ some bSP then false else
  if s[n + 1]? = some bStar ∧ s[n + 2]? = some bSlash then
    let k := ((s.drop (n + 3)).takeWhile isDigit).length
    decide (k ≠ 0 ∧ n + 3 + k = s.length)
  else
  let f := ((s.drop (n + 1)).takeWhile isDigit).length
  if f = 0 ∨ s[n + 1 + f]? ≠ some rangeRespB.bDashC then false else
  let l := ((s.drop (n + 1 + f + 1)).takeWhile isDigit).length
  if l = 0 ∨ s[n + 1 + f + 1 + l]? ≠ some bSlash then false else
  if decValue ((s.take (n + 1 + f + 1 + l)).drop (n + 1 + f + 1)) <
      decValue ((s.take (n + 1 + f)).drop (n + 1)) then false else
  let t := n + 1 + f + 1 + l + 1
  if s[t]? = some bStar ∧ t + 1 = s.length then true else
  let k := ((s.drop t).takeWhile isDigit).length
  decide (k ≠ 0 ∧ t + k = s.length) &&
    decide (decValue ((s.take (n + 1 + f + 1 + l)).drop (n + 1 + f + 1)) <
      decValue ((s.take (t + k)).drop t))

theorem at16_is (bytes : Slice U8) (p : Nat) (k : U8) :
    at16 bytes.val p = UScalar.cast .U16 k ↔ (specBytes bytes.val)[p]? = some (specByte k) := by
  by_cases h : p < bytes.val.length
  · rw [Http1Bridge.at16_lt _ _ h, cast16_eq_spec,
      List.getElem?_eq_getElem (by rw [Http1ChunkLine.specBytes_length]; exact h),
      spec_get bytes p h, Option.some.injEq]
  · rw [Http1Bridge.at16_ge _ _ (by omega),
      List.getElem?_eq_none (by rw [Http1ChunkLine.specBytes_length]; omega)]
    constructor
    · intro h'
      exact absurd h'.symm (Http1Bridge.cast16_ne_256 k)
    · intro h'
      cases h'

theorem at16_bne (bytes : Slice U8) (p : Nat) (k : U8) :
    (at16 bytes.val p != UScalar.cast .U16 k) =
      decide ((specBytes bytes.val)[p]? ≠ some (specByte k)) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, at16_is, decide_eq_true_eq]

theorem at16_beq (bytes : Slice U8) (p : Nat) (k : U8) :
    decide (at16 bytes.val p = UScalar.cast .U16 k) =
      decide ((specBytes bytes.val)[p]? = some (specByte k)) := by
  rw [decide_eq_decide, at16_is]

theorem usize_beq (a b : Usize) : decide (a = b) = decide (a.val = b.val) := by
  rw [decide_eq_decide]
  exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩

theorem usize_bne (a b : Usize) : (a != b) = decide (a.val ≠ b.val) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, decide_eq_true_eq]
  exact ⟨fun h h' => h (UScalar.eq_of_val_eq h'), fun h h' => h (by rw [h'])⟩

theorem port_eq (bytes : Slice U8) (frm : Usize) :
    ∃ e : Usize, http1.uri.port bytes frm = ok e ∧
      e.val = frm.val + (((specBytes bytes.val).drop frm.val).takeWhile isDigit).length := by
  obtain ⟨e, he, hev⟩ := Http1Bridge.port_spec bytes frm
  rw [Http1ChunkLine.specBytes_drop] at hev
  exact ⟨e, he, hev⟩

theorem run_eq (S : Bytes) (a : Nat) :
    (S.take (a + ((S.drop a).takeWhile isDigit).length)).drop a = (S.drop a).takeWhile isDigit := by
  rw [List.drop_take, Nat.add_sub_cancel_left]
  exact Http1Bridge.take_run _ _

/-- The digits of a run, as `digits_less` takes them. -/
theorem run_digits (S : Bytes) (a : Nat) :
    ((S.take (a + ((S.drop a).takeWhile isDigit).length)).drop a).all isDigit = true := by
  rw [run_eq]
  exact Http1Spec.Ref.takeWhile_all _ _

theorem run_le (S : Bytes) (a : Nat) (ha : a ≤ S.length) :
    a + ((S.drop a).takeWhile isDigit).length ≤ S.length := by
  have := Http1Bridge.Field.takeWhile_length_le isDigit (S.drop a)
  rw [List.length_drop] at this
  omega

theorem sp_spec : specByte 32#u8 = bSP := rfl
theorem star_spec : specByte 42#u8 = bStar := rfl
theorem slash_spec : specByte 47#u8 = bSlash := rfl
theorem dash_spec : specByte 45#u8 = rangeRespB.bDashC := rfl

theorem bne_sp (bytes : Slice U8) (p : Nat) :
    (at16 bytes.val p != UScalar.cast .U16 32#u8) =
      decide ((specBytes bytes.val)[p]? ≠ some bSP) := at16_bne bytes p 32#u8

theorem bne_dash (bytes : Slice U8) (p : Nat) :
    (at16 bytes.val p != UScalar.cast .U16 45#u8) =
      decide ((specBytes bytes.val)[p]? ≠ some rangeRespB.bDashC) := at16_bne bytes p 45#u8

theorem bne_slash (bytes : Slice U8) (p : Nat) :
    (at16 bytes.val p != UScalar.cast .U16 47#u8) =
      decide ((specBytes bytes.val)[p]? ≠ some bSlash) := at16_bne bytes p 47#u8

theorem beq_star (bytes : Slice U8) (p : Nat) :
    decide (at16 bytes.val p = UScalar.cast .U16 42#u8) =
      decide ((specBytes bytes.val)[p]? = some bStar) := at16_beq bytes p 42#u8

theorem beq_slash (bytes : Slice U8) (p : Nat) :
    decide (at16 bytes.val p = UScalar.cast .U16 47#u8) =
      decide ((specBytes bytes.val)[p]? = some bSlash) := at16_beq bytes p 47#u8

theorem some_lt {S : Bytes} {p : Nat} {x : Http1Spec.Byte} (h : S[p]? = some x) : p < S.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem or_dec {P Q : Prop} [Decidable P] [Decidable Q] :
    ((decide P || decide Q) = true) ↔ (P ∨ Q) := by
  simp

theorem and_dec {P Q : Prop} [Decidable P] [Decidable Q] :
    ((decide P && decide Q) = true) ↔ (P ∧ Q) := by
  simp

theorem dec_true {P : Prop} [Decidable P] : (decide P = true) ↔ P := decide_eq_true_iff

/-- `send::content_range` computes `crR` of the value's octets. -/
theorem content_range_spec (bytes : Slice U8) :
    http1.send.content_range bytes = ok (crR (specBytes bytes.val)) := by
  have hmax := len_le_max bytes
  have hSl : (specBytes bytes.val).length = bytes.val.length := Http1ChunkLine.specBytes_length _
  have hlen : (Slice.len bytes).val = bytes.val.length := Slice.len_val bytes
  obtain ⟨n, hn, hnv⟩ := leading_short_spec ascii.Token.Insts.Fictionet_codecAsciiClass _
    Http1ChunkLine.token_spec bytes
  rw [Http1Bridge.cnt_specBytes] at hnv
  have h0 : (0#usize : Usize).val = 0 := by simp
  unfold http1.send.content_range crR
  simp only [hn, bind_ok, Http1Bridge.at_eq, lift, bne_sp, bne_dash, bne_slash, beq_star,
    beq_slash, usize_beq, usize_bne, h0, hlen]
  rw [← hnv]
  generalize hS : specBytes bytes.val = S at hSl
  -- the range unit and its SP
  split
  · rename_i hc
    rw [or_dec] at hc
    simp only [hc, ↓reduceIte]
  rename_i hc
  rw [or_dec, not_or, not_not] at hc
  obtain ⟨hn0, hsp⟩ := hc
  have hnl := some_lt hsp
  have h1 : ¬ (n.val = 0 ∨ S[n.val]? ≠ some bSP) := by
    rintro (h | h)
    · exact hn0 h
    · exact h hsp
  simp only [h1, ↓reduceIte]
  have hr : (core.num.Usize.wrapping_add n 1#usize).val = n.val + 1 :=
    Http1Bridge.wadd_val _ _ (by simp; omega)
  -- `*/` and a complete length
  have hc2 : (decide (S[(core.num.Usize.wrapping_add n 1#usize).val]? = some bStar) &&
      decide (S[(core.num.Usize.wrapping_add (core.num.Usize.wrapping_add n 1#usize)
        1#usize).val]? = some bSlash)) =
      decide (S[n.val + 1]? = some bStar ∧ S[n.val + 2]? = some bSlash) := by
    rw [hr]
    by_cases h2 : S[n.val + 1]? = some bStar
    · have hlt := some_lt h2
      rw [Http1Bridge.wadd_val _ _ (by rw [hr]; simp; omega), hr]
      simp [h2]
    · simp [h2]
  rw [hc2]
  split
  · rename_i hc
    rw [dec_true] at hc
    simp only [hc, and_self, ↓reduceIte]
    have hlt := some_lt hc.2
    have hf : (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add n 1#usize)
        2#usize).val = n.val + 3 := by
      rw [Http1Bridge.wadd_val _ _ (by rw [hr]; simp; omega), hr]
      simp
    obtain ⟨e, he, hev⟩ := port_eq bytes (core.num.Usize.wrapping_add
      (core.num.Usize.wrapping_add n 1#usize) 2#usize)
    rw [he, bind_ok, hev, hf, hS]
    simp only [ok.injEq]
    rw [Bool.eq_iff_iff, and_dec, dec_true, hSl]
    constructor <;> intro h <;> omega
  rename_i hc
  rw [dec_true] at hc
  simp only [hc, ↓reduceIte]
  -- the first position
  obtain ⟨e1, he1, he1v⟩ := port_eq bytes (core.num.Usize.wrapping_add n 1#usize)
  rw [hS, hr] at he1v
  rw [he1, bind_ok, he1v, hr]
  generalize hf : ((S.drop (n.val + 1)).takeWhile isDigit).length = f at he1v ⊢
  split
  · rename_i hc
    rw [or_dec] at hc
    have : f = 0 ∨ S[n.val + 1 + f]? ≠ some rangeRespB.bDashC := by
      rcases hc with h | h
      · exact Or.inl (by omega)
      · exact Or.inr h
    simp only [this, ↓reduceIte]
  rename_i hc
  rw [or_dec, not_or, not_not] at hc
  obtain ⟨hf0, hdash⟩ := hc
  have hdl := some_lt hdash
  have h3 : ¬ (f = 0 ∨ S[n.val + 1 + f]? ≠ some rangeRespB.bDashC) := by
    rintro (h | h)
    · exact hf0 (by omega)
    · exact h hdash
  simp only [h3, ↓reduceIte]
  have hl1 : (core.num.Usize.wrapping_add e1 1#usize).val = n.val + 1 + f + 1 :=
    by rw [Http1Bridge.wadd_val _ _ (by simp; omega), he1v]; simp
  -- the last position
  obtain ⟨e2, he2, he2v⟩ := port_eq bytes (core.num.Usize.wrapping_add e1 1#usize)
  rw [hS, hl1] at he2v
  rw [he2, bind_ok, he2v, hl1]
  generalize hl : ((S.drop (n.val + 1 + f + 1)).takeWhile isDigit).length = l at he2v ⊢
  split
  · rename_i hc
    rw [or_dec] at hc
    have : l = 0 ∨ S[n.val + 1 + f + 1 + l]? ≠ some bSlash := by
      rcases hc with h | h
      · exact Or.inl (by omega)
      · exact Or.inr h
    simp only [this, ↓reduceIte]
  rename_i hc
  rw [or_dec, not_or, not_not] at hc
  obtain ⟨hl0, hsl⟩ := hc
  have hsll := some_lt hsl
  have h4 : ¬ (l = 0 ∨ S[n.val + 1 + f + 1 + l]? ≠ some bSlash) := by
    rintro (h | h)
    · exact hl0 (by omega)
    · exact h hsl
  simp only [h4, ↓reduceIte]
  -- first ≤ last
  have hd1 := digits_less_spec bytes (core.num.Usize.wrapping_add e1 1#usize) e2
    (core.num.Usize.wrapping_add n 1#usize) e1 (by rw [hl1, he2v]; omega)
    (by rw [he2v]; omega) (by rw [hr, he1v]; omega) (by rw [he1v]; omega)
    (by rw [hS, hl1, he2v, ← hl]; exact run_digits S _)
    (by rw [hS, hr, he1v, ← hf]; exact run_digits S _)
  rw [hd1, bind_ok, hS, hl1, he2v, hr, he1v]
  split
  · rename_i hc
    rw [dec_true] at hc
    simp only [hc, ↓reduceIte]
  rename_i hc
  rw [dec_true] at hc
  simp only [hc, ↓reduceIte]
  have ht : (core.num.Usize.wrapping_add e2 1#usize).val = n.val + 1 + f + 1 + l + 1 := by
    rw [Http1Bridge.wadd_val _ _ (by simp; omega), he2v]
    simp
  -- `*`, or a complete length
  have hc5 : (decide (S[(core.num.Usize.wrapping_add e2 1#usize).val]? = some bStar) &&
      decide ((core.num.Usize.wrapping_add (core.num.Usize.wrapping_add e2 1#usize)
        1#usize).val = bytes.val.length)) =
      decide (S[n.val + 1 + f + 1 + l + 1]? = some bStar ∧
        n.val + 1 + f + 1 + l + 1 + 1 = S.length) := by
    rw [ht, hSl]
    by_cases h5 : S[n.val + 1 + f + 1 + l + 1]? = some bStar
    · have hlt := some_lt h5
      rw [Http1Bridge.wadd_val _ _ (by rw [ht]; simp; omega), ht]
      simp [h5]
    · simp [h5]
  rw [hc5]
  split
  · rename_i hc
    rw [dec_true] at hc
    simp only [hc, and_self, ↓reduceIte]
  rename_i hc
  rw [dec_true] at hc
  simp only [hc, ↓reduceIte]
  obtain ⟨e3, he3, he3v⟩ := port_eq bytes (core.num.Usize.wrapping_add e2 1#usize)
  rw [hS, ht] at he3v
  have hd2 := digits_less_spec bytes (core.num.Usize.wrapping_add e1 1#usize) e2
    (core.num.Usize.wrapping_add e2 1#usize) e3 (by rw [hl1, he2v]; omega)
    (by rw [he2v]; omega) (by rw [ht, he3v]; omega) (by rw [he3v]; exact hSl ▸ run_le S _ (by omega))
    (by rw [hS, hl1, he2v, ← hl]; exact run_digits S _)
    (by rw [hS, ht, he3v]; exact run_digits S _)
  rw [he3, bind_ok, hd2, bind_ok, hS, hl1, he2v, ht, he3v]
  simp only [ok.injEq]
  congr 1
  rw [Bool.eq_iff_iff, and_dec, dec_true, hSl]
  constructor <;> intro h <;> omega

/-! ## `crR` is the reference's `contentRangeB` -/

/-- A range-resp as `crR` reads it after the range unit's SP, positions
counted from there. -/
def crResp (r : Bytes) : Bool :=
  let f := (r.takeWhile isDigit).length
  if f = 0 ∨ r[f]? ≠ some rangeRespB.bDashC then false else
  let l := ((r.drop (f + 1)).takeWhile isDigit).length
  if l = 0 ∨ r[f + 1 + l]? ≠ some bSlash then false else
  if decValue ((r.take (f + 1 + l)).drop (f + 1)) < decValue (r.take f) then false else
  let t := f + 1 + l + 1
  if r[t]? = some bStar ∧ t + 1 = r.length then true else
  let k := ((r.drop t).takeWhile isDigit).length
  decide (k ≠ 0 ∧ t + k = r.length) &&
    decide (decValue ((r.take (f + 1 + l)).drop (f + 1)) < decValue ((r.take (t + k)).drop t))

/-- What follows the range unit's SP, as `crR` reads it. -/
def crRest (r : Bytes) : Bool :=
  if r[0]? = some bStar ∧ r[1]? = some bSlash then
    let k := ((r.drop 2).takeWhile isDigit).length
    decide (k ≠ 0 ∧ 2 + k = r.length)
  else crResp r

theorem tw_len_iff (p : Http1Spec.Byte → Bool) : ∀ c : Bytes,
    (c.takeWhile p).length = c.length ↔ c.all p = true
  | [] => by simp
  | x :: t => by
    have ih := tw_len_iff p t
    cases hx : p x
    · simp [hx]
    · simp [hx, ih]

theorem clv_iff (c : Bytes) :
    contentLengthValueB c = decide ((c.takeWhile isDigit).length ≠ 0 ∧
      (c.takeWhile isDigit).length = c.length) := by
  rw [Bool.eq_iff_iff, dec_true, tw_len_iff]
  unfold contentLengthValueB
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    refine ⟨fun h0 => h.1 (List.length_eq_zero_iff.mp ?_), h.2⟩
    rw [← (tw_len_iff isDigit c).mpr h.2]
    exact h0
  · rintro ⟨h1, h2⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    refine ⟨fun h => h1 (by rw [h]; rfl), h2⟩

theorem star_only (r : Bytes) (t : Nat) (ht : t ≤ r.length) :
    (r.drop t == [bStar]) = decide (r[t]? = some bStar ∧ t + 1 = r.length) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, dec_true]
  constructor
  · intro h
    have hl := congrArg List.length h
    rw [List.length_drop] at hl
    have h0 := congrArg (·[0]?) h
    simp only [List.getElem?_drop, Nat.add_zero] at h0
    exact ⟨by simpa using h0, by simp at hl; omega⟩
  · rintro ⟨h1, h2⟩
    rw [List.drop_eq_getElem_cons (some_lt h1), List.drop_of_length_le (by omega)]
    simp [List.getElem?_eq_getElem (some_lt h1)] at h1
    rw [h1]

theorem crResp_eq (r : Bytes) : crResp r = rangeRespB r := by
  unfold crResp rangeRespB
  simp only []
  rw [Http1Bridge.Field.dropWhile_eq_drop isDigit r]
  generalize hf : (r.takeWhile isDigit).length = f
  have hfirst : r.takeWhile isDigit = r.take f := by
    rw [← hf]; exact (Http1Bridge.take_run _ _).symm
  rw [hfirst]
  by_cases h1 : f = 0 ∨ r[f]? ≠ some rangeRespB.bDashC
  · simp only [h1, ↓reduceIte]
    rcases h1 with h | h
    · subst h
      cases hd : r.drop 0 with
      | nil => rfl
      | cons x r1 =>
        simp only [List.take_zero]
        cases r1.dropWhile isDigit <;> simp [contentLengthValueB]
    · cases hd : r.drop f with
      | nil => rfl
      | cons x r1 =>
        have hx : r[f]? = some x := by
          rw [← Nat.add_zero f, ← List.getElem?_drop, hd]; rfl
        have hxd : (x == rangeRespB.bDashC) = false := by
          rw [beq_eq_false_iff_ne]
          intro hx'
          exact h (by rw [hx, hx'])
        simp only []
        cases r1.dropWhile isDigit <;> simp [hxd]
  rw [not_or, not_not] at h1
  obtain ⟨hf0, hdash⟩ := h1
  have h1 : ¬ (f = 0 ∨ r[f]? ≠ some rangeRespB.bDashC) := by
    rintro (h | h)
    · exact hf0 h
    · exact h hdash
  simp only [h1, ↓reduceIte]
  have hfl := some_lt hdash
  rw [List.drop_eq_getElem_cons hfl]
  simp only [List.getElem?_eq_getElem hfl, Option.some.injEq] at hdash
  rw [hdash]
  simp only [beq_self_eq_true, Bool.true_and]
  rw [Http1Bridge.Field.dropWhile_eq_drop isDigit (r.drop (f + 1))]
  generalize hl : ((r.drop (f + 1)).takeWhile isDigit).length = l
  have hlast : (r.drop (f + 1)).takeWhile isDigit = (r.drop (f + 1)).take l := by
    rw [← hl]; exact (Http1Bridge.take_run _ _).symm
  rw [hlast]
  have hlast' : (r.take (f + 1 + l)).drop (f + 1) = (r.drop (f + 1)).take l := by
    rw [List.drop_take]; congr 1; omega
  rw [hlast']
  have hidx : ∀ i, (r.drop (f + 1))[i]? = r[f + 1 + i]? := fun i => List.getElem?_drop
  by_cases h2 : l = 0 ∨ r[f + 1 + l]? ≠ some bSlash
  · simp only [h2, ↓reduceIte]
    rcases h2 with h | h
    · subst h
      cases (r.drop (f + 1)).drop 0 <;> simp [contentLengthValueB]
    · cases hd : (r.drop (f + 1)).drop l with
      | nil => rfl
      | cons y r2 =>
        have hy : r[f + 1 + l]? = some y := by
          rw [← hidx, ← Nat.add_zero l, ← List.getElem?_drop, hd]; rfl
        have hyd : (y == bSlash) = false := by
          rw [beq_eq_false_iff_ne]
          intro hy'
          exact h (by rw [hy, hy'])
        simp [hyd]
  rw [not_or, not_not] at h2
  obtain ⟨hl0, hsl⟩ := h2
  have h2 : ¬ (l = 0 ∨ r[f + 1 + l]? ≠ some bSlash) := by
    rintro (h | h)
    · exact hl0 h
    · exact h hsl
  simp only [h2, ↓reduceIte]
  have hsll := some_lt hsl
  have hd2 : (r.drop (f + 1)).drop l = bSlash :: r.drop (f + 1 + l + 1) := by
    rw [List.drop_drop, List.drop_eq_getElem_cons (by omega)]
    simp only [List.getElem?_eq_getElem hsll, Option.some.injEq] at hsl
    simp only [hsl]
  rw [hd2]
  simp only [beq_self_eq_true, Bool.true_and]
  have hcf : contentLengthValueB (r.take f) = true := by
    rw [← hfirst]
    simp only [contentLengthValueB, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff]
    exact ⟨fun h => hf0 (by rw [← hf, h]; rfl), Http1Spec.Ref.takeWhile_all _ _⟩
  have hcl : contentLengthValueB ((r.drop (f + 1)).take l) = true := by
    rw [← hlast]
    simp only [contentLengthValueB, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff]
    exact ⟨fun h => hl0 (by rw [← hl, h]; rfl), Http1Spec.Ref.takeWhile_all _ _⟩
  simp only [hcf, hcl, Bool.true_and]
  by_cases h3 : decValue ((r.drop (f + 1)).take l) < decValue (r.take f)
  · simp only [h3, ↓reduceIte]
    simp [Nat.not_le.mpr h3]
  simp only [h3, ↓reduceIte]
  simp only [Nat.not_lt.mp h3, decide_true, Bool.true_and]
  unfold completeB
  rw [star_only r (f + 1 + l + 1) (by omega)]
  generalize ht : f + 1 + l + 1 = t
  by_cases h4 : r[t]? = some bStar ∧ t + 1 = r.length
  · simp [h4]
  simp only [h4, ↓reduceIte, decide_false, Bool.false_or]
  rw [clv_iff]
  have htl : t ≤ r.length := by omega
  generalize hk : ((r.drop t).takeWhile isDigit).length = k
  rw [List.length_drop]
  have hcond : decide (k ≠ 0 ∧ k = r.length - t) = decide (k ≠ 0 ∧ t + k = r.length) := by
    rw [decide_eq_decide]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [hcond]
  by_cases h5 : k ≠ 0 ∧ t + k = r.length
  · have hk2 : (r.take (t + k)).drop t = r.drop t := by
      rw [List.drop_take, show t + k - t = k by omega, List.take_of_length_le (by
        rw [List.length_drop]; omega)]
    rw [hk2]
  · simp only [h5, decide_false, Bool.false_and]

theorem crRest_eq (r : Bytes) : crRest r = rangeRestB r := by
  unfold crRest
  match r with
  | x :: y :: c =>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      List.length_cons]
    simp only [rangeRestB, Bool.and_eq_true, beq_iff_eq]
    by_cases hxy : x = bStar ∧ y = bSlash
    · simp only [hxy, and_self, ↓reduceIte, List.drop_succ_cons, List.drop_zero]
      rw [clv_iff, Bool.eq_iff_iff, dec_true, dec_true]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    · simp only [hxy, ↓reduceIte]
      exact crResp_eq _
  | [] =>
    simp only [List.getElem?_nil, reduceCtorEq, false_and, ↓reduceIte, rangeRestB]
    exact crResp_eq _
  | [x] =>
    simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq, and_false,
      ↓reduceIte, rangeRestB]
    exact crResp_eq _

theorem crR_eq (s : Bytes) : crR s = contentRangeB s := by
  unfold crR contentRangeB
  simp only []
  rw [Http1Bridge.Field.dropWhile_eq_drop isTchar s]
  generalize hn : (s.takeWhile isTchar).length = n
  have htok : tokenB (s.takeWhile isTchar) = decide (n ≠ 0) := by
    unfold tokenB
    rw [Http1Spec.Ref.takeWhile_all, Bool.and_true, ← hn]
    cases s.takeWhile isTchar <;> simp
  rw [htok]
  by_cases h1 : n = 0 ∨ s[n]? ≠ some bSP
  · simp only [h1, ↓reduceIte]
    rcases h1 with h | h
    · simp [h]
    · cases hd : s.drop n with
      | nil => simp
      | cons x r =>
        have hx : s[n]? = some x := by
          rw [← Nat.add_zero n, ← List.getElem?_drop, hd]; rfl
        have hxs : (x == bSP) = false := by
          rw [beq_eq_false_iff_ne]
          intro hx'
          exact h (by rw [hx, hx'])
        simp [hxs]
  rw [not_or, not_not] at h1
  obtain ⟨hn0, hsp⟩ := h1
  have h1 : ¬ (n = 0 ∨ s[n]? ≠ some bSP) := by
    rintro (h | h)
    · exact hn0 h
    · exact h hsp
  rw [ite_eq_right h1, show decide (n ≠ 0) = true from decide_eq_true hn0, Bool.true_and]
  have hnl := some_lt hsp
  rw [List.drop_eq_getElem_cons hnl]
  simp only [List.getElem?_eq_getElem hnl, Option.some.injEq] at hsp
  rw [hsp]
  simp only [beq_self_eq_true, Bool.true_and]
  rw [← crRest_eq]
  unfold crRest crResp
  generalize hr : s.drop (n + 1) = r
  have hidx : ∀ i, s[n + 1 + i]? = r[i]? := fun i => by rw [← hr, List.getElem?_drop]
  have hdrop : ∀ j, s.drop (n + 1 + j) = r.drop j := fun j => by
    rw [← hr, List.drop_drop]
  have htake : ∀ a b, (s.take (n + 1 + a)).drop (n + 1 + b) = (r.take a).drop b := fun a b => by
    rw [List.drop_take, List.drop_take, ← hr, List.drop_drop]
    congr 1
    omega
  have hlen : s.length = n + 1 + r.length := by rw [← hr, List.length_drop]; omega
  have a0 : s[n + 1]? = r[0]? := by simpa using hidx 0
  have a1 : s[n + 2]? = r[1]? := by rw [show n + 2 = n + 1 + 1 by omega]; exact hidx 1
  have d3 : s.drop (n + 3) = r.drop 2 := by rw [show n + 3 = n + 1 + 2 by omega]; exact hdrop 2
  have G1 : ∀ i, s[n + (1 + i)]? = r[i]? := fun i => by rw [← Nat.add_assoc]; exact hidx i
  have G2 : ∀ j, s.drop (n + (1 + j)) = r.drop j := fun j => by
    rw [← Nat.add_assoc]; exact hdrop j
  have G3 : ∀ a b, (s.take (n + (1 + a))).drop (n + (1 + b)) = (r.take a).drop b := fun a b => by
    rw [← Nat.add_assoc, ← Nat.add_assoc]; exact htake a b
  have G4 : ∀ a, (s.take (n + (1 + a))).drop (n + 1) = r.take a := fun a => by
    have := htake a 0
    rw [Nat.add_zero, List.drop_zero] at this
    rw [← Nat.add_assoc]
    exact this
  rw [a0, a1, d3, hlen]
  have h32 : ∀ k L : Nat, (3 + k = 1 + L) = (2 + k = L) := fun k L => by
    apply propext; omega
  simp only [Nat.add_assoc, G1, G2, G3, G4, Nat.add_left_cancel_iff, h32]

end Http1Bridge.Range
