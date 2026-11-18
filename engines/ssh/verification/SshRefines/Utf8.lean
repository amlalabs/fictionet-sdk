import SshEngineSpec

/-! # RFC 3629 UTF-8 is what Lean's `String.fromUTF8?` accepts

`EngineStep.preamble` (RFC 4253 section 4.2) requires a preamble line to be
UTF-8 by `String.fromUTF8?`, Lean core's validator. The protocol spec's
`Ssh.validUtf8` is RFC 3629 section 4's table (`UTF8-octets`).
`validUtf8_iff_fromUTF8` proves the two accept the same byte strings, so
an engine that checks the RFC 3629 table checks exactly the spec's premise.

The proof follows core's validator, `ByteArray.validateUTF8.go`: at each
position it classifies the first byte (`parseFirstByte`) and checks the
sequence with `verify₂`, `verify₃` or `verify₄`, which assemble the code
point and reject overlong forms, surrogates and values past U+10FFFF. Each
`verify` is shown equal to the byte ranges of RFC 3629's table by turning
the assembled code point into arithmetic on the bytes. -/

namespace SshRefines.Utf8

open Ssh ByteArray.utf8DecodeChar?

set_option maxRecDepth 8192

/-! ## Bytes as numbers -/

theorem low6 (x : UInt8) : (x &&& 0x3f).toNat = x.toNat % 64 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 6

theorem low5 (x : UInt8) : (x &&& 0x1f).toNat = x.toNat % 32 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 5

theorem low4 (x : UInt8) : (x &&& 0x0f).toNat = x.toNat % 16 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

theorem low3 (x : UInt8) : (x &&& 0x07).toNat = x.toNat % 8 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3

/-- Or-ing `b` into the free low bits of `a * 2^k` adds it. -/
theorem or_add (a b k : Nat) (small : b < 2 ^ k) : a * 2 ^ k ||| b = a * 2 ^ k + b := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt small]

theorem cont_iff (x : UInt8) :
    x.isUTF8ContinuationByte = true ↔ 0x80 ≤ x.toNat ∧ x.toNat ≤ 0xbf := by
  rw [UInt8.isUTF8ContinuationByte_iff_le_and_lt, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt]
  simp only [UInt8.reduceToNat]
  omega

theorem assemble₂_toNat (w x : UInt8) :
    (assemble₂Unchecked w x).toNat = (w.toNat % 32) * 64 + x.toNat % 64 := by
  simp only [assemble₂Unchecked, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    low5, low6, UInt32.reduceToNat, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (a := (w.toNat % 32) <<< 6) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.shiftLeft_eq, or_add _ _ 6 (by omega)]
  simp only [Nat.reducePow]

theorem assemble₃_toNat (w x y : UInt8) :
    (assemble₃Unchecked w x y).toNat =
      (w.toNat % 16) * 4096 + (x.toNat % 64) * 64 + y.toNat % 64 := by
  simp only [assemble₃Unchecked, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    low4, low6, UInt32.reduceToNat, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (a := (w.toNat % 16) <<< 12) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (a := (x.toNat % 64) <<< 6) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    or_add (w.toNat % 16) ((x.toNat % 64) * 2 ^ 6) 12 (by omega)]
  have regroup : w.toNat % 16 * 2 ^ 12 + x.toNat % 64 * 2 ^ 6 =
      (w.toNat % 16 * 64 + x.toNat % 64) * 2 ^ 6 := by omega
  rw [regroup, or_add _ _ 6 (by omega)]
  omega

theorem assemble₄_toNat (w x y z : UInt8) :
    (assemble₄Unchecked w x y z).toNat =
      (w.toNat % 8) * 262144 + (x.toNat % 64) * 4096 + (y.toNat % 64) * 64 + z.toNat % 64 := by
  simp only [assemble₄Unchecked, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    low3, low6, UInt32.reduceToNat, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (a := (w.toNat % 8) <<< 18) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (a := (x.toNat % 64) <<< 12) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (a := (y.toNat % 64) <<< 6) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    or_add (w.toNat % 8) ((x.toNat % 64) * 2 ^ 12) 18 (by omega)]
  have ha : w.toNat % 8 < 8 := Nat.mod_lt _ (by omega)
  have hb : x.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
  have hc : y.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
  have hd : z.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
  generalize w.toNat % 8 = a at *
  generalize x.toNat % 64 = b at *
  generalize y.toNat % 64 = c at *
  generalize z.toNat % 64 = d at *
  have regroup₁ : a * 2 ^ 18 + b * 2 ^ 12 = (a * 64 + b) * 2 ^ 12 := by
    simp only [Nat.reducePow]; omega
  rw [regroup₁, or_add _ (c * 2 ^ 6) 12 (by simp only [Nat.reducePow]; omega)]
  have regroup₂ : (a * 64 + b) * 2 ^ 12 + c * 2 ^ 6 = ((a * 64 + b) * 64 + c) * 2 ^ 6 := by
    simp only [Nat.reducePow, Nat.add_mul, Nat.mul_assoc, Nat.reduceMul]
  rw [regroup₂, or_add _ _ 6 (by simp only [Nat.reducePow]; omega)]
  simp only [Nat.reducePow, Nat.add_mul, Nat.mul_assoc, Nat.reduceMul, Nat.add_assoc]

/-! ## Each `verify` is RFC 3629's byte ranges

`tail x` is RFC 3629's `UTF8-tail`, 0x80 to 0xBF. -/

abbrev tail (x : UInt8) : Prop := 0x80 ≤ x.toNat ∧ x.toNat ≤ 0xbf

theorem verify₂_eq (w x : UInt8) (hw : 0xc0 ≤ w.toNat ∧ w.toNat ≤ 0xdf) :
    verify₂ w x = decide (0xc2 ≤ w.toNat ∧ tail x) := by
  have hwn := w.toNat_lt
  unfold verify₂
  by_cases hx : x.isUTF8ContinuationByte = true
  · have r := (cont_iff x).mp hx
    simp only [hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, UInt32.le_iff_toNat_le,
      assemble₂_toNat, UInt32.reduceToNat]
    apply decide_eq_decide.mpr
    omega
  · have r : ¬ (0x80 ≤ x.toNat ∧ x.toNat ≤ 0xbf) := fun h => hx ((cont_iff x).mpr h)
    simp only [hx, Bool.not_false, ↓reduceIte, Bool.false_eq]
    rw [decide_eq_false_iff_not]
    omega

/-- RFC 3629's second byte for a three-byte sequence led by `w`. -/
def second₃ (w x : UInt8) : Prop :=
  if w.toNat = 0xe0 then 0xa0 ≤ x.toNat ∧ x.toNat ≤ 0xbf
  else if w.toNat = 0xed then 0x80 ≤ x.toNat ∧ x.toNat ≤ 0x9f
  else tail x

instance (w x : UInt8) : Decidable (second₃ w x) := by unfold second₃; infer_instance

/-- RFC 3629's second byte for a four-byte sequence led by `w`; none after
0xF4. -/
def second₄ (w x : UInt8) : Prop :=
  if w.toNat = 0xf0 then 0x90 ≤ x.toNat ∧ x.toNat ≤ 0xbf
  else if w.toNat ≤ 0xf3 then tail x
  else if w.toNat = 0xf4 then 0x80 ≤ x.toNat ∧ x.toNat ≤ 0x8f
  else False

instance (w x : UInt8) : Decidable (second₄ w x) := by unfold second₄; infer_instance

theorem verify₃_eq (w x y : UInt8) (hw : 0xe0 ≤ w.toNat ∧ w.toNat ≤ 0xef) :
    verify₃ w x y = decide (second₃ w x ∧ tail y) := by
  have hwn := w.toNat_lt
  unfold verify₃
  by_cases hx : x.isUTF8ContinuationByte = true
  · have rx := (cont_iff x).mp hx
    by_cases hy : y.isUTF8ContinuationByte = true
    · have ry := (cont_iff y).mp hy
      simp only [hx, hy, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, assemble₃_toNat, UInt32.reduceToNat]
      apply decide_eq_decide.mpr
      unfold second₃
      by_cases h1 : w.toNat = 0xe0 <;> by_cases h2 : w.toNat = 0xed <;>
        (try simp +decide only [h1, h2, ↓reduceIte]) <;> omega
    · have ry : ¬ (0x80 ≤ y.toNat ∧ y.toNat ≤ 0xbf) := fun h => hy ((cont_iff y).mpr h)
      simp only [hy, Bool.not_false, Bool.or_true, ↓reduceIte, Bool.false_eq]
      rw [decide_eq_false_iff_not]
      exact fun h => ry h.2
  · have rx : ¬ (0x80 ≤ x.toNat ∧ x.toNat ≤ 0xbf) := fun h => hx ((cont_iff x).mpr h)
    simp only [hx, Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_eq]
    rw [decide_eq_false_iff_not]
    unfold second₃
    by_cases h1 : w.toNat = 0xe0 <;> by_cases h2 : w.toNat = 0xed <;>
      (try simp +decide only [h1, h2, ↓reduceIte]) <;> omega

theorem verify₄_eq (w x y z : UInt8) (hw : 0xf0 ≤ w.toNat ∧ w.toNat ≤ 0xf7) :
    verify₄ w x y z = decide (second₄ w x ∧ tail y ∧ tail z) := by
  have hwn := w.toNat_lt
  unfold verify₄
  by_cases hx : x.isUTF8ContinuationByte = true
  · have rx := (cont_iff x).mp hx
    by_cases hy : y.isUTF8ContinuationByte = true
    · have ry := (cont_iff y).mp hy
      by_cases hz : z.isUTF8ContinuationByte = true
      · have rz := (cont_iff z).mp hz
        simp only [hx, hy, hz, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          UInt32.le_iff_toNat_le, assemble₄_toNat, UInt32.reduceToNat]
        apply decide_eq_decide.mpr
        unfold second₄
        by_cases h1 : w.toNat = 0xf0 <;> by_cases h2 : w.toNat ≤ 0xf3 <;>
          by_cases h3 : w.toNat = 0xf4 <;> (try simp +decide only [h1, h2, h3, ↓reduceIte, false_and, iff_false]) <;> omega
      · have rz : ¬ (0x80 ≤ z.toNat ∧ z.toNat ≤ 0xbf) := fun h => hz ((cont_iff z).mpr h)
        simp only [hz, Bool.not_false, Bool.or_true, ↓reduceIte, Bool.false_eq]
        rw [decide_eq_false_iff_not]
        exact fun h => rz h.2.2
    · have ry : ¬ (0x80 ≤ y.toNat ∧ y.toNat ≤ 0xbf) := fun h => hy ((cont_iff y).mpr h)
      simp only [hy, Bool.not_false, Bool.or_true, Bool.true_or, ↓reduceIte, Bool.false_eq]
      rw [decide_eq_false_iff_not]
      exact fun h => ry h.2.1
  · have rx : ¬ (0x80 ≤ x.toNat ∧ x.toNat ≤ 0xbf) := fun h => hx ((cont_iff x).mpr h)
    simp only [hx, Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_eq]
    rw [decide_eq_false_iff_not]
    unfold second₄
    by_cases h1 : w.toNat = 0xf0 <;> by_cases h2 : w.toNat ≤ 0xf3 <;>
      by_cases h3 : w.toNat = 0xf4 <;> (try simp +decide only [h1, h2, h3, ↓reduceIte, false_and, not_false_eq_true]) <;> omega


/-! ## One sequence at the head of a list

`head` is core's `validateUTF8At` read at the head of a list: the class of
the first byte (`parseFirstByte`) and that class's `verify`. `width` is the
sequence length core then skips (`UInt8.utf8ByteSize`). `table` shows
`validUtf8` takes one RFC 3629 sequence exactly when `head` accepts it,
and then continues after `width` bytes. -/

def head : List UInt8 → Bool
  | [] => false
  | w :: r => match parseFirstByte w with
    | .invalid => false
    | .done => true
    | .oneMore => match r with
      | x :: _ => verify₂ w x
      | [] => false
    | .twoMore => match r with
      | x :: y :: _ => verify₃ w x y
      | _ => false
    | .threeMore => match r with
      | x :: y :: z :: _ => verify₄ w x y z
      | _ => false

def width (w : UInt8) : Nat :=
  if w &&& 0x80 = 0 then 1
  else if w &&& 0xe0 = 0xc0 then 2
  else if w &&& 0xf0 = 0xe0 then 3
  else 4

/-- The four masks `parseFirstByte` tests, as ranges of the byte. -/
theorem masks (w : UInt8) :
    ((w &&& 128).toNat = 0 ↔ w.toNat < 128) ∧
    ((w &&& 224).toNat = 192 ↔ 192 ≤ w.toNat ∧ w.toNat < 224) ∧
    ((w &&& 240).toNat = 224 ↔ 224 ≤ w.toNat ∧ w.toNat < 240) ∧
    ((w &&& 248).toNat = 240 ↔ 240 ≤ w.toNat ∧ w.toNat < 248) := by
  simp only [UInt8.toNat_and, UInt8.reduceToNat]
  have hw := w.toNat_lt
  generalize w.toNat = n at *
  revert n
  decide

theorem byte_eq (w : UInt8) (k : UInt8) : w = k ↔ w.toNat = k.toNat := UInt8.toNat_inj.symm

/-- Unfold `validUtf8`, `head`, `width` and `parseFirstByte` at a first byte
whose class the context fixes, deciding every range test with `omega`. -/
macro "unfold_head" : tactic => `(tactic| (
  simp (disch := omega) only [head, width, parseFirstByte, utf8Tail, masks,
    UInt8.le_iff_toNat_le, byte_eq, UInt8.reduceToNat, beq_iff_eq, ite_eq_left, ite_eq_right,
    Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.drop, Nat.add_one_sub_one,
    Nat.sub_self, verify₂_eq, verify₃_eq, verify₄_eq, second₃, second₄, Bool.and_true,
    Bool.true_and, Bool.and_false, Bool.false_and, Bool.decide_and, Bool.and_assoc, tail,
    decide_true, decide_false, and_true, true_and, decide_eq_true, decide_eq_false,
    Bool.false_eq_true, ite_true, ite_false, or_false, false_or, true_or,
    or_true, ↓reduceIte]))

theorem table (w : UInt8) (r : List UInt8) :
    validUtf8 (w :: r) = (head (w :: r) && validUtf8 (r.drop (width w - 1))) := by
  have hw := w.toNat_lt
  rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
  all_goals
    conv_lhs => unfold validUtf8
    -- The lead byte's place in RFC 3629's table, one range per row.
    rcases (show w.toNat < 0x80 ∨ (0x80 ≤ w.toNat ∧ w.toNat < 0xc0) ∨
        (0xc0 ≤ w.toNat ∧ w.toNat < 0xc2) ∨
        (0xc2 ≤ w.toNat ∧ w.toNat < 0xe0) ∨ w.toNat = 0xe0 ∨
        (0xe1 ≤ w.toNat ∧ w.toNat < 0xed) ∨ w.toNat = 0xed ∨
        (0xee ≤ w.toNat ∧ w.toNat < 0xf0) ∨ w.toNat = 0xf0 ∨
        (0xf1 ≤ w.toNat ∧ w.toNat < 0xf4) ∨ w.toNat = 0xf4 ∨
        (0xf5 ≤ w.toNat ∧ w.toNat < 0xf8) ∨ 0xf8 ≤ w.toNat by omega)
      with c | c | c | c | c | c | c | c | c | c | c | c | c <;> unfold_head


/-! ## Core's loop is `validUtf8` -/

theorem size_mk (l : List UInt8) : (ByteArray.mk l.toArray).size = l.length := by
  simp [ByteArray.size]

theorem get_mk (l : List UInt8) (i : Nat) (h : i < (ByteArray.mk l.toArray).size) :
    (ByteArray.mk l.toArray)[i] = l[i]'(by rw [size_mk] at h; exact h) := rfl

/-- The bytes from `i` on, one at a time. -/
theorem drop_cons (l : List UInt8) (i : Nat) (h : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons h

theorem drop_nil (l : List UInt8) (i : Nat) (h : l.length ≤ i) : l.drop i = [] :=
  List.drop_eq_nil_of_le h

/-- Core's check at position `i` is `head` of the bytes from `i` on. -/
theorem at_eq (l : List UInt8) (i : Nat) (h : i < l.length) :
    ByteArray.validateUTF8At ⟨l.toArray⟩ i = head (l.drop i) := by
  have hs : i < (ByteArray.mk l.toArray).size := by rw [size_mk]; exact h
  rw [drop_cons l i h]
  unfold ByteArray.validateUTF8At
  simp only [hs, ↓reduceDIte]
  split
  all_goals
    rename_i hp
    rw [get_mk] at hp
    simp only [head, hp]
  · rfl
  · by_cases h1 : i + 1 < l.length
    · rw [drop_cons l (i + 1) h1]
      simp only [size_mk, h1, ↓reduceDIte, get_mk]
    · rw [drop_nil l (i + 1) (by omega)]
      simp only [size_mk, h1, ↓reduceDIte]
  · by_cases h2 : i + 2 < l.length
    · rw [drop_cons l (i + 1) (by omega), drop_cons l (i + 2) h2]
      simp only [size_mk, h2, ↓reduceDIte, get_mk]
    · by_cases h1 : i + 1 < l.length
      · rw [drop_cons l (i + 1) h1, drop_nil l (i + 2) (by omega)]
        simp only [size_mk, h2, ↓reduceDIte]
      · rw [drop_nil l (i + 1) (by omega)]
        simp only [size_mk, h2, ↓reduceDIte]
  · by_cases h3 : i + 3 < l.length
    · rw [drop_cons l (i + 1) (by omega), drop_cons l (i + 2) (by omega), drop_cons l (i + 3) h3]
      simp only [size_mk, h3, ↓reduceDIte, get_mk]
    · by_cases h2 : i + 2 < l.length
      · rw [drop_cons l (i + 1) (by omega), drop_cons l (i + 2) h2,
          drop_nil l (i + 3) (by omega)]
        simp only [size_mk, h3, ↓reduceDIte]
      · by_cases h1 : i + 1 < l.length
        · rw [drop_cons l (i + 1) h1, drop_nil l (i + 2) (by omega)]
          simp only [size_mk, h3, ↓reduceDIte]
        · rw [drop_nil l (i + 1) (by omega)]
          simp only [size_mk, h3, ↓reduceDIte]

theorem go_eq (l : List UInt8) (i : Nat) (hi : i ≤ (ByteArray.mk l.toArray).size) :
    ByteArray.validateUTF8.go ⟨l.toArray⟩ i hi = validUtf8 (l.drop i) := by
  fun_induction ByteArray.validateUTF8.go with
  | case1 i hi hs hat =>
    have h : i < l.length := by rw [size_mk] at hs; exact hs
    rw [drop_cons l i h, table, ← drop_cons l i h, ← at_eq l i h, hat]
    rfl
  | case2 i hi hs hat ih =>
    have h : i < l.length := by rw [size_mk] at hs; exact hs
    have hw1 : 1 ≤ width l[i] := by
      unfold width; split <;> (try split) <;> (try split) <;> omega
    have hsz : ∀ (hp : ((ByteArray.mk l.toArray)[i]'hs).IsUTF8FirstByte),
        UInt8.utf8ByteSize ((ByteArray.mk l.toArray)[i]'hs) hp = width l[i] := by
      intro hp
      unfold UInt8.utf8ByteSize width
      simp only [get_mk]
    rw [ih, drop_cons l i h, table, ← drop_cons l i h, ← at_eq l i h, hat, Bool.true_and,
      List.drop_drop, hsz]
    congr 2
    omega
  | case3 i hi hs =>
    have h : l.length ≤ i := by rw [size_mk] at hs; omega
    rw [drop_nil l i h]
    rfl

/-- RFC 3629's table accepts exactly what Lean core's `String.fromUTF8?`
accepts. -/
theorem validUtf8_iff_fromUTF8 (l : List UInt8) :
    validUtf8 l = true ↔ (String.fromUTF8? (ByteArray.mk l.toArray)).isSome = true := by
  have core : (String.fromUTF8? (ByteArray.mk l.toArray)).isSome = true ↔
      (ByteArray.mk l.toArray).validateUTF8 = true := by
    rw [ByteArray.validateUTF8_eq_true_iff]
    unfold String.fromUTF8?
    split <;> simp_all
  rw [core]
  unfold ByteArray.validateUTF8
  rw [go_eq]
  rfl

#print axioms validUtf8_iff_fromUTF8

end SshRefines.Utf8
