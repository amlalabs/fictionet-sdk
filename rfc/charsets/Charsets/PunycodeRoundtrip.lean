import Charsets.Punycode

/-!
# Punycode: decoding the encoder's output (RFC 3492)

RFC 3492, in its abstract: Punycode "uniquely and reversibly transforms a
Unicode string into an ASCII string". This file proves that property of the procedures of
`Charsets.Punycode` (6.2 decoding, 6.3 encoding), as they stand:

* `decode_encode`: when the encoder of 6.3 succeeds on `x`, the decoder of
  6.2 gives back `x` or fails; it never gives another string. It gives back
  `x` whenever its integers are wide enough for the encoder's: thirty-five
  times the encoder's `maxint` plus the length of `x`, and at least every
  code point of `x`.
* `decode_encode_overflow`: with the same `maxint` on both sides the
  decoder can fail on the encoder's output. 6.2 fails when
  `w * (base - t)` overflows, and 6.3 checks only `delta`, so the next
  weight can overflow although the delta does not. The pair is RFC 3492
  as written. RFC 3492 6.4 lets a decoder "check the final output string by
  re-encoding it", and IDNA does that (RFC 5891 4.4, `Idna.Ucd.ULabel`).
* `decode_not_injective`: decoding is not one-to-one, since 5 makes a
  decoder read both letter cases. 6.2 ends: "encode the output and verify
  that it matches the input in order to guarantee the uniqueness of the
  encoding". `reencode_decodes` is what re-encoding gives: a string that
  decodes to the same output.

The proof follows the encoder. Each delta of 6.3 is the distance, in the
decoder's state (n and i, counted as `n * (length + 1) + i`), from where the
decoder is to where the next code point goes; the decoder adds it, divides,
and inserts the code point where the encoder found it.
-/

namespace Charsets.Punycode.Roundtrip

open Charsets.Punycode

/-! ## Digits and thresholds -/

theorem digitValue_digitCode {d : Nat} (h : d < 36) : digitValue (digitCode d) = some d := by
  unfold digitValue digitCode
  by_cases hd : d < 26
  · simp only [hd, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    congr 1; omega
  · simp only [hd, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    congr 1; omega

theorem digitCode_ne_delimiter (d : Nat) : digitCode d ≠ delimiter := by
  unfold digitCode delimiter; split <;> omega

theorem threshold_pos (bias k : Nat) : 1 ≤ threshold bias k := by
  unfold threshold tmin tmax; split
  · omega
  · split <;> omega

theorem threshold_le (bias k : Nat) : threshold bias k ≤ 26 := by
  unfold threshold tmin tmax; split
  · omega
  · split <;> omega

/-! ## One integer (6.2 inner loop against 6.3 inner loop) -/

theorem encodeInt_ne_nil (bias : Nat) : ∀ fuel k q, encodeInt bias fuel k q ≠ [] := by
  intro fuel k q
  cases fuel with
  | zero => simp [encodeInt]
  | succ f => simp only [encodeInt]; split <;> simp

theorem encodeInt_codes (bias : Nat) :
    ∀ fuel k q, ∀ c ∈ encodeInt bias fuel k q, c ≠ delimiter := by
  intro fuel
  induction fuel with
  | zero => intro k q c hc; simp [encodeInt] at hc; subst hc; exact digitCode_ne_delimiter _
  | succ f ih =>
    intro k q c hc
    simp only [encodeInt] at hc
    split at hc
    · simp at hc; subst hc; exact digitCode_ne_delimiter _
    · simp only [List.mem_cons] at hc
      rcases hc with hc | hc
      · subst hc; exact digitCode_ne_delimiter _
      · exact ih _ _ c hc

/-- The digits 6.3 writes for `q` read back, under 6.2, as `i + q * w`, or
the reading fails on overflow; and it does not fail when thirty-five times
the result fits. -/
theorem decodeInt_encodeInt (M bias : Nat) :
    ∀ (fuel k q i w : Nat) (rest : List Nat), q < fuel →
      (decodeInt M bias (encodeInt bias fuel k q ++ rest) k i w = none ∨
        decodeInt M bias (encodeInt bias fuel k q ++ rest) k i w = some (i + q * w, rest)) ∧
      (35 * (i + q * w) ≤ M →
        decodeInt M bias (encodeInt bias fuel k q ++ rest) k i w = some (i + q * w, rest)) := by
  intro fuel
  induction fuel with
  | zero => intro k q i w rest h; omega
  | succ f ih =>
    intro k q i w rest hq
    have ht1 := threshold_pos bias k
    have ht2 := threshold_le bias k
    simp only [encodeInt]
    by_cases hlt : q < threshold bias k
    · simp only [hlt, ↓reduceIte, List.singleton_append, decodeInt,
        digitValue_digitCode (show q < 36 by omega)]
      by_cases ho : i + q * w > M
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ho)]; refine ⟨.inl rfl, fun h => ?_⟩
        have : q * w ≤ 35 * (i + q * w) := by
          have := Nat.le_mul_of_pos_left (q * w) (show 0 < 35 by omega); omega
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ho)]
        exact ⟨.inr rfl, fun _ => rfl⟩
    · simp only [hlt, ↓reduceIte, List.cons_append, decodeInt]
      have hb : base - threshold bias k ≠ 0 := by simp only [base]; omega
      have hd36 : threshold bias k + (q - threshold bias k) % (base - threshold bias k) < 36 := by
        have := Nat.mod_lt (q - threshold bias k) (Nat.pos_of_ne_zero hb)
        simp only [base] at this ⊢; omega
      rw [digitValue_digitCode hd36]
      simp only
      generalize ht : threshold bias k = t at *
      generalize hr : (q - t) % (base - t) = r at *
      have hdiv := Nat.mod_add_div (q - t) (base - t)
      rw [hr] at hdiv
      generalize hs : (q - t) / (base - t) = s at *
      have hq' : q = t + r + (base - t) * s := by omega
      have hsum : i + (t + r) * w + s * (w * (base - t)) = i + q * w := by
        rw [hq', Nat.mul_comm w, ← Nat.mul_assoc, Nat.mul_comm s, Nat.add_assoc,
          ← Nat.add_mul]
      have hdq : t + r ≤ q := by omega
      have hwle : w * (base - t) ≤ 35 * (i + q * w) := by
        have h1 : w * (base - t) ≤ w * 35 := Nat.mul_le_mul_left _ (by simp only [base]; omega)
        have h2 : w ≤ q * w := Nat.le_mul_of_pos_left w (by omega)
        have h3 : w * 35 = 35 * w := Nat.mul_comm _ _
        omega
      have hdw : (t + r) * w ≤ q * w := Nat.mul_le_mul_right _ hdq
      by_cases ho : i + (t + r) * w > M
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ho)]; refine ⟨.inl rfl, fun h => ?_⟩
        have : q * w ≤ 35 * (i + q * w) := by
          have := Nat.le_mul_of_pos_left (q * w) (show 0 < 35 by omega); omega
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ho)]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ t + r < t by omega))]
        by_cases hw : w * (base - t) > M
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]; exact ⟨.inl rfl, fun h => by omega⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
          have hs_lt : s < f := by
            have : s ≤ q - t := by
              rw [← hs]; exact Nat.div_le_self _ _
            omega
          have := ih (k + base) s (i + (t + r) * w) (w * (base - t)) rest hs_lt
          rw [hsum] at this
          exact ⟨this.1, fun h => this.2 h⟩

/-! ## The decoding loop (6.2 outer loop) -/

/-- Fuel beyond the input's length does not change the decoding loop. -/
theorem decodeLoop_fuel (M : Nat) : ∀ (f : Nat) (input : List Nat) (n i bias : Nat)
    (out : List Nat), input.length ≤ f →
    decodeLoop M (f + 1) input n i bias out = decodeLoop M f input n i bias out := by
  intro f
  induction f with
  | zero =>
    intro input n i bias out h
    cases input with
    | nil => simp [decodeLoop]
    | cons => simp at h
  | succ g ih =>
    intro input n i bias out h
    cases input with
    | nil => simp [decodeLoop]
    | cons c rest =>
      simp only [decodeLoop]
      split
      · rfl
      · next i' rest' hdec =>
        have hc := decodeInt_consumes M bias (c :: rest) base i 1 i' rest' hdec
        split
        · rfl
        · exact ih _ _ _ _ _ (by simp at hc h; omega)

/-- The decoding loop with exactly enough fuel. -/
def D (M : Nat) (input : List Nat) (n i bias : Nat) (out : List Nat) : Option (List Nat) :=
  decodeLoop M input.length input n i bias out

theorem decodeLoop_eq_D (M : Nat) : ∀ (k : Nat) (input : List Nat) (n i bias : Nat)
    (out : List Nat), decodeLoop M (input.length + k) input n i bias out = D M input n i bias out := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; rfl
  | succ k ih =>
    intro input n i bias out
    rw [← Nat.add_assoc, decodeLoop_fuel M _ _ _ _ _ _ (by omega)]
    exact ih _ _ _ _ _

/-- `a` is `b`, or `a` failed; and under `big`, `a` is `b`. -/
def Agrees (big : Prop) (a b : Option (List Nat)) : Prop := (a = none ∨ a = b) ∧ (big → a = b)

theorem Agrees.trans {big : Prop} {a b c : Option (List Nat)} (h1 : Agrees big a b)
    (h2 : Agrees big b c) : Agrees big a c := by
  refine ⟨?_, fun h => (h1.2 h).trans (h2.2 h)⟩
  rcases h1.1 with h | h
  · exact .inl h
  · subst h; exact h2.1

theorem Agrees.refl (big : Prop) (a : Option (List Nat)) : Agrees big a a :=
  ⟨.inr rfl, fun _ => rfl⟩

/-- One delta: reading the encoder's digits for `delta` from decoder state
(n, i) inserts the code point `n + (i + delta) / (h + 1)` at
`(i + delta) % (h + 1)`, as 6.2 does. -/
theorem D_step (M bias n i delta : Nat) (S rest : List Nat) :
    Agrees (35 * (i + delta) ≤ M ∧ n + (i + delta) / (S.length + 1) ≤ M)
      (D M (encodeInt bias (delta + 1) base delta ++ rest) n i bias S)
      (D M rest (n + (i + delta) / (S.length + 1)) ((i + delta) % (S.length + 1) + 1)
        (adapt delta (S.length + 1) (i == 0))
        (insertAt (n + (i + delta) / (S.length + 1)) ((i + delta) % (S.length + 1)) S)) := by
  obtain ⟨c, cs, hpc⟩ : ∃ c cs, encodeInt bias (delta + 1) base delta = c :: cs := by
    cases h : encodeInt bias (delta + 1) base delta with
    | nil => exact absurd h (encodeInt_ne_nil _ _ _ _)
    | cons c cs => exact ⟨c, cs, rfl⟩
  have hint := decodeInt_encodeInt M bias (delta + 1) base delta i 1 rest (by omega)
  rw [hpc, Nat.mul_one, List.cons_append] at hint
  unfold D
  rw [hpc]
  simp only [List.cons_append, List.length_cons]
  simp only [decodeLoop]
  have hlen : rest.length ≤ (cs ++ rest).length := by simp
  rcases hint with ⟨hor, hbig⟩
  refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · rcases hor with h | h
    · rw [h]; exact .inl rfl
    · rw [h]
      simp only [show i + delta - i = delta by omega]
      split
      · exact .inl rfl
      · right
        obtain ⟨k, hk⟩ : ∃ k, (cs ++ rest).length = rest.length + k := ⟨_, (Nat.add_sub_of_le hlen).symm⟩
        rw [hk, decodeLoop_eq_D]; rfl
  · rw [hbig h1]
    simp only [show i + delta - i = delta by omega]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    obtain ⟨k, hk⟩ : ∃ k, (cs ++ rest).length = rest.length + k := ⟨_, (Nat.add_sub_of_le hlen).symm⟩
    rw [hk, decodeLoop_eq_D]; rfl

/-! ## The encoder against the decoder -/

theorem insertAt_append (a : Nat) : ∀ (l1 l2 : List Nat), insertAt a l1.length (l1 ++ l2) = l1 ++ a :: l2
  | [], l2 => by simp [insertAt]
  | x :: l1, l2 => by simp [insertAt, insertAt_append a l1 l2]

theorem filter_eq_of_length {p : Nat → Bool} : ∀ {l : List Nat}, l.length ≤ (l.filter p).length →
    l.filter p = l
  | [], _ => rfl
  | a :: t, h => by
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons] at h ⊢
      rw [filter_eq_of_length (by omega)]
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.false_eq_true, List.length_cons] at h ⊢
      have := List.length_filter_le p t
      omega

/-- The division the decoder makes: from `nd * (h + 1) + i' = m * (h + 1) + P`
with `P ≤ h`, the new n is `m` and the new i is `P`. -/
theorem div_step {nd i' m P h : Nat} (heq : nd * (h + 1) + i' = m * (h + 1) + P) (hP : P ≤ h) :
    nd + i' / (h + 1) = m ∧ i' % (h + 1) = P := by
  have hnd : nd ≤ m := by
    apply Classical.byContradiction
    intro hc
    have : (m + 1) * (h + 1) ≤ nd * (h + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    omega
  have hsub : (m - nd) * (h + 1) + nd * (h + 1) = m * (h + 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hnd]
  have hi : i' = P + (h + 1) * (m - nd) := by rw [Nat.mul_comm (h + 1)]; omega
  subst hi
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem Agrees.mono {big big' : Prop} {a b : Option (List Nat)} (h : big' → big)
    (hab : Agrees big a b) : Agrees big' a b :=
  ⟨hab.1, fun h' => hab.2 (h h')⟩

section Sim

variable (maxint M : Nat) (x : List Nat) (b : Nat)

/-- The decoder's integers are wide enough. -/
def Big : Prop := 35 * (maxint + x.length) ≤ M ∧ ∀ c ∈ x, c ≤ M

theorem filter_le_length (pre ys : List Nat) (m : Nat) :
    (pre.filter (· ≤ m) ++ ys.filter (· < m)).length ≤ (pre ++ ys).length := by
  simp only [List.length_append]
  have := List.length_filter_le (· ≤ m) pre
  have := List.length_filter_le (· < m) ys
  omega

/-- One pass of 6.3 for the code point `m`, from the position after `pre`:
the encoder's state, with the decoder's state (n `nd`, i `id`, the code
points inserted so far), where `nd * (h + 1) + id + delta` is the place
`m * (h + 1) + P` of the scanning point, `P` being the number of inserted
code points before it. -/
theorem pass_sim (m : Nat) : ∀ (ys pre : List Nat) (st st' : EncState) (nd id : Nat),
    x = pre ++ ys → encodePass maxint m b ys st = some st' →
    st.h = (pre.filter (· ≤ m) ++ ys.filter (· < m)).length → b ≤ st.h → id ≤ st.h →
    (id = 0 ↔ st.h = b) →
    nd * (st.h + 1) + id + st.delta = m * (st.h + 1) + (pre.filter (· ≤ m)).length →
    st.delta ≤ maxint →
    ∃ nd' id' mid, st'.output = st.output ++ mid ∧ (∀ c ∈ mid, c ≠ delimiter) ∧
      st'.h = (x.filter (· ≤ m)).length ∧ b ≤ st'.h ∧ id' ≤ st'.h ∧ (id' = 0 ↔ st'.h = b) ∧
      nd' * (st'.h + 1) + id' + st'.delta = m * (st'.h + 1) + st'.h ∧
      ∀ rest, Agrees (Big maxint M x)
        (D M (mid ++ rest) nd id st.bias (pre.filter (· ≤ m) ++ ys.filter (· < m)))
        (D M rest nd' id' st'.bias (x.filter (· ≤ m))) := by
  intro ys
  induction ys with
  | nil =>
    intro pre st st' nd id hx hpass hh hb hih hid heq _
    simp only [encodePass, Option.some.injEq] at hpass
    subst hpass
    simp only [List.append_nil] at hx
    subst hx
    simp only [List.filter_nil, List.append_nil] at hh heq ⊢
    refine ⟨nd, id, [], by simp, by simp, hh, hb, hih, hid, by omega,
      fun rest => Agrees.refl _ _⟩
  | cons c ys ih =>
    intro pre st st' nd id hx hpass hh hb hih hid heq hdl
    have hx' : x = (pre ++ [c]) ++ ys := by simp [hx]
    simp only [encodePass] at hpass
    by_cases hlt : c < m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hpass
      by_cases hov : st.delta + 1 > maxint
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hov)] at hpass; cases hpass
      rw [ite_eq_right_of_eq_false _ _ (eq_false hov)] at hpass
      have hS : (pre ++ [c]).filter (· ≤ m) ++ ys.filter (· < m) =
          pre.filter (· ≤ m) ++ (c :: ys).filter (· < m) := by
        simp [List.filter_append, hlt, Nat.le_of_lt hlt]
      obtain ⟨nd', id', mid, ho, hmid, hh', hb', hih', hid', heq', hag⟩ :=
        ih (pre ++ [c]) { st with delta := st.delta + 1 } st' nd id hx' hpass
          (by rw [hS]; exact hh) hb hih hid
          (by simp [List.filter_append, Nat.le_of_lt hlt]; omega) (by simp; omega)
      refine ⟨nd', id', mid, ho, hmid, hh', hb', hih', hid', heq', fun rest => ?_⟩
      rw [← hS]; exact hag rest
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at hpass
      by_cases hcm : c = m
      · subst c
        simp only [beq_self_eq_true, ↓reduceIte] at hpass
        have hSys : pre.filter (· ≤ m) ++ (m :: ys).filter (· < m) =
            pre.filter (· ≤ m) ++ ys.filter (· < m) := by
          simp
        rw [hSys] at hh ⊢
        have hh2 : st.h = (pre.filter (· ≤ m)).length + (ys.filter (· < m)).length := by
          rw [hh, List.length_append]
        have hP : (pre.filter (· ≤ m)).length ≤ st.h := by omega
        have hdiv := div_step (nd := nd) (i' := id + st.delta) (m := m)
          (P := (pre.filter (· ≤ m)).length) (h := st.h) (by omega) hP
        have hS' : insertAt m (pre.filter (· ≤ m)).length
            (pre.filter (· ≤ m) ++ ys.filter (· < m)) =
            (pre ++ [m]).filter (· ≤ m) ++ ys.filter (· < m) := by
          rw [insertAt_append]; simp [List.filter_append]
        have hbool : (id == 0) = (st.h == b) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact hid
        have hpre1 : ((pre ++ [m]).filter (· ≤ m)).length = (pre.filter (· ≤ m)).length + 1 := by
          simp [List.filter_append]
        obtain ⟨nd', id', mid, ho, hmid, hh', hb', hih', hid', heq', hag⟩ :=
          ih (pre ++ [m]) _ st' m ((pre.filter (· ≤ m)).length + 1) hx' hpass
            (by simp only [List.length_append]; rw [hpre1]; omega) (by simp only; omega)
            (by simp only; omega) (by simp only; constructor <;> intro <;> omega)
            (by simp only; rw [hpre1]; omega) (by simp only; omega)
        refine ⟨nd', id', encodeInt st.bias (st.delta + 1) base st.delta ++ mid, ?_, ?_, hh', hb',
          hih', hid', heq', fun rest => ?_⟩
        · rw [ho]; simp
        · intro c hc
          simp only [List.mem_append] at hc
          rcases hc with hc | hc
          · exact encodeInt_codes _ _ _ _ c hc
          · exact hmid c hc
        · have hstep := D_step M st.bias nd id st.delta
            (pre.filter (· ≤ m) ++ ys.filter (· < m)) (mid ++ rest)
          rw [← hh, hdiv.1, hdiv.2, hS', hbool] at hstep
          rw [List.append_assoc]
          refine (Agrees.mono ?_ hstep).trans (hag rest)
          intro ⟨hbig, hmem⟩
          have hxl : st.h ≤ x.length := by
            have := filter_le_length pre ys m
            rw [hh, hx]; simp only [List.length_append, List.length_cons] at this ⊢; omega
          refine ⟨by omega, hmem m (by rw [hx]; simp)⟩
      · have hne : (c == m) = false := by simp [hcm]
        rw [hne] at hpass
        simp only [Bool.false_eq_true, ↓reduceIte] at hpass
        have hgt : m < c := by omega
        have hS : (pre ++ [c]).filter (· ≤ m) ++ ys.filter (· < m) =
            pre.filter (· ≤ m) ++ (c :: ys).filter (· < m) := by
          simp [List.filter_append, hlt, show ¬ c ≤ m by omega]
        have hpre : ((pre ++ [c]).filter (· ≤ m)).length = (pre.filter (· ≤ m)).length := by
          simp [List.filter_append, show ¬ c ≤ m by omega]
        obtain ⟨nd', id', mid, ho, hmid, hh', hb', hih', hid', heq', hag⟩ :=
          ih (pre ++ [c]) st st' nd id hx' hpass (by rw [hS]; exact hh) hb hih hid
            (by rw [hpre]; exact heq) hdl
        refine ⟨nd', id', mid, ho, hmid, hh', hb', hih', hid', heq', fun rest => ?_⟩
        rw [← hS]; exact hag rest

/-- The outer loop of 6.3 from code point `n`: the passes still to come
write `mid`, and the decoder, reading `mid` from the state that corresponds
to the encoder's, ends with the input or fails. -/
theorem loop_sim : ∀ (fuel n : Nat) (st : EncState) (nd id : Nat) (o : List Nat),
    encodeLoop maxint b x fuel n st = some o →
    st.h = (x.filter (· < n)).length → b ≤ st.h → id ≤ st.h → (id = 0 ↔ st.h = b) →
    nd * (st.h + 1) + id + st.delta = n * (st.h + 1) →
    ∃ mid, o = st.output ++ mid ∧ (∀ c ∈ mid, c ≠ delimiter) ∧
      Agrees (Big maxint M x) (D M mid nd id st.bias (x.filter (· < n))) (some x) := by
  have finish : ∀ (n : Nat) (st : EncState) (nd id : Nat),
      st.h = (x.filter (· < n)).length → ¬ st.h < x.length →
      ∃ mid, st.output = st.output ++ mid ∧ (∀ c ∈ mid, c ≠ delimiter) ∧
        Agrees (Big maxint M x) (D M mid nd id st.bias (x.filter (· < n))) (some x) := by
    intro n st nd id hh hlt
    refine ⟨[], by simp, by simp, ?_⟩
    rw [filter_eq_of_length (by omega)]
    simp only [D, List.length_nil, decodeLoop]
    exact Agrees.refl _ _
  intro fuel
  induction fuel with
  | zero =>
    intro n st nd id o hloop hh _ _ _ _
    simp only [encodeLoop] at hloop
    by_cases hlt : st.h < x.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop; cases hloop
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), Option.some.injEq] at hloop
      subst hloop
      exact finish n st nd id hh hlt
  | succ f ih =>
    intro n st nd id o hloop hh hb hih hid heq
    simp only [encodeLoop] at hloop
    by_cases hlt : st.h < x.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop
      split at hloop
      · cases hloop
      · next m hmin =>
        rw [List.min?_eq_some_iff] at hmin
        obtain ⟨hmx, hmle⟩ := hmin
        simp only [List.mem_filter, decide_eq_true_eq] at hmx hmle
        have hnm : n ≤ m := hmx.2
        by_cases hov : st.delta + (m - n) * (st.h + 1) > maxint
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hov)] at hloop; cases hloop
        rw [ite_eq_right_of_eq_false _ _ (eq_false hov)] at hloop
        split at hloop
        · cases hloop
        · next st' hpass =>
          have hfm : x.filter (· < m) = x.filter (· < n) := by
            apply List.filter_congr
            intro c hc
            simp only [decide_eq_decide]
            constructor
            · intro hcm
              apply Classical.byContradiction
              intro hcn
              have := hmle c ⟨hc, by omega⟩
              omega
            · intro hcn; omega
          have hsub : (m - n) * (st.h + 1) + n * (st.h + 1) = m * (st.h + 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hnm]
          obtain ⟨nd', id', mid1, ho1, hmid1, hh', hb', hih', hid', heq', hag1⟩ :=
            pass_sim maxint M x b m x [] _ st' nd id (by simp) hpass
              (by simp only [List.filter_nil, List.nil_append]; rw [hfm]; exact hh) hb hih hid
              (by simp only [List.filter_nil, List.length_nil, Nat.add_zero]; omega)
              (by simp only; omega)
          have hfm1 : x.filter (· ≤ m) = x.filter (· < m + 1) := by
            apply List.filter_congr
            intro c _
            simp only [decide_eq_decide]
            omega
          obtain ⟨mid2, ho2, hmid2, hag2⟩ :=
            ih (m + 1) { st' with delta := st'.delta + 1 } nd' id' o hloop
              (by simp only; rw [← hfm1]; exact hh') hb' hih' hid'
              (by simp only; rw [Nat.succ_mul]; omega)
          refine ⟨mid1 ++ mid2, ?_, ?_, ?_⟩
          · rw [ho2]; simp only at ho1 ⊢; rw [ho1, List.append_assoc]
          · intro c hc
            simp only [List.mem_append] at hc
            rcases hc with hc | hc
            · exact hmid1 c hc
            · exact hmid2 c hc
          · have h1 := hag1 mid2
            simp only [List.filter_nil, List.nil_append] at h1
            rw [hfm] at h1
            rw [hfm1] at h1
            exact h1.trans hag2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), Option.some.injEq] at hloop
      subst hloop
      exact finish n st nd id hh hlt

end Sim

/-! ## The delimiter -/

theorem foldl_last_none (l : List Nat) : ∀ n, (∀ j < n, l[j]? ≠ some delimiter) →
    (List.range n).foldl (fun acc j => if l[j]? = some delimiter then some j else acc) none = none := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [List.range_succ, List.foldl_append, ih (fun j hj => h j (by omega))]
    simp [h n (by omega)]

theorem foldl_last_some (l : List Nat) (k : Nat) (hk : l[k]? = some delimiter) :
    ∀ n, k < n → (∀ j, k < j → j < n → l[j]? ≠ some delimiter) →
    (List.range n).foldl (fun acc j => if l[j]? = some delimiter then some j else acc) none = some k := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hkn h
    rw [List.range_succ, List.foldl_append]
    by_cases hkn' : k = n
    · subst hkn'; simp [hk]
    · rw [ih (by omega) (fun j hj hjn => h j hj (by omega))]
      simp [h n (by omega) (by omega)]

theorem lastDelimiter_none {l : List Nat} (h : ∀ c ∈ l, c ≠ delimiter) : lastDelimiter l = none := by
  unfold lastDelimiter
  apply foldl_last_none
  intro j _ hj
  exact h _ (List.mem_of_getElem? hj) rfl

theorem lastDelimiter_append {p r : List Nat} (h : ∀ c ∈ r, c ≠ delimiter) :
    lastDelimiter (p ++ delimiter :: r) = some p.length := by
  unfold lastDelimiter
  apply foldl_last_some
  · simp
  · simp
  · intro j hj _ hjd
    rw [List.getElem?_append_right (by omega)] at hjd
    obtain ⟨i, hi⟩ : ∃ i, j - p.length = i + 1 := ⟨j - p.length - 1, by omega⟩
    rw [hi, List.getElem?_cons_succ] at hjd
    exact h _ (List.mem_of_getElem? hjd) rfl

/-! ## The round trip -/

/-- RFC 3492 (abstract), "uniquely and reversibly": decoding (6.2) what the encoder
(6.3) wrote gives back the input, or fails on overflow; and it does not fail
when the decoder's `maxint` is at least thirty-five times the encoder's plus
the input's length, and at least every code point of the input. -/
theorem decode_encode {maxint M : Nat} {x y : List Nat} (h : encode maxint x = some y) :
    (decode M y = none ∨ decode M y = some x) ∧
      (35 * (maxint + x.length) ≤ M → (∀ c ∈ x, c ≤ M) → decode M y = some x) := by
  unfold encode at h
  have hbasic : x.filter (fun c => decide (IsBasic c)) = x.filter (· < initialN) := rfl
  rw [hbasic] at h
  generalize hB : x.filter (· < initialN) = B at h
  obtain ⟨mid, hy, hmid, hag⟩ :=
    loop_sim maxint M x B.length x.length initialN _ initialN 0 y h
      (by simp [hB]) (by simp) (by simp) (by simp) (by simp)
  simp only [hB] at hag
  have hdec : decode M y = D M mid initialN 0 initialBias B := by
    have hBb : B.all (fun c => decide (IsBasic c)) = true := by
      rw [← hB, List.all_eq_true]
      intro c hc
      simp only [List.mem_filter] at hc
      have h2 := of_decide_eq_true hc.2
      exact decide_eq_true (show c < 0x80 from h2)
    by_cases hb0 : B.length > 0
    · simp only [hb0, ↓reduceIte] at hy
      rw [hy]
      unfold decode
      rw [List.append_assoc, List.singleton_append, lastDelimiter_append hmid]
      simp only [hb0, ↓reduceIte]
      have hd : List.drop (B.length + 1) (B ++ delimiter :: mid) = mid := by simp
      have ht : List.take B.length (B ++ delimiter :: mid) = B := by simp
      rw [hd, ht]; simp only [hBb, ↓reduceIte]; rfl
    · have hBnil : B = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hBnil
      simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte, List.nil_append] at hy
      rw [hy]
      unfold decode
      rw [lastDelimiter_none hmid]
      rfl
  rw [hdec]
  exact ⟨hag.1, fun h1 h2 => hag.2 ⟨h1, h2⟩⟩

/-- With the same `maxint` for the encoder and the decoder, the decoder can
fail on the encoder's output: 6.3 checks the delta (523 - 128 = 395 ≤ 1000)
and writes "kla"; 6.2 reads "k" (10, at least t = 1) and "l" (11, at least
t = 1), and the weight w = 35 * 35 = 1225 overflows before "a" (0) ends the
integer. -/
theorem decode_encode_overflow :
    encode 1000 [523] = some (ascii "kla") ∧ decode 1000 (ascii "kla") = none := by
  decide

/-- RFC 3492 5: "A decoder MUST recognize the letters in both uppercase and
lowercase forms". So two inputs decode to one string, and decoding is not
one-to-one (6.2: "encode the output and verify that it matches the input
in order to guarantee the uniqueness of the encoding"). -/
theorem decode_not_injective :
    ascii "bcher-kva" ≠ ascii "bcher-KVA" ∧
      decode idnaMaxint (ascii "bcher-kva") = some [0x62, 0xFC, 0x63, 0x68, 0x65, 0x72] ∧
      decode idnaMaxint (ascii "bcher-KVA") = some [0x62, 0xFC, 0x63, 0x68, 0x65, 0x72] := by
  decide

end Charsets.Punycode.Roundtrip
