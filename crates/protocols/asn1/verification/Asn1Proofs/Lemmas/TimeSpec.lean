import Asn1Proofs.Effect.Time
import Asn1Proofs.Lemmas.Prim

/-!
# Spec-level equivalences for `UTCTime` and `GeneralizedTime`

Calendar, decimal-digit, and `UtcTimeContent`/`GenTimeContent` equivalences
used by `Asn1Proofs.Lemmas.Time`.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 Asn1Proofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Asn1Time

open Classical Asn1Prim

def full (utc : Bool) : Nat := if utc then 12 else 14

/-- An ASCII digit. -/
def IsDig (b : U8) : Prop := 48 ≤ b.val ∧ b.val ≤ 57

/-- Octets that are all ASCII digits. -/
def AllDig (l : List U8) : Prop := ∀ b, b ∈ l → IsDig b

/-- The decimal number ASCII digits write. -/
def dec (l : List U8) : Nat := l.foldl (fun v b => v * 10 + (b.val - 48)) 0

theorem dec_snoc (l : List U8) (b : U8) : dec (l ++ [b]) = dec l * 10 + (b.val - 48) := by
  simp [dec, List.foldl_append]

theorem dec_lt (l : List U8) (h : AllDig l) : dec l < 10 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [dec]
  | append_singleton l b ih =>
    rw [dec_snoc, List.length_append, List.length_singleton, Nat.pow_succ]
    have hb := h b (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    unfold IsDig at hb
    omega

theorem isLeapNat_eq (y : Nat) : isLeapNat y = Asn1Spec.isLeap y := by
  unfold isLeapNat Asn1Spec.isLeap
  by_cases h400 : y % 400 = 0
  · have h4 : y % 4 = 0 := by omega
    simp [h400, h4]
  · simp [show (y % 400 == 0) = false by simp [h400]]

theorem daysInMonthNat_eq (y m : Nat) : daysInMonthNat y m = Asn1Spec.daysInMonth y m := by
  unfold daysInMonthNat Asn1Spec.daysInMonth
  match m with
  | 0 | 1 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl
  | 2 => simp [isLeapNat_eq]

/-- The date and time fields of a full value, checked as `calendar_finish` checks them. -/
structure CalOk (utc : Bool) (v : Nat) : Prop where
  moLo : 1 ≤ v / 100000000 % 100
  moHi : v / 100000000 % 100 ≤ 12
  dayLo : 1 ≤ v / 1000000 % 100
  dayHi : v / 1000000 % 100 ≤ Asn1Spec.daysInMonth
    (if utc then (if 50 ≤ v / 10000000000 then v / 10000000000 + 1900 else v / 10000000000 + 2000)
      else v / 10000000000)
    (v / 100000000 % 100)
  hourHi : v / 10000 % 100 ≤ 23
  minHi : v / 100 % 100 ≤ 59
  secOk : v % 100 < 60 ∨ (utc = false ∧ v % 100 = 60 ∧ v / 10000 % 100 = 23 ∧
    v / 100 % 100 = 59 ∧ v / 1000000 % 100 = Asn1Spec.daysInMonth
      (if utc then (if 50 ≤ v / 10000000000 then v / 10000000000 + 1900 else v / 10000000000 + 2000)
        else v / 10000000000)
      (v / 100000000 % 100))

theorem calOk_iff_nat (utc : Bool) (v : Nat) : CalOkNat utc v ↔ CalOk utc v := by
  unfold CalOkNat
  simp only [daysInMonthNat_eq]
  constructor
  · intro h
    exact {
      moLo := by tauto, moHi := by tauto, dayLo := by tauto, dayHi := by tauto,
      hourHi := by tauto, minHi := by tauto, secOk := by tauto
    }
  · intro h
    have := h.moLo; have := h.moHi; have := h.dayLo; have := h.dayHi
    have := h.hourHi; have := h.minHi; have := h.secOk
    tauto

theorem sat_sub_val (b : U8) (h : 48 ≤ b.val) :
    (core.num.U8.saturating_sub b 48#u8).val = b.val - 48 := by
  have hb : b.val < 256 := b.bv.isLt
  change (BitVec.ofNat 8 (max 0 (b.val - 48))).toNat = _
  rw [BitVec.toNat_ofNat]
  simp only [Nat.zero_max]
  omega

/-- A time contents octet the DER check takes after `p`. -/
def timeGood (utc : Bool) (p : List U8) (b : U8) : Prop :=
  (AllDig p ∧ ((IsDig b ∧ p.length < full utc) ∨ (b.val = 46 ∧ utc = false) ∨ b.val = 90)) ∨
  ((∃ D x F, p = D ++ x :: F ∧ AllDig D ∧ x.val = 46 ∧ AllDig F) ∧
    (IsDig b ∨ (b.val = 90 ∧ ∃ l, p.getLast? = some l ∧ IsDig l ∧ l.val ≠ 48)))

/-- The octets the DER time check refuses. -/
def timeBad (utc : Bool) (p : List U8) (b : U8) : Prop := ¬ timeGood utc p b

theorem timeGood_dot {utc : Bool} {p : List U8} {b : U8}
    (hD : AllDig p) (h46 : b.val = 46 ∧ utc = false) : timeGood utc p b := by
  left; refine ⟨hD, ?_⟩; right; left; exact h46

theorem timeGood_zone {utc : Bool} {p : List U8} {b : U8}
    (hD : AllDig p) (h90 : b.val = 90) : timeGood utc p b := by
  left; refine ⟨hD, ?_⟩; right; right; exact h90

theorem allDig_append (A B : List U8) : AllDig (A ++ B) ↔ AllDig A ∧ AllDig B := by
  unfold AllDig; simp only [List.mem_append]
  exact ⟨fun h => ⟨fun b hb => h b (Or.inl hb), fun b hb => h b (Or.inr hb)⟩,
    fun ⟨h1, h2⟩ b hb => hb.elim (h1 b) (h2 b)⟩

theorem not_dig_of (x : U8) (h : x.val = 46 ∨ x.val = 90) : ¬ IsDig x := by
  unfold IsDig; omega

theorem no_split_of_allDig (p : List U8) (hp : AllDig p) :
    ¬ ∃ D x F, p = D ++ x :: F ∧ AllDig D ∧ x.val = 46 ∧ AllDig F := by
  intro h
  cases h with | intro D h1 =>
  cases h1 with | intro x h2 =>
  cases h2 with | intro F h3 =>
  have heq : p = D ++ x :: F := by tauto
  have hx : x.val = 46 := by tauto
  subst heq
  exact not_dig_of x (Or.inl hx) (hp x (by simp))

theorem no_split_of_last (p : List U8) (z : U8) (hz : z.val = 90) (hl : p.getLast? = some z) :
    ¬ ∃ D x F, p = D ++ x :: F ∧ AllDig D ∧ x.val = 46 ∧ AllDig F := by
  intro h
  cases h with | intro D h1 =>
  cases h1 with | intro x h2 =>
  cases h2 with | intro F h3 =>
  have heq : p = D ++ x :: F := by tauto
  have hx : x.val = 46 := by tauto
  have hF : AllDig F := by tauto
  subst heq
  cases F using List.reverseRecOn with
  | nil => simp at hl; subst hl; omega
  | append_singleton F y =>
    have he : D ++ x :: (F ++ [y]) = (D ++ x :: F) ++ [y] := by simp
    rw [he, List.getLast?_append] at hl
    have : y = z := by
      simp only [List.getLast?_singleton, Option.some_or, Option.some.injEq] at hl; exact hl
    subst this
    exact not_dig_of y (Or.inr hz) (hF y (by simp))

theorem not_allDig_of_mem (p : List U8) (x : U8) (hx : x ∈ p) (h : x.val = 46 ∨ x.val = 90) :
    ¬ AllDig p := fun hp => not_dig_of x h (hp x hx)

theorem getLast_split (D F : List U8) (x : U8) :
    (D ++ x :: F).getLast? = if F = [] then some x else F.getLast? := by
  cases F using List.reverseRecOn with
  | nil => simp
  | append_singleton F y =>
    have he : D ++ x :: (F ++ [y]) = (D ++ x :: F) ++ [y] := by simp
    rw [he, List.getLast?_append]
    simp

theorem ite_true_of {α : Type} {c : Prop} [Decidable c] (a b : α) (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_false_of {α : Type} {c : Prop} [Decidable c] (a b : α) (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- Fraction followed by `Z` tail of a valid `GeneralizedTime`. -/
structure FracZoneEnd (utc : Bool) (rest : List U8) where
  dot : U8
  frac : List U8
  zone : U8
  eq : rest = dot :: (frac ++ [zone])
  dotVal : dot.val = 46
  fracDig : AllDig frac
  fracNe : frac ≠ []
  fracLast : ∀ l, frac.getLast? = some l → l.val ≠ 48
  zoneVal : zone.val = 90
  notUtc : utc = false

/-- Valid trailing part of a DER time encoding (either `Z`, or `.fracZ`). -/
inductive TimeEndTail (utc : Bool) (rest : List U8) : Prop
  | zone (z : U8) (heq : rest = [z]) (hz : z.val = 90) : TimeEndTail utc rest
  | fracZone (fz : FracZoneEnd utc rest) : TimeEndTail utc rest

/-- Witness for `TimeEnd`. -/
structure TimeEndData (utc : Bool) (c : List U8) where
  digits : List U8
  rest : List U8
  eq : c = digits ++ rest
  allDig : AllDig digits
  lenEq : digits.length = full utc
  calOk : CalOk utc (dec digits)
  tail : TimeEndTail utc rest

/-- What `finish` asks of the time contents the check has taken: all
`full` date and time digits, a valid calendar value, and the Z, after a
fraction for `GeneralizedTime`. -/
def TimeEnd (utc : Bool) (c : List U8) : Prop := Nonempty (TimeEndData utc c)

theorem digits_unique : ∀ (D D' r r' : List U8), AllDig D → AllDig D' →
    (∀ y r0, r = y :: r0 → ¬ IsDig y) → (∀ y r0, r' = y :: r0 → ¬ IsDig y) →
    D ++ r = D' ++ r' → D = D' ∧ r = r'
  | [], [], _, _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], y :: D', _, _, _, hD', hr, _, h =>
    absurd (hD' y (by simp)) (hr y (D' ++ _) (by simpa using h))
  | y :: D, [], _, _, hD, _, _, hr', h =>
    absurd (hD y (by simp)) (hr' y (D ++ _) (by simpa using h.symm))
  | y :: D, y' :: D', r, r', hD, hD', hr, hr', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := digits_unique D D' r r' (fun x hx => hD x (by simp [hx]))
      (fun x hx => hD' x (by simp [hx])) hr hr' h
    exact ⟨by rw [h1], h2⟩

/-! ## Digits of the translation as digits of the spec -/

theorem dec_append (A B : List U8) : dec (A ++ B) = dec A * 10 ^ B.length + dec B := by
  induction B using List.reverseRecOn with
  | nil => simp [dec]
  | append_singleton B b ih =>
    rw [← List.append_assoc, dec_snoc, ih, dec_snoc, List.length_append, List.length_singleton,
      Nat.pow_succ]
    ring

theorem allDig_take_drop (l : List U8) (n : Nat) (h : AllDig l) :
    AllDig (l.take n) ∧ AllDig (l.drop n) := by
  rw [← List.take_append_drop n l, allDig_append] at h
  exact h

theorem two_cases {α : Type} : ∀ (l : List α), l.length = 2 → ∃ a b, l = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | _ :: _ :: _ :: _, h => by simp at h

theorem block2 (Y : List U8) (h : AllDig Y) (hl : Y.length = 2) :
    Y.map (·.val) = Asn1Spec.digits2 (dec Y) ∧ dec Y < 100 := by
  obtain ⟨a, b, rfl⟩ := two_cases Y hl
  have ha := h a (by simp)
  have hb := h b (by simp)
  unfold IsDig at ha hb
  simp only [dec, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, Asn1Spec.digits2,
    List.cons.injEq, and_true]
  omega

theorem block2_inv (Y : List U8) (n : Nat) (hn : n < 100)
    (h : Y.map (·.val) = Asn1Spec.digits2 n) : AllDig Y ∧ dec Y = n := by
  have hl : Y.length = 2 := by
    have := congrArg List.length h; simpa [Asn1Spec.digits2] using this
  obtain ⟨a, b, rfl⟩ := two_cases Y hl
  simp only [List.map_cons, List.map_nil, Asn1Spec.digits2, List.cons.injEq, and_true] at h
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    unfold IsDig
    rcases hx with rfl | rfl <;> omega
  · simp only [dec, List.foldl_cons, List.foldl_nil]
    omega

/-- Splitting a list at `n`. -/
structure SplitAt (l : List α) (n : Nat) where
  left : List α
  right : List α
  eq : l = left ++ right
  leftLen : left.length = n
  rightLen : right.length = l.length - n

theorem split_at {α : Type} (l : List α) (n : Nat) (h : n ≤ l.length) :
    Nonempty (SplitAt l n) :=
  ⟨{ left := l.take n, right := l.drop n, eq := (List.take_append_drop n l).symm,
     leftLen := List.length_take_of_le h, rightLen := List.length_drop }⟩

/-- Ten date and time digits, `MMDDhhmmss`, as the spec writes them. -/
theorem block10 (T : List U8) (h : AllDig T) (hl : T.length = 10) :
    T.map (·.val) = Asn1Spec.digits2 (dec T / 100000000) ++ Asn1Spec.digits2 (dec T / 1000000 % 100) ++
      Asn1Spec.digits2 (dec T / 10000 % 100) ++ Asn1Spec.digits2 (dec T / 100 % 100) ++
      Asn1Spec.digits2 (dec T % 100) := by
  obtain ⟨s1⟩ := split_at T 2 (by omega)
  obtain ⟨hB1, hR1d⟩ := (allDig_append s1.left s1.right).mp (s1.eq ▸ h)
  have hR1l : s1.right.length = 8 := by have := s1.rightLen; omega
  obtain ⟨s2⟩ := split_at s1.right 2 (by omega)
  obtain ⟨hB2, hR2d⟩ := (allDig_append s2.left s2.right).mp (s2.eq ▸ hR1d)
  have hR2l : s2.right.length = 6 := by have := s2.rightLen; omega
  obtain ⟨s3⟩ := split_at s2.right 2 (by omega)
  obtain ⟨hB3, hR3d⟩ := (allDig_append s3.left s3.right).mp (s3.eq ▸ hR2d)
  have hR3l : s3.right.length = 4 := by have := s3.rightLen; omega
  obtain ⟨s4⟩ := split_at s3.right 2 (by omega)
  obtain ⟨hB4, hB5⟩ := (allDig_append s4.left s4.right).mp (s4.eq ▸ hR3d)
  have h5l : s4.right.length = 2 := by have := s4.rightLen; omega
  obtain ⟨e1, l1⟩ := block2 s1.left hB1 s1.leftLen
  obtain ⟨e2, l2⟩ := block2 s2.left hB2 s2.leftLen
  obtain ⟨e3, l3⟩ := block2 s3.left hB3 s3.leftLen
  obtain ⟨e4, l4⟩ := block2 s4.left hB4 s4.leftLen
  obtain ⟨e5, l5⟩ := block2 s4.right hB5 h5l
  have hT : T = s1.left ++ (s2.left ++ (s3.left ++ (s4.left ++ s4.right))) :=
    s1.eq.trans (congrArg (s1.left ++ ·)
      (s2.eq.trans (congrArg (s2.left ++ ·)
        (s3.eq.trans (congrArg (s3.left ++ ·) s4.eq)))))
  have hv : dec T =
      dec s1.left * 100000000 + dec s2.left * 1000000 + dec s3.left * 10000 +
        dec s4.left * 100 + dec s4.right := by
    rw [congrArg dec hT]; simp only [dec_append, List.length_append, s2.leftLen, s3.leftLen, s4.leftLen, h5l]
    ring
  rw [congrArg (List.map (·.val)) hT, hv]
  simp only [List.map_append, e1, e2, e3, e4, e5, List.append_assoc]
  have q1 : (dec s1.left * 100000000 + dec s2.left * 1000000 + dec s3.left * 10000 +
      dec s4.left * 100 + dec s4.right) / 100000000 = dec s1.left := by omega
  have q2 : (dec s1.left * 100000000 + dec s2.left * 1000000 + dec s3.left * 10000 +
      dec s4.left * 100 + dec s4.right) / 1000000 % 100 = dec s2.left := by omega
  have q3 : (dec s1.left * 100000000 + dec s2.left * 1000000 + dec s3.left * 10000 +
      dec s4.left * 100 + dec s4.right) / 10000 % 100 = dec s3.left := by omega
  have q4 : (dec s1.left * 100000000 + dec s2.left * 1000000 + dec s3.left * 10000 +
      dec s4.left * 100 + dec s4.right) / 100 % 100 = dec s4.left := by omega
  have q5 : (dec s1.left * 100000000 + dec s2.left * 1000000 + dec s3.left * 10000 +
      dec s4.left * 100 + dec s4.right) % 100 = dec s4.right := by omega
  rw [q1, q2, q3, q4, q5]

theorem allGood_append (bad : List U8 → U8 → Prop) :
    ∀ (A p B : List U8), AllGood bad p (A ++ B) ↔ AllGood bad p A ∧ AllGood bad (p ++ A) B
  | [], p, B => by simp [allGood_nil]
  | a :: A, p, B => by
    rw [List.cons_append, allGood_cons, allGood_cons, allGood_append bad A (p ++ [a]) B]
    simp only [List.append_assoc, List.singleton_append, and_assoc]

theorem allGood_digits (utc : Bool) (D : List U8) (hD : AllDig D) (hl : D.length ≤ full utc) :
    AllGood (timeBad utc) [] D := by
  intro q b r hq hbad
  apply hbad
  have hq' : AllDig q := fun x hx => hD x (by rw [hq]; simp [hx])
  refine Or.inl ⟨by simpa using hq', Or.inl ⟨hD b (by rw [hq]; simp), ?_⟩⟩
  have := congrArg List.length hq
  simp at this ⊢; omega

theorem timeEnd_allGood (utc : Bool) (c : List U8) (h : TimeEnd utc c) :
    AllGood (timeBad utc) [] c := by
  obtain ⟨ed⟩ := h
  rw [ed.eq, allGood_append]
  refine ⟨allGood_digits utc ed.digits ed.allDig (by have := ed.lenEq; omega), ?_⟩
  simp only [List.nil_append]
  cases ed.tail with
  | zone z hreq hz =>
    rw [hreq, allGood_cons]
    exact ⟨fun h => h (timeGood_zone ed.allDig hz), allGood_nil _ _⟩
  | fracZone fz =>
    rw [fz.eq, allGood_cons, allGood_append]
    refine ⟨fun h => h (timeGood_dot ed.allDig ⟨fz.dotVal, fz.notUtc⟩), ?_, ?_⟩
    · intro q b r hq hbad
      apply hbad
      refine Or.inr ⟨?_, Or.inl (fz.fracDig b (by rw [hq]; simp))⟩
      exists ed.digits, fz.dot, q
      exact ⟨by simp, ed.allDig, fz.dotVal, fun y hy => fz.fracDig y (by rw [hq]; simp [hy])⟩
    · rw [allGood_cons]
      refine ⟨fun h => h ?_, allGood_nil _ _⟩
      obtain ⟨l, hl⟩ : ∃ l, fz.frac.getLast? = some l := by
        cases h : fz.frac.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h) fz.fracNe
        | some l => exact ⟨l, rfl⟩
      refine Or.inr ⟨?_, Or.inr ⟨fz.zoneVal, ?_⟩⟩
      · exists ed.digits, fz.dot, fz.frac
        exact ⟨by simp, ed.allDig, fz.dotVal, fz.fracDig⟩
      · exists l
        refine ⟨?_, fz.fracDig l (List.mem_of_getLast? hl), fz.fracLast l hl⟩
        simp only [List.append_assoc, List.singleton_append]
        rw [getLast_split, ite_false_of _ _ fz.fracNe, hl]

/-- The date and time digits of a `UTCTime` as the spec writes them. -/
theorem utc_digits (D : List U8) (hD : AllDig D) (hl : D.length = 12) :
    D.map (·.val) = Asn1Spec.digits2 (dec D / 10000000000) ++
      Asn1Spec.digits2 (dec D / 100000000 % 100) ++ Asn1Spec.digits2 (dec D / 1000000 % 100) ++
      Asn1Spec.digits2 (dec D / 10000 % 100) ++ Asn1Spec.digits2 (dec D / 100 % 100) ++
      Asn1Spec.digits2 (dec D % 100) ∧ dec D < 10 ^ 12 := by
  obtain ⟨sp⟩ := split_at D 2 (by omega)
  obtain ⟨hY, hT⟩ := (allDig_append sp.left sp.right).mp (sp.eq ▸ hD)
  have hTl : sp.right.length = 10 := by have := sp.rightLen; omega
  obtain ⟨e1, l1⟩ := block2 sp.left hY sp.leftLen
  have e2 := block10 sp.right hT hTl
  have lT := dec_lt sp.right hT
  rw [hTl] at lT
  have hv : dec D = dec sp.left * 10000000000 + dec sp.right := by
    rw [congrArg dec sp.eq, dec_append, hTl]; rfl
  refine ⟨?_, by rw [hv]; omega⟩
  rw [congrArg (List.map (·.val)) sp.eq, List.map_append, e1, e2, hv]
  have q0 : (dec sp.left * 10000000000 + dec sp.right) / 10000000000 = dec sp.left := by omega
  have q1 : (dec sp.left * 10000000000 + dec sp.right) / 100000000 % 100 = dec sp.right / 100000000 := by omega
  have q2 : (dec sp.left * 10000000000 + dec sp.right) / 1000000 % 100 = dec sp.right / 1000000 % 100 := by omega
  have q3 : (dec sp.left * 10000000000 + dec sp.right) / 10000 % 100 = dec sp.right / 10000 % 100 := by omega
  have q4 : (dec sp.left * 10000000000 + dec sp.right) / 100 % 100 = dec sp.right / 100 % 100 := by omega
  have q5 : (dec sp.left * 10000000000 + dec sp.right) % 100 = dec sp.right % 100 := by omega
  rw [q0, q1, q2, q3, q4, q5]
  simp only [List.append_assoc]

/-- Result of splitting `c` along a mapped append `c.map f = A ++ B`. -/
structure PeelOut {α : Type} (f : α → Nat) (c : List α) (A B : List Nat) where
  c1 : List α
  c2 : List α
  eq : c = c1 ++ c2
  map1 : c1.map f = A
  map2 : c2.map f = B

theorem peel {α : Type} (f : α → Nat) (c : List α) (A B : List Nat) (h : c.map f = A ++ B) :
    Nonempty (PeelOut f c A B) := by
  obtain ⟨ma⟩ := map_append_parts h
  exact ⟨{ c1 := ma.left, c2 := ma.right, eq := ma.eq, map1 := ma.mapLeft, map2 := ma.mapRight }⟩

/-- Six two-digit fields written as the spec writes them are digits, with this value. -/
theorem utc_digits_inv (D : List U8) (y mo d h mi se : Nat) (hy : y < 100) (hmo : mo < 100)
    (hd : d < 100) (hh : h < 100) (hmi : mi < 100) (hse : se < 100)
    (heq : D.map (·.val) = Asn1Spec.digits2 y ++ Asn1Spec.digits2 mo ++ Asn1Spec.digits2 d ++
      Asn1Spec.digits2 h ++ Asn1Spec.digits2 mi ++ Asn1Spec.digits2 se) :
    AllDig D ∧ D.length = 12 ∧
      dec D = y * 10000000000 + mo * 100000000 + d * 1000000 + h * 10000 + mi * 100 + se := by
  obtain ⟨p5⟩ := peel _ D _ _ heq
  obtain ⟨p4⟩ := peel _ p5.c1 _ _ p5.map1
  obtain ⟨p3⟩ := peel _ p4.c1 _ _ p4.map1
  obtain ⟨p2⟩ := peel _ p3.c1 _ _ p3.map1
  obtain ⟨p1⟩ := peel _ p2.c1 _ _ p2.map1
  obtain ⟨a1, d1⟩ := block2_inv p1.c1 y hy p1.map1
  obtain ⟨a2, d2⟩ := block2_inv p1.c2 mo hmo p1.map2
  obtain ⟨a3, d3⟩ := block2_inv p2.c2 d hd p2.map2
  obtain ⟨a4, d4⟩ := block2_inv p3.c2 h hh p3.map2
  obtain ⟨a5, d5⟩ := block2_inv p4.c2 mi hmi p4.map2
  obtain ⟨a6, d6⟩ := block2_inv p5.c2 se hse p5.map2
  have len : ∀ (B : List U8) (n : Nat), B.map (·.val) = Asn1Spec.digits2 n → B.length = 2 := by
    intro B n hB; have := congrArg List.length hB; simpa [Asn1Spec.digits2] using this
  have l1 := len _ _ p1.map1; have l2 := len _ _ p1.map2; have l3 := len _ _ p2.map2
  have l4 := len _ _ p3.map2; have l5 := len _ _ p4.map2; have l6 := len _ _ p5.map2
  have hD : D = ((((p1.c1 ++ p1.c2) ++ p2.c2) ++ p3.c2) ++ p4.c2) ++ p5.c2 :=
    p5.eq.trans (congrArg (· ++ p5.c2)
      (p4.eq.trans (congrArg (· ++ p4.c2)
        (p3.eq.trans (congrArg (· ++ p3.c2)
          (p2.eq.trans (congrArg (· ++ p2.c2) p1.eq)))))))
  rw [hD]
  refine ⟨by simp only [allDig_append]; exact ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩,
    by simp [l1, l2, l3, l4, l5, l6], ?_⟩
  simp only [dec_append, List.length_append, l2, l3, l4, l5, l6, d1, d2, d3, d4, d5, d6]
  ring

theorem utc_spec (c : List U8) :
    (AllGood (timeBad true) [] c ∧ TimeEnd true c) ↔
      ∃ v, Asn1Spec.PrimDecodes .utcTime (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes, Asn1Spec.UtcTimeContent]
  rw [map_toNat]
  constructor
  · rintro ⟨_, ⟨ed⟩⟩
    cases ed.tail with
    | zone z hreq hz =>
      obtain ⟨he, hlt⟩ := utc_digits ed.digits ed.allDig ed.lenEq
      have hcal := ed.calOk
      let t : Asn1Spec.UtcTime :=
        { year2 := dec ed.digits / 10000000000
          month := dec ed.digits / 100000000 % 100
          day := dec ed.digits / 1000000 % 100
          hour := dec ed.digits / 10000 % 100
          minute := dec ed.digits / 100 % 100
          second := dec ed.digits % 100 }
      have hfy : (if 50 ≤ dec ed.digits / 10000000000 then dec ed.digits / 10000000000 + 1900
          else dec ed.digits / 10000000000 + 2000) = t.fullYear := by
        simp only [Asn1Spec.UtcTime.fullYear, t]; split_ifs <;> omega
      have hd2 : t.day ≤ Asn1Spec.daysInMonth t.fullYear t.month := by
        have := hcal.dayHi; simp only [↓reduceIte] at this; rw [hfy] at this; exact this
      have hm1 : 1 ≤ t.month := hcal.moLo
      have hm2 : t.month ≤ 12 := hcal.moHi
      have hd1 : 1 ≤ t.day := hcal.dayLo
      have hsec : t.second < 60 := by
        rcases hcal.secOk with h | ⟨h, _⟩
        · exact h
        · cases h
      have h1 : c.map (·.val) = Asn1Spec.digits2 t.year2 ++ Asn1Spec.digits2 t.month ++
          Asn1Spec.digits2 t.day ++ Asn1Spec.digits2 t.hour ++ Asn1Spec.digits2 t.minute ++
          Asn1Spec.digits2 t.second ++ [0x5A] := by
        rw [ed.eq, hreq, List.map_append, he]; simp [hz, t]
      have h2 : t.year2 < 100 := by simp only [t]; omega
      have h3 : Asn1Spec.ValidDate t.fullYear t.month t.day := ⟨hm1, hm2, hd1, hd2⟩
      have h4 : t.hour < 24 := by have := hcal.hourHi; simp only [t]; omega
      have h5 : t.minute < 60 := by have := hcal.minHi; simp only [t]; omega
      refine ⟨.utcTime t, t, ?_, rfl⟩
      tauto
    | fracZone fz => cases fz.notUtc
  · rintro ⟨v, t, hutc, _⟩
    have heq : c.map (·.val) = Asn1Spec.digits2 t.year2 ++ Asn1Spec.digits2 t.month ++
        Asn1Spec.digits2 t.day ++ Asn1Spec.digits2 t.hour ++ Asn1Spec.digits2 t.minute ++
        Asn1Spec.digits2 t.second ++ [0x5A] := by tauto
    have hy : t.year2 < 100 := by tauto
    have hvd : Asn1Spec.ValidDate t.fullYear t.month t.day := by tauto
    have hh : t.hour < 24 := by tauto
    have hmi : t.minute < 60 := by tauto
    have hse : t.second < 60 := by tauto
    obtain ⟨hm1, hm2, hd1, hd2⟩ := hvd
    obtain ⟨p⟩ := peel _ c _ _ heq
    obtain ⟨mc⟩ := map_cons_parts p.map2
    let z := mc.head; let R' := mc.tail
    have hR := mc.eq; have hz := mc.mapHead; have hR' := mc.mapTail
    have hRnil : R' = [] := List.map_eq_nil_iff.mp hR'
    have hdm := Asn1Spec.daysInMonth_le t.fullYear t.month
    obtain ⟨hD, hDl, hdec⟩ := utc_digits_inv p.c1 _ _ _ _ _ _ hy (by omega) (by omega) (by omega)
      (by omega) (by omega) p.map1
    have hcal : CalOk true (dec p.c1) := by
      rw [hdec]
      have q0 : (t.year2 * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 10000000000 = t.year2 := by omega
      have q1 : (t.year2 * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 100000000 % 100 = t.month := by omega
      have q2 : (t.year2 * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 1000000 % 100 = t.day := by omega
      have hfy : (if 50 ≤ t.year2 then t.year2 + 1900 else t.year2 + 2000) = t.fullYear := by
        simp only [Asn1Spec.UtcTime.fullYear]; split_ifs <;> omega
      exact {
        moLo := by omega
        moHi := by omega
        dayLo := by omega
        dayHi := by simp only [↓reduceIte]; rw [q0, q1, q2, hfy]; exact hd2
        hourHi := by omega
        minHi := by omega
        secOk := Or.inl (by omega)
      }
    have hend : TimeEnd true c :=
      ⟨{ digits := p.c1
         rest := [z]
         eq := p.eq.trans (congrArg (p.c1 ++ ·) (hR.trans (congrArg (z :: ·) hRnil)))
         allDig := hD
         lenEq := hDl
         calOk := hcal
         tail := .zone z rfl hz }⟩
    exact ⟨timeEnd_allGood true _ hend, hend⟩

theorem digits4_split (n : Nat) :
    Asn1Spec.digits4 n = Asn1Spec.digits2 (n / 100) ++ Asn1Spec.digits2 (n % 100) := by
  have h1 : n / 100 / 10 % 10 = n / 1000 % 10 := by omega
  have h2 : n % 100 / 10 % 10 = n / 10 % 10 := by omega
  have h3 : n % 100 % 10 = n % 10 := by omega
  simp only [Asn1Spec.digits4, Asn1Spec.digits2, h1, h2, h3, List.cons_append, List.nil_append]

theorem block4 (Y : List U8) (h : AllDig Y) (hl : Y.length = 4) :
    Y.map (·.val) = Asn1Spec.digits4 (dec Y) ∧ dec Y < 10000 := by
  obtain ⟨sp⟩ := split_at Y 2 (by omega)
  obtain ⟨h1, h2⟩ := (allDig_append sp.left sp.right).mp (sp.eq ▸ h)
  have h2l : sp.right.length = 2 := by have := sp.rightLen; omega
  obtain ⟨e1, l1⟩ := block2 sp.left h1 sp.leftLen
  obtain ⟨e2, l2⟩ := block2 sp.right h2 h2l
  have hv : dec Y = dec sp.left * 100 + dec sp.right := by
    rw [congrArg dec sp.eq, dec_append, h2l]; rfl
  rw [congrArg (List.map (·.val)) sp.eq, hv, digits4_split, List.map_append, e1, e2]
  refine ⟨?_, by omega⟩
  rw [show (dec sp.left * 100 + dec sp.right) / 100 = dec sp.left by omega,
    show (dec sp.left * 100 + dec sp.right) % 100 = dec sp.right by omega]

theorem block4_inv (Y : List U8) (n : Nat) (hn : n < 10000)
    (h : Y.map (·.val) = Asn1Spec.digits4 n) : AllDig Y ∧ Y.length = 4 ∧ dec Y = n := by
  rw [digits4_split] at h
  obtain ⟨p⟩ := peel _ Y _ _ h
  obtain ⟨a1, d1⟩ := block2_inv p.c1 _ (by omega) p.map1
  obtain ⟨a2, d2⟩ := block2_inv p.c2 _ (by omega) p.map2
  have l2 : p.c2.length = 2 := by
    have := congrArg List.length p.map2; simpa [Asn1Spec.digits2] using this
  have l1 : p.c1.length = 2 := by
    have := congrArg List.length p.map1; simpa [Asn1Spec.digits2] using this
  rw [p.eq]
  refine ⟨by rw [allDig_append]; exact ⟨a1, a2⟩, by simp [l1, l2], ?_⟩
  rw [dec_append, l2, d1, d2]; omega

/-- The date and time digits of a `GeneralizedTime` as the spec writes them. -/
theorem gen_digits (D : List U8) (hD : AllDig D) (hl : D.length = 14) :
    D.map (·.val) = Asn1Spec.digits4 (dec D / 10000000000) ++
      Asn1Spec.digits2 (dec D / 100000000 % 100) ++ Asn1Spec.digits2 (dec D / 1000000 % 100) ++
      Asn1Spec.digits2 (dec D / 10000 % 100) ++ Asn1Spec.digits2 (dec D / 100 % 100) ++
      Asn1Spec.digits2 (dec D % 100) ∧ dec D < 10 ^ 14 := by
  obtain ⟨sp⟩ := split_at D 4 (by omega)
  obtain ⟨hY, hT⟩ := (allDig_append sp.left sp.right).mp (sp.eq ▸ hD)
  have hTl : sp.right.length = 10 := by have := sp.rightLen; omega
  obtain ⟨e1, l1⟩ := block4 sp.left hY sp.leftLen
  have e2 := block10 sp.right hT hTl
  have lT := dec_lt sp.right hT
  rw [hTl] at lT
  have hv : dec D = dec sp.left * 10000000000 + dec sp.right := by
    rw [congrArg dec sp.eq, dec_append, hTl]; rfl
  refine ⟨?_, by rw [hv]; omega⟩
  rw [congrArg (List.map (·.val)) sp.eq, List.map_append, e1, e2, hv]
  have q0 : (dec sp.left * 10000000000 + dec sp.right) / 10000000000 = dec sp.left := by omega
  have q1 : (dec sp.left * 10000000000 + dec sp.right) / 100000000 % 100 = dec sp.right / 100000000 := by omega
  have q2 : (dec sp.left * 10000000000 + dec sp.right) / 1000000 % 100 = dec sp.right / 1000000 % 100 := by omega
  have q3 : (dec sp.left * 10000000000 + dec sp.right) / 10000 % 100 = dec sp.right / 10000 % 100 := by omega
  have q4 : (dec sp.left * 10000000000 + dec sp.right) / 100 % 100 = dec sp.right / 100 % 100 := by omega
  have q5 : (dec sp.left * 10000000000 + dec sp.right) % 100 = dec sp.right % 100 := by omega
  rw [q0, q1, q2, q3, q4, q5]
  simp only [List.append_assoc]

theorem gen_digits_inv (D : List U8) (y mo d h mi se : Nat) (hy : y < 10000) (hmo : mo < 100)
    (hd : d < 100) (hh : h < 100) (hmi : mi < 100) (hse : se < 100)
    (heq : D.map (·.val) = Asn1Spec.digits4 y ++ Asn1Spec.digits2 mo ++ Asn1Spec.digits2 d ++
      Asn1Spec.digits2 h ++ Asn1Spec.digits2 mi ++ Asn1Spec.digits2 se) :
    AllDig D ∧ D.length = 14 ∧
      dec D = y * 10000000000 + mo * 100000000 + d * 1000000 + h * 10000 + mi * 100 + se := by
  obtain ⟨p5⟩ := peel _ D _ _ heq
  obtain ⟨p4⟩ := peel _ p5.c1 _ _ p5.map1
  obtain ⟨p3⟩ := peel _ p4.c1 _ _ p4.map1
  obtain ⟨p2⟩ := peel _ p3.c1 _ _ p3.map1
  obtain ⟨p1⟩ := peel _ p2.c1 _ _ p2.map1
  obtain ⟨a1, l1, d1⟩ := block4_inv p1.c1 y hy p1.map1
  obtain ⟨a2, d2⟩ := block2_inv p1.c2 mo hmo p1.map2
  obtain ⟨a3, d3⟩ := block2_inv p2.c2 d hd p2.map2
  obtain ⟨a4, d4⟩ := block2_inv p3.c2 h hh p3.map2
  obtain ⟨a5, d5⟩ := block2_inv p4.c2 mi hmi p4.map2
  obtain ⟨a6, d6⟩ := block2_inv p5.c2 se hse p5.map2
  have len : ∀ (B : List U8) (n : Nat), B.map (·.val) = Asn1Spec.digits2 n → B.length = 2 := by
    intro B n hB; have := congrArg List.length hB; simpa [Asn1Spec.digits2] using this
  have l2 := len _ _ p1.map2; have l3 := len _ _ p2.map2
  have l4 := len _ _ p3.map2; have l5 := len _ _ p4.map2; have l6 := len _ _ p5.map2
  have hD : D = ((((p1.c1 ++ p1.c2) ++ p2.c2) ++ p3.c2) ++ p4.c2) ++ p5.c2 :=
    p5.eq.trans (congrArg (· ++ p5.c2)
      (p4.eq.trans (congrArg (· ++ p4.c2)
        (p3.eq.trans (congrArg (· ++ p3.c2)
          (p2.eq.trans (congrArg (· ++ p2.c2) p1.eq)))))))
  rw [hD]
  refine ⟨by simp only [allDig_append]; exact ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩,
    by simp [l1, l2, l3, l4, l5, l6], ?_⟩
  simp only [dec_append, List.length_append, l2, l3, l4, l5, l6, d1, d2, d3, d4, d5, d6]
  ring

theorem gen_spec (c : List U8) :
    (AllGood (timeBad false) [] c ∧ TimeEnd false c) ↔
      ∃ v, Asn1Spec.PrimDecodes .generalizedTime (c.map fun b => UInt8.ofNat b.val) v := by
  simp only [Asn1Spec.PrimDecodes, Asn1Spec.GenTimeContent]
  rw [map_toNat]
  constructor
  · rintro ⟨_, ⟨ed⟩⟩
    obtain ⟨he, hlt⟩ := gen_digits ed.digits ed.allDig ed.lenEq
    have hcal := ed.calOk
    have hd2 : dec ed.digits / 1000000 % 100 ≤
        Asn1Spec.daysInMonth (dec ed.digits / 10000000000) (dec ed.digits / 100000000 % 100) := by
      have := hcal.dayHi; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
    have hsec : dec ed.digits % 100 < 60 ∨ (dec ed.digits % 100 = 60 ∧ dec ed.digits / 10000 % 100 = 23 ∧
        dec ed.digits / 100 % 100 = 59 ∧ dec ed.digits / 1000000 % 100 =
          Asn1Spec.daysInMonth (dec ed.digits / 10000000000) (dec ed.digits / 100000000 % 100)) := by
      have := hcal.secOk; simp only [Bool.false_eq_true, ↓reduceIte, true_and] at this; exact this
    cases ed.tail with
    | zone z hreq hz =>
      let t : Asn1Spec.GenTime :=
        { year := dec ed.digits / 10000000000
          month := dec ed.digits / 100000000 % 100
          day := dec ed.digits / 1000000 % 100
          hour := dec ed.digits / 10000 % 100
          minute := dec ed.digits / 100 % 100
          second := dec ed.digits % 100
          fraction := [] }
      have h1 : c.map (·.val) = Asn1Spec.digits4 t.year ++ Asn1Spec.digits2 t.month ++
          Asn1Spec.digits2 t.day ++ Asn1Spec.digits2 t.hour ++ Asn1Spec.digits2 t.minute ++
          Asn1Spec.digits2 t.second ++ (if t.fraction = [] then [] else 0x2E :: t.fraction.map (· + 0x30)) ++
          [0x5A] := by rw [ed.eq, hreq, List.map_append, he]; simp [hz, t]
      have h2 : t.year < 10000 := by simp only [t]; omega
      have h3 : Asn1Spec.ValidDate t.year t.month t.day := ⟨hcal.moLo, hcal.moHi, hcal.dayLo, hd2⟩
      have h4 : t.hour < 24 := by have := hcal.hourHi; simp only [t]; omega
      have h5 : t.minute < 60 := by have := hcal.minHi; simp only [t]; omega
      have h6 : t.second < 60 ∨ (t.second = 60 ∧ t.hour = 23 ∧ t.minute = 59 ∧
          t.day = Asn1Spec.daysInMonth t.year t.month) := hsec
      have h7 : ∀ d, d ∈ t.fraction → d < 10 := by simp [t]
      have h8 : t.fraction.getLast? ≠ some 0 := by simp [t]
      refine ⟨.generalizedTime t, t, ?_, rfl⟩
      tauto
    | fracZone fz =>
      let t : Asn1Spec.GenTime :=
        { year := dec ed.digits / 10000000000
          month := dec ed.digits / 100000000 % 100
          day := dec ed.digits / 1000000 % 100
          hour := dec ed.digits / 10000 % 100
          minute := dec ed.digits / 100 % 100
          second := dec ed.digits % 100
          fraction := fz.frac.map (fun b => b.val - 48) }
      have hFm : (fz.frac.map fun b => b.val - 48).map (· + 0x30) = fz.frac.map (·.val) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro b hb
        have := fz.fracDig b hb; unfold IsDig at this; simp only [Function.comp_apply]; omega
      have hne : (fz.frac.map fun b => b.val - 48) ≠ [] := by simpa using fz.fracNe
      have h1 : c.map (·.val) = Asn1Spec.digits4 t.year ++ Asn1Spec.digits2 t.month ++
          Asn1Spec.digits2 t.day ++ Asn1Spec.digits2 t.hour ++ Asn1Spec.digits2 t.minute ++
          Asn1Spec.digits2 t.second ++ (if t.fraction = [] then [] else 0x2E :: t.fraction.map (· + 0x30)) ++
          [0x5A] := by
        rw [ed.eq, fz.eq, List.map_append, he]; simp only [t, ite_false_of _ _ hne, hFm]
        simp [fz.dotVal, fz.zoneVal]
      have h2 : t.year < 10000 := by simp only [t]; omega
      have h3 : Asn1Spec.ValidDate t.year t.month t.day := ⟨hcal.moLo, hcal.moHi, hcal.dayLo, hd2⟩
      have h4 : t.hour < 24 := by have := hcal.hourHi; simp only [t]; omega
      have h5 : t.minute < 60 := by have := hcal.minHi; simp only [t]; omega
      have h6 : t.second < 60 ∨ (t.second = 60 ∧ t.hour = 23 ∧ t.minute = 59 ∧
          t.day = Asn1Spec.daysInMonth t.year t.month) := hsec
      have h7 : ∀ d, d ∈ t.fraction → d < 10 := by
        intro dd hdd
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hdd
        have := fz.fracDig b hb; unfold IsDig at this; omega
      have h8 : t.fraction.getLast? ≠ some 0 := by
        simp only [t, List.getLast?_map]
        cases hl : fz.frac.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hl) fz.fracNe
        | some l =>
          have := fz.fracLast l hl
          have hld := fz.fracDig l (List.mem_of_getLast? hl)
          unfold IsDig at hld
          simp only [Option.map_some, ne_eq, Option.some.injEq]; omega
      refine ⟨.generalizedTime t, t, ?_, rfl⟩
      tauto
  · rintro ⟨v, t, hgen, _⟩
    have heq : c.map (·.val) = Asn1Spec.digits4 t.year ++ Asn1Spec.digits2 t.month ++
        Asn1Spec.digits2 t.day ++ Asn1Spec.digits2 t.hour ++ Asn1Spec.digits2 t.minute ++
        Asn1Spec.digits2 t.second ++ (if t.fraction = [] then [] else 0x2E :: t.fraction.map (· + 0x30)) ++
        [0x5A] := by tauto
    have hy : t.year < 10000 := by tauto
    have hvd : Asn1Spec.ValidDate t.year t.month t.day := by tauto
    have hh : t.hour < 24 := by tauto
    have hmi : t.minute < 60 := by tauto
    have hse : t.second < 60 ∨ (t.second = 60 ∧ t.hour = 23 ∧ t.minute = 59 ∧
        t.day = Asn1Spec.daysInMonth t.year t.month) := by tauto
    have hfd : ∀ d, d ∈ t.fraction → d < 10 := by tauto
    have hfl : t.fraction.getLast? ≠ some 0 := by tauto
    obtain ⟨hm1, hm2, hd1, hd2⟩ := hvd
    obtain ⟨p1⟩ := peel _ c _ _ heq
    obtain ⟨mc⟩ := map_cons_parts p1.map2
    let z := mc.head; let R' := mc.tail
    have hR := mc.eq; have hz := mc.mapHead; have hR' := mc.mapTail
    have hRnil : R' = [] := List.map_eq_nil_iff.mp hR'
    obtain ⟨p2⟩ := peel _ p1.c1 _ _ p1.map1
    have hdm := Asn1Spec.daysInMonth_le t.year t.month
    have hsec : t.second < 100 := by omega
    obtain ⟨hD, hDl, hdec⟩ := gen_digits_inv p2.c1 _ _ _ _ _ _ hy (by omega) (by omega) (by omega)
      (by omega) hsec p2.map1
    have hcal : CalOk false (dec p2.c1) := by
      rw [hdec]
      have q0 : (t.year * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 10000000000 = t.year := by omega
      have q1 : (t.year * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 100000000 % 100 = t.month := by omega
      have q2 : (t.year * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 1000000 % 100 = t.day := by omega
      have q3 : (t.year * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 10000 % 100 = t.hour := by omega
      have q4 : (t.year * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) / 100 % 100 = t.minute := by omega
      have q5 : (t.year * 10000000000 + t.month * 100000000 + t.day * 1000000 + t.hour * 10000 +
          t.minute * 100 + t.second) % 100 = t.second := by omega
      exact {
        moLo := by rw [q1]; exact hm1
        moHi := by rw [q1]; exact hm2
        dayLo := by rw [q2]; exact hd1
        dayHi := by simp only [Bool.false_eq_true, ↓reduceIte]; rw [q0, q1, q2]; exact hd2
        hourHi := by rw [q3]; omega
        minHi := by rw [q4]; omega
        secOk := by simp only [Bool.false_eq_true, ↓reduceIte, true_and]; rw [q0, q1, q2, q3, q4, q5]; exact hse
      }
    have hend : TimeEnd false c := by
      have hc_eq : c = (p2.c1 ++ p2.c2) ++ [z] :=
        p1.eq.trans (congrArg₂ (· ++ ·) p2.eq (hR.trans (congrArg (z :: ·) hRnil)))
      by_cases hf0 : t.fraction = []
      · have hFr : p2.c2.map (·.val) = [] := p2.map2.trans (ite_true_of _ _ hf0)
        have hFnil : p2.c2 = [] := List.map_eq_nil_iff.mp hFr
        exact ⟨{
          digits := p2.c1, rest := [z], eq := hc_eq.trans (by rw [hFnil]; simp)
          allDig := hD, lenEq := hDl, calOk := hcal, tail := .zone z rfl hz
        }⟩
      · have hFr : p2.c2.map (·.val) = 0x2E :: t.fraction.map (· + 0x30) :=
          p2.map2.trans (ite_false_of _ _ hf0)
        obtain ⟨mf⟩ := map_cons_parts hFr
        let x := mf.head; let F := mf.tail
        have hFrEq := mf.eq; have hx := mf.mapHead; have hF := mf.mapTail
        have hFd : AllDig F := by
          intro b hb
          have : b.val ∈ t.fraction.map (· + 0x30) := by rw [← hF]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
          obtain ⟨dd, hdd, he⟩ := List.mem_map.mp this
          have := hfd dd hdd; unfold IsDig; omega
        have hFne : F ≠ [] := by
          intro h; rw [show mf.tail = [] from h] at hF; simp at hF; exact hf0 (by simpa [eq_comm] using hF)
        have hFl : ∀ l, F.getLast? = some l → l.val ≠ 48 := by
          intro l hl
          have h1 : (F.map (·.val)).getLast? = some l.val := by rw [List.getLast?_map, hl]; rfl
          rw [hF, List.getLast?_map] at h1
          cases hfl' : t.fraction.getLast? with
          | none => rw [hfl'] at h1; cases h1
          | some dd =>
            rw [hfl'] at h1
            simp only [Option.map_some, Option.some.injEq] at h1
            have : dd ≠ 0 := fun h0 => hfl (by rw [hfl', h0])
            omega
        exact ⟨{
          digits := p2.c1, rest := x :: (F ++ [z])
          eq := hc_eq.trans (by rw [hFrEq]; simp [x, F])
          allDig := hD, lenEq := hDl, calOk := hcal
          tail := .fracZone {
            dot := x, frac := F, zone := z, eq := rfl, dotVal := hx
            fracDig := hFd, fracNe := hFne, fracLast := hFl, zoneVal := hz, notUtc := rfl
          }
        }⟩
    exact ⟨timeEnd_allGood false _ hend, hend⟩

end Asn1Time
