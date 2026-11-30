import Asn1.Facts.Same

section

set_option autoImplicit false

/-!
# Primitive contents have one meaning

`primDecodes_unique`: contents octets of a primitive kind denote at most one
value (X.690 8.2 to 8.8, 8.19, 8.23, 11.7, 11.8). Together with
`Asn1Properties.Unique` this gives one meaning per encoding.
-/

namespace Asn1Spec

/-! ## UTF-8 (X.690 8.23.10; RFC 3629 3) -/

theorem utf8Encode_head_class (x : Nat) (hx : x ≤ 0x10FFFF) :
    ∃ l r, utf8Encode x = l :: r ∧
      ((x < 0x80 ∧ l < 0x80 ∧ r.length = 0) ∨ (0x80 ≤ x ∧ x < 0x800 ∧ 0xC2 ≤ l ∧ l < 0xE0 ∧ r.length = 1) ∨
        (0x800 ≤ x ∧ x < 0x10000 ∧ 0xE0 ≤ l ∧ l < 0xF0 ∧ r.length = 2) ∨
        (0x10000 ≤ x ∧ 0xF0 ≤ l ∧ l < 0xF8 ∧ r.length = 3)) := by
  unfold utf8Encode
  by_cases h1 : x < 0x80
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; exact ⟨_, _, rfl, Or.inl ⟨h1, h1, rfl⟩⟩
  by_cases h2 : x < 0x800
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
    exact ⟨_, _, rfl, Or.inr (Or.inl ⟨by omega, h2, by omega, by omega, rfl⟩)⟩
  by_cases h3 : x < 0x10000
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_left_of_eq_true _ _ (eq_true h3)]
    exact ⟨_, _, rfl, Or.inr (Or.inr (Or.inl ⟨by omega, h3, by omega, by omega, rfl⟩))⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h3)]
    exact ⟨_, _, rfl, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, rfl⟩))⟩

/-- UTF-8 is a prefix code on scalar values: the first character's octets
end where its lead octet says. -/
theorem utf8Encode_prefix (x y : Nat) (hx : x ≤ 0x10FFFF) (hy : y ≤ 0x10FFFF) (A B : List Nat)
    (h : utf8Encode x ++ A = utf8Encode y ++ B) : x = y ∧ A = B := by
  have hlen : (utf8Encode x).length = (utf8Encode y).length := by
    obtain ⟨l1, r1, e1, c1⟩ := utf8Encode_head_class x hx
    obtain ⟨l2, r2, e2, c2⟩ := utf8Encode_head_class y hy
    rw [e1, e2] at h ⊢
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, _⟩ := h
    simp only [List.length_cons]
    omega
  have hAB := List.append_inj_right h hlen
  have hxy := List.append_inj_left h hlen
  refine ⟨?_, hAB⟩
  unfold utf8Encode at hxy
  by_cases a1 : x < 0x80 <;> by_cases b1 : y < 0x80 <;>
    by_cases a2 : x < 0x800 <;> by_cases b2 : y < 0x800 <;>
    by_cases a3 : x < 0x10000 <;> by_cases b3 : y < 0x10000 <;>
    simp only [a1, b1, a2, b2, a3, b3, ↓reduceIte, List.cons.injEq, and_true,
      List.ne_cons_self, reduceCtorEq] at hxy <;> omega

theorem utf8_flatMap_inj : ∀ (a b : List Nat), (∀ x, x ∈ a → x ≤ 0x10FFFF) →
    (∀ x, x ∈ b → x ≤ 0x10FFFF) → a.flatMap utf8Encode = b.flatMap utf8Encode → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, hb, h => by
    obtain ⟨l, r, e, _⟩ := utf8Encode_head_class y (hb y (by simp))
    simp [e] at h
  | x :: a, [], ha, _, h => by
    obtain ⟨l, r, e, _⟩ := utf8Encode_head_class x (ha x (by simp))
    simp [e] at h
  | x :: a, y :: b, ha, hb, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨rfl, hr⟩ := utf8Encode_prefix x y (ha x (by simp)) (hb y (by simp)) _ _ h
    rw [utf8_flatMap_inj a b (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) hr]

/-! ## Fixed-width code units (X.690 8.23.7, 8.23.8) -/


theorem chunks_inj {w : Nat} (hw : 0 < w) (f : Nat → List Nat) (bound : Nat)
    (hlen : ∀ x, (f x).length = w)
    (hinj : ∀ x y, x < bound → y < bound → f x = f y → x = y) :
    ∀ (a b : List Nat), (∀ x, x ∈ a → x < bound) → (∀ x, x ∈ b → x < bound) →
      a.flatMap f = b.flatMap f → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => by
    have := congrArg List.length h
    simp only [List.flatMap_nil, List.length_nil, List.flatMap_cons, List.length_append, hlen] at this
    omega
  | x :: a, [], _, _, h => by
    have := congrArg List.length h
    simp only [List.flatMap_nil, List.length_nil, List.flatMap_cons, List.length_append, hlen] at this
    omega
  | x :: a, y :: b, ha, hb, h => by
    simp only [List.flatMap_cons] at h
    have hl : (f x).length = (f y).length := by rw [hlen, hlen]
    have hx := hinj x y (ha x (by simp)) (hb y (by simp)) (List.append_inj_left h hl)
    subst hx
    rw [chunks_inj hw f bound hlen hinj a b (fun z hz => ha z (by simp [hz]))
      (fun z hz => hb z (by simp [hz])) (List.append_inj_right h hl)]

/-! ## OBJECT IDENTIFIER subidentifiers (X.690 8.19.2) -/

/-- A subidentifier's octets: bit 8 set on all but the last. -/
def GroupShape (g : Bytes) : Prop :=
  ∃ init last, g = init ++ [last] ∧ last.toNat < 128 ∧ ∀ x, x ∈ init → x.toNat ≥ 128

theorem group_prefix : ∀ (i1 i2 : Bytes) (l1 l2 : UInt8) (R1 R2 : Bytes),
    l1.toNat < 128 → (∀ x, x ∈ i1 → x.toNat ≥ 128) →
    l2.toNat < 128 → (∀ x, x ∈ i2 → x.toNat ≥ 128) →
    i1 ++ [l1] ++ R1 = i2 ++ [l2] ++ R2 → i1 ++ [l1] = i2 ++ [l2] ∧ R1 = R2
  | [], [], _, _, _, _, _, _, _, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | [], x :: i2, l1, _, _, _, h1, _, _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, _⟩ := h
    have := h2 l1 (by simp); omega
  | x :: i1, [], _, l2, _, _, _, h1, h2, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, _⟩ := h
    have := h1 x (by simp); omega
  | x :: i1, y :: i2, l1, l2, R1, R2, hl1, h1, hl2, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨e1, e2⟩ := group_prefix i1 i2 l1 l2 R1 R2 hl1 (fun z hz => h1 z (by simp [hz])) hl2
      (fun z hz => h2 z (by simp [hz])) (by simpa using h)
    exact ⟨by simp [e1], e2⟩

theorem groups_unique : ∀ (G1 G2 : List Bytes), (∀ g, g ∈ G1 → GroupShape g) →
    (∀ g, g ∈ G2 → GroupShape g) → G1.flatten = G2.flatten → G1 = G2
  | [], [], _, _, _ => rfl
  | [], g :: G2, _, h2, h => by
    obtain ⟨i, l, rfl, _, _⟩ := h2 g (by simp)
    simp at h
  | g :: G1, [], h1, _, h => by
    obtain ⟨i, l, rfl, _, _⟩ := h1 g (by simp)
    simp at h
  | g1 :: G1, g2 :: G2, h1, h2, h => by
    obtain ⟨i1, l1, rfl, hl1, hi1⟩ := h1 g1 (by simp)
    obtain ⟨i2, l2, rfl, hl2, hi2⟩ := h2 g2 (by simp)
    simp only [List.flatten_cons] at h
    obtain ⟨e1, e2⟩ := group_prefix i1 i2 l1 l2 _ _ hl1 hi1 hl2 hi2 h
    rw [e1, groups_unique G1 G2 (fun g hg => h1 g (by simp [hg])) (fun g hg => h2 g (by simp [hg])) e2]

theorem oidContent_unique {c : Bytes} {a1 a2 : List Nat} (h1 : OidContent c a1) (h2 : OidContent c a2) :
    a1 = a2 := by
  obtain ⟨g1, gs1, hc1, hs1, rfl⟩ := h1
  obtain ⟨g2, gs2, hc2, hs2, rfl⟩ := h2
  have hshape : ∀ (G : List Bytes), (∀ x, x ∈ G → SubidGroup x) → ∀ g, g ∈ G → GroupShape g := by
    intro G hG g hg
    obtain ⟨i, l, e, hl, hi, _⟩ := hG g hg
    exact ⟨i, l, e, hl, hi⟩
  have := groups_unique (g1 :: gs1) (g2 :: gs2) (hshape _ hs1) (hshape _ hs2) (hc1.symm.trans hc2)
  simp only [List.cons.injEq] at this
  rw [this.1, this.2]

/-! ## Digits of times (X.690 11.7, 11.8) -/

theorem digits2_inj {a b : Nat} (ha : a < 100) (hb : b < 100) (h : digits2 a = digits2 b) : a = b := by
  simp only [digits2, List.cons.injEq, and_true] at h
  omega

theorem digits4_inj {a b : Nat} (ha : a < 10000) (hb : b < 10000) (h : digits4 a = digits4 b) :
    a = b := by
  simp only [digits4, List.cons.injEq, and_true] at h
  omega

theorem daysInMonth_le (y m : Nat) : daysInMonth y m ≤ 31 := by
  unfold daysInMonth
  split
  all_goals (try split) <;> omega

theorem utcTimeContent_unique {c : Bytes} {t1 t2 : UtcTime} (h1 : UtcTimeContent c t1)
    (h2 : UtcTimeContent c t2) : t1 = t2 := by
  obtain ⟨e1, y1, ⟨m1, m1', d1, d1'⟩, hh1, mi1, s1⟩ := h1
  obtain ⟨e2, y2, ⟨m2, m2', d2, d2'⟩, hh2, mi2, s2⟩ := h2
  have hd1 := daysInMonth_le t1.fullYear t1.month
  have hd2 := daysInMonth_le t2.fullYear t2.month
  rw [e1] at e2
  simp only [List.append_assoc] at e2
  have l2 : ∀ n, (digits2 n).length = 2 := fun _ => rfl
  have a1 := List.append_inj e2 (by rw [l2, l2])
  have a2 := List.append_inj a1.2 (by rw [l2, l2])
  have a3 := List.append_inj a2.2 (by rw [l2, l2])
  have a4 := List.append_inj a3.2 (by rw [l2, l2])
  have a5 := List.append_inj a4.2 (by rw [l2, l2])
  have a6 := List.append_inj a5.2 (by rw [l2, l2])
  cases t1; cases t2
  simp only at *
  rw [digits2_inj y1 y2 a1.1, digits2_inj (by omega) (by omega) a2.1, digits2_inj (by omega) (by omega) a3.1,
    digits2_inj (by omega) (by omega) a4.1, digits2_inj (by omega) (by omega) a5.1,
    digits2_inj (by omega) (by omega) a6.1]

theorem genTimeContent_unique {c : Bytes} {t1 t2 : GenTime} (h1 : GenTimeContent c t1)
    (h2 : GenTimeContent c t2) : t1 = t2 := by
  obtain ⟨e1, y1, ⟨m1, m1', d1, d1'⟩, hh1, mi1, s1, f1, z1⟩ := h1
  obtain ⟨e2, y2, ⟨m2, m2', d2, d2'⟩, hh2, mi2, s2, f2, z2⟩ := h2
  have hd1 := daysInMonth_le t1.year t1.month
  have hd2 := daysInMonth_le t2.year t2.month
  rw [e1] at e2
  simp only [List.append_assoc] at e2
  have l2 : ∀ n, (digits2 n).length = 2 := fun _ => rfl
  have a1 := List.append_inj e2 rfl
  have a2 := List.append_inj a1.2 (by rw [l2, l2])
  have a3 := List.append_inj a2.2 (by rw [l2, l2])
  have a4 := List.append_inj a3.2 (by rw [l2, l2])
  have a5 := List.append_inj a4.2 (by rw [l2, l2])
  have a6 := List.append_inj a5.2 (by rw [l2, l2])
  have sec1 : t1.second < 100 := by omega
  have sec2 : t2.second < 100 := by omega
  -- the fraction, then Z
  have hfr : t1.fraction = t2.fraction := by
    have tail := List.append_inj_left' a6.2 rfl
    generalize t1.fraction = f1 at tail
    generalize t2.fraction = f2 at tail
    cases f1 with
    | nil =>
      cases f2 with
      | nil => rfl
      | cons b bs => simp at tail
    | cons a as =>
      cases f2 with
      | nil => simp at tail
      | cons b bs =>
        simp only [reduceCtorEq, ↓reduceIte, List.cons.injEq, true_and] at tail
        exact (List.map_inj_right (fun x y h => by simpa using h)).mp tail
  cases t1; cases t2
  simp only at *
  rw [digits4_inj y1 y2 a1.1, digits2_inj (by omega) (by omega) a2.1, digits2_inj (by omega) (by omega) a3.1,
    digits2_inj (by omega) (by omega) a4.1, digits2_inj (by omega) (by omega) a5.1, digits2_inj sec1 sec2 a6.1, hfr]

/-! ## Every primitive kind -/

theorem bitStringContent_unique {nb : Bool} {c : Bytes} {b1 b2 : List Bool}
    (h1 : BitStringContent nb c b1) (h2 : BitStringContent nb c b2) : b1 = b2 := by
  obtain ⟨u1, r1, e1, _, _, _, rfl, _⟩ := h1
  obtain ⟨u2, r2, e2, _, _, _, rfl, _⟩ := h2
  rw [e1] at e2
  simp only [List.cons.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  rfl

theorem ucs_bound {c : Nat} (h : Charsets.IsUcs c) : c ≤ 0x10FFFF := (Charsets.IsUcs.scalar h).1.1

theorem primDecodes_unique {k : PrimKind} {c : Bytes} {v w : Value}
    (h1 : PrimDecodes k c v) (h2 : PrimDecodes k c w) : v = w := by
  cases k with
  | boolean =>
    simp only [PrimDecodes] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
  | integer => simp only [PrimDecodes] at h1 h2; rw [h1.2, h2.2]
  | enumerated => simp only [PrimDecodes] at h1 h2; rw [h1.2, h2.2]
  | bitString nb =>
    obtain ⟨b1, hb1, rfl⟩ := h1
    obtain ⟨b2, hb2, rfl⟩ := h2
    rw [bitStringContent_unique hb1 hb2]
  | octetString => simp only [PrimDecodes] at h1 h2; rw [h1, h2]
  | null => simp only [PrimDecodes] at h1 h2; rw [h1.2, h2.2]
  | oid =>
    obtain ⟨a1, ha1, rfl⟩ := h1
    obtain ⟨a2, ha2, rfl⟩ := h2
    rw [oidContent_unique ha1 ha2]
  | utcTime =>
    obtain ⟨t1, ht1, rfl⟩ := h1
    obtain ⟨t2, ht2, rfl⟩ := h2
    rw [utcTimeContent_unique ht1 ht2]
  | generalizedTime =>
    obtain ⟨t1, ht1, rfl⟩ := h1
    obtain ⟨t2, ht2, rfl⟩ := h2
    rw [genTimeContent_unique ht1 ht2]
  | string sk =>
    cases sk with
    | teletex =>
      obtain ⟨e1, he1, rfl⟩ := h1
      obtain ⟨e2, he2, rfl⟩ := h2
      rw [Charsets.Iso2022.Der.value_unique he1 he2]
    | utf8 =>
      obtain ⟨a, ⟨ea, ua, _⟩, rfl⟩ := h1
      obtain ⟨b, ⟨eb, ub, _⟩, rfl⟩ := h2
      rw [utf8_flatMap_inj a b (fun x hx => ucs_bound (ua x hx)) (fun x hx => ucs_bound (ub x hx))
        (ea.symm.trans eb)]
    | universal =>
      obtain ⟨a, ⟨ea, ua, _⟩, rfl⟩ := h1
      obtain ⟨b, ⟨eb, ub, _⟩, rfl⟩ := h2
      rw [chunks_inj (w := 4) (by omega) _ 0x110000 (fun _ => rfl)
        (fun x y hx hy hxy => by simp only [List.cons.injEq, and_true] at hxy; omega) a b
        (fun x hx => by have := ucs_bound (ua x hx); omega)
        (fun x hx => by have := ucs_bound (ub x hx); omega) (ea.symm.trans eb)]
    | bmp =>
      obtain ⟨a, ⟨ea, ua, _⟩, rfl⟩ := h1
      obtain ⟨b, ⟨eb, ub, _⟩, rfl⟩ := h2
      rw [chunks_inj (w := 2) (by omega) _ 0x10000 (fun _ => rfl)
        (fun x y hx hy hxy => by simp only [List.cons.injEq, and_true] at hxy; omega) a b
        (fun x hx => (ua x hx).2) (fun x hx => (ub x hx).2) (ea.symm.trans eb)]
    | numeric | printable | ia5 | visible =>
      obtain ⟨a, ha, rfl⟩ := h1
      obtain ⟨b, hb, rfl⟩ := h2
      rw [ha.1, hb.1]

/-- The characters of a restricted string coded as numbers are one list per
contents. -/
theorem stringContent_unique {k : StringKind} {c : Bytes} {a b : List Nat}
    (ha : StringContent k c a) (hb : StringContent k c b) : a = b := by
  have key : ∀ k', k' ≠ StringKind.teletex → StringContent k' c a → StringContent k' c b → a = b := by
    intro k' hk ha hb
    cases k' with
    | teletex => exact absurd rfl hk
    | utf8 =>
      have := primDecodes_unique (k := .string .utf8) (v := .string .utf8 a) (w := .string .utf8 b)
        ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      simpa using this
    | numeric =>
      have := primDecodes_unique (k := .string .numeric) (v := .string .numeric a)
        (w := .string .numeric b) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      simpa using this
    | printable =>
      have := primDecodes_unique (k := .string .printable) (v := .string .printable a)
        (w := .string .printable b) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      simpa using this
    | ia5 =>
      have := primDecodes_unique (k := .string .ia5) (v := .string .ia5 a) (w := .string .ia5 b)
        ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      simpa using this
    | visible =>
      have := primDecodes_unique (k := .string .visible) (v := .string .visible a)
        (w := .string .visible b) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      simpa using this
    | universal =>
      have := primDecodes_unique (k := .string .universal) (v := .string .universal a)
        (w := .string .universal b) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      simpa using this
    | bmp =>
      have := primDecodes_unique (k := .string .bmp) (v := .string .bmp a) (w := .string .bmp b)
        ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      simpa using this
  by_cases hk : k = .teletex
  · subst hk; exact absurd ha (by simp [StringContent])
  · exact key k hk ha hb

end Asn1Spec

end
