import Http1Reference.Token

/-!
# The URI grammar (RFC 3986 2.1, 3.1, 3.2.1, 3.2.2, 3.2.3, 3.3, 3.4; RFC 9110 4.1)

pct-encoded, pchar, segment, query, scheme, userinfo, reg-name, port and the path
rules. Every rule here except scheme and port is a run of octets from a class
mixed with pct-encoded triplets, so one scanner (`pctAll`, and `spanPct` for a
run at the front) reads them all: one forward pass, with a "%" followed by its
two hex digits.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## ABNF operators as list facts -/

/-- Induction on the length of a list. -/
theorem length_ind {α : Type} (motive : List α → Prop)
    (h : ∀ s, (∀ t, t.length < s.length → motive t) → motive s) (s : List α) : motive s := by
  have key : ∀ n, ∀ t : List α, t.length < n → motive t := by
    intro n
    induction n with
    | zero => intro t ht; omega
    | succ n ih => intro t ht; exact h t (fun u hu => ih u (by omega))
  exact key (s.length + 1) s (by omega)

theorem rep_mono {p q : Lang} (h : ∀ s, p s → q s) : ∀ n s, rep n p s → rep n q s
  | 0, _, hs => hs
  | n + 1, _, ⟨a, b, hs, ha, hb⟩ => ⟨a, b, hs, h a ha, rep_mono h n b hb⟩

theorem star_congr {p q : Lang} (h : ∀ s, p s ↔ q s) (s : Bytes) : star p s ↔ star q s :=
  ⟨fun ⟨n, hn⟩ => ⟨n, rep_mono (fun s => (h s).mp) n s hn⟩,
   fun ⟨n, hn⟩ => ⟨n, rep_mono (fun s => (h s).mpr) n s hn⟩⟩

theorem star_nil (p : Lang) : star p [] := ⟨0, rfl⟩

theorem star_cons {p : Lang} {a b : Bytes} (ha : p a) (hb : star p b) : star p (a ++ b) := by
  obtain ⟨n, hn⟩ := hb
  exact ⟨n + 1, a, b, rfl, ha, hn⟩

/-- `1*rule` is a non-empty `*rule` when the rule matches no empty string. -/
theorem repMin_one_iff (p : Lang) (hne : ∀ a, p a → a ≠ []) (s : Bytes) :
    repMin 1 p s ↔ s ≠ [] ∧ star p s := by
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨?_, n, h⟩
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a, b, rfl, ha, _⟩ := h
      intro h0
      exact hne a ha (List.append_eq_nil_iff.mp h0).1
  · rintro ⟨hs, n, h⟩
    cases n with
    | zero => exact absurd h hs
    | succ n => exact ⟨n + 1, by omega, h⟩

theorem cat_lit_iff (t : Bytes) (q : Lang) (s : Bytes) : cat (lit t) q s ↔ ∃ r, s = t ++ r ∧ q r := by
  constructor
  · rintro ⟨x, y, rfl, hx, hy⟩
    cases hx
    exact ⟨y, rfl, hy⟩
  · rintro ⟨r, rfl, hr⟩
    exact ⟨t, r, rfl, rfl, hr⟩

theorem cat_oneOf_iff (p : Byte → Bool) (q : Lang) (s : Bytes) :
    cat (oneOf p) q s ↔ ∃ x r, s = x :: r ∧ p x = true ∧ q r := by
  constructor
  · rintro ⟨_, y, rfl, ⟨x, rfl, hx⟩, hy⟩
    exact ⟨x, y, rfl, hx, hy⟩
  · rintro ⟨x, r, rfl, hx, hr⟩
    exact ⟨[x], r, rfl, ⟨x, rfl, hx⟩, hr⟩

theorem cat_nil_right (p : Lang) (s : Bytes) : cat p (lit []) s ↔ p s := by
  constructor
  · rintro ⟨x, y, rfl, hx, hy⟩
    cases hy
    simpa using hx
  · intro h
    exact ⟨s, [], by simp, h, rfl⟩

theorem cat_assoc (p q r : Lang) (s : Bytes) : cat (cat p q) r s ↔ cat p (cat q r) s := by
  constructor
  · rintro ⟨_, z, rfl, ⟨x, y, rfl, hx, hy⟩, hz⟩
    exact ⟨x, y ++ z, by simp, hx, y, z, rfl, hy, hz⟩
  · rintro ⟨x, _, rfl, hx, y, z, rfl, hy, hz⟩
    exact ⟨x ++ y, z, by simp, ⟨x, y, rfl, hx, hy⟩, hz⟩

/-! ## Octets a rule never holds

`Avoids b rule`: no string of the rule holds the octet `b`. The request-line
parser needs this for SP and CR, the IP-literal scanner for "]" and "v". -/

def Avoids (b : Byte) (p : Lang) : Prop := ∀ s, p s → b ∉ s

theorem avoids_lit {b : Byte} {t : Bytes} (h : b ∉ t) : Avoids b (lit t) := by
  intro s hs
  cases hs
  exact h

theorem avoids_oneOf {b : Byte} {p : Byte → Bool} (h : p b = false) : Avoids b (oneOf p) := by
  rintro _ ⟨x, rfl, hx⟩ hm
  have hbx : b = x := by simpa using hm
  subst hbx
  rw [h] at hx
  cases hx

theorem avoids_cat {b : Byte} {p q : Lang} (hp : Avoids b p) (hq : Avoids b q) :
    Avoids b (cat p q) := by
  rintro _ ⟨x, y, rfl, hx, hy⟩ hm
  rcases List.mem_append.mp hm with h | h
  · exact hp x hx h
  · exact hq y hy h

theorem avoids_alt {b : Byte} {p q : Lang} (hp : Avoids b p) (hq : Avoids b q) :
    Avoids b (alt p q) :=
  fun s hs => hs.elim (hp s) (hq s)

theorem avoids_false {b : Byte} : Avoids b (fun _ => False) := fun _ h => h.elim

theorem avoids_rep {b : Byte} {p : Lang} (hp : Avoids b p) : ∀ n, Avoids b (rep n p)
  | 0 => avoids_lit (by simp)
  | n + 1 => avoids_cat hp (avoids_rep hp n)

theorem avoids_star {b : Byte} {p : Lang} (hp : Avoids b p) : Avoids b (star p) :=
  fun s ⟨n, h⟩ => avoids_rep hp n s h

theorem avoids_repMin {b : Byte} {p : Lang} {m : Nat} (hp : Avoids b p) : Avoids b (repMin m p) :=
  fun s ⟨n, _, h⟩ => avoids_rep hp n s h

theorem avoids_repRange {b : Byte} {p : Lang} {lo hi : Nat} (hp : Avoids b p) :
    Avoids b (repRange lo hi p) :=
  fun s ⟨n, _, _, h⟩ => avoids_rep hp n s h

theorem avoids_litCI {b : Byte} {t : Bytes} (h : lowerByte b ∉ lowerBytes t) :
    Avoids b (litCI t) := by
  intro s hs hm
  have he : lowerBytes s = lowerBytes t := by simpa [litCI, ciEq] using hs
  apply h
  rw [← he]
  exact List.mem_map_of_mem hm

/-- Proves `Avoids b rule` for a rule written with the ABNF operators, once the
rule's definition is unfolded: the octet is in none of the rule's classes and
literals. -/
macro "avoids_rule" : tactic =>
  `(tactic| repeat (first
    | exact avoids_false
    | exact avoids_lit (by decide)
    | exact avoids_oneOf (by decide)
    | exact avoids_litCI (by decide)
    | apply avoids_cat
    | apply avoids_alt
    | apply avoids_star
    | apply avoids_repMin
    | apply avoids_repRange
    | apply avoids_rep))

/-! ## Runs of class octets and pct-encoded triplets -/

/-- pct-encoded = "%" HEXDIG HEXDIG (RFC 3986 2.1). -/
theorem pctEncoded_iff (a : Bytes) :
    pctEncoded a ↔ ∃ h1 h2, a = [bPercent, h1, h2] ∧ isHexdig h1 = true ∧ isHexdig h2 = true := by
  constructor
  · rintro ⟨_, _, rfl, hx, _, _, rfl, ⟨h1, rfl, hh1⟩, _, _, rfl, ⟨h2, rfl, hh2⟩, hn⟩
    cases hx
    cases hn
    exact ⟨h1, h2, rfl, hh1, hh2⟩
  · rintro ⟨h1, h2, rfl, hh1, hh2⟩
    exact ⟨[bPercent], [h1, h2], rfl, rfl, [h1], [h2], rfl, ⟨h1, rfl, hh1⟩, [h2], [], rfl,
      ⟨h2, rfl, hh2⟩, rfl⟩

/-- `pctAll` with `k` hex digits of a pct-encoded triplet still to come. -/
def pctGo (p : Byte → Bool) : Nat → Bytes → Bool
  | 0, [] => true
  | _ + 1, [] => false
  | 0, x :: r => if p x then pctGo p 0 r else x == bPercent && pctGo p 2 r
  | k + 1, x :: r => isHexdig x && pctGo p k r

/-- `*( class / pct-encoded )`: every octet is in the class or is the "%" of a
"%" HEXDIG HEXDIG triplet. -/
def pctAll (p : Byte → Bool) (s : Bytes) : Bool := pctGo p 0 s

@[simp] theorem pctAll_nil (p : Byte → Bool) : pctAll p [] = true := rfl

theorem pctAll_cons (p : Byte → Bool) (x : Byte) (r : Bytes) :
    pctAll p (x :: r) =
      if p x then pctAll p r
      else if x == bPercent then
        match r with
        | h1 :: h2 :: r' => isHexdig h1 && isHexdig h2 && pctAll p r'
        | _ => false
      else false := by
  cases r with
  | nil => by_cases hx : p x = true <;> simp [pctAll, pctGo, hx]
  | cons h1 r1 =>
    cases r1 with
    | nil => by_cases hx : p x = true <;> simp [pctAll, pctGo, hx]
    | cons h2 r' =>
      by_cases hx : p x = true <;> by_cases hpc : x = bPercent <;>
        simp [pctAll, pctGo, hx, hpc, Bool.and_assoc]

theorem pctAll_cons_pos {p : Byte → Bool} {x : Byte} (h : p x = true) (r : Bytes) :
    pctAll p (x :: r) = pctAll p r := by
  rw [pctAll_cons]
  simp [h]

theorem pctAll_pct {p : Byte → Bool} (hp : p bPercent = false) (h1 h2 : Byte) (r : Bytes) :
    pctAll p (bPercent :: h1 :: h2 :: r) = (isHexdig h1 && isHexdig h2 && pctAll p r) := by
  rw [pctAll_cons]
  simp [hp]

/-- Induction along the way `pctAll` reads its input. -/
theorem pctAll_ind {p : Byte → Bool} (motive : Bytes → Prop) (nil : motive [])
    (one : ∀ x r, p x = true → pctAll p r = true → motive r → motive (x :: r))
    (pct : ∀ h1 h2 r, isHexdig h1 = true → isHexdig h2 = true → pctAll p r = true → motive r →
      motive (bPercent :: h1 :: h2 :: r)) :
    ∀ s, pctAll p s = true → motive s := by
  intro s
  induction s using length_ind with
  | h s ih =>
    intro hs
    cases s with
    | nil => exact nil
    | cons x r =>
      by_cases hx : p x = true
      · rw [pctAll_cons_pos hx] at hs
        exact one x r hx hs (ih r (by simp) hs)
      · have hx' : p x = false := by simpa using hx
        by_cases hpc : x = bPercent
        · subst hpc
          cases r with
          | nil => rw [pctAll_cons] at hs; simp [hx'] at hs
          | cons h1 r1 =>
            cases r1 with
            | nil => rw [pctAll_cons] at hs; simp [hx'] at hs
            | cons h2 r' =>
              rw [pctAll_pct hx'] at hs
              simp only [Bool.and_eq_true] at hs
              exact pct h1 h2 r' hs.1.1 hs.1.2 hs.2
                (ih r' (by simp only [List.length_cons]; omega) hs.2)
        · rw [pctAll_cons] at hs
          simp [hx', hpc] at hs

/-- The scanner decides `*( class / pct-encoded )` for a class without "%". -/
theorem pctAll_iff (p : Byte → Bool) (hp : p bPercent = false) (s : Bytes) :
    pctAll p s = true ↔ star (alt (oneOf p) pctEncoded) s := by
  constructor
  · intro h
    refine pctAll_ind (p := p) (motive := fun s => star (alt (oneOf p) pctEncoded) s)
      (star_nil _) ?_ ?_ s h
    · intro x r hx _ ih
      exact star_cons (a := [x]) (Or.inl ⟨x, rfl, hx⟩) ih
    · intro h1 h2 r hh1 hh2 _ ih
      exact star_cons (a := [bPercent, h1, h2])
        (Or.inr ((pctEncoded_iff _).mpr ⟨h1, h2, rfl, hh1, hh2⟩)) ih
  · rintro ⟨n, h⟩
    induction n generalizing s with
    | zero => cases h; rfl
    | succ n ih =>
      obtain ⟨a, b, rfl, ha, hb⟩ := h
      rcases ha with ⟨x, rfl, hx⟩ | ha
      · rw [List.singleton_append, pctAll_cons_pos hx]
        exact ih b hb
      · obtain ⟨h1, h2, rfl, hh1, hh2⟩ := (pctEncoded_iff a).mp ha
        show pctAll p (bPercent :: h1 :: h2 :: b) = true
        rw [pctAll_pct hp]
        simp [hh1, hh2, ih b hb]

theorem pctAll_mono {p q : Byte → Bool} (h : ∀ x, p x = true → q x = true)
    (hq : q bPercent = false) (s : Bytes) : pctAll p s = true → pctAll q s = true := by
  refine pctAll_ind (p := p) (motive := fun s => pctAll q s = true) rfl ?_ ?_ s
  · intro x r hx _ ih
    rw [pctAll_cons_pos (h x hx)]
    exact ih
  · intro h1 h2 r hh1 hh2 _ ih
    rw [pctAll_pct hq]
    simp [hh1, hh2, ih]

theorem pctAll_append {p : Byte → Bool} (hp : p bPercent = false) {a b : Bytes}
    (ha : pctAll p a = true) (hb : pctAll p b = true) : pctAll p (a ++ b) = true := by
  revert ha
  refine pctAll_ind (p := p) (motive := fun a => pctAll p (a ++ b) = true) (by simpa using hb)
    ?_ ?_ a
  · intro x r hx _ ih
    rw [List.cons_append, pctAll_cons_pos hx]
    exact ih
  · intro h1 h2 r hh1 hh2 _ ih
    show pctAll p (bPercent :: h1 :: h2 :: (r ++ b)) = true
    rw [pctAll_pct hp]
    simp [hh1, hh2, ih]

/-- The first octet of a run is in the class or is "%". -/
theorem pctAll_head {p : Byte → Bool} {x : Byte} {r : Bytes} (h : pctAll p (x :: r) = true) :
    p x = true ∨ x = bPercent := by
  by_cases hx : p x = true
  · exact Or.inl hx
  · by_cases hpc : x = bPercent
    · exact Or.inr hpc
    · rw [pctAll_cons] at h
      simp [hx, hpc] at h

/-- Octets of a class inside the run's class can be read off the front. -/
theorem pctAll_all_append {p c : Byte → Bool} (hc : ∀ x, c x = true → p x = true) :
    ∀ (a b : Bytes), a.all c = true → pctAll p (a ++ b) = pctAll p b
  | [], _, _ => rfl
  | x :: a, b, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.cons_append, pctAll_cons_pos (hc x h.1)]
    exact pctAll_all_append hc a b h.2

theorem pctAll_of_all {p c : Byte → Bool} (hc : ∀ x, c x = true → p x = true) (a : Bytes)
    (h : a.all c = true) : pctAll p a = true := by
  have := pctAll_all_append hc a [] h
  simpa using this

/-- `spanPct` with `k` hex digits of a pct-encoded triplet still to come. -/
def spanPctGo (p : Byte → Bool) : Nat → Bytes → Option (Bytes × Bytes)
  | 0, [] => some ([], [])
  | _ + 1, [] => none
  | 0, x :: r =>
    if p x then (spanPctGo p 0 r).map (fun q => (x :: q.1, q.2))
    else if x == bPercent then (spanPctGo p 2 r).map (fun q => (x :: q.1, q.2))
    else some ([], x :: r)
  | k + 1, x :: r =>
    if isHexdig x then (spanPctGo p k r).map (fun q => (x :: q.1, q.2)) else none

/-- The longest `*( class / pct-encoded )` at the front, and what follows it.
`none` when a "%" is not followed by two hex digits. -/
def spanPct (p : Byte → Bool) (s : Bytes) : Option (Bytes × Bytes) := spanPctGo p 0 s

theorem spanPct_nil (p : Byte → Bool) : spanPct p [] = some ([], []) := rfl

theorem spanPct_cons (p : Byte → Bool) (x : Byte) (r : Bytes) :
    spanPct p (x :: r) =
      if p x then (spanPct p r).map (fun q => (x :: q.1, q.2))
      else if x == bPercent then
        match r with
        | h1 :: h2 :: r' =>
          if isHexdig h1 && isHexdig h2 then
            (spanPct p r').map (fun q => (x :: h1 :: h2 :: q.1, q.2))
          else none
        | _ => none
      else some ([], x :: r) := by
  cases r with
  | nil => simp [spanPct, spanPctGo]
  | cons h1 r1 =>
    cases r1 with
    | nil => by_cases hh : isHexdig h1 = true <;> simp [spanPct, spanPctGo, hh]
    | cons h2 r' =>
      by_cases hh1 : isHexdig h1 = true <;> by_cases hh2 : isHexdig h2 = true <;>
        cases hsp : spanPctGo p 0 r' <;> simp [spanPct, spanPctGo, hh1, hh2, hsp]

/-- What follows a run read to its longest extent: the end, or an octet that is
neither in the class nor "%". -/
def PctStop (p : Byte → Bool) (r : Bytes) : Prop :=
  ∀ x r', r = x :: r' → p x = false ∧ x ≠ bPercent

theorem pctStop_nil (p : Byte → Bool) : PctStop p [] := fun _ _ h => by cases h

theorem pctStop_cons {p : Byte → Bool} {x : Byte} (h1 : p x = false) (h2 : x ≠ bPercent)
    (r : Bytes) : PctStop p (x :: r) := by
  intro y r' h
  cases h
  exact ⟨h1, h2⟩

theorem spanPct_sound (p : Byte → Bool) : ∀ (s a r : Bytes), spanPct p s = some (a, r) →
    s = a ++ r ∧ pctAll p a = true ∧ PctStop p r := by
  intro s
  induction s using length_ind with
  | h s ih =>
    intro a r h
    cases s with
    | nil =>
      simp only [spanPct_nil, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, pctStop_nil p⟩
    | cons x t =>
      rw [spanPct_cons] at h
      by_cases hx : p x = true
      · cases hsp : spanPct p t with
        | none => simp [hx, hsp] at h
        | some q =>
          obtain ⟨a', r'⟩ := q
          obtain ⟨h1, h2, h3⟩ := ih t (by simp) a' r' hsp
          simp only [hx, ite_true, hsp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by rw [h1]; rfl, by rw [pctAll_cons_pos hx]; exact h2, h3⟩
      · have hx' : p x = false := by simpa using hx
        by_cases hpc : x = bPercent
        · subst hpc
          cases t with
          | nil => simp [hx'] at h
          | cons h1 t1 =>
            cases t1 with
            | nil => simp [hx'] at h
            | cons h2 t' =>
              by_cases hh : (isHexdig h1 && isHexdig h2) = true
              · cases hsp : spanPct p t' with
                | none => simp [hx', hh, hsp] at h
                | some q =>
                  obtain ⟨a', r'⟩ := q
                  obtain ⟨e1, e2, e3⟩ :=
                    ih t' (by simp only [List.length_cons]; omega) a' r' hsp
                  simp only [hx', hh, hsp, Option.map_some, Option.some.injEq, Prod.mk.injEq,
                    beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨by rw [e1]; rfl, ?_, e3⟩
                  rw [pctAll_pct hx']
                  simp only [Bool.and_eq_true] at hh
                  simp [hh.1, hh.2, e2]
              · simp [hx', hh] at h
        · simp only [hx', hpc, beq_iff_eq, Bool.false_eq_true, ite_false, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, rfl, pctStop_cons hx' hpc t⟩

theorem spanPct_append {p : Byte → Bool} (hp : p bPercent = false) {a r : Bytes}
    (ha : pctAll p a = true) (hr : PctStop p r) : spanPct p (a ++ r) = some (a, r) := by
  revert ha
  refine pctAll_ind (p := p) (motive := fun a => spanPct p (a ++ r) = some (a, r)) ?_ ?_ ?_ a
  · cases r with
    | nil => rfl
    | cons x r' =>
      obtain ⟨h1, h2⟩ := hr x r' rfl
      show spanPct p (x :: r') = some ([], x :: r')
      rw [spanPct_cons]
      simp [h1, h2]
  · intro x t hx _ ih
    rw [List.cons_append, spanPct_cons, ih]
    simp [hx]
  · intro h1 h2 t hh1 hh2 _ ih
    show spanPct p (bPercent :: h1 :: h2 :: (t ++ r)) = some (bPercent :: h1 :: h2 :: t, r)
    rw [spanPct_cons]
    simp [hp, hh1, hh2, ih]

theorem spanPct_iff (p : Byte → Bool) (hp : p bPercent = false) (s a r : Bytes) :
    spanPct p s = some (a, r) ↔ s = a ++ r ∧ pctAll p a = true ∧ PctStop p r :=
  ⟨spanPct_sound p s a r, fun ⟨h1, h2, h3⟩ => h1 ▸ spanPct_append hp h2 h3⟩

/-! ## The byte classes of the rules -/

/-- unreserved / sub-delims / ":" / "@": pchar without pct-encoded. -/
def isPchar (x : Byte) : Bool := isUnreserved x || isSubDelim x || x == bColon || x == bAt
/-- pchar / "/" / "?": the octets of a query. -/
def isQueryChar (x : Byte) : Bool := isPchar x || x == bSlash || x == bQuestion
/-- pchar / "/": the octets of a path. -/
def isPathChar (x : Byte) : Bool := isPchar x || x == bSlash
/-- unreserved / sub-delims / ":": the octets of userinfo. -/
def isUserChar (x : Byte) : Bool := isUnreserved x || isSubDelim x || x == bColon
/-- unreserved / sub-delims: the octets of a reg-name. -/
def isRegChar (x : Byte) : Bool := isUnreserved x || isSubDelim x
/-- ALPHA / DIGIT / "+" / "-" / ".": the octets of a scheme after its first. -/
def isSchemeChar (x : Byte) : Bool := isAlpha x || isDigit x || (str "+-.").contains x

theorem pchar_not_pct : isPchar bPercent = false := by decide
theorem queryChar_not_pct : isQueryChar bPercent = false := by decide
theorem pathChar_not_pct : isPathChar bPercent = false := by decide
theorem userChar_not_pct : isUserChar bPercent = false := by decide
theorem regChar_not_pct : isRegChar bPercent = false := by decide

/-! ## segment, query, userinfo, reg-name -/

/-- segment = *pchar (RFC 3986 3.3). -/
def segmentB (s : Bytes) : Bool := pctAll isPchar s

theorem segmentB_iff (s : Bytes) : segmentB s = true ↔ segment s :=
  pctAll_iff isPchar pchar_not_pct s

/-- segment-nz = 1*pchar. -/
theorem segmentNz_iff (s : Bytes) : segmentNz s ↔ s ≠ [] ∧ pctAll isPchar s = true := by
  have h : repMin 1 pchar s ↔ s ≠ [] ∧ star pchar s := by
    apply repMin_one_iff
    rintro a (⟨x, rfl, _⟩ | ha)
    · simp
    · obtain ⟨h1, h2, rfl, _, _⟩ := (pctEncoded_iff a).mp ha
      simp
  exact h.trans (and_congr Iff.rfl (segmentB_iff s).symm)

/-- query = *( pchar / "/" / "?" ) (RFC 3986 3.4). -/
def queryB (s : Bytes) : Bool := pctAll isQueryChar s

theorem queryB_iff (s : Bytes) : queryB s = true ↔ query s := by
  unfold queryB query
  rw [pctAll_iff isQueryChar queryChar_not_pct]
  apply star_congr
  intro a
  constructor
  · rintro (⟨x, rfl, hx⟩ | h)
    · simp only [isQueryChar, Bool.or_eq_true] at hx
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl ⟨x, rfl, hx⟩)
      · exact Or.inr ⟨x, rfl, by simp [hx]⟩
      · exact Or.inr ⟨x, rfl, by simp [hx]⟩
    · exact Or.inl (Or.inr h)
  · rintro ((⟨x, rfl, hx⟩ | h) | ⟨x, rfl, hx⟩)
    · exact Or.inl ⟨x, rfl, by simp [isQueryChar, isPchar, hx]⟩
    · exact Or.inr h
    · refine Or.inl ⟨x, rfl, ?_⟩
      simp only [Bool.or_eq_true] at hx
      rcases hx with hx | hx <;> simp [isQueryChar, hx]

/-- userinfo = *( unreserved / pct-encoded / sub-delims / ":" ) (RFC 3986 3.2.1). -/
def userinfoB (s : Bytes) : Bool := pctAll isUserChar s

theorem userinfoB_iff (s : Bytes) : userinfoB s = true ↔ userinfo s :=
  pctAll_iff isUserChar userChar_not_pct s

/-- reg-name = *( unreserved / pct-encoded / sub-delims ) (RFC 3986 3.2.2). -/
def regNameB (s : Bytes) : Bool := pctAll isRegChar s

theorem regNameB_iff (s : Bytes) : regNameB s = true ↔ regName s :=
  pctAll_iff isRegChar regChar_not_pct s

/-! ## scheme and port -/

/-- scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) (RFC 3986 3.1). -/
def schemeB : Bytes → Bool
  | [] => false
  | x :: r => isAlpha x && r.all isSchemeChar

theorem scheme_iff (s : Bytes) :
    scheme s ↔ ∃ x r, s = x :: r ∧ isAlpha x = true ∧ r.all isSchemeChar = true := by
  unfold scheme ALPHA
  rw [cat_oneOf_iff]
  constructor
  · rintro ⟨x, r, rfl, hx, hr⟩
    exact ⟨x, r, rfl, hx, (star_oneOf_iff _ r).mp hr⟩
  · rintro ⟨x, r, rfl, hx, hr⟩
    exact ⟨x, r, rfl, hx, (star_oneOf_iff _ r).mpr hr⟩

theorem schemeB_iff (s : Bytes) : schemeB s = true ↔ scheme s := by
  rw [scheme_iff]
  cases s with
  | nil => simp [schemeB]
  | cons x r =>
    simp only [schemeB, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x, r, rfl, h1, h2⟩
    · rintro ⟨x', r', he, h1, h2⟩
      cases he
      exact ⟨h1, h2⟩

/-- port = *DIGIT (RFC 3986 3.2.3). -/
def portB (s : Bytes) : Bool := s.all isDigit

theorem portB_iff (s : Bytes) : portB s = true ↔ port s := (star_oneOf_iff isDigit s).symm

/-! ## Paths (RFC 3986 3.3, RFC 9110 4.1)

A path is a run of pchar and "/"; the rules differ only in how it may begin. -/

/-- path-abempty = *( "/" segment ): empty, or "/" and a run of path octets. -/
def pathAbemptyB : Bytes → Bool
  | [] => true
  | x :: r => x == bSlash && pctAll isPathChar r

/-- absolute-path = 1*( "/" segment ): "/" and a run of path octets. -/
def absolutePathB : Bytes → Bool
  | [] => false
  | x :: r => x == bSlash && pctAll isPathChar r

/-- path-rootless = segment-nz *( "/" segment ): a non-empty run of path octets
that does not begin with "/". -/
def pathRootlessB : Bytes → Bool
  | [] => false
  | x :: r => x != bSlash && pctAll isPathChar (x :: r)

/-- path-absolute = "/" [ segment-nz *( "/" segment ) ]: "/" alone, or "/" and a
path-rootless. -/
def pathAbsoluteB : Bytes → Bool
  | [] => false
  | x :: r => x == bSlash && (r.isEmpty || pathRootlessB r)

theorem pchar_pathChar (x : Byte) (h : isPchar x = true) : isPathChar x = true := by
  simp [isPathChar, h]

theorem slash_pathChar : isPathChar bSlash = true := by decide

/-- A run of path octets is a segment followed by a path-abempty. -/
theorem pathRun_split : ∀ r : Bytes, pctAll isPathChar r = true →
    ∃ seg rest, r = seg ++ rest ∧ pctAll isPchar seg = true ∧ pathAbempty rest := by
  refine pctAll_ind (p := isPathChar)
    (motive := fun r => ∃ seg rest, r = seg ++ rest ∧ pctAll isPchar seg = true ∧ pathAbempty rest)
    ⟨[], [], rfl, rfl, star_nil _⟩ ?_ ?_
  · rintro x r hx _ ⟨seg, rest, rfl, hseg, hrest⟩
    by_cases hs : x = bSlash
    · subst hs
      exact ⟨[], bSlash :: seg ++ rest, rfl, rfl,
        star_cons (a := bSlash :: seg) ⟨[bSlash], seg, rfl, rfl, (segmentB_iff seg).mp hseg⟩ hrest⟩
    · have hp : isPchar x = true := by
        simp only [isPathChar, Bool.or_eq_true, beq_iff_eq] at hx
        exact hx.resolve_right hs
      exact ⟨x :: seg, rest, rfl, by rw [pctAll_cons_pos hp]; exact hseg, hrest⟩
  · rintro h1 h2 r hh1 hh2 _ ⟨seg, rest, rfl, hseg, hrest⟩
    refine ⟨bPercent :: h1 :: h2 :: seg, rest, rfl, ?_, hrest⟩
    rw [pctAll_pct pchar_not_pct]
    simp [hh1, hh2, hseg]

theorem pathAbempty_iff (s : Bytes) :
    pathAbempty s ↔ s = [] ∨ ∃ r, s = bSlash :: r ∧ pctAll isPathChar r = true := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing s with
    | zero => exact Or.inl h
    | succ n ih =>
      obtain ⟨a, b, rfl, ⟨_, seg, rfl, hl, hseg⟩, hb⟩ := h
      cases hl
      refine Or.inr ⟨seg ++ b, rfl, ?_⟩
      have h1 : pctAll isPathChar seg = true :=
        pctAll_mono pchar_pathChar pathChar_not_pct seg ((segmentB_iff seg).mpr hseg)
      have h2 : pctAll isPathChar b = true := by
        rcases ih b hb with rfl | ⟨r, rfl, hr⟩
        · rfl
        · rw [pctAll_cons_pos slash_pathChar]
          exact hr
      exact pctAll_append pathChar_not_pct h1 h2
  · rintro (rfl | ⟨r, rfl, hr⟩)
    · exact star_nil _
    · obtain ⟨seg, rest, rfl, hseg, hrest⟩ := pathRun_split r hr
      exact star_cons (a := bSlash :: seg) ⟨[bSlash], seg, rfl, rfl, (segmentB_iff seg).mp hseg⟩ hrest

theorem pathAbemptyB_iff (s : Bytes) : pathAbemptyB s = true ↔ pathAbempty s := by
  rw [pathAbempty_iff]
  cases s with
  | nil => simp [pathAbemptyB]
  | cons x r =>
    simp only [pathAbemptyB, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨rfl, h⟩
      exact Or.inr ⟨r, rfl, h⟩
    · rintro (h | ⟨r', he, h⟩)
      · cases h
      · cases he
        exact ⟨rfl, h⟩

/-- A path-abempty is a run of path octets. -/
theorem pathAbempty_run {s : Bytes} (h : pathAbempty s) : pctAll isPathChar s = true := by
  rcases (pathAbempty_iff s).mp h with rfl | ⟨r, rfl, hr⟩
  · rfl
  · rw [pctAll_cons_pos slash_pathChar]
    exact hr

theorem absolutePath_iff (s : Bytes) :
    absolutePath s ↔ ∃ r, s = bSlash :: r ∧ pctAll isPathChar r = true := by
  unfold absolutePath
  rw [repMin_one_iff]
  · show s ≠ [] ∧ pathAbempty s ↔ _
    rw [pathAbempty_iff]
    constructor
    · rintro ⟨hne, rfl | h⟩
      · exact absurd rfl hne
      · exact h
    · rintro ⟨r, rfl, hr⟩
      exact ⟨by simp, Or.inr ⟨r, rfl, hr⟩⟩
  · rintro a ⟨x, y, rfl, hx, _⟩
    cases hx
    simp

theorem absolutePathB_iff (s : Bytes) : absolutePathB s = true ↔ absolutePath s := by
  rw [absolutePath_iff]
  cases s with
  | nil => simp [absolutePathB]
  | cons x r =>
    simp only [absolutePathB, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨r, rfl, h⟩
    · rintro ⟨r', he, h⟩
      cases he
      exact ⟨rfl, h⟩

theorem pathRootless_iff (s : Bytes) :
    pathRootless s ↔ ∃ x r, s = x :: r ∧ x ≠ bSlash ∧ pctAll isPathChar (x :: r) = true := by
  constructor
  · rintro ⟨a, b, rfl, ha, hb⟩
    obtain ⟨hne, hseg⟩ := (segmentNz_iff a).mp ha
    cases a with
    | nil => exact absurd rfl hne
    | cons x a' =>
      refine ⟨x, a' ++ b, rfl, ?_, ?_⟩
      · rintro rfl
        rcases pctAll_head hseg with h | h
        · revert h; decide
        · revert h; decide
      · exact pctAll_append (a := x :: a') pathChar_not_pct
          (pctAll_mono pchar_pathChar pathChar_not_pct _ hseg) (pathAbempty_run hb)
  · rintro ⟨x, r, rfl, hx, hr⟩
    obtain ⟨seg, rest, he, hseg, hrest⟩ := pathRun_split (x :: r) hr
    refine ⟨seg, rest, he, (segmentNz_iff seg).mpr ⟨?_, hseg⟩, hrest⟩
    rintro rfl
    rcases (pathAbempty_iff rest).mp hrest with rfl | ⟨r', rfl, _⟩
    · cases he
    · simp only [List.nil_append, List.cons.injEq] at he
      exact hx he.1

theorem pathRootlessB_iff (s : Bytes) : pathRootlessB s = true ↔ pathRootless s := by
  rw [pathRootless_iff]
  cases s with
  | nil => simp [pathRootlessB]
  | cons x r =>
    simp only [pathRootlessB, Bool.and_eq_true, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x, r, rfl, h1, h2⟩
    · rintro ⟨x', r', he, h1, h2⟩
      cases he
      exact ⟨h1, h2⟩

theorem pathAbsolute_iff (s : Bytes) :
    pathAbsolute s ↔ ∃ r, s = bSlash :: r ∧ (r = [] ∨ pathRootless r) := by
  unfold pathAbsolute
  rw [cat_lit_iff]
  exact Iff.rfl

theorem pathAbsoluteB_iff (s : Bytes) : pathAbsoluteB s = true ↔ pathAbsolute s := by
  rw [pathAbsolute_iff]
  cases s with
  | nil => simp [pathAbsoluteB]
  | cons x r =>
    simp only [pathAbsoluteB, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.isEmpty_iff,
      pathRootlessB_iff, List.cons.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨r, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨r', ⟨rfl, rfl⟩, h⟩
      exact ⟨rfl, h⟩

/-! ## Checks -/

example : segmentB (str "where") = true := by decide
example : queryB (str "q=now") = true := by decide
example : absolutePathB (str "/pub/WWW/TheProject.html") = true := by decide
example : absolutePathB (str "/a%4") = false := by decide
example : absolutePathB (str "/a%zz") = false := by decide
example : absolutePathB (str "/a%41b") = true := by decide
example : absolutePathB (str "/a b") = false := by decide
example : spanPct isPathChar (str "/a%41?q") = some (str "/a%41", str "?q") := by decide
example : spanPct isPathChar (str "/a%4") = none := by decide
example : pathAbemptyB [] = true := by decide
example : pathAbsoluteB (str "/") = true := by decide
example : pathAbsoluteB (str "//a") = false := by decide
example : pathRootlessB (str "80") = true := by decide
example : pathRootlessB (str "/a") = false := by decide
example : schemeB (str "example.com") = true := by decide
example : schemeB (str "1http") = false := by decide
example : regNameB (str "256.1.1.1") = true := by decide
example : regNameB (str "a:b") = false := by decide
example : userinfoB (str "a:b") = true := by decide
example : portB (str "8080") = true := by decide

end Http1Spec.Ref
