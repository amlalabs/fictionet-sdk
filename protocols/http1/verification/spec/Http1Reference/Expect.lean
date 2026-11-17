import Http1Reference.KnownFields

/-!
# Content-Type and Expect: the rules that use `parameters`

RFC 9110 5.6.6 (parameters), 8.3 and 8.3.1 (Content-Type, media-type), and
10.1.1 (Expect).

`parameters = *( OWS ";" OWS [ parameter ] )` lets an expectation end in
whitespace: `a=b; ` is an expectation whose last item is ";", whitespace and no
parameter. So `a=b; , c` splits into list elements in two ways (`a=b;` or
`a=b; `), and the elements of an Expect list are not a function of its octets.
The scanner here keeps the whitespace after a ";" in the element. (Giving it back
to the list fails on a value that ends there: `a=b; ` would leave whitespace
after the last element, which the list syntax does not allow.) The list parser
of `ListSyntax` with this scanner reads one of the splits; the theorems below
show that the questions the spec asks (is the value a list at all, does it hold
"100-continue") have the same answer for every split.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## parameters (RFC 9110 5.6.6) -/

/-- `parameters` at the front: what follows them. One round per ";". After a ";"
and whitespace, a tchar starts a parameter, which must then be complete;
anything else leaves the parameter empty. Whitespace not followed by ";" is not
part of the parameters and is given back. -/
def scanParamsGo : Nat → Bytes → Option Bytes
  | 0, _ => none
  | fuel + 1, s =>
    match s.dropWhile isWsp with
    | [] => some s
    | x :: q =>
      if x == bSemi then
        match q.dropWhile isWsp with
        | [] => some []
        | y :: r =>
          if isTchar y then
            match r.dropWhile isTchar with
            | [] => none
            | z :: v =>
              if z == bEq then
                match scanTokenOrQuoted v with
                | none => none
                | some (_, rest) => scanParamsGo fuel rest
              else none
          else scanParamsGo fuel (y :: r)
      else some s

/-- `parameters` at the front. The fuel is one more than the octets: each round
consumes a ";". -/
def scanParameters (s : Bytes) : Option Bytes := scanParamsGo (s.length + 1) s

/-- Content-Type = media-type = type "/" subtype parameters (RFC 9110 8.3, 8.3.1). -/
def mediaTypeB (v : Bytes) : Bool :=
  !(v.takeWhile isTchar).isEmpty &&
    match v.dropWhile isTchar with
    | [] => false
    | x :: r =>
      x == bSlash && !(r.takeWhile isTchar).isEmpty && scanParameters (r.dropWhile isTchar) == some []

/-- expectation = token [ "=" ( token / quoted-string ) parameters ] at the front
(RFC 9110 10.1.1): whether it is "100-continue" (ignoring case), and what follows
it. An expectation with a "=" part is never "100-continue". -/
def scanExpectation (s : Bytes) : Option (Bool × Bytes) :=
  let name := s.takeWhile isTchar
  if name.isEmpty then none
  else
    match s.dropWhile isTchar with
    | [] => some (ciEq name (str "100-continue"), [])
    | x :: r =>
      if x == bEq then
        match scanTokenOrQuoted r with
        | none => none
        | some (_, rest) => (scanParameters rest).map (fun rest' => (false, rest'))
      else some (ciEq name (str "100-continue"), x :: r)

/-- Expect as a sender generates it (RFC 9110 10.1.1, 5.6.1.1). -/
def senderExpectB (v : Bytes) : Bool := (senderList scanExpectation v).isSome

/-- The message carries the 100-continue expectation. -/
def hasExpect100B (fs : List Field) : Bool :=
  match combinedValue fs (str "Expect") with
  | none => false
  | some v =>
    match recipientList scanExpectation v with
    | none => false
    | some bs => bs.contains true

namespace Fields

/-! ### Runs -/

theorem split_run (p : Byte → Bool) (s : Bytes) :
    ∃ a, a.all p = true ∧ s = a ++ s.dropWhile p :=
  ⟨s.takeWhile p, run_all p s, List.takeWhile_append_dropWhile.symm⟩

/-- Dropping a class skips a prefix that is in the class. -/
theorem run_skip (p : Byte → Bool) : ∀ (a b : Bytes), a.all p = true →
    (a ++ b).dropWhile p = b.dropWhile p
  | [], _, _ => rfl
  | x :: a, b, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.cons_append, List.dropWhile_cons, ite_eq_left h.1]
    exact run_skip p a b h.2

theorem run_id (p : Byte → Bool) (s : Bytes) : (s.dropWhile p).dropWhile p = s.dropWhile p := by
  cases h : s.dropWhile p with
  | nil => rfl
  | cons x r =>
    have hx := run_stop p s x r h
    rw [List.dropWhile_cons, ite_eq_right (by simp [hx])]

theorem length_run_le (p : Byte → Bool) : ∀ s : Bytes, (s.dropWhile p).length ≤ s.length
  | [] => Nat.le_refl _
  | x :: r => by
    by_cases h : p x = true
    · rw [List.dropWhile_cons, ite_eq_left h]
      exact Nat.le_succ_of_le (length_run_le p r)
    · rw [List.dropWhile_cons, ite_eq_right h]
      exact Nat.le_refl _

theorem wsp_not_tchar : ∀ x : Byte, isWsp x = true → isTchar x = false := by decide

/-! ### The shape of `parameters` -/

theorem params_nil : parameters [] := ⟨0, rfl⟩

theorem params_cons {w1 w2 par p : Bytes} (h1 : w1.all isWsp = true) (h2 : w2.all isWsp = true)
    (hpar : par = [] ∨ parameter par) (hp : parameters p) :
    parameters (w1 ++ bSemi :: (w2 ++ (par ++ p))) := by
  obtain ⟨n, hn⟩ := hp
  refine ⟨n + 1, w1 ++ bSemi :: (w2 ++ par), p, by simp, ?_, hn⟩
  exact ⟨w1, bSemi :: (w2 ++ par), rfl, (ows_iff _).mpr h1, [bSemi], w2 ++ par, rfl, rfl,
    w2, par, rfl, (ows_iff _).mpr h2, par, [], (List.append_nil par).symm, hpar, rfl⟩

theorem params_inv {p : Bytes} (hp : parameters p) :
    p = [] ∨ ∃ w1 w2 par p', w1.all isWsp = true ∧ w2.all isWsp = true ∧
      (par = [] ∨ parameter par) ∧ parameters p' ∧ p = w1 ++ bSemi :: (w2 ++ (par ++ p')) := by
  obtain ⟨n, hn⟩ := hp
  cases n with
  | zero => exact .inl hn
  | succ n =>
    obtain ⟨i, p', rfl, hi, hp'⟩ := hn
    obtain ⟨w1, t1, rfl, hw1, a, t2, rfl, ha, w2, t3, rfl, hw2, par, e, rfl, hpar, he⟩ := hi
    have ha' : a = [bSemi] := ha
    have he' : e = [] := he
    subst ha' he'
    exact .inr ⟨w1, w2, par, p', (ows_iff _).mp hw1, (ows_iff _).mp hw2, hpar, ⟨n, hp'⟩,
      by simp⟩

/-- What may follow `parameters` for the scanner to stop where they end: the next
octet after optional whitespace is not ";" and does not start a parameter. -/
def Stop (rest : Bytes) : Prop :=
  ∀ x r, rest.dropWhile isWsp = x :: r → x ≠ bSemi ∧ isTchar x = false

theorem stop_nil : Stop [] := by
  intro x r hx
  cases hx

theorem stop_of_sep {rest : Bytes} (h : rest = [] ∨ ∃ w r, OWS w ∧ rest = w ++ bComma :: r) :
    Stop rest := by
  intro x r hx
  rcases h with rfl | ⟨w, t, hw, rfl⟩
  · cases hx
  · rw [(run_append isWsp w (bComma :: t) ((ows_iff _).mp hw)
      (by intro x r hx; cases hx; decide)).2] at hx
    cases hx
    exact ⟨by decide, by decide⟩

/-- Parameters, then something the scanner stops at, do not start with a tchar. -/
theorem params_stop_head {p rest : Bytes} (hp : parameters p) (hs : Stop rest) :
    ∀ x r, p ++ rest = x :: r → isTchar x = false := by
  intro x r hx
  rcases params_inv hp with rfl | ⟨w1, w2, par, p', hw1, _, _, _, rfl⟩
  · rw [List.nil_append] at hx
    subst hx
    by_cases hw : isWsp x = true
    · exact wsp_not_tchar x hw
    · exact (hs x r (by rw [List.dropWhile_cons, ite_eq_right hw])).2
  · cases w1 with
    | nil =>
      cases hx
      decide
    | cons a w1 =>
      simp only [List.all_cons, Bool.and_eq_true] at hw1
      cases hx
      exact wsp_not_tchar _ hw1.1

/-- Dropping the whitespace in front of parameters and what follows them leaves
parameters and what follows them. -/
theorem params_strip {p rest : Bytes} (hp : parameters p) (hs : Stop rest) :
    ∃ p2 rest2 w, (p ++ rest).dropWhile isWsp = p2 ++ rest2 ∧ parameters p2 ∧ Stop rest2 ∧
      w.all isWsp = true ∧ rest = w ++ rest2 := by
  rcases params_inv hp with rfl | ⟨w1, w2, par, p', hw1, hw2, hpar, hp', rfl⟩
  · obtain ⟨w, hw, hr⟩ := split_run isWsp rest
    refine ⟨[], rest.dropWhile isWsp, w, rfl, params_nil, ?_, hw, hr⟩
    intro x r hx
    rw [run_id] at hx
    exact hs x r hx
  · refine ⟨bSemi :: (w2 ++ (par ++ p')), rest, [], ?_,
      params_cons (w1 := []) rfl hw2 hpar hp', hs, rfl, rfl⟩
    have hshape : (w1 ++ bSemi :: (w2 ++ (par ++ p'))) ++ rest =
        w1 ++ (bSemi :: (w2 ++ (par ++ p')) ++ rest) := by simp
    rw [hshape]
    exact (run_append isWsp w1 _ hw1 (by intro x r hx; cases hx; decide)).2

/-! ### The parameters scanner -/

/-- What the scanner does after a ";". -/
def paramsAfterSemi (fuel : Nat) (q : Bytes) : Option Bytes :=
  match q.dropWhile isWsp with
  | [] => some []
  | y :: r =>
    if isTchar y then
      match r.dropWhile isTchar with
      | [] => none
      | z :: v =>
        if z == bEq then
          match scanTokenOrQuoted v with
          | none => none
          | some (_, rest) => scanParamsGo fuel rest
        else none
    else scanParamsGo fuel (y :: r)

theorem scanParamsGo_stop (fuel : Nat) (s : Bytes)
    (h : ∀ x q, s.dropWhile isWsp = x :: q → x ≠ bSemi) : scanParamsGo (fuel + 1) s = some s := by
  rw [scanParamsGo]
  cases hd : s.dropWhile isWsp with
  | nil => rfl
  | cons x q =>
    have hx : (x == bSemi) = false := by simpa using h x q hd
    simp [hx]

theorem scanParamsGo_semi (fuel : Nat) (s q : Bytes) (h : s.dropWhile isWsp = bSemi :: q) :
    scanParamsGo (fuel + 1) s = paramsAfterSemi fuel q := by
  rw [scanParamsGo, h]
  simp only [beq_self_eq_true, ite_true]
  rfl

theorem paramsAfterSemi_end (fuel : Nat) (q : Bytes) (h : q.dropWhile isWsp = []) :
    paramsAfterSemi fuel q = some [] := by
  simp only [paramsAfterSemi, h]

theorem paramsAfterSemi_empty (fuel : Nat) (q : Bytes) (y : Byte) (r : Bytes)
    (h : q.dropWhile isWsp = y :: r) (hy : isTchar y = false) :
    paramsAfterSemi fuel q = scanParamsGo fuel (y :: r) := by
  simp [paramsAfterSemi, h, hy]

theorem paramsAfterSemi_param (fuel : Nat) (q : Bytes) (y : Byte) (r v val rest : Bytes)
    (h : q.dropWhile isWsp = y :: r) (hy : isTchar y = true)
    (hr : r.dropWhile isTchar = bEq :: v) (hv : scanTokenOrQuoted v = some (val, rest)) :
    paramsAfterSemi fuel q = scanParamsGo fuel rest := by
  simp [paramsAfterSemi, h, hy, hr, hv]

/-- What the scanner consumed is `parameters`. -/
theorem scanParamsGo_sound : ∀ (fuel : Nat) (s rest : Bytes), scanParamsGo fuel s = some rest →
    ∃ p, s = p ++ rest ∧ parameters p
  | 0, _, _, h => by simp [scanParamsGo] at h
  | fuel + 1, s, rest, h => by
    obtain ⟨w1, hw1, hs⟩ := split_run isWsp s
    cases hd : s.dropWhile isWsp with
    | nil =>
      rw [scanParamsGo_stop fuel s (by intro x q hx; rw [hd] at hx; cases hx)] at h
      cases h
      exact ⟨[], rfl, params_nil⟩
    | cons x q =>
      by_cases hx : x = bSemi
      · subst hx
        rw [scanParamsGo_semi fuel s q hd] at h
        rw [hd] at hs
        subst hs
        obtain ⟨w2, hw2, hq⟩ := split_run isWsp q
        cases hd2 : q.dropWhile isWsp with
        | nil =>
          rw [paramsAfterSemi_end fuel q hd2] at h
          cases h
          rw [hd2, List.append_nil] at hq
          subst hq
          exact ⟨_, (List.append_nil _).symm, by
            simpa using params_cons hw1 hw2 (.inl rfl) params_nil⟩
        | cons y r =>
          rw [hd2] at hq
          subst hq
          by_cases hy : isTchar y = true
          · obtain ⟨t, ht, hr⟩ := split_run isTchar r
            cases hd3 : r.dropWhile isTchar with
            | nil => simp [paramsAfterSemi, hd2, hy, hd3] at h
            | cons z v =>
              rw [hd3] at hr
              subst hr
              by_cases hz : z = bEq
              · subst hz
                cases hv : scanTokenOrQuoted v with
                | none => simp [paramsAfterSemi, hd2, hy, hd3, hv] at h
                | some pr =>
                  obtain ⟨val, r3⟩ := pr
                  rw [paramsAfterSemi_param fuel _ y _ v val r3 hd2 hy hd3 hv] at h
                  obtain ⟨p3, rfl, hp3⟩ := scanParamsGo_sound fuel r3 rest h
                  obtain ⟨raw, rfl, hTQ, _⟩ := (scanTokenOrQuoted_iff v val _).mp hv
                  have halt : alt token quotedString raw := by
                    rcases hTQ with ⟨htok, _⟩ | hq
                    · exact .inl htok
                    · exact .inr ⟨val, hq⟩
                  have hpar : parameter (y :: t ++ bEq :: raw) :=
                    ⟨y :: t, bEq :: raw, rfl, (token_iff _).mpr ⟨by simp, by simp [hy, ht]⟩,
                      [bEq], raw, rfl, rfl, raw, [], (List.append_nil raw).symm, halt, rfl⟩
                  exact ⟨_, by simp, params_cons hw1 hw2 (.inr hpar) hp3⟩
              · have hz' : (z == bEq) = false := by simpa using hz
                simp [paramsAfterSemi, hd2, hy, hd3, hz'] at h
          · have hy' : isTchar y = false := by simpa using hy
            rw [paramsAfterSemi_empty fuel _ y r hd2 hy'] at h
            obtain ⟨p3, hp3eq, hp3⟩ := scanParamsGo_sound fuel (y :: r) rest h
            refine ⟨w1 ++ bSemi :: (w2 ++ ([] ++ p3)), ?_, params_cons hw1 hw2 (.inl rfl) hp3⟩
            rw [hp3eq]
            simp
      · rw [scanParamsGo_stop fuel s (by intro x' q' hx'; rw [hd] at hx'; cases hx'; exact hx)] at h
        cases h
        exact ⟨[], rfl, params_nil⟩

/-- The scanner reads `parameters` to their end, taking at most some whitespace of
what follows (the whitespace after a ";" that ends them). -/
theorem scanParamsGo_complete : ∀ (fuel : Nat) (p rest : Bytes), parameters p → Stop rest →
    (p ++ rest).length < fuel →
    ∃ w rest', w.all isWsp = true ∧ rest = w ++ rest' ∧ scanParamsGo fuel (p ++ rest) = some rest'
  | 0, _, _, _, _, hl => absurd hl (Nat.not_lt_zero _)
  | fuel + 1, p, rest, hp, hs, hl => by
    rcases params_inv hp with rfl | ⟨w1, w2, par, p', hw1, hw2, hpar, hp', rfl⟩
    · exact ⟨[], rest, rfl, rfl, scanParamsGo_stop fuel rest (fun x q hx => (hs x q hx).1)⟩
    · have hshape : (w1 ++ bSemi :: (w2 ++ (par ++ p'))) ++ rest =
          w1 ++ bSemi :: (w2 ++ (par ++ (p' ++ rest))) := by simp
      have hd1 : (w1 ++ bSemi :: (w2 ++ (par ++ (p' ++ rest)))).dropWhile isWsp =
          bSemi :: (w2 ++ (par ++ (p' ++ rest))) :=
        (run_append isWsp w1 _ hw1 (by intro x r hx; cases hx; decide)).2
      rw [hshape] at hl ⊢
      rw [scanParamsGo_semi fuel _ _ hd1]
      have hlen : (p' ++ rest).length < fuel := by
        simp only [List.length_append, List.length_cons] at hl ⊢
        omega
      rcases hpar with rfl | hpar
      · have hd2 : (w2 ++ ([] ++ (p' ++ rest))).dropWhile isWsp = (p' ++ rest).dropWhile isWsp :=
          run_skip isWsp w2 _ hw2
        obtain ⟨p2, rest2, w, hd, hp2, hs2, hw, rfl⟩ := params_strip hp' hs
        rw [hd] at hd2
        have hlen2 : (p2 ++ rest2).length < fuel := by
          have hle := length_run_le isWsp (p' ++ (w ++ rest2))
          rw [hd] at hle
          omega
        cases hq : p2 ++ rest2 with
        | nil =>
          rw [hq] at hd2
          rw [paramsAfterSemi_end fuel _ hd2]
          have hr2 : rest2 = [] := (List.append_eq_nil_iff.mp hq).2
          subst hr2
          exact ⟨w, [], hw, rfl, rfl⟩
        | cons y r =>
          have hy := params_stop_head hp2 hs2 y r hq
          rw [hq] at hd2
          rw [paramsAfterSemi_empty fuel _ y r hd2 hy, ← hq]
          obtain ⟨w', rest', hw', rfl, hgo⟩ := scanParamsGo_complete fuel p2 rest2 hp2 hs2 hlen2
          exact ⟨w ++ w', rest', by simp [hw, hw'], by simp, hgo⟩
      · obtain ⟨t, r1, rfl, ht, e, r2, rfl, he, val, e2, rfl, hval, he2⟩ := hpar
        have he' : e = [bEq] := he
        have he2' : e2 = [] := he2
        subst he' he2'
        obtain ⟨htne, htall⟩ := (token_iff t).mp ht
        cases t with
        | nil => exact absurd rfl htne
        | cons y t =>
          simp only [List.all_cons, Bool.and_eq_true] at htall
          have hshape2 : w2 ++ ((y :: t ++ ([bEq] ++ (val ++ []))) ++ (p' ++ rest)) =
              w2 ++ y :: (t ++ bEq :: (val ++ (p' ++ rest))) := by simp
          have hd2 : (w2 ++ y :: (t ++ bEq :: (val ++ (p' ++ rest)))).dropWhile isWsp =
              y :: (t ++ bEq :: (val ++ (p' ++ rest))) :=
            (run_append isWsp w2 _ hw2
              (by intro x r hx; cases hx; exact (tchar_not_sep _ htall.1).2.1)).2
          have hd3 : (t ++ bEq :: (val ++ (p' ++ rest))).dropWhile isTchar =
              bEq :: (val ++ (p' ++ rest)) :=
            (run_append isTchar t _ htall.2 (by intro x r hx; cases hx; decide)).2
          have hstop := params_stop_head hp' hs
          obtain ⟨v, hv⟩ : ∃ v, scanTokenOrQuoted (val ++ (p' ++ rest)) = some (v, p' ++ rest) := by
            rcases hval with htok | ⟨v, hq⟩
            · exact ⟨val, (scanTokenOrQuoted_iff _ _ _).mpr
                ⟨val, rfl, .inl ⟨htok, rfl⟩, fun _ => hstop⟩⟩
            · exact ⟨v, (scanTokenOrQuoted_iff _ _ _).mpr ⟨val, rfl, .inr hq, fun _ => hstop⟩⟩
          rw [hshape2, paramsAfterSemi_param fuel _ y _ _ v _ hd2 htall.1 hd3 hv]
          exact scanParamsGo_complete fuel p' rest hp' hs hlen

/-- The scanner reads the whole string exactly when it is `parameters`. -/
theorem scanParams_whole (s : Bytes) : scanParameters s = some [] ↔ parameters s := by
  constructor
  · intro h
    obtain ⟨p, hp, hpar⟩ := scanParamsGo_sound _ _ _ h
    rw [List.append_nil] at hp
    exact hp ▸ hpar
  · intro h
    obtain ⟨w, rest', _, h0, hgo⟩ :=
      scanParamsGo_complete (s.length + 1) s [] h stop_nil (by simp)
    have hr : rest' = [] := (List.append_eq_nil_iff.mp h0.symm).2
    subst hr
    rw [List.append_nil] at hgo
    exact hgo

/-! ### List parsers with a scanner that may take whitespace after an element

`ElemScan` asks the scanner to stop exactly where the element ends. The
expectation scanner cannot: it keeps the whitespace after a final ";". These
theorems are the list theorems for a scanner that returns the element and
possibly some of the whitespace after it. -/

structure ElemScanW {α : Type} (R : Bytes → α → Prop) (scan : Bytes → Option (α × Bytes)) :
    Prop where
  sound : ∀ s a rest, scan s = some (a, rest) → ∃ raw, s = raw ++ rest ∧ R raw a ∧ raw ≠ []
  complete : ∀ raw a rest, R raw a → raw ≠ [] →
    (rest = [] ∨ ∃ w r, OWS w ∧ rest = w ++ bComma :: r) →
    ∃ w rest', w.all isWsp = true ∧ rest = w ++ rest' ∧ scan (raw ++ rest) = some (a, rest')
  head : ∀ x r a, R (x :: r) a → x ≠ bComma ∧ isWsp x = false
  nonempty : ∀ a, ¬ R [] a

theorem comma_split {s r : Bytes} (hd : s.dropWhile isWsp = bComma :: r) :
    ∃ w1 w2, w1.all isWsp = true ∧ w2.all isWsp = true ∧
      s = w1 ++ [bComma] ++ w2 ++ r.dropWhile isWsp := by
  obtain ⟨w1, h1, hs⟩ := split_run isWsp s
  obtain ⟨w2, h2, hr⟩ := split_run isWsp r
  rw [hd] at hs
  refine ⟨w1, w2, h1, h2, ?_⟩
  calc s = w1 ++ bComma :: r := hs
    _ = w1 ++ bComma :: (w2 ++ r.dropWhile isWsp) := by rw [← hr]
    _ = w1 ++ [bComma] ++ w2 ++ r.dropWhile isWsp := by simp

/-- `w1 "," w2 tail` after dropping whitespace, and after dropping it again past
the comma. -/
theorem sep_drop (w1 w2 t : Bytes) (h1 : w1.all isWsp = true) (h2 : w2.all isWsp = true) :
    (w1 ++ [bComma] ++ w2 ++ t).dropWhile isWsp = bComma :: (w2 ++ t) ∧
      (w2 ++ t).dropWhile isWsp = t.dropWhile isWsp := by
  refine ⟨?_, run_skip isWsp w2 t h2⟩
  have hshape : w1 ++ [bComma] ++ w2 ++ t = w1 ++ bComma :: (w2 ++ t) := by simp
  rw [hshape]
  exact (run_append isWsp w1 _ h1 (by intro x r hx; cases hx; decide)).2

theorem stail_head {p : Lang} {t : Bytes} {es : List Bytes} (h : SenderListTail p t es) :
    t = [] ∨ ∃ w r, OWS w ∧ t = w ++ bComma :: r := by
  cases h with
  | nil => exact .inl rfl
  | @cons w1 w2 x rest es hw1 _ _ _ =>
    exact .inr ⟨w1, w2 ++ x ++ rest, hw1, by simp [List.append_assoc]⟩

/-- A recipient list with the whitespace at its front dropped is the same list. -/
theorem list_strip {p : Lang} (hhead : ∀ x r, p (x :: r) → isWsp x = false)
    {s : Bytes} {es : List Bytes} (h : RecipientList p s es) :
    RecipientList p (s.dropWhile isWsp) es := by
  obtain ⟨x, rest, eo, es', rfl, hopt, hT, rfl⟩ := h
  rcases hopt with ⟨rfl, rfl⟩ | ⟨hne, hp, rfl⟩
  · rw [List.nil_append]
    cases hT with
    | nil => exact ⟨[], [], none, [], rfl, .inl ⟨rfl, rfl⟩, .nil, rfl⟩
    | @cons w1 w2 x' rest' e' es'' hw1 hw2 hopt' hT' =>
      have hd : (w1 ++ [bComma] ++ w2 ++ x' ++ rest').dropWhile isWsp =
          [] ++ [bComma] ++ w2 ++ x' ++ rest' := by
        have h1 := (sep_drop w1 w2 (x' ++ rest') ((ows_iff _).mp hw1) ((ows_iff _).mp hw2)).1
        simp only [← List.append_assoc] at h1
        rw [h1]
        simp
      rw [hd]
      exact ⟨[], [] ++ [bComma] ++ w2 ++ x' ++ rest', none, e'.toList ++ es'', rfl,
        .inl ⟨rfl, rfl⟩, .cons (w1 := []) ((ows_iff _).mpr rfl) hw2 hopt' hT', rfl⟩
  · cases x with
    | nil => exact absurd rfl hne
    | cons c x' =>
      have hd : ((c :: x') ++ rest).dropWhile isWsp = (c :: x') ++ rest := by
        rw [List.cons_append, List.dropWhile_cons, ite_eq_right (by simp [hhead c _ hp])]
      rw [hd]
      exact ⟨c :: x', rest, _, _, rfl, .inr ⟨hne, hp, rfl⟩, hT, rfl⟩

/-- What the recipient parser does after an element. -/
def afterElem {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat) (e : List α)
    (rest : Bytes) : Option (List α) :=
  match rest.dropWhile isWsp with
  | [] => if rest.isEmpty then some e else none
  | y :: r =>
    if y == bComma then (recipientListGo scan fuel (r.dropWhile isWsp)).map (e ++ ·)
    else none

theorem recipientListGo_nil {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat) :
    recipientListGo scan (fuel + 1) [] = afterElem scan fuel [] [] := rfl

theorem recipientListGo_skip {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat)
    (x : Byte) (t : Bytes) (hx : (x == bComma || isWsp x) = true) :
    recipientListGo scan (fuel + 1) (x :: t) = afterElem scan fuel [] (x :: t) := by
  simp only [recipientListGo, hx, ite_true]
  rfl

theorem recipientListGo_elem {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat)
    (x : Byte) (t : Bytes) (hx : ¬ (x == bComma || isWsp x) = true) :
    recipientListGo scan (fuel + 1) (x :: t) =
      match scan (x :: t) with
      | none => none
      | some (a, rest) => afterElem scan fuel [a] rest := by
  simp only [recipientListGo, hx]
  cases scan (x :: t) with
  | none => rfl
  | some p => rfl

theorem afterElem_sound {α : Type} {R : Bytes → α → Prop} {scan : Bytes → Option (α × Bytes)}
    (fuel : Nat)
    (ih : ∀ s as, recipientListGo scan fuel s = some as →
      ∃ raws, RecipientList (fun r => ∃ a, R r a) s raws ∧ Each2 R raws as)
    (e : List α) (rest : Bytes) (as : List α) (h : afterElem scan fuel e rest = some as) :
    ∃ as' raws, as = e ++ as' ∧ RecipientListTail (fun r => ∃ a, R r a) rest raws ∧
      Each2 R raws as' := by
  cases hd : rest.dropWhile isWsp with
  | nil =>
    cases rest with
    | nil =>
      have has : e = as := by simpa [afterElem] using h
      exact ⟨[], [], by simp [has], .nil, .nil⟩
    | cons c rest' => simp [afterElem, hd] at h
  | cons y r =>
    by_cases hy : y = bComma
    · subst hy
      cases hg : recipientListGo scan fuel (r.dropWhile isWsp) with
      | none => simp [afterElem, hd, hg] at h
      | some as' =>
        have has : e ++ as' = as := by simpa [afterElem, hd, hg] using h
        obtain ⟨raws, ⟨x, rest2, eo, es', hs, hopt, hT, rfl⟩, hE⟩ := ih _ _ hg
        obtain ⟨w1, w2, h1, h2, hsplit⟩ := comma_split hd
        refine ⟨as', _, has.symm, ?_, hE⟩
        rw [hsplit, hs, ← List.append_assoc]
        exact .cons ((ows_iff _).mpr h1) ((ows_iff _).mpr h2) hopt hT
    · have hy' : (y == bComma) = false := by simpa using hy
      simp [afterElem, hd, hy'] at h

theorem recipientListGo_sound {α : Type} {R : Bytes → α → Prop}
    {scan : Bytes → Option (α × Bytes)} (h : ElemScanW R scan) :
    ∀ (fuel : Nat) (s : Bytes) (as : List α), recipientListGo scan fuel s = some as →
      ∃ raws, RecipientList (fun r => ∃ a, R r a) s raws ∧ Each2 R raws as := by
  intro fuel
  induction fuel with
  | zero => intro s as hgo; simp [recipientListGo] at hgo
  | succ fuel ih =>
    intro s as hgo
    cases s with
    | nil =>
      rw [recipientListGo_nil] at hgo
      obtain ⟨as', raws, rfl, hT, hE⟩ := afterElem_sound fuel ih [] [] as hgo
      exact ⟨raws, ⟨[], [], none, raws, rfl, .inl ⟨rfl, rfl⟩, hT, rfl⟩, hE⟩
    | cons x t =>
      by_cases hx : (x == bComma || isWsp x) = true
      · rw [recipientListGo_skip scan fuel x t hx] at hgo
        obtain ⟨as', raws, rfl, hT, hE⟩ := afterElem_sound fuel ih [] _ as hgo
        exact ⟨raws, ⟨[], x :: t, none, raws, rfl, .inl ⟨rfl, rfl⟩, hT, rfl⟩, hE⟩
      · rw [recipientListGo_elem scan fuel x t hx] at hgo
        cases hsc : scan (x :: t) with
        | none => simp [hsc] at hgo
        | some pr =>
          obtain ⟨a, rest⟩ := pr
          simp only [hsc] at hgo
          obtain ⟨raw, hs, hR, hne⟩ := h.sound _ a rest hsc
          obtain ⟨as', raws, rfl, hT, hE⟩ := afterElem_sound fuel ih [a] rest as hgo
          exact ⟨raw :: raws, ⟨raw, rest, some raw, raws, hs, .inr ⟨hne, ⟨a, hR⟩, rfl⟩, hT, rfl⟩,
            .cons hR hE⟩

theorem afterElem_complete {α : Type} {R : Bytes → α → Prop} {scan : Bytes → Option (α × Bytes)}
    (h : ElemScanW R scan) (fuel : Nat)
    (ih : ∀ s, s.length < fuel → ∀ raws as, RecipientList (fun r => ∃ a, R r a) s raws →
      Each2 R raws as → recipientListGo scan fuel s = some as)
    (e : List α) (w rest' : Bytes) (raws : List Bytes) (as' : List α) (hw : w.all isWsp = true)
    (hT : RecipientListTail (fun r => ∃ a, R r a) (w ++ rest') raws) (hE : Each2 R raws as')
    (hl : rest'.length ≤ fuel) : afterElem scan fuel e rest' = some (e ++ as') := by
  generalize hrest : w ++ rest' = rest at hT
  cases hT with
  | nil =>
    have hr : rest' = [] := (List.append_eq_nil_iff.mp hrest).2
    subst hr
    cases hE
    simp [afterElem]
  | @cons w1 w2 x rest2 eo es hw1 hw2 hopt hT' =>
    obtain ⟨hd1, hd2⟩ :=
      sep_drop w1 w2 (x ++ rest2) ((ows_iff _).mp hw1) ((ows_iff _).mp hw2)
    have hd : rest'.dropWhile isWsp = bComma :: (w2 ++ (x ++ rest2)) := by
      rw [← run_skip isWsp w rest' hw, hrest, ← hd1]
      simp [List.append_assoc]
    have hRL : RecipientList (fun r => ∃ a, R r a) ((x ++ rest2).dropWhile isWsp)
        (eo.toList ++ es) :=
      list_strip (fun c r ⟨a, hR⟩ => (h.head c r a hR).2)
        ⟨x, rest2, eo, es, rfl, hopt, hT', rfl⟩
    have hlen : ((x ++ rest2).dropWhile isWsp).length < fuel := by
      have h1 := length_run_le isWsp (x ++ rest2)
      have h2 := length_run_le isWsp rest'
      rw [hd] at h2
      simp only [List.length_append, List.length_cons] at h1 h2 ⊢
      omega
    have hg := ih _ hlen _ _ hRL hE
    rw [afterElem, hd]
    simp only [beq_self_eq_true, ite_true, hd2, hg, Option.map_some]

theorem recipientListGo_complete {α : Type} {R : Bytes → α → Prop}
    {scan : Bytes → Option (α × Bytes)} (h : ElemScanW R scan) :
    ∀ (fuel : Nat) (s : Bytes), s.length < fuel → ∀ (raws : List Bytes) (as : List α),
      RecipientList (fun r => ∃ a, R r a) s raws → Each2 R raws as →
      recipientListGo scan fuel s = some as := by
  intro fuel
  induction fuel with
  | zero => intro s hl; exact absurd hl (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro s hl raws as hRL hE
    obtain ⟨x', rest, eo, es', hs, hopt, hT, rfl⟩ := hRL
    cases s with
    | nil =>
      obtain ⟨rfl, rfl⟩ : x' = [] ∧ rest = [] := List.append_eq_nil_iff.mp hs.symm
      rcases hopt with ⟨_, rfl⟩ | ⟨hne, _⟩
      · rw [recipientListGo_nil]
        exact afterElem_complete h fuel ih [] [] [] es' as rfl hT hE (Nat.zero_le _)
      · exact absurd rfl hne
    | cons x t =>
      have hl' : (x :: t).length ≤ fuel := Nat.le_of_lt_succ hl
      by_cases hx : (x == bComma || isWsp x) = true
      · rw [recipientListGo_skip scan fuel x t hx]
        rcases hopt with ⟨rfl, rfl⟩ | ⟨hne, ⟨a, hR⟩, _⟩
        · rw [List.nil_append] at hs
          subst hs
          exact afterElem_complete h fuel ih [] [] _ es' as rfl hT hE hl'
        · cases x' with
          | nil => exact absurd rfl hne
          | cons c x'' =>
            simp only [List.cons_append, List.cons.injEq] at hs
            obtain ⟨hc1, hc2⟩ := h.head c x'' a hR
            rw [← hs.1] at hc1 hc2
            simp [hc1, hc2] at hx
      · rw [recipientListGo_elem scan fuel x t hx]
        rcases hopt with ⟨rfl, rfl⟩ | ⟨hne, _, rfl⟩
        · rw [List.nil_append] at hs
          rcases after_elem_head (tail_head hT) x t hs.symm with hc | hw
          · simp [hc] at hx
          · simp [hw] at hx
        · cases hE with
          | @cons _ a _ as' hR hE' =>
            obtain ⟨w, rest', hw, rfl, hsc⟩ := h.complete x' a rest hR hne (tail_head hT)
            have hlr : rest'.length ≤ fuel := by
              have h1 := congrArg List.length hs
              have h2 : 0 < x'.length := List.length_pos_iff.mpr hne
              simp only [List.length_append, List.length_cons] at h1 hl'
              omega
            rw [hs, hsc]
            exact afterElem_complete h fuel ih [a] w rest' es' as' hw hT hE' hlr

/-- What the sender parser does after an element. -/
def afterElemS {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat) (a : α)
    (rest : Bytes) : Option (List α) :=
  match rest.dropWhile isWsp with
  | [] => if rest.isEmpty then some [a] else none
  | y :: r =>
    if y == bComma then (senderListGo scan fuel (r.dropWhile isWsp)).map (a :: ·)
    else none

theorem senderListGo_succ {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat)
    (s : Bytes) :
    senderListGo scan (fuel + 1) s =
      match scan s with
      | none => none
      | some (a, rest) => afterElemS scan fuel a rest := by
  rw [senderListGo]
  cases scan s with
  | none => rfl
  | some p => rfl

theorem afterElemS_sound {α : Type} {R : Bytes → α → Prop} {scan : Bytes → Option (α × Bytes)}
    (fuel : Nat)
    (ih : ∀ s as, senderListGo scan fuel s = some as →
      ∃ raws, SenderList1 (fun r => ∃ a, R r a) s raws ∧ Each2 R raws as)
    (a : α) (rest : Bytes) (as : List α) (h : afterElemS scan fuel a rest = some as) :
    ∃ as' raws, as = a :: as' ∧ SenderListTail (fun r => ∃ a, R r a) rest raws ∧
      Each2 R raws as' := by
  cases hd : rest.dropWhile isWsp with
  | nil =>
    cases rest with
    | nil =>
      have has : [a] = as := by simpa [afterElemS] using h
      exact ⟨[], [], has.symm, .nil, .nil⟩
    | cons c rest' => simp [afterElemS, hd] at h
  | cons y r =>
    by_cases hy : y = bComma
    · subst hy
      cases hg : senderListGo scan fuel (r.dropWhile isWsp) with
      | none => simp [afterElemS, hd, hg] at h
      | some as' =>
        have has : a :: as' = as := by simpa [afterElemS, hd, hg] using h
        obtain ⟨raws, ⟨x, rest2, es', hs, hp, hT, rfl⟩, hE⟩ := ih _ _ hg
        obtain ⟨w1, w2, h1, h2, hsplit⟩ := comma_split hd
        refine ⟨as', _, has.symm, ?_, hE⟩
        rw [hsplit, hs, ← List.append_assoc]
        exact .cons ((ows_iff _).mpr h1) ((ows_iff _).mpr h2) hp hT
    · have hy' : (y == bComma) = false := by simpa using hy
      simp [afterElemS, hd, hy'] at h

theorem senderListGo_sound {α : Type} {R : Bytes → α → Prop}
    {scan : Bytes → Option (α × Bytes)} (h : ElemScanW R scan) :
    ∀ (fuel : Nat) (s : Bytes) (as : List α), senderListGo scan fuel s = some as →
      ∃ raws, SenderList1 (fun r => ∃ a, R r a) s raws ∧ Each2 R raws as := by
  intro fuel
  induction fuel with
  | zero => intro s as hgo; simp [senderListGo] at hgo
  | succ fuel ih =>
    intro s as hgo
    rw [senderListGo_succ] at hgo
    cases hsc : scan s with
    | none => simp [hsc] at hgo
    | some pr =>
      obtain ⟨a, rest⟩ := pr
      simp only [hsc] at hgo
      obtain ⟨raw, hs, hR, _⟩ := h.sound _ a rest hsc
      obtain ⟨as', raws, rfl, hT, hE⟩ := afterElemS_sound fuel ih a rest as hgo
      exact ⟨raw :: raws, ⟨raw, rest, raws, hs, ⟨a, hR⟩, hT, rfl⟩, .cons hR hE⟩

theorem afterElemS_complete {α : Type} {R : Bytes → α → Prop}
    {scan : Bytes → Option (α × Bytes)} (h : ElemScanW R scan) (fuel : Nat)
    (ih : ∀ s, s.length < fuel → ∀ raws as, SenderList1 (fun r => ∃ a, R r a) s raws →
      Each2 R raws as → senderListGo scan fuel s = some as)
    (a : α) (w rest' : Bytes) (raws : List Bytes) (as' : List α) (hw : w.all isWsp = true)
    (hT : SenderListTail (fun r => ∃ a, R r a) (w ++ rest') raws) (hE : Each2 R raws as')
    (hl : rest'.length ≤ fuel) : afterElemS scan fuel a rest' = some (a :: as') := by
  generalize hrest : w ++ rest' = rest at hT
  cases hT with
  | nil =>
    have hr : rest' = [] := (List.append_eq_nil_iff.mp hrest).2
    subst hr
    cases hE
    simp [afterElemS]
  | @cons w1 w2 x rest2 es hw1 hw2 hp hT' =>
    obtain ⟨hd1, hd2⟩ :=
      sep_drop w1 w2 (x ++ rest2) ((ows_iff _).mp hw1) ((ows_iff _).mp hw2)
    have hd : rest'.dropWhile isWsp = bComma :: (w2 ++ (x ++ rest2)) := by
      rw [← run_skip isWsp w rest' hw, hrest, ← hd1]
      simp [List.append_assoc]
    obtain ⟨a', hR'⟩ := hp
    cases x with
    | nil => exact absurd hR' (h.nonempty a')
    | cons c x' =>
      have hd3 : ((c :: x') ++ rest2).dropWhile isWsp = (c :: x') ++ rest2 := by
        rw [List.cons_append, List.dropWhile_cons, ite_eq_right (by simp [(h.head c x' a' hR').2])]
      have hlen : ((c :: x') ++ rest2).length < fuel := by
        have h2 := length_run_le isWsp rest'
        rw [hd] at h2
        simp only [List.length_append, List.length_cons] at h2 ⊢
        omega
      have hg := ih _ hlen _ _ ⟨c :: x', rest2, es, rfl, ⟨a', hR'⟩, hT', rfl⟩ hE
      rw [hd3] at hd2
      rw [afterElemS, hd]
      simp only [beq_self_eq_true, ite_true, hd2, hg, Option.map_some]

theorem senderListGo_complete {α : Type} {R : Bytes → α → Prop}
    {scan : Bytes → Option (α × Bytes)} (h : ElemScanW R scan) :
    ∀ (fuel : Nat) (s : Bytes), s.length < fuel → ∀ (raws : List Bytes) (as : List α),
      SenderList1 (fun r => ∃ a, R r a) s raws → Each2 R raws as →
      senderListGo scan fuel s = some as := by
  intro fuel
  induction fuel with
  | zero => intro s hl; exact absurd hl (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro s hl raws as hSL hE
    obtain ⟨x, rest, es', rfl, ⟨a0, hR0⟩, hT, rfl⟩ := hSL
    cases hE with
    | @cons _ a _ as' hR hE' =>
      have hne : x ≠ [] := by
        rintro rfl
        exact h.nonempty a hR
      obtain ⟨w, rest', hw, rfl, hsc⟩ := h.complete x a rest hR hne (stail_head hT)
      have hlr : rest'.length ≤ fuel := by
        have h2 : 0 < x.length := List.length_pos_iff.mpr hne
        simp only [List.length_append] at hl
        omega
      rw [senderListGo_succ, hsc]
      exact afterElemS_complete h fuel ih a w rest' es' as' hw hT hE' hlr

/-! ### The expectation scanner -/

/-- expectation, as its name and optional value with parameters. -/
theorem expectation_iff (raw : Bytes) :
    expectation raw ↔ ∃ t, token t ∧ (raw = t ∨ ∃ val p, (token val ∨ quotedString val) ∧
      parameters p ∧ raw = t ++ bEq :: (val ++ p)) := by
  constructor
  · rintro ⟨t, y, rfl, ht, hy⟩
    rcases hy with hy | ⟨e, r2, rfl, he, val, r3, rfl, hval, p, e2, rfl, hp, he2⟩
    · have hy' : y = [] := hy
      subst hy'
      exact ⟨t, ht, .inl (List.append_nil t)⟩
    · have he' : e = [bEq] := he
      have he2' : e2 = [] := he2
      subst he' he2'
      exact ⟨t, ht, .inr ⟨val, p, hval, hp, by simp⟩⟩
  · rintro ⟨t, ht, h | ⟨val, p, hval, hp, h⟩⟩
    · exact ⟨t, [], by rw [h, List.append_nil], ht, .inl rfl⟩
    · exact ⟨t, bEq :: (val ++ p), h, ht, .inr ⟨[bEq], val ++ p, rfl, rfl, val, p, rfl, hval,
        p, [], (List.append_nil p).symm, hp, rfl⟩⟩

/-- A string that holds "=" is not "100-continue" in any case. -/
theorem not_100_of_eq {a : Bytes} (h : bEq ∈ a) : ciEq a (str "100-continue") = false := by
  cases hc : ciEq a (str "100-continue") with
  | false => rfl
  | true =>
    have h1 : lowerBytes a = lowerBytes (str "100-continue") := by simpa [ciEq] using hc
    have h2 : lowerByte bEq ∈ lowerBytes a := List.mem_map_of_mem h
    rw [h1] at h2
    exact absurd h2 (by decide)

/-- An expectation, with whether it is "100-continue". -/
def Exp (raw : Bytes) (b : Bool) : Prop := expectation raw ∧ b = ciEq raw (str "100-continue")

theorem scanExpectation_ok : ElemScanW Exp scanExpectation where
  sound := by
    intro s b rest h
    have hs : s.takeWhile isTchar ++ s.dropWhile isTchar = s := List.takeWhile_append_dropWhile
    simp only [scanExpectation] at h
    by_cases hn : (s.takeWhile isTchar).isEmpty = true
    · rw [ite_eq_left hn] at h; cases h
    · rw [ite_eq_right hn] at h
      have hne : s.takeWhile isTchar ≠ [] := by simpa using hn
      have htok : token (s.takeWhile isTchar) := (token_iff _).mpr ⟨hne, run_all _ _⟩
      cases hd : s.dropWhile isTchar with
      | nil =>
        rw [hd] at h hs
        cases h
        exact ⟨_, hs.symm, ⟨(expectation_iff _).mpr ⟨_, htok, .inl rfl⟩, rfl⟩, hne⟩
      | cons x r =>
        rw [hd] at h hs
        simp only at h
        by_cases hx : (x == bEq) = true
        · rw [ite_eq_left hx] at h
          have hx' : x = bEq := eq_of_beq hx
          subst hx'
          cases hv : scanTokenOrQuoted r with
          | none => rw [hv] at h; cases h
          | some pr =>
            obtain ⟨val, r2⟩ := pr
            rw [hv] at h
            simp only at h
            cases hp : scanParameters r2 with
            | none => rw [hp] at h; cases h
            | some rest' =>
              rw [hp] at h
              cases h
              obtain ⟨p, rfl, hpar⟩ := scanParamsGo_sound _ _ _ hp
              obtain ⟨raw, rfl, hTQ, _⟩ := (scanTokenOrQuoted_iff r val _).mp hv
              have hval : token raw ∨ quotedString raw := by
                rcases hTQ with ⟨h1, _⟩ | hq
                · exact .inl h1
                · exact .inr ⟨val, hq⟩
              refine ⟨s.takeWhile isTchar ++ bEq :: (raw ++ p), ?_,
                ⟨(expectation_iff _).mpr ⟨_, htok, .inr ⟨raw, p, hval, hpar, rfl⟩⟩, ?_⟩, by simp⟩
              · exact hs.symm.trans (by simp)
              · exact (not_100_of_eq (by simp)).symm
        · rw [ite_eq_right hx] at h
          cases h
          exact ⟨_, hs.symm, ⟨(expectation_iff _).mpr ⟨_, htok, .inl rfl⟩, rfl⟩, hne⟩
  complete := by
    intro raw b rest ⟨he, hb⟩ _ hrest
    rw [hb]
    have hstop := after_elem_not_tchar hrest
    obtain ⟨t, ht, hraw | ⟨val, p, hval, hp, hraw⟩⟩ := (expectation_iff raw).mp he
    · rw [hraw]
      obtain ⟨hne, hall⟩ := (token_iff _).mp ht
      obtain ⟨h1, h2⟩ := run_append isTchar t rest hall hstop
      refine ⟨[], rest, rfl, rfl, ?_⟩
      simp only [scanExpectation]
      rw [h1, h2, ite_eq_right (by simpa using hne)]
      cases rest with
      | nil => rfl
      | cons x r =>
        have hx : (x == bEq) = false := by
          rcases after_elem_head hrest x r rfl with rfl | hw
          · decide
          · cases hb : x == bEq with
            | false => rfl
            | true =>
              rw [eq_of_beq hb] at hw
              exact absurd hw (by decide)
        simp only [hx]
        rfl
    · rw [hraw]
      obtain ⟨hne, hall⟩ := (token_iff _).mp ht
      have hshape : t ++ bEq :: (val ++ p) ++ rest = t ++ bEq :: (val ++ (p ++ rest)) := by simp

      obtain ⟨h1, h2⟩ := run_append isTchar t (bEq :: (val ++ (p ++ rest))) hall (by
        intro x r hx
        cases hx
        decide)
      have hs := stop_of_sep hrest
      have hhead := params_stop_head hp hs
      obtain ⟨v, hv⟩ : ∃ v, scanTokenOrQuoted (val ++ (p ++ rest)) = some (v, p ++ rest) := by
        rcases hval with htok | ⟨v, hq⟩
        · exact ⟨val, (scanTokenOrQuoted_iff _ _ _).mpr
            ⟨val, rfl, .inl ⟨htok, rfl⟩, fun _ => hhead⟩⟩
        · exact ⟨v, (scanTokenOrQuoted_iff _ _ _).mpr ⟨val, rfl, .inr hq, fun _ => hhead⟩⟩
      obtain ⟨w, rest', hw, hr, hgo⟩ :=
        scanParamsGo_complete ((p ++ rest).length + 1) p rest hp hs (Nat.lt_succ_self _)
      refine ⟨w, rest', hw, hr, ?_⟩
      have hb : ciEq (t ++ bEq :: (val ++ p)) (str "100-continue") = false :=
        not_100_of_eq (by simp)
      simp only [scanExpectation]
      rw [hshape, h1, h2, ite_eq_right (by simpa using hne)]
      simp only [beq_self_eq_true, ite_true, hv, scanParameters, hgo, Option.map_some, hb]
  head := by
    intro x r b ⟨he, _⟩
    obtain ⟨t, ht, hraw⟩ := (expectation_iff _).mp he
    obtain ⟨hne, hall⟩ := (token_iff _).mp ht
    cases t with
    | nil => exact absurd rfl hne
    | cons y t =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have hxy : x = y := by
        rcases hraw with h | ⟨_, _, _, _, h⟩
        · exact (List.cons.inj h).1
        · exact (List.cons.inj h).1
      subst hxy
      exact ⟨(tchar_not_sep x hall.1).1, (tchar_not_sep x hall.1).2.1⟩
  nonempty := by
    intro b ⟨he, _⟩
    obtain ⟨t, ht, hraw⟩ := (expectation_iff _).mp he
    obtain ⟨hne, _⟩ := (token_iff _).mp ht
    cases t with
    | nil => exact hne rfl
    | cons y t =>
      rcases hraw with h | ⟨_, _, _, _, h⟩
      · cases h
      · cases h

theorem exp_lang : (fun r => ∃ a, Exp r a) = expectation := by
  funext r
  exact propext ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

theorem each2_exp : ∀ es : List Bytes, (∀ e ∈ es, expectation e) →
    Each2 Exp es (es.map (fun e => ciEq e (str "100-continue")))
  | [], _ => .nil
  | e :: es, h =>
    .cons ⟨h e (List.mem_cons_self ..), rfl⟩
      (each2_exp es (fun e' he' => h e' (List.mem_cons_of_mem _ he')))

theorem each2_exp_true {es : List Bytes} {bs : List Bool} (h : Each2 Exp es bs) :
    true ∈ bs → ∃ e ∈ es, ciEq e (str "100-continue") = true := by
  induction h with
  | nil => intro hb; cases hb
  | @cons e b es bs hab _ ih =>
    intro hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨e, List.mem_cons_self .., hab.2.symm⟩
    · obtain ⟨e', he', hc⟩ := ih hb'
      exact ⟨e', List.mem_cons_of_mem _ he', hc⟩

theorem stail_mem {p : Lang} {t : Bytes} {es : List Bytes} (h : SenderListTail p t es) :
    ∀ e ∈ es, p e := by
  induction h with
  | nil => intro e he; cases he
  | @cons w1 w2 x rest es _ _ hx _ ih =>
    intro e' he
    rcases List.mem_cons.mp he with rfl | h2
    · exact hx
    · exact ih e' h2

end Fields

/-! ## The exported statements -/

theorem mediaTypeB_iff (v : Bytes) : mediaTypeB v = true ↔ mediaType v := by
  constructor
  · intro h
    unfold mediaTypeB at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hne : v.takeWhile isTchar ≠ [] := by simpa using h1
    have hv : v.takeWhile isTchar ++ v.dropWhile isTchar = v := List.takeWhile_append_dropWhile
    cases hd : v.dropWhile isTchar with
    | nil => rw [hd] at h2; cases h2
    | cons x r =>
      rw [hd] at h2 hv
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨⟨hx, hst⟩, hp⟩ := h2
      subst hx
      have hstne : r.takeWhile isTchar ≠ [] := by simpa using hst
      have hr : r.takeWhile isTchar ++ r.dropWhile isTchar = r := List.takeWhile_append_dropWhile
      exact ⟨_, _, hv.symm, (Fields.token_iff _).mpr ⟨hne, Fields.run_all _ _⟩,
        [bSlash], r, rfl, rfl, _, _, hr.symm,
        (Fields.token_iff _).mpr ⟨hstne, Fields.run_all _ _⟩,
        _, [], (List.append_nil _).symm, (Fields.scanParams_whole _).mp hp, rfl⟩
  · rintro ⟨t, r1, rfl, ht, e, r2, rfl, he, st, r3, rfl, hst, p, e2, rfl, hp, he2⟩
    have he' : e = [bSlash] := he
    have he2' : e2 = [] := he2
    subst he' he2'
    obtain ⟨htne, htall⟩ := (Fields.token_iff _).mp ht
    obtain ⟨hstne, hstall⟩ := (Fields.token_iff _).mp hst
    obtain ⟨h1, h2⟩ := Fields.run_append isTchar t ([bSlash] ++ (st ++ (p ++ []))) htall (by
      intro x r hx
      cases hx
      decide)
    obtain ⟨h3, h4⟩ := Fields.run_append isTchar st (p ++ []) hstall
      (Fields.params_stop_head hp Fields.stop_nil)
    have hpar : scanParameters (p ++ []) = some [] :=
      (Fields.scanParams_whole _).mpr (by rw [List.append_nil]; exact hp)
    unfold mediaTypeB
    rw [h1, h2]
    simp only [List.singleton_append, beq_self_eq_true, Bool.true_and, h3, h4, hpar,
      Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq]
    exact ⟨htne, hstne, trivial⟩

theorem senderExpectB_iff (v : Bytes) :
    senderExpectB v = true ↔ ∃ es, SenderList expectation v es := by
  unfold senderExpectB senderList
  cases v with
  | nil =>
    constructor
    · intro _
      exact ⟨[], .inl ⟨rfl, rfl⟩⟩
    · intro _
      rfl
  | cons x t =>
    have hif : (x :: t).isEmpty = false := rfl
    simp only [hif, Bool.false_eq_true, ite_false]
    constructor
    · intro h
      cases hs : senderListGo scanExpectation ((x :: t).length + 1) (x :: t) with
      | none => rw [hs] at h; cases h
      | some bs =>
        obtain ⟨raws, hSL, _⟩ := Fields.senderListGo_sound Fields.scanExpectation_ok _ _ _ hs
        rw [Fields.exp_lang] at hSL
        exact ⟨raws, .inr hSL⟩
    · rintro ⟨es, h⟩
      rcases h with ⟨h0, _⟩ | hSL
      · cases h0
      · have hmem : ∀ e ∈ es, expectation e := by
          obtain ⟨x', rest, es', _, hx', hT, rfl⟩ := hSL
          intro e he
          rcases List.mem_cons.mp he with rfl | h2
          · exact hx'
          · exact Fields.stail_mem hT e h2
        rw [← Fields.exp_lang] at hSL
        rw [Fields.senderListGo_complete Fields.scanExpectation_ok _ _ (Nat.lt_succ_self _)
          es _ hSL (Fields.each2_exp es hmem)]
        rfl

theorem hasExpect100B_iff (fs : List Field) : hasExpect100B fs = true ↔ hasExpect100 fs := by
  unfold hasExpect100B hasExpect100
  cases combinedValue fs (str "Expect") with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨v, es, h, _⟩; cases h
  | some v =>
    dsimp only
    constructor
    · intro h
      cases hr : recipientList scanExpectation v with

      | none => rw [hr] at h; cases h
      | some bs =>
        rw [hr] at h
        obtain ⟨raws, hRL, hE⟩ := Fields.recipientListGo_sound Fields.scanExpectation_ok _ _ _ hr
        rw [Fields.exp_lang] at hRL
        exact ⟨v, raws, rfl, hRL, Fields.each2_exp_true hE (by simpa using h)⟩
    · rintro ⟨v', es, h, hRL, e, he, hc⟩
      cases h
      have hmem := Fields.list_mem hRL
      rw [← Fields.exp_lang] at hRL
      have hr : recipientList scanExpectation v =
          some (es.map (fun e => ciEq e (str "100-continue"))) :=
        Fields.recipientListGo_complete Fields.scanExpectation_ok _ _ (Nat.lt_succ_self _)
          es _ hRL (Fields.each2_exp es hmem)
      rw [hr]
      simp only [List.contains_eq_mem, List.mem_map, decide_eq_true_eq]
      exact ⟨e, he, hc⟩

/-! ## Checks

The two checks with a quoted-string use `decide +kernel`: the elaborator's evaluator
reads a quoted-string again for each use of the scanner's result, and the kernel does
not. -/

/-- RFC 9110 8.3: "Content-Type: text/html; charset=ISO-8859-4". -/
example : mediaTypeB (str "text/html; charset=ISO-8859-4") = true := by decide

/-- RFC 9110 8.3.1: the four equivalent forms of its example. -/
example : mediaTypeB (str "text/html;charset=utf-8") = true := by decide

example : mediaTypeB (str "Text/HTML;Charset=\"utf-8\"") = true := by decide +kernel

example : mediaTypeB (str "text/html; charset=\"utf-8\"") = true := by decide +kernel

example : mediaTypeB (str "text/html;charset=UTF-8") = true := by decide

/-- A ";" may be followed by whitespace and no parameter (RFC 9110 5.6.6). -/
example : mediaTypeB (str "text/html; ") = true := by decide

/-- Whitespace belongs to the parameters only before or after a ";". -/
example : mediaTypeB (str "text/html ") = false := by decide

example : mediaTypeB (str "text/html; charset") = false := by decide

example : mediaTypeB (str "text") = false := by decide

/-- RFC 9110 10.1.1: "Expect: 100-continue"; the value ignores case. -/
example : hasExpect100B [⟨str "Expect", str "100-continue"⟩] = true := by decide

example : hasExpect100B [⟨str "expect", str "100-Continue"⟩] = true := by decide

example : hasExpect100B [⟨str "Expect", str "foo=bar; x=y, 100-continue"⟩] = true := by decide

/-- "x" alone is not a parameter (parameter = name "=" value), so this value is
not an Expect list at all. -/
example : hasExpect100B [⟨str "Expect", str "foo=bar; x, 100-continue"⟩] = false := by decide

/-- `a=b; , ...` splits in two ways (`a=b;` or `a=b; `); the answer is the same. -/
example : hasExpect100B [⟨str "Expect", str "a=b; , 100-continue"⟩] = true := by decide

/-- A value may end in the whitespace after a final ";". -/
example : hasExpect100B [⟨str "Expect", str "100-continue, a=b; "⟩] = true := by decide

example : hasExpect100B [⟨str "Expect", str "a=b"⟩] = false := by decide

/-- An expectation with a value is not the 100-continue expectation. -/
example : hasExpect100B [⟨str "Expect", str "100-continue=1"⟩] = false := by decide

example : senderExpectB (str "100-continue") = true := by decide

example : senderExpectB (str "a=b; , c") = true := by decide

example : senderExpectB (str "a=b; ") = true := by decide

/-- A sender generates no empty element, and no whitespace after a value. -/
example : senderExpectB (str "100-continue,") = false := by decide

example : senderExpectB (str "a=b ") = false := by decide

end Http1Spec.Ref
