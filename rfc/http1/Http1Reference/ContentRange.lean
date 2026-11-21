import Http1Reference.KnownFields

/-!
# Content-Range as a sender generates it (RFC 9110 14.4)

RFC 9110 14.4:

    Content-Range       = range-unit SP
                          ( range-resp / unsatisfied-range )

    range-resp          = incl-range "/" ( complete-length / "*" )
    incl-range          = first-pos "-" last-pos
    unsatisfied-range   = "*/" complete-length

    complete-length     = 1*DIGIT

  "A Content-Range field value is invalid if it contains a range-resp that
  has a last-pos value less than its first-pos value, or a complete-length
  value less than or equal to its last-pos value."

`contentRangeB` reads a value in one forward pass: the range unit (a token, RFC
9110 14.1) up to the SP, then either `*/` and a complete length, or the first
and last positions and what follows the `/`. `contentRangeB_iff` ties it to the
spec's `ContentRangeValue` and `ContentRange.Valid`.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-- What follows the `/` of a range-resp, with the last position: `*`, or a
complete length greater than the last position. -/
def completeB (last r : Bytes) : Bool :=
  r == [bStar] || (contentLengthValueB r && decide (decValue last < decValue r))

/-- range-resp, valid: `first "-" last "/" ( complete / "*" )` with first ≤ last. -/
def rangeRespB (r : Bytes) : Bool :=
  let first := r.takeWhile isDigit
  match r.dropWhile isDigit with
  | x :: r1 =>
    let last := r1.takeWhile isDigit
    match r1.dropWhile isDigit with
    | y :: r2 =>
      x == bDashC && y == bSlash && contentLengthValueB first && contentLengthValueB last &&
        decide (decValue first ≤ decValue last) && completeB last r2
    | [] => false
  | [] => false
where
  bDashC : Byte := 0x2D

/-- What follows the range unit's SP: `*/` and a complete length, or a valid
range-resp. -/
def rangeRestB : Bytes → Bool
  | x :: y :: c => if x == bStar && y == bSlash then contentLengthValueB c
      else rangeRespB (x :: y :: c)
  | r => rangeRespB r

/-- A valid Content-Range field value. -/
def contentRangeB (s : Bytes) : Bool :=
  tokenB (s.takeWhile isTchar) &&
    match s.dropWhile isTchar with
    | x :: r => x == bSP && rangeRestB r
    | [] => false

private theorem dash_eq : str "-" = [rangeRespB.bDashC] := by decide

private theorem sp_not_tchar : isTchar bSP = false := by decide
private theorem dash_not_digit : isDigit rangeRespB.bDashC = false := by decide
private theorem slash_not_digit : isDigit bSlash = false := by decide
private theorem star_not_digit : isDigit bStar = false := by decide

private theorem digits_of {v : Bytes} (h : contentLengthValue v) :
    v ≠ [] ∧ v.all isDigit = true := by
  have := (contentLengthValueB_iff v).mpr h
  unfold contentLengthValueB at this
  cases v with
  | nil => simp at this
  | cons x t => simpa using this

private theorem tchars_of {v : Bytes} (h : token v) : v ≠ [] ∧ v.all isTchar = true := by
  have := (tokenB_iff v).mpr h
  unfold tokenB at this
  cases v with
  | nil => simp at this
  | cons x t => simpa using this

private theorem tw {p : Byte → Bool} {a : Bytes} (b : Bytes) (ha : a.all p = true)
    (hb : ∀ x r, b = x :: r → p x = false) :
    (a ++ b).takeWhile p = a ∧ (a ++ b).dropWhile p = b :=
  takeWhile_dropWhile_append p b hb a ha

/-- A range-resp with valid positions reads as one. -/
private theorem rangeResp_mk {first last : Bytes} (hf : contentLengthValue first)
    (hl : contentLengthValue last) (hle : decValue first ≤ decValue last) (r2 : Bytes)
    (hc : completeB last r2 = true) :
    rangeRespB (first ++ str "-" ++ last ++ bSlash :: r2) = true := by
  obtain ⟨_, hfd⟩ := digits_of hf
  obtain ⟨_, hld⟩ := digits_of hl
  rw [dash_eq]
  have e : first ++ [rangeRespB.bDashC] ++ last ++ bSlash :: r2 =
      first ++ (rangeRespB.bDashC :: (last ++ bSlash :: r2)) := by simp
  rw [e]
  obtain ⟨t1, d1⟩ := tw (p := isDigit) (rangeRespB.bDashC :: (last ++ bSlash :: r2)) hfd
    (by intro x r h; cases h; exact dash_not_digit)
  obtain ⟨t2, d2⟩ := tw (p := isDigit) (bSlash :: r2) hld
    (by intro x r h; cases h; exact slash_not_digit)
  simp only [rangeRespB, t1, d1, t2, d2]
  simp [(contentLengthValueB_iff _).mpr hf, (contentLengthValueB_iff _).mpr hl, hle, hc]

/-- A valid range-resp read by `rangeRespB` is the spec's. -/
private theorem rangeResp_inv {r : Bytes} (h : rangeRespB r = true) :
    ∃ first last r2, r = first ++ str "-" ++ last ++ bSlash :: r2 ∧
      contentLengthValue first ∧ contentLengthValue last ∧ decValue first ≤ decValue last ∧
      completeB last r2 = true := by
  have hs1 := List.takeWhile_append_dropWhile (p := isDigit) (l := r)
  unfold rangeRespB at h
  split at h
  · rename_i x r1 hd1
    have hs2 := List.takeWhile_append_dropWhile (p := isDigit) (l := r1)
    split at h
    · rename_i y r2 hd2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hf⟩, hl⟩, hle⟩, hc⟩ := h
      refine ⟨r.takeWhile isDigit, r1.takeWhile isDigit, r2, ?_,
        (contentLengthValueB_iff _).mp hf, (contentLengthValueB_iff _).mp hl, hle, hc⟩
      rw [dash_eq]
      conv => lhs; rw [← hs1, hd1, ← hs2, hd2]
      simp
    · cases h
  · cases h

theorem completeB_iff (last r : Bytes) :
    completeB last r = true ↔
      r = [bStar] ∨ (contentLengthValue r ∧ decValue last < decValue r) := by
  unfold completeB
  simp [contentLengthValueB_iff]

/-- RFC 9110 14.4: `contentRangeB` holds of a value exactly when it is a
Content-Range value the section does not call invalid. -/
theorem contentRangeB_iff (s : Bytes) :
    contentRangeB s = true ↔ ∃ cr, ContentRangeValue s cr ∧ cr.Valid := by
  constructor
  · intro h
    unfold contentRangeB at h
    have hs := List.takeWhile_append_dropWhile (p := isTchar) (l := s)
    generalize s.takeWhile isTchar = unit at h hs
    simp only [Bool.and_eq_true] at h
    obtain ⟨hu, h⟩ := h
    have hunit := (tokenB_iff _).mp hu
    split at h
    · rename_i x r hd
      rw [hd] at hs
      subst hs
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hr⟩ := h
      -- `*/` complete-length, or a range-resp
      have resp : rangeRespB r = true →
          ∃ cr, ContentRangeValue (unit ++ bSP :: r) cr ∧ cr.Valid := by
        intro hrr
        obtain ⟨first, last, r2, rfl, hf, hl, hle, hc⟩ := rangeResp_inv hrr
        rcases (completeB_iff last r2).mp hc with rfl | ⟨hcl, hlt⟩
        · exact ⟨.range _ (decValue first) (decValue last) none,
            Or.inl ⟨_, first, last, hunit, hf, hl, Or.inl ⟨by simp, rfl⟩⟩, hle, by simp⟩
        · refine ⟨.range _ (decValue first) (decValue last) (some (decValue r2)),
            Or.inl ⟨_, first, last, hunit, hf, hl, Or.inr ⟨r2, hcl, by simp, rfl⟩⟩, hle, ?_⟩
          intro n hn
          cases hn
          exact hlt
      match r, hr, resp with
      | x :: y :: c, hr, resp =>
        by_cases hxy : (x == bStar && y == bSlash) = true
        · simp only [rangeRestB, hxy, ↓reduceIte] at hr
          simp only [Bool.and_eq_true, beq_iff_eq] at hxy
          obtain ⟨rfl, rfl⟩ := hxy
          exact ⟨.unsatisfied _ (decValue c),
            Or.inr ⟨_, c, hunit, (contentLengthValueB_iff _).mp hr, by simp, rfl⟩, trivial⟩
        · have hxy' : (x == bStar && y == bSlash) = false := by simpa using hxy
          simp only [rangeRestB, hxy', Bool.false_eq_true, ↓reduceIte] at hr
          exact resp hr
      | [], hr, resp => exact resp (by simpa [rangeRestB] using hr)
      | [x], hr, resp => exact resp (by simpa [rangeRestB] using hr)
    · cases h
  · rintro ⟨cr, hv, hval⟩
    have unit_read : ∀ (unit rest : Bytes), token unit →
        contentRangeB (unit ++ [bSP] ++ rest) = rangeRestB rest := by
      intro unit rest hu
      obtain ⟨_, ha⟩ := tchars_of hu
      obtain ⟨t1, d1⟩ := tw (p := isTchar) (bSP :: rest) ha
        (by intro x r h; cases h; exact sp_not_tchar)
      have e : unit ++ [bSP] ++ rest = unit ++ bSP :: rest := by simp
      rw [e]
      unfold contentRangeB
      rw [t1, d1, (tokenB_iff _).mpr hu]
      simp
    have rest_resp : ∀ (first rest : Bytes), contentLengthValue first →
        rangeRestB (first ++ rest) = rangeRespB (first ++ rest) := by
      intro first rest hf
      obtain ⟨hne, hd⟩ := digits_of hf
      cases first with
      | nil => exact absurd rfl hne
      | cons x t =>
        have hx : isDigit x = true := by simp at hd; exact hd.1
        have hxs : (x == bStar) = false := by
          cases hb : x == bStar
          · rfl
          · have := beq_iff_eq.mp hb; subst this; rw [star_not_digit] at hx; cases hx
        cases t with
        | nil =>
          cases rest with
          | nil => rfl
          | cons y r => simp [rangeRestB, hxs]
        | cons y t => simp [rangeRestB, hxs]
    rcases hv with ⟨unit, first, last, hu, hf, hl, ⟨rfl, rfl⟩ | ⟨complete, hcl, rfl, rfl⟩⟩ |
      ⟨unit, complete, hu, hcl, rfl, rfl⟩
    · obtain ⟨hle, _⟩ := hval
      have e : unit ++ [bSP] ++ first ++ str "-" ++ last ++ [bSlash, bStar] =
          unit ++ [bSP] ++ (first ++ (str "-" ++ last ++ bSlash :: [bStar])) := by simp
      rw [e, unit_read _ _ hu, rest_resp _ _ hf]
      have := rangeResp_mk hf hl hle [bStar] (by simp [completeB])
      simpa using this
    · obtain ⟨hle, hlt⟩ := hval
      have e : unit ++ [bSP] ++ first ++ str "-" ++ last ++ [bSlash] ++ complete =
          unit ++ [bSP] ++ (first ++ (str "-" ++ last ++ bSlash :: complete)) := by simp
      rw [e, unit_read _ _ hu, rest_resp _ _ hf]
      have := rangeResp_mk hf hl hle complete
        ((completeB_iff _ _).mpr (Or.inr ⟨hcl, hlt _ rfl⟩))
      simpa using this
    · have e : unit ++ [bSP, bStar, bSlash] ++ complete =
          unit ++ [bSP] ++ (bStar :: bSlash :: complete) := by simp
      rw [e, unit_read _ _ hu]
      simp [rangeRestB, (contentLengthValueB_iff _).mpr hcl]

end Http1Spec.Ref
