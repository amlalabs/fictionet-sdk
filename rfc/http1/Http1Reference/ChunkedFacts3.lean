import Http1Reference.ChunkedFacts2

/-!
# Trailer lines that can still be a field section (RFC 9112 5, 5.2, 7.1.2)

`trailerLinesOk` holds of exactly the lines that decode as a field section with
each obs-fold replaced. An unfinished line passes `trailerTailOk` exactly when
some further octets make it such a line or the empty line that ends the section.
-/

namespace Http1Spec.Ref.ChunkedFacts

set_option autoImplicit false

/-! ## Octet classes -/

theorem valueOctet_cls : ∀ x : Byte, isValueOctet x = true → x ≠ bCR ∧ x ≠ bLF := by decide

theorem tchar_cls3 : ∀ x : Byte, isTchar x = true → x ≠ bCR ∧ x ≠ bLF ∧ x ≠ bColon ∧ x ≠ bSP := by
  decide

theorem wsp_value : ∀ x : Byte, isWsp x = true → isValueOctet x = true := by decide

theorem value_vchar : ∀ x : Byte, isValueOctet x = true → isWsp x = false →
    isFieldVchar x = true := by decide

theorem colon_cls : bColon ≠ bCR ∧ bColon ≠ bLF ∧ bColon ≠ bSP ∧ isWsp bColon = false := by decide

theorem sp_value : isValueOctet bSP = true := by decide

theorem all_wsp_value {w : Bytes} (h : w.all isWsp = true) : w.all isValueOctet = true :=
  List.all_eq_true.mpr (fun x hx => wsp_value x (List.all_eq_true.mp h x hx))

theorem clean_of_all {l : Bytes} (h : ∀ x ∈ l, x ≠ bCR ∧ x ≠ bLF) : bCR ∉ l ∧ bLF ∉ l :=
  ⟨fun m => (h _ m).1 rfl, fun m => (h _ m).2 rfl⟩

/-! ## Trimming -/

theorem dropWsRight_split (l : Bytes) : ∃ w, l = dropWsRight l ++ w ∧ w.all isWsp = true := by
  refine ⟨(l.reverse.takeWhile isWsp).reverse, ?_, ?_⟩
  · unfold dropWsRight
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · rw [List.all_reverse]
    exact takeWhile_all isWsp _

/-- Octets of a value with a field-vchar at the end are the rest of a field-value. -/
theorem fieldValueRest_of : ∀ (t : Bytes) (last : Byte), t.all isValueOctet = true →
    (∀ init z, last :: t = init ++ [z] → isFieldVchar z = true) → fieldValueRest last t = true
  | [], last, _, h => h [] last rfl
  | y :: t, last, ha, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    rw [fieldValueRest, Bool.and_eq_true]
    exact ⟨ha.1, fieldValueRest_of t y ha.2 (fun init z e => h (last :: init) z (by rw [e]; rfl))⟩

theorem fieldValueB_of {v : Bytes} (ha : v.all isValueOctet = true) (hs : startsWs v = false)
    (he : startsWs v.reverse = false) : fieldValueB v = true := by
  cases v with
  | nil => rfl
  | cons x t =>
    have hx : isFieldVchar x = true :=
      value_vchar x (List.all_eq_true.mp ha x (by simp)) hs
    simp only [List.all_cons, Bool.and_eq_true] at ha
    simp only [fieldValueB, Bool.and_eq_true]
    refine ⟨hx, fieldValueRest_of t x ha.2 ?_⟩
    intro init z e
    have hz : isValueOctet z = true := by
      have hm : z ∈ x :: t := by rw [e]; simp
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ha.1
      · exact List.all_eq_true.mp ha.2 z hm
    rw [e, List.reverse_append] at he
    exact value_vchar z hz he

/-- The octets after the colon trim to a field-value exactly when they are all
value octets. -/
theorem trim_value (r : Bytes) :
    fieldValueB (dropWsRight (dropWsLeft r)) = r.all isValueOctet := by
  obtain ⟨w1, w2, hr, h1, h2⟩ := trim_split r
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    rw [hr, List.all_append, List.all_append, all_wsp_value h1, all_wsp_value h2]
    have hv : (dropWsRight (dropWsLeft r)).all isValueOctet = true := fieldValueB_all h
    rw [hv]
    rfl
  · intro h
    rw [hr, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true] at h
    refine fieldValueB_of h.1.2 ?_ ?_
    · obtain ⟨w, hw, _⟩ := dropWsRight_split (dropWsLeft r)
      cases hd : dropWsLeft r with
      | nil => rfl
      | cons y t =>
        have hy : isWsp y = false := dropWhile_head isWsp r y t hd
        rw [hd] at hw
        cases hx : dropWsRight (y :: t) with
        | nil => rfl
        | cons z u =>
          rw [hx] at hw
          simp only [List.cons_append, List.cons.injEq] at hw
          rw [← hw.1]
          exact hy
    · unfold dropWsRight
      rw [List.reverse_reverse]
      cases hd : (dropWsLeft r).reverse.dropWhile isWsp with
      | nil => rfl
      | cons y t => exact dropWhile_head isWsp _ y t hd

/-! ## The first line of a field -/

theorem fieldHeadOk_iff (l : Bytes) : fieldHeadOk l = true ↔
    ∃ n v, l = n ++ bColon :: v ∧ n ≠ [] ∧ n.all isTchar = true ∧ v.all isValueOctet = true := by
  constructor
  · intro h
    unfold fieldHeadOk at h
    have hs := List.takeWhile_append_dropWhile (p := isTchar) (l := l)
    cases hd : l.dropWhile isTchar with
    | nil => simp [hd] at h
    | cons x r =>
      rw [hd] at h hs
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hx : x = bColon := eq_of_beq h2
      subst hx
      refine ⟨l.takeWhile isTchar, r, hs.symm, ?_, takeWhile_all isTchar l, h3⟩
      intro e
      simp [e] at h1
  · rintro ⟨n, v, rfl, hn, hnt, hv⟩
    obtain ⟨h1, h2⟩ := takeWhile_dropWhile_append isTchar (bColon :: v)
      (by intro x t e; cases e; exact colon_not_tchar) n hnt
    unfold fieldHeadOk
    rw [h1, h2]
    cases n with
    | nil => exact absurd rfl hn
    | cons _ _ => simp [hv]

theorem fieldHeadOk_clean {l : Bytes} (h : fieldHeadOk l = true) : bCR ∉ l ∧ bLF ∉ l := by
  obtain ⟨n, v, rfl, _, hnt, hv⟩ := (fieldHeadOk_iff l).mp h
  apply clean_of_all
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ⟨(tchar_cls3 x (List.all_eq_true.mp hnt x hx)).1,
      (tchar_cls3 x (List.all_eq_true.mp hnt x hx)).2.1⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨colon_cls.1, colon_cls.2.1⟩
    · exact valueOctet_cls x (List.all_eq_true.mp hv x hx)

theorem parseFieldLine_isSome (l : Bytes) : (parseFieldLine l).isSome = fieldHeadOk l := by
  unfold parseFieldLine fieldHeadOk
  cases hd : l.dropWhile isTchar with
  | nil => simp
  | cons x r =>
    simp only []
    rw [← trim_value r]
    cases hx : x == bColon <;> cases hn : (l.takeWhile isTchar).isEmpty <;>
      cases hv : fieldValueB (dropWsRight (dropWsLeft r)) <;> simp

/-- Joining a continuation line onto a field line: `D` is the line without its
closing whitespace `w`. -/
theorem fieldHeadOk_join (D w l : Bytes) (hwa : w.all isWsp = true) :
    fieldHeadOk (D ++ [bSP] ++ dropWsLeft l) = (fieldHeadOk (D ++ w) && contOk l) := by
  have hl : l.takeWhile isWsp ++ dropWsLeft l = l := List.takeWhile_append_dropWhile
  have hla := takeWhile_all isWsp l
  rw [Bool.eq_iff_iff, Bool.and_eq_true, fieldHeadOk_iff, fieldHeadOk_iff]
  constructor
  · rintro ⟨n, v, he, hn, hnt, hv⟩
    rw [List.append_assoc] at he
    rcases List.append_eq_append_iff.mp he with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
    · cases as with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2
        exact absurd h2.1.symm colon_cls.2.2.1
      | cons a as =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2
        have : isTchar bSP = true := by
          rw [h2.1]
          exact List.all_eq_true.mp hnt a (by simp [h1])
        exact absurd this (by decide)
    · cases bs with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2
        exact absurd h2.1 colon_cls.2.2.1
      | cons b bs =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h2
        obtain ⟨hb, hv2⟩ := h2
        subst hb hv2
        rw [List.all_append, Bool.and_eq_true] at hv
        simp only [List.all_cons, Bool.and_eq_true] at hv
        refine ⟨⟨n, bs ++ w, ?_, hn, hnt, ?_⟩, ?_⟩
        · rw [h1]
          simp
        · rw [List.all_append, hv.1, all_wsp_value hwa]
          rfl
        · unfold contOk
          rw [← hl, List.all_append, all_wsp_value hla, hv.2.2]
          rfl
  · rintro ⟨⟨n, v, hc, hn, hnt, hv⟩, hcont⟩
    have hdl : (dropWsLeft l).all isValueOctet = true := by
      unfold contOk at hcont
      rw [← hl, List.all_append, Bool.and_eq_true] at hcont
      exact hcont.2
    rcases List.append_eq_append_iff.mp hc with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
    · have hm : bColon ∈ w := by rw [h2]; simp
      have := List.all_eq_true.mp hwa bColon hm
      rw [colon_cls.2.2.2] at this
      cases this
    · cases bs with
      | nil =>
        simp only [List.nil_append] at h2
        have hm : bColon ∈ w := by rw [← h2]; simp
        have := List.all_eq_true.mp hwa bColon hm
        rw [colon_cls.2.2.2] at this
        cases this
      | cons b bs =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨hb, hv2⟩ := h2
        subst hb
        rw [hv2, List.all_append, Bool.and_eq_true] at hv
        refine ⟨n, bs ++ bSP :: dropWsLeft l, ?_, hn, hnt, ?_⟩
        · rw [h1]
          simp
        · rw [List.all_append, hv.1, List.all_cons, sp_value, hdl]
          rfl

/-! ## Lines that decode with obs-fold replaced -/

theorem joined_isSome : ∀ (ls : List Bytes) (acc cur : Bytes),
    (parseFieldsFold.parseFieldsStrictJoined (unfoldGo acc cur ls)).isSome =
      (fieldHeadOk (acc ++ cur) && trailerLinesOk true ls)
  | [], acc, cur => by
    simp only [unfoldGo, parseFieldsFold.parseFieldsStrictJoined, trailerLinesOk, Bool.and_true]
    rw [← parseFieldLine_isSome]
    cases parseFieldLine (acc ++ cur) <;> rfl
  | l :: ls, acc, cur => by
    simp only [unfoldGo, trailerLinesOk, trailerLineOk]
    by_cases hw : startsWs l = true
    · obtain ⟨w, hcw, hwa⟩ := dropWsRight_split cur
      have e : acc ++ cur = acc ++ dropWsRight cur ++ w := by
        rw [List.append_assoc, ← hcw]
      simp only [hw, ite_true, joined_isSome ls, fieldHeadOk_join (acc ++ dropWsRight cur) w l hwa,
        ← e, Bool.true_and,
        Bool.and_assoc]
    · simp only [hw, Bool.false_eq_true, ite_false, parseFieldsFold.parseFieldsStrictJoined]
      rw [← parseFieldLine_isSome (acc ++ cur)]
      cases parseFieldLine (acc ++ cur) with
      | none => rfl
      | some f => simp [joined_isSome ls [] l]

theorem lineOk_clean {prev : Bool} {l : Bytes} (h : trailerLineOk prev l = true) :
    bCR ∉ l ∧ bLF ∉ l := by
  unfold trailerLineOk at h
  split at h
  · rw [Bool.and_eq_true] at h
    exact clean_of_all (fun x hx => valueOctet_cls x (List.all_eq_true.mp h.2 x hx))
  · exact fieldHeadOk_clean h

theorem linesOk_clean : ∀ (ls : List Bytes) (prev : Bool), trailerLinesOk prev ls = true →
    ∀ l ∈ ls, bCR ∉ l ∧ bLF ∉ l
  | [], _, _, _, hl => by cases hl
  | l :: ls, prev, h, l', hl' => by
    rw [trailerLinesOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact lineOk_clean h.1
    · exact linesOk_clean ls true h.2 l' hl'

/-- The lines decode as a field section with obs-fold replaced exactly when
they pass the check. -/
theorem parseFieldsFold_isSome (ls : List Bytes) :
    (parseFieldsFold ls).isSome = trailerLinesOk false ls := by
  by_cases hcr : ls.any (fun l => l.contains bCR) = true
  · have hno : trailerLinesOk false ls = false := by
      cases hok : trailerLinesOk false ls with
      | false => rfl
      | true =>
        obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp hcr
        exact absurd (by simpa using hc) (linesOk_clean ls false hok l hl).1
    unfold parseFieldsFold
    rw [ite_eq_left hcr, hno]
    rfl
  · cases ls with
    | nil => simp [parseFieldsFold, trailerLinesOk]
    | cons l ls =>
      unfold parseFieldsFold
      rw [ite_eq_right hcr]
      simp only [trailerLinesOk, trailerLineOk, unfoldLines]
      by_cases hw : startsWs l = true
      · simp [hw]
      · simp [hw, joined_isSome]

theorem linesOk_append : ∀ (a b : List Bytes) (prev : Bool),
    trailerLinesOk prev (a ++ b) =
      (trailerLinesOk prev a && trailerLinesOk (prev || !a.isEmpty) b)
  | [], b, prev => by simp [trailerLinesOk]
  | l :: a, b, prev => by
    simp [trailerLinesOk, linesOk_append a b true, Bool.and_assoc]

/-! ## The unfinished line -/

theorem fieldHeadPrefixOk_iff (p : Bytes) :
    fieldHeadPrefixOk p = true ↔ p.all isTchar = true ∨ fieldHeadOk p = true := by
  have hs := List.takeWhile_append_dropWhile (p := isTchar) (l := p)
  unfold fieldHeadPrefixOk fieldHeadOk
  cases hd : p.dropWhile isTchar with
  | nil =>
    have : p.all isTchar = true := by
      rw [hd, List.append_nil] at hs
      rw [← hs]
      exact takeWhile_all isTchar p
    simp [this]
  | cons x r =>
    have hx := dropWhile_head isTchar p x r hd
    have : p.all isTchar = false := by
      cases hall : p.all isTchar with
      | false => rfl
      | true =>
        have := List.all_eq_true.mp hall x (by rw [← hs, hd]; simp)
        rw [hx] at this
        cases this
    simp [this, Bool.and_assoc]

/-- The start of a first line of a field can become one. -/
theorem fieldHead_prefix {p x : Bytes} (h : fieldHeadOk (p ++ x) = true) :
    fieldHeadPrefixOk p = true := by
  obtain ⟨n, v, he, hn, hnt, hv⟩ := (fieldHeadOk_iff _).mp h
  rw [fieldHeadPrefixOk_iff]
  rcases List.append_eq_append_iff.mp he with ⟨as, h1, _⟩ | ⟨bs, h1, h2⟩
  · rw [h1, List.all_append, Bool.and_eq_true] at hnt
    exact Or.inl hnt.1
  · cases bs with
    | nil =>
      rw [List.append_nil] at h1
      exact Or.inl (h1 ▸ hnt)
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨hb, hv2⟩ := h2
      subst hb
      rw [hv2, List.all_append, Bool.and_eq_true] at hv
      exact Or.inr ((fieldHeadOk_iff _).mpr ⟨n, bs, h1, hn, hnt, hv.1⟩)

theorem tailOk_nil (prev : Bool) : trailerTailOk prev [] = true := by
  simp [trailerTailOk, startsWs, fieldHeadPrefixOk]

theorem tailOk_cr (prev : Bool) (l : Bytes) :
    trailerTailOk prev (l ++ [bCR]) = (l.isEmpty || trailerLineOk prev l) := by
  simp [trailerTailOk]

/-- An unfinished line with no CR. -/
theorem tailOk_noCR {prev : Bool} {p : Bytes} (h : bCR ∉ p) :
    trailerTailOk prev p = (if startsWs p then prev && contOk p else fieldHeadPrefixOk p) := by
  have hnc : (p.getLast? == some bCR) = false := by
    cases hb : p.getLast? == some bCR with
    | false => rfl
    | true =>
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp (eq_of_beq hb)
      exact absurd (by simp) h
  simp only [trailerTailOk, hnc, Bool.false_eq_true, ite_false]

/-- The start of a line that passes the check passes the check of an unfinished
line. -/
theorem tailOk_of_line {prev : Bool} {tail x : Bytes}
    (h : trailerLineOk prev (tail ++ x) = true) : trailerTailOk prev tail = true := by
  have hc : bCR ∉ tail := fun m => (lineOk_clean h).1 (List.mem_append_left _ m)
  rw [tailOk_noCR hc]
  cases tail with
  | nil => simp [startsWs, fieldHeadPrefixOk]
  | cons y t =>
    unfold trailerLineOk at h
    have hs : startsWs (y :: t ++ x) = startsWs (y :: t) := rfl
    rw [hs] at h
    by_cases hw : startsWs (y :: t) = true
    · rw [ite_eq_left hw] at h ⊢
      simp only [Bool.and_eq_true, contOk, List.all_append] at h ⊢
      exact ⟨h.1, h.2.1⟩
    · rw [ite_eq_right hw] at h ⊢
      exact fieldHead_prefix h

/-- Fewer octets of an unfinished line that passes still pass. -/
theorem tailOk_prefix {prev : Bool} {p x : Bytes} (h : trailerTailOk prev (p ++ x) = true) :
    trailerTailOk prev p = true := by
  by_cases hcr : (p ++ x).getLast? = some bCR
  · obtain ⟨ys, he⟩ := List.getLast?_eq_some_iff.mp hcr
    rw [he, tailOk_cr, Bool.or_eq_true] at h
    rcases List.append_eq_append_iff.mp he with ⟨as, h1, _⟩ | ⟨bs, h1, h2⟩
    · rcases h with h | h
      · have : ys = [] := by simpa using h
        rw [this] at h1
        have : p = [] := (List.append_eq_nil_iff.mp h1.symm).1
        rw [this]
        exact tailOk_nil prev
      · rw [h1] at h
        exact tailOk_of_line h
    · cases bs with
      | nil =>
        rw [List.append_nil] at h1
        rcases h with h | h
        · have : ys = [] := by simpa using h
          rw [h1, this]
          exact tailOk_nil prev
        · rw [h1]
          exact tailOk_of_line (x := []) (by simpa using h)
      | cons b bs =>
        simp only [List.cons_append, List.cons.injEq] at h2
        have hbs : bs = [] := (List.append_eq_nil_iff.mp h2.2.symm).1
        rw [h1, hbs, ← h2.1, tailOk_cr, Bool.or_eq_true]
        exact h
  · have hnc : ((p ++ x).getLast? == some bCR) = false := by simpa using hcr
    simp only [trailerTailOk, hnc, Bool.false_eq_true, ite_false] at h
    cases p with
    | nil => exact tailOk_nil prev
    | cons y t =>
      have hs : startsWs (y :: t ++ x) = startsWs (y :: t) := rfl
      rw [hs] at h
      by_cases hw : startsWs (y :: t) = true
      · rw [ite_eq_left hw] at h
        simp only [Bool.and_eq_true, contOk, List.all_append] at h
        have hc : bCR ∉ y :: t :=
          (clean_of_all (fun z hz => valueOctet_cls z (List.all_eq_true.mp h.2.1 z hz))).1
        rw [tailOk_noCR hc, ite_eq_left hw]
        simp only [Bool.and_eq_true, contOk]
        exact ⟨h.1, h.2.1⟩
      · rw [ite_eq_right hw] at h
        rcases (fieldHeadPrefixOk_iff _).mp h with ht | hf
        · rw [List.all_append, Bool.and_eq_true] at ht
          have hc : bCR ∉ y :: t :=
            (clean_of_all (fun z hz => ⟨(tchar_cls3 z (List.all_eq_true.mp ht.1 z hz)).1,
              (tchar_cls3 z (List.all_eq_true.mp ht.1 z hz)).2.1⟩)).1
          rw [tailOk_noCR hc, ite_eq_right hw]
          exact (fieldHeadPrefixOk_iff _).mpr (Or.inl ht.1)
        · have hc : bCR ∉ y :: t := fun m => (fieldHeadOk_clean hf).1 (List.mem_append_left _ m)
          rw [tailOk_noCR hc, ite_eq_right hw]
          exact fieldHead_prefix hf

/-- An unfinished line that passes the check becomes, with some further octets,
the empty line that ends the section or a line that passes. -/
theorem tailOk_extend {prev : Bool} {tail : Bytes} (h : trailerTailOk prev tail = true) :
    (∃ x, tail ++ x = [bCR, bLF]) ∨
    (∃ x l, tail ++ x = l ++ [bCR, bLF] ∧ l ≠ [] ∧ trailerLineOk prev l = true) := by
  by_cases hcr : tail.getLast? = some bCR
  · obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hcr
    rw [tailOk_cr, Bool.or_eq_true] at h
    cases ys with
    | nil => exact Or.inl ⟨[bLF], rfl⟩
    | cons y t =>
      rcases h with h | h
      · simp at h
      · exact Or.inr ⟨[bLF], y :: t, by simp, by simp, h⟩
  · have hnc : (tail.getLast? == some bCR) = false := by simpa using hcr
    simp only [trailerTailOk, hnc, Bool.false_eq_true, ite_false] at h
    by_cases hw : startsWs tail = true
    · rw [ite_eq_left hw] at h
      refine Or.inr ⟨[bCR, bLF], tail, rfl, ?_, ?_⟩
      · rintro rfl
        cases hw
      · rw [trailerLineOk, ite_eq_left hw]
        exact h
    · rw [ite_eq_right hw] at h
      rcases (fieldHeadPrefixOk_iff _).mp h with ht | hf
      · cases tail with
        | nil => exact Or.inl ⟨[bCR, bLF], rfl⟩
        | cons y t =>
          refine Or.inr ⟨bColon :: [bCR, bLF], y :: t ++ [bColon], by simp, by simp, ?_⟩
          have hs : startsWs (y :: t ++ [bColon]) = startsWs (y :: t) := rfl
          rw [trailerLineOk, hs, ite_eq_right hw]
          exact (fieldHeadOk_iff _).mpr ⟨y :: t, [], rfl, by simp, ht, rfl⟩
      · refine Or.inr ⟨[bCR, bLF], tail, rfl, ?_, ?_⟩
        · rintro rfl
          simp [fieldHeadOk] at hf
        · rw [trailerLineOk, ite_eq_right hw]
          exact hf

/-! ## A section and its unfinished line -/

/-- Lines and an unfinished line that pass the checks extend to a complete
section whose lines pass. -/
theorem trailer_extend {ch : Choices} {sect tail : Bytes} {ls : List Bytes}
    (hl : Lines ch sect ls) (hok : trailerLinesOk false ls = true)
    (ht : trailerTailOk (!ls.isEmpty) tail = true) :
    ∃ ext sect' ls', sect ++ tail ++ ext = sect' ++ [bCR, bLF] ∧ Lines ch sect' ls' ∧
      trailerLinesOk false ls' = true := by
  rcases tailOk_extend ht with ⟨x, hx⟩ | ⟨x, l, hx, hne, hlo⟩
  · exact ⟨x, sect, ls, by rw [List.append_assoc, hx], hl, hok⟩
  · refine ⟨x ++ [bCR, bLF], sect ++ (l ++ [bCR, bLF]), ls ++ [l], ?_, ?_, ?_⟩
    · rw [show sect ++ tail ++ (x ++ [bCR, bLF]) = sect ++ (tail ++ x) ++ [bCR, bLF] by simp, hx]
    · exact lines_append hl (lines_cons_mk hne (lineOk_clean hlo).2 Lines.nil)
    · rw [linesOk_append, hok]
      simp [trailerLinesOk, hlo]

/-- The line after the lines read so far, in a longer reading of the same
octets, starts with the unfinished line; if it passes, the unfinished line did. -/
theorem tailOk_of_next {ch : Choices} (h : StrictLines ch) {prev : Bool}
    {tail ext sect2 b l : Bytes} {more : List Bytes} (ht : bLF ∉ tail)
    (hm : Lines ch sect2 (l :: more)) (he : tail ++ ext = sect2 ++ b)
    (hlo : trailerLineOk prev l = true) : trailerTailOk prev tail = true := by
  obtain ⟨rest2, rfl, _, _, _⟩ := lines_cons_inv h hm
  rcases tail_line (z := rest2 ++ b) ht (by simpa using he) with ⟨x, rfl⟩ | rfl
  · exact tailOk_of_line hlo
  · rw [tailOk_cr, hlo, Bool.or_true]

/-- Lines or an unfinished line that fail the checks: no further octets give a
complete section whose lines pass. -/
theorem trailer_bad_complete {ch : Choices} (h : StrictLines ch) {sect tail : Bytes}
    {ls : List Bytes} (hl : Lines ch sect ls) (ht : bLF ∉ tail)
    (hbad : ¬ (trailerLinesOk false ls = true ∧ trailerTailOk (!ls.isEmpty) tail = true))
    {ext sect' rest : Bytes} {ls' : List Bytes} (hl' : Lines ch sect' ls')
    (he : sect ++ tail ++ ext = sect' ++ bCR :: bLF :: rest) : trailerLinesOk false ls' = false := by
  cases hok : trailerLinesOk false ls' with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨sect2, more, rfl, ha, hm⟩ := lines_common h hl hl'
      (fun l x h1 h2 => no_line_at_end h1 h2) (by simpa using he)
    rw [linesOk_append, Bool.and_eq_true, Bool.false_or] at hok
    refine hbad ⟨hok.1, ?_⟩
    cases more with
    | nil =>
      have := lines_nil_inv hm
      subst this
      rcases tail_end ht ha with rfl | rfl
      · exact tailOk_nil _
      · exact (tailOk_cr _ []).trans rfl
    | cons l more =>
      rw [trailerLinesOk, Bool.and_eq_true] at hok
      exact tailOk_of_next h ht hm ha hok.2.1

/-- The same when the further octets leave the section unfinished. -/
theorem trailer_bad_unfinished {ch : Choices} (h : StrictLines ch) {sect tail : Bytes}
    {ls : List Bytes} (hl : Lines ch sect ls) (ht : bLF ∉ tail)
    (hbad : ¬ (trailerLinesOk false ls = true ∧ trailerTailOk (!ls.isEmpty) tail = true))
    {ext sect' tail' : Bytes} {ls' : List Bytes} (hl' : Lines ch sect' ls') (ht' : bLF ∉ tail')
    (he : sect ++ tail ++ ext = sect' ++ tail') :
    ¬ (trailerLinesOk false ls' = true ∧ trailerTailOk (!ls'.isEmpty) tail' = true) := by
  rintro ⟨hok, htl⟩
  obtain ⟨sect2, more, rfl, ha, hm⟩ := lines_common h hl hl'
    (fun l x _ _ => no_line_in_tail ht') (by simpa using he)
  rw [linesOk_append, Bool.and_eq_true, Bool.false_or] at hok
  refine hbad ⟨hok.1, ?_⟩
  cases more with
  | nil =>
    have := lines_nil_inv hm
    subst this
    rw [List.append_nil] at htl
    rw [List.nil_append] at ha
    rw [← ha] at htl
    exact tailOk_prefix htl
  | cons l more =>
    rw [trailerLinesOk, Bool.and_eq_true] at hok
    exact tailOk_of_next h ht hm ha hok.2.1

end Http1Spec.Ref.ChunkedFacts
