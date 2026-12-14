import Http1Reference.Head.Part1

namespace Http1Spec.Ref

set_option autoImplicit false

open HeadFacts


theorem wsColonLine_iff (ch : Choices) (hcr : ch.bareCR = .reject) (raw : Bytes) :
    wsColonLine raw = true ↔
      ∃ norm, NormCR ch raw norm ∧ ∃ n w tail, norm = n ++ w ++ [bColon] ++ tail ∧
        token n ∧ RWS w := by
  constructor
  · intro h
    simp only [wsColonLine, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hc, hne⟩, hm⟩ := h
    have hsplit := List.takeWhile_append_dropWhile (p := isTchar) (l := raw)
    cases hd : raw.dropWhile isTchar with
    | nil => rw [hd] at hm; cases hm
    | cons x r =>
      rw [hd] at hm hsplit
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨hx, hcolon⟩ := hm
      have hsplit2 := List.takeWhile_append_dropWhile (p := isWsp) (l := r)
      cases hd2 : r.dropWhile isWsp with
      | nil => rw [hd2] at hcolon; cases hcolon
      | cons c tail =>
        rw [hd2] at hcolon hsplit2
        cases hcolon
        refine ⟨raw, (normCR_reject hcr _ _).mpr ⟨by simpa using hc, rfl⟩,
          raw.takeWhile isTchar, x :: r.takeWhile isWsp, tail, ?_, ?_, ?_⟩
        · calc raw = raw.takeWhile isTchar ++ x :: r := hsplit.symm
            _ = raw.takeWhile isTchar ++ x :: (r.takeWhile isWsp ++ bColon :: tail) :=
              congrArg (fun z => raw.takeWhile isTchar ++ x :: z) hsplit2.symm
            _ = _ := by simp
        · refine (tokenB_iff _).mp ?_
          simp only [tokenB, hne, takeWhile_all_self, Bool.not_false, Bool.and_self]
        · exact (rws_iff _).mpr ⟨by simp, by
            simp only [List.all_cons, hx, takeWhile_all_self, Bool.and_self]⟩
  · rintro ⟨norm, hn, n, w, tail, rfl, hn', hw⟩
    obtain ⟨hc, rfl⟩ := (normCR_reject hcr _ _).mp hn
    have ht := (tokenB_iff n).mpr hn'
    simp only [tokenB, Bool.and_eq_true, Bool.not_eq_true'] at ht
    obtain ⟨hwne, hwall⟩ := (rws_iff w).mp hw
    match w, hwne, hwall with
    | x :: w', _, hwall =>
      simp only [List.all_cons, Bool.and_eq_true] at hwall
      have e : n ++ x :: w' ++ [bColon] ++ tail = n ++ x :: (w' ++ bColon :: tail) := by simp
      rw [e] at hc ⊢
      have h1 := takeWhile_all_append isTchar n x (w' ++ bColon :: tail) ht.2
        (isWsp_not_isTchar x hwall.1)
      have h2 := takeWhile_all_append isWsp w' bColon tail hwall.2 (by decide)
      have hc' : (n ++ x :: (w' ++ bColon :: tail)).contains bCR = false := by simpa using hc
      simp only [wsColonLine, hc', h1.1, h1.2, h2.2, ht.1, hwall.1, List.head?_cons,
        Bool.not_false, Bool.true_and, beq_self_eq_true]

namespace HeadFacts

/-- With bare CR rejected, lines pass `NormCR` unchanged when none holds a CR. -/
theorem each2_normCR_reject {ch : Choices} (hcr : ch.bareCR = .reject) {raws norms : List Bytes} :
    Each2 (NormCR ch) raws norms ↔ norms = raws ∧ ∀ l ∈ raws, bCR ∉ l := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨rfl, by simp⟩
    | cons h _ ih =>
      obtain ⟨h1, rfl⟩ := (normCR_reject hcr _ _).mp h
      obtain ⟨rfl, h2⟩ := ih
      exact ⟨rfl, by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact h1
        · exact h2 l hl⟩
  · rintro ⟨rfl, h⟩
    induction norms with
    | nil => exact Each2.nil
    | cons l ls ih =>
      exact Each2.cons ((normCR_reject hcr _ _).mpr ⟨h l (List.mem_cons_self ..), rfl⟩)
        (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

end HeadFacts

/-- The lines hold an obs-fold: none holds a CR, and a line that does not start
with whitespace is followed by one that does (RFC 9112 5.2). One pass, carrying
whether the line before started with whitespace. -/
def hasFoldGo : Bool → List Bytes → Bool
  | _, [] => false
  | prevField, l :: ls => (prevField && startsWs l) || hasFoldGo (!startsWs l) ls

def hasFoldB (lines : List Bytes) : Bool :=
  lines.all (fun l => !l.contains bCR) && hasFoldGo false lines

namespace HeadFacts

theorem hasFoldGo_iff : ∀ (ls : List Bytes) (prev : Bool),
    hasFoldGo prev ls = true ↔
      (prev = true ∧ ∃ c post, ls = c :: post ∧ startsWs c = true) ∨
      ∃ pre a c post, ls = pre ++ a :: c :: post ∧ startsWs a = false ∧ startsWs c = true
  | [], prev => by simp [hasFoldGo]
  | l :: ls, prev => by
    simp only [hasFoldGo, Bool.or_eq_true, Bool.and_eq_true, hasFoldGo_iff ls]
    constructor
    · rintro (⟨hp, hl⟩ | ⟨hl, c, post, rfl, hc⟩ | ⟨pre, a, c, post, rfl, ha, hc⟩)
      · exact Or.inl ⟨hp, l, ls, rfl, hl⟩
      · exact Or.inr ⟨[], l, c, post, rfl, by simpa using hl, hc⟩
      · exact Or.inr ⟨l :: pre, a, c, post, rfl, ha, hc⟩
    · rintro (⟨hp, c, post, he, hc⟩ | ⟨pre, a, c, post, he, ha, hc⟩)
      · cases he
        exact Or.inl ⟨hp, hc⟩
      · cases pre with
        | nil =>
          cases he
          exact Or.inr (Or.inl ⟨by simp [ha], c, post, rfl, hc⟩)
        | cons y pre =>
          cases he
          exact Or.inr (Or.inr ⟨pre, a, c, post, rfl, ha, hc⟩)

end HeadFacts

theorem hasFoldB_iff (ch : Choices) (hcr : ch.bareCR = .reject) (fls : List Bytes) :
    hasFoldB fls = true ↔
      ∃ norms, Each2 (NormCR ch) fls norms ∧
        ∃ pre a c post, norms = pre ++ a :: c :: post ∧ startsWs a = false ∧ startsWs c = true := by
  have hall : (fls.all (fun l => !l.contains bCR)) = true ↔ ∀ l ∈ fls, bCR ∉ l := by simp
  simp only [hasFoldB, Bool.and_eq_true, hall, hasFoldGo_iff, each2_normCR_reject hcr]
  constructor
  · rintro ⟨h, ⟨hf, _⟩ | h2⟩
    · cases hf
    · exact ⟨fls, ⟨rfl, h⟩, h2⟩
  · rintro ⟨norms, ⟨rfl, h⟩, h2⟩
    exact ⟨h, Or.inr h2⟩

/-! ## Size limits on the header section (RFC 9110 5.4) -/

/-- A physical field line already over its limit, in the octets after the
start-line: at a line boundary, more than `max` octets with no CR and no LF,
not counting whitespace-led lines before the first field line. -/
def fieldLineTooLongGo (max : Nat) : Nat → Bool → Bytes → Bool
  | 0, _, _ => false
  | fuel + 1, seenField, s =>
    let clean := s.takeWhile (fun x => x != bCR && x != bLF)
    if decide (clean.length > max) && (seenField || !startsWs clean) then true
    else
      match readLine s with
      | .line l rest =>
        if l.isEmpty then false
        else fieldLineTooLongGo max fuel (seenField || (!l.contains bCR && !startsWs l)) rest
      | _ => false

def fieldLineTooLongB (max : Nat) (s : Bytes) : Bool :=
  fieldLineTooLongGo max (s.length + 1) false s

namespace HeadFacts

/-- At a line boundary reached through whole lines, more than `max` octets
with no CR and no LF; `seen` says a field line came before the lines. -/
def TooLongAt (max : Nat) (seen : Bool) (s : Bytes) : Prop :=
  ∃ ls line rest, s = joinLines ls ++ line ++ rest ∧ GoodLines ls ∧ bLF ∉ line ∧ bCR ∉ line ∧
    max < line.length ∧
    (startsWs line = false ∨ seen = true ∨ ∃ l ∈ ls, bCR ∉ l ∧ startsWs l = false)

theorem tooLongGo_succ (max fuel : Nat) (seen : Bool) (s : Bytes) :
    fieldLineTooLongGo max (fuel + 1) seen s =
      if decide ((s.takeWhile (fun x => x != bCR && x != bLF)).length > max) &&
          (seen || !startsWs (s.takeWhile (fun x => x != bCR && x != bLF))) then true
      else
        match readLine s with
        | .line l rest =>
          if l.isEmpty then false
          else fieldLineTooLongGo max fuel (seen || (!l.contains bCR && !startsWs l)) rest
        | _ => false := rfl

theorem takeWhile_clean_append : ∀ (line rest : Bytes), bLF ∉ line → bCR ∉ line →
    (line ++ rest).takeWhile (fun x => x != bCR && x != bLF) =
      line ++ rest.takeWhile (fun x => x != bCR && x != bLF)
  | [], _, _, _ => rfl
  | x :: line, rest, h1, h2 => by
    simp only [List.mem_cons, not_or] at h1 h2
    simp [Ne.symm h1.1, Ne.symm h2.1,
      takeWhile_clean_append line rest h1.2 h2.2]

theorem startsWs_append {a : Bytes} (b : Bytes) (h : a ≠ []) :
    startsWs (a ++ b) = startsWs a := by
  cases a with
  | nil => exact absurd rfl h
  | cons x a => rfl

theorem tooLongGo_iff (max : Nat) : ∀ (fuel : Nat) (seen : Bool) (s : Bytes), s.length < fuel →
    (fieldLineTooLongGo max fuel seen s = true ↔ TooLongAt max seen s)
  | 0, _, _, hf => by simp at hf
  | f + 1, seen, s, hf => by
    rw [tooLongGo_succ]
    have cond : ∀ (n : Nat) (b : Bool), (decide (n > max) && (seen || !b)) = true ↔
        n > max ∧ (seen = true ∨ b = false) := by simp
    constructor
    · intro h
      by_cases hc : (decide ((s.takeWhile (fun x => x != bCR && x != bLF)).length > max) &&
          (seen || !startsWs (s.takeWhile (fun x => x != bCR && x != bLF)))) = true
      · rw [cond] at hc
        refine ⟨[], s.takeWhile (fun x => x != bCR && x != bLF),
          s.dropWhile (fun x => x != bCR && x != bLF), ?_, goodLines_nil, ?_, ?_, hc.1, ?_⟩
        · simp [joinLines_nil, List.takeWhile_append_dropWhile]
        · exact fun hm => absurd (mem_takeWhile_true _ _ _ hm) (by decide)
        · exact fun hm => absurd (mem_takeWhile_true _ _ _ hm) (by decide)
        · exact hc.2.elim (fun h => Or.inr (Or.inl h)) Or.inl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : readLine s with
        | line l r =>
          rw [hr] at h
          obtain ⟨rfl, hl⟩ := readLine_eq_line hr
          by_cases he : l = []
          · subst he; simp at h
          · simp only [List.isEmpty_iff, he, ↓reduceIte] at h
            obtain ⟨ls, line, rest, rfl, hg, h1, h2, h3, h4⟩ :=
              (tooLongGo_iff max f _ r (by
                simp only [List.length_append, List.length_cons] at hf; omega)).mp h
            refine ⟨l :: ls, line, rest, by simp [joinLines_cons],
              goodLines_cons.mpr ⟨⟨he, hl⟩, hg⟩, h1, h2, h3, ?_⟩
            rcases h4 with h4 | h4 | ⟨x, hx, hx'⟩
            · exact Or.inl h4
            · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h4
              rcases h4 with h4 | ⟨h5, h6⟩
              · exact Or.inr (Or.inl h4)
              · exact Or.inr (Or.inr ⟨l, List.mem_cons_self .., by simpa using h5, h6⟩)
            · exact Or.inr (Or.inr ⟨x, List.mem_cons_of_mem _ hx, hx'⟩)
        | unfinished p => rw [hr] at h; cases h
        | bareLF => rw [hr] at h; cases h
    · rintro ⟨ls, line, rest, rfl, hg, h1, h2, h3, h4⟩
      by_cases hc : (decide (((joinLines ls ++ line ++ rest).takeWhile
          (fun x => x != bCR && x != bLF)).length > max) &&
          (seen || !startsWs ((joinLines ls ++ line ++ rest).takeWhile
            (fun x => x != bCR && x != bLF)))) = true
      · simp only [hc, ↓reduceIte]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        cases ls with
        | nil =>
          exfalso
          apply hc
          have hne : line ≠ [] := fun e => by rw [e] at h3; exact Nat.not_lt_zero _ h3
          rw [cond, joinLines_nil, List.nil_append, takeWhile_clean_append line rest h1 h2,
            startsWs_append _ hne, List.length_append]
          refine ⟨by omega, ?_⟩
          rcases h4 with h4 | h4 | ⟨x, hx, _⟩
          · exact Or.inr h4
          · exact Or.inl h4
          · cases hx
        | cons l ls =>
          obtain ⟨⟨hne, hl⟩, hg'⟩ := goodLines_cons.mp hg
          have e : joinLines (l :: ls) ++ line ++ rest =
              l ++ bCR :: bLF :: (joinLines ls ++ line ++ rest) := by simp [joinLines_cons]
          rw [e] at hf ⊢
          rw [readLine_crlf _ hl]
          simp only [List.isEmpty_iff, hne, ↓reduceIte]
          refine (tooLongGo_iff max f _ _ (by
            simp only [List.length_append, List.length_cons] at hf ⊢; omega)).mpr
            ⟨ls, line, rest, rfl, hg', h1, h2, h3, ?_⟩
          rcases h4 with h4 | h4 | ⟨x, hx, hx'⟩
          · exact Or.inl h4
          · exact Or.inr (Or.inl (by simp [h4]))
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inr (Or.inl (by
                simp [hx'.1, hx'.2]))
            · exact Or.inr (Or.inr ⟨x, hx, hx'⟩)

theorem tooLongAt_iff (ch : Choices) (hlf : ch.lfAlone = false) (hcr : ch.bareCR = .reject)
    (max : Nat) (s : Bytes) : TooLongAt max false s ↔ FieldLineTooLong ch max s := by
  constructor
  · rintro ⟨ls, line, rest, rfl, hg, h1, h2, h3, h4⟩
    have hl : line.getLast? ≠ some bCR := fun h => by
      obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp h
      exact h2 (by simp)
    refine ⟨joinLines ls, ls, line, rest, line, rfl, lines_joinLines ch _ hg, h1, ?_, ?_, ?_⟩
    · simp only [hl, ↓reduceIte]
      exact (normCR_reject hcr _ _).mpr ⟨h2, rfl⟩
    · rcases h4 with h4 | h4 | ⟨x, hx, hx'⟩
      · exact Or.inl h4
      · cases h4
      · exact Or.inr ⟨x, hx, x, (normCR_reject hcr _ _).mpr ⟨hx'.1, rfl⟩, hx'.2⟩
    · simp only [hl, ↓reduceIte]
      exact h3
  · rintro ⟨before, lines, line, rest, norm, rfl, hL, h1, hN, hd, hlen⟩
    obtain ⟨rfl, hg⟩ := lines_strict hlf hL
    obtain ⟨hN1, rfl⟩ := (normCR_reject hcr _ _).mp hN
    have hd' : ∀ line' : Bytes, (startsWs line' = false ∨
        ∃ l ∈ lines, ∃ n, NormCR ch l n ∧ startsWs n = false) →
        (startsWs line' = false ∨ false = true ∨ ∃ l ∈ lines, bCR ∉ l ∧ startsWs l = false) := by
      rintro line' (h | ⟨l, hl, n, hn, hs⟩)
      · exact Or.inl h
      · obtain ⟨hn1, rfl⟩ := (normCR_reject hcr _ _).mp hn
        exact Or.inr (Or.inr ⟨_, hl, hn1, hs⟩)
    by_cases hc : line.getLast? = some bCR
    · obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp hc
      simp only [hc, ↓reduceIte, List.dropLast_concat] at hN1 hlen hd
      simp only [List.mem_append, not_or] at h1
      exact ⟨lines, q, bCR :: rest, by simp, hg, h1.1, hN1, by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega, hd' _ hd⟩
    · simp only [hc, ↓reduceIte] at hN1 hlen hd
      exact ⟨lines, line, rest, rfl, hg, h1, hN1, by omega, hd' _ hd⟩

end HeadFacts

theorem fieldLineTooLongB_iff (ch : Choices) (hlf : ch.lfAlone = false)
    (hcr : ch.bareCR = .reject) (max : Nat) (s : Bytes) :
    fieldLineTooLongB max s = true ↔ FieldLineTooLong ch max s := by
  unfold fieldLineTooLongB
  rw [tooLongGo_iff max _ false s (Nat.lt_succ_self _)]
  exact tooLongAt_iff ch hlf hcr max s

namespace HeadFacts

theorem fieldLineTooLongB_append (max : Nat) (s more : Bytes)
    (h : fieldLineTooLongB max s = true) : fieldLineTooLongB max (s ++ more) = true := by
  unfold fieldLineTooLongB at h ⊢
  rw [tooLongGo_iff max _ false _ (Nat.lt_succ_self _)] at h ⊢
  obtain ⟨ls, line, rest, rfl, hg, h1, h2, h3, h4⟩ := h
  exact ⟨ls, line, rest ++ more, by simp, hg, h1, h2, h3, h4⟩

theorem fieldLineTooLongB_nil (max : Nat) : fieldLineTooLongB max [] = false := by
  cases hb : fieldLineTooLongB max [] with
  | false => rfl
  | true =>
    unfold fieldLineTooLongB at hb
    rw [tooLongGo_iff max _ false _ (Nat.lt_succ_self _)] at hb
    obtain ⟨ls, line, rest, he, _, _, _, h3, _⟩ := hb
    have : line = [] := by
      have := congrArg List.length he
      simp only [List.length_append, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [this] at h3
    exact absurd h3 (Nat.not_lt_zero _)

end HeadFacts

/-- The header section, or one field line of it, is over the server's limits. -/
def headerTooLargeB (lim : Limits) (ch : Choices) (input : Bytes) : Bool :=
  let hfb := headFieldBytes ch input
  let sectionLen :=
    match headOf ch true input with
    | .complete _ _ rest => hfb.length - rest.length
    | _ => hfb.length
  decide (sectionLen > lim.maxHeader) || fieldLineTooLongB lim.maxFieldLine hfb

namespace HeadFacts

/-! ### The octets after the start-line -/

theorem headFieldBytes_eq (ch : Choices) (input : Bytes) :
    headFieldBytes ch input =
      ((dropEmptyLines ch ch.emptyLinesBeforeRequest input).dropWhile (· != bLF)).drop 1 := rfl

theorem headOf_server (ch : Choices) (input : Bytes) :
    headOf ch true input = scanHead (dropEmptyLines ch ch.emptyLinesBeforeRequest input) := rfl

theorem afterLF_crlf {st : Bytes} (X : Bytes) (h : bLF ∉ st) :
    ((st ++ bCR :: bLF :: X).dropWhile (· != bLF)).drop 1 = X := by
  have h' : bLF ∉ st ++ [bCR] := by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨h, by decide⟩
  have := dropWhile_neLF_append X h'
  rw [List.append_assoc] at this
  rw [List.singleton_append] at this
  rw [this]; rfl

theorem afterLF_noLF {D : Bytes} (h : bLF ∉ D) : ((D.dropWhile (· != bLF)).drop 1) = [] := by
  rw [dropWhile_neLF_of_not_mem h]; rfl

theorem afterLF_append {D : Bytes} (m : Bytes) (h : bLF ∈ D) :
    (((D ++ m).dropWhile (· != bLF)).drop 1) = ((D.dropWhile (· != bLF)).drop 1) ++ m := by
  rcases split_LF D with hn | ⟨p, r, rfl, hp⟩
  · exact absurd h hn
  · rw [List.append_assoc, List.cons_append, dropWhile_neLF_append _ hp,
      dropWhile_neLF_append _ hp]
    rfl

/-- The length of the header section received so far: up to the end of the
head when it is complete. -/
def headSectionLen (ch : Choices) (input : Bytes) : Nat :=
  match headOf ch true input with
  | .complete _ _ rest => (headFieldBytes ch input).length - rest.length
  | _ => (headFieldBytes ch input).length

theorem headerTooLargeB_eq (lim : Limits) (ch : Choices) (input : Bytes) :
    headerTooLargeB lim ch input =
      (decide (headSectionLen ch input > lim.maxHeader) ||
        fieldLineTooLongB lim.maxFieldLine (headFieldBytes ch input)) := rfl

theorem headSectionLen_complete {ch : Choices} {input st : Bytes} {fls : List Bytes}
    {rest : Bytes} (h : headOf ch true input = .complete st fls rest) :
    headSectionLen ch input = (headFieldBytes ch input).length - rest.length := by
  unfold headSectionLen; rw [h]

theorem headSectionLen_incomplete {ch : Choices} {input : Bytes}
    (h : ∀ st fls rest, headOf ch true input ≠ .complete st fls rest) :
    headSectionLen ch input = (headFieldBytes ch input).length := by
  unfold headSectionLen
  cases hsc : headOf ch true input with
  | complete a b c => exact absurd hsc (h a b c)
  | inFields _ _ _ => rfl
  | inStart _ => rfl
  | bareLF => rfl

/-- The spec's received field-section prefix has the length the scanner counts. -/
theorem headPart_length_iff (ch : Choices) (hlf : ch.lfAlone = false) (m : Nat) (input : Bytes) :
    (∃ h, headPart ch input h ∧ h.length > m) ↔ headSectionLen ch input > m := by
  by_cases hex : ∃ st fls rest, headOf ch true input = .complete st fls rest
  · obtain ⟨st, fls, rest, hsc⟩ := hex
    have hs := (headOf_complete_iff ch hlf true _ _ _ _).mp hsc
    rw [headSectionLen_complete hsc]
    constructor
    · rintro ⟨h, hp, hlen⟩
      rcases hp with ⟨st', fls', rest', hs', rfl⟩ | ⟨hno, _⟩
      · have := (headOf_complete_iff ch hlf true _ _ _ _).mpr hs'
        rw [hsc] at this
        cases this
        simp only [List.length_take] at hlen
        omega
      · exact absurd ⟨st, fls, rest, hs⟩ hno
    · intro hlen
      exact ⟨_, Or.inl ⟨st, fls, rest, hs, rfl⟩, by simp only [List.length_take]; omega⟩
  · have hno : ¬ ∃ start fls rest, HeadSplitAny ch true input start fls rest := by
      rintro ⟨a, b, c, hs⟩
      exact hex ⟨a, b, c, (headOf_complete_iff ch hlf true _ _ _ _).mpr hs⟩
    rw [headSectionLen_incomplete (fun a b c h => hex ⟨a, b, c, h⟩)]
    constructor
    · rintro ⟨h, hp, hlen⟩
      rcases hp with ⟨a, b, c, hs, _⟩ | ⟨_, rfl⟩
      · exact absurd ⟨a, b, c, hs⟩ hno
      · exact hlen
    · intro hlen
      exact ⟨_, Or.inr ⟨hno, rfl⟩, hlen⟩

theorem unfold_false {kept logical : List Bytes} (h : Unfold false kept logical) :
    logical = kept ∧ ∀ l ∈ kept, startsWs l = false := by
  induction h with
  | nil => exact ⟨rfl, by simp⟩
  | @line l conts rest logical ks hl _ _ hfold _ _ _ ih =>
    rcases hfold with hfold | rfl
    · cases hfold
    · obtain ⟨rfl, hall⟩ := ih
      refine ⟨by simp [joinFold_nil], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hl
      · exact hall x (by simpa using hx)

/-- A strict server's complete field section with a line over the limit already
has a physical line over the limit. -/
theorem strict_section_tooLong (ch : Choices) (hlf : ch.lfAlone = false)
    (hcr : ch.bareCR = .reject) (hws : ch.wsAfterStartLine = .reject)
    (hfold : ch.obsFold = .reject) (max : Nat) (input start : Bytes) (fls : List Bytes)
    (rest : Bytes) (hs : HeadSplitAny ch true input start fls rest) (kept logical : List Bytes)
    (fs : List Field) (hdec : RecvFieldSectionL ch true ch.foldAllowed fls kept logical fs)
    (hno : ¬ FieldLinesWithin max kept logical) :
    FieldLineTooLong ch max (headFieldBytes ch input) := by
  obtain ⟨norms, hn, hdrop, hunf, _⟩ := hdec
  obtain ⟨rfl, hnocr⟩ := (each2_normCR_reject hcr).mp hn
  simp only [↓reduceIte] at hdrop
  obtain ⟨pre, hpre, _, _, hign⟩ := hdrop
  have hpre0 : pre = [] := by
    rcases hign with h | h
    · rw [hws] at h; cases h
    · exact h
  subst hpre0
  rw [List.nil_append] at hpre
  subst hpre
  have hfa : ch.foldAllowed = false := by simp [Choices.foldAllowed, hfold]
  rw [hfa] at hunf
  obtain ⟨rfl, hstart⟩ := unfold_false hunf
  have hlong : ∃ l ∈ logical, max < l.length := by
    apply Classical.byContradiction
    intro hc
    apply hno
    intro l hl
    have hl' : l ∈ logical := by simpa using hl
    exact Nat.le_of_not_lt (fun h => hc ⟨l, hl', h⟩)
  obtain ⟨l, hl, hlen⟩ := hlong
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hl
  have hsc := (headOf_complete_iff ch hlf true _ _ _ _).mpr hs
  rw [headOf_server] at hsc
  obtain ⟨hst, hg, hD⟩ := (scanHead_complete_iff _ _ _ _).mp hsc
  rw [headFieldBytes_eq, hD, afterLF_crlf _ hst]
  obtain ⟨hgpre, hgl⟩ := goodLines_append.mp hg
  obtain ⟨⟨_, hllf⟩, _⟩ := goodLines_cons.mp hgl
  have hlcr : bCR ∉ l := hnocr l hl
  have hlast : l.getLast? ≠ some bCR := fun h => by
    obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp h
    exact hlcr (by simp)
  refine ⟨joinLines pre, pre, l, bCR :: bLF :: (joinLines post ++ bCR :: bLF :: rest), l, ?_,
    lines_joinLines ch _ hgpre, hllf, ?_, Or.inl (hstart l hl), ?_⟩
  · simp [joinLines_append, joinLines_cons]
  · simp only [hlast, ↓reduceIte]
    exact (normCR_reject hcr _ _).mpr ⟨hlcr, rfl⟩
  · simp only [hlast, ↓reduceIte]
    exact hlen

end HeadFacts

-- The proof does not need `hnul` or `hctl`.
set_option linter.unusedVariables false in
/-- For a strict server (no obs-fold, no whitespace-led lines dropped) the
function is the spec's condition. -/
theorem headerTooLargeB_iff (lim : Limits) (ch : Choices) (hlf : ch.lfAlone = false)
    (hcr : ch.bareCR = .reject) (hws : ch.wsAfterStartLine = .reject)
    (hfold : ch.obsFold = .reject) (hnul : ch.nul = .reject) (hctl : ch.otherCtl = .reject)
    (input : Bytes) :
    headerTooLargeB lim ch input = true ↔ headerTooLargeAt lim ch input := by
  rw [headerTooLargeB_eq, Bool.or_eq_true, decide_eq_true_eq, fieldLineTooLongB_iff ch hlf hcr]
  unfold headerTooLargeAt
  rw [headPart_length_iff ch hlf]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rintro (h | h | ⟨st, fls, rest, hs, ⟨kept, logical, fs, hdec⟩, hall⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (strict_section_tooLong ch hlf hcr hws hfold _ input st fls rest hs kept
        logical fs hdec (hall kept logical fs hdec))

namespace HeadFacts

theorem headSectionLen_le (ch : Choices) (input : Bytes) :
    headSectionLen ch input ≤ (headFieldBytes ch input).length := by
  unfold headSectionLen
  cases headOf ch true input with
  | complete _ _ rest => exact Nat.sub_le _ _
  | inFields _ _ _ => exact Nat.le_refl _
  | inStart _ => exact Nat.le_refl _
  | bareLF => exact Nat.le_refl _

/-- More octets do not shorten the header section counted so far. -/
theorem headSectionLen_append (ch : Choices) (input more : Bytes)
    (hD : dropEmptyLines ch ch.emptyLinesBeforeRequest (input ++ more) =
      dropEmptyLines ch ch.emptyLinesBeforeRequest input ++ more)
    (hfb : headFieldBytes ch (input ++ more) = headFieldBytes ch input ++ more) :
    headSectionLen ch input ≤ headSectionLen ch (input ++ more) := by
  by_cases hex : ∃ st fls rest, headOf ch true input = .complete st fls rest
  · obtain ⟨st, fls, rest, hsc⟩ := hex
    rw [headSectionLen_complete hsc,
      headSectionLen_complete (headOf_complete_append ch true input more st fls rest hsc), hfb]
    simp only [List.length_append]
    omega
  · rw [headSectionLen_incomplete (fun a b c h => hex ⟨a, b, c, h⟩)]
    by_cases hex' : ∃ st fls rest, headOf ch true (input ++ more) = .complete st fls rest
    · obtain ⟨st, fls, rest, hsc⟩ := hex'
      rw [headSectionLen_complete hsc, hfb]
      rw [headOf_server, hD] at hsc
      obtain ⟨hst, hg, hE⟩ := (scanHead_complete_iff _ _ _ _).mp hsc
      have hE' : dropEmptyLines ch ch.emptyLinesBeforeRequest input ++ more =
          (st ++ bCR :: bLF :: (joinLines fls ++ [bCR, bLF])) ++ rest := by
        rw [hE]; simp
      rcases List.append_eq_append_iff.mp hE' with ⟨a', _, hm⟩ | ⟨c', hc, _⟩
      · have := congrArg List.length hm
        simp only [List.length_append] at this ⊢
        omega
      · exfalso
        refine hex ⟨st, fls, c', ?_⟩
        rw [headOf_server]
        exact (scanHead_complete_iff _ _ _ _).mpr ⟨hst, hg, by rw [hc]; simp⟩
    · rw [headSectionLen_incomplete (fun a b c h => hex' ⟨a, b, c, h⟩), hfb]
      simp only [List.length_append]
      omega

end HeadFacts

/-- The limits are passed for good: more octets do not bring the head back
within them. -/
theorem headerTooLargeB_append (lim : Limits) (ch : Choices) (input more : Bytes)
    (h : headerTooLargeB lim ch input = true) : headerTooLargeB lim ch (input ++ more) = true := by
  rw [headerTooLargeB_eq, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  by_cases hm : bLF ∈ dropEmptyLines ch ch.emptyLinesBeforeRequest input
  · have hD := dropEmptyLines_append ch _ input more (mem_LF_shape more hm)
    have hfb : headFieldBytes ch (input ++ more) = headFieldBytes ch input ++ more := by
      rw [headFieldBytes_eq, headFieldBytes_eq, hD, afterLF_append _ hm]
    rcases h with h | h
    · exact Or.inl (Nat.lt_of_lt_of_le h (headSectionLen_append ch input more hD hfb))
    · exact Or.inr (by rw [hfb]; exact fieldLineTooLongB_append _ _ _ h)
  · exfalso
    have hfb : headFieldBytes ch input = [] := by rw [headFieldBytes_eq, afterLF_noLF hm]
    have hle := headSectionLen_le ch input
    rw [hfb] at hle h
    rw [fieldLineTooLongB_nil] at h
    rcases h with h | h
    · simp only [List.length_nil] at hle; omega
    · cases h

end Http1Spec.Ref
