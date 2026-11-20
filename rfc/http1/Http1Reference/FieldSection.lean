import Http1Reference.FieldValue
import Http1Reference.Head

/-!
# Field sections (RFC 9112 2.2, 5, 5.2; RFC 9110 5.5)

A header or trailer section from its raw lines, for the two recipients of the
strict profile. Both reject a bare CR, a line that starts with whitespace right
after the start-line, NUL and other control characters. A server also rejects
obs-fold; a user agent replaces each obs-fold with one SP (it must replace,
RFC 9112 5.2).
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-- One line of a section with no obs-fold: no CR, no leading whitespace, and a
field line. -/
def parsePlainLine (l : Bytes) : Option Field :=
  if l.contains bCR || startsWs l then none else parseFieldLine l

/-- A field section with no obs-fold allowed: every line is a field line. -/
def parseFieldsStrict : List Bytes → Option (List Field)
  | [] => some []
  | l :: ls =>
    match parsePlainLine l with
    | none => none
    | some f => (parseFieldsStrict ls).map (f :: ·)

/-- The profile of choices both recipients share for field sections. -/
structure StrictLines (ch : Choices) : Prop where
  lf : ch.lfAlone = false
  cr : ch.bareCR = .reject
  ws : ch.wsAfterStartLine = .reject
  nul : ch.nul = .reject
  ctl : ch.otherCtl = .reject

/-- Each line parsed as a field line, in order: what is left of a section once
its logical lines are known. -/
def parseFieldLines : List Bytes → Option (List Field)
  | [] => some []
  | l :: ls =>
    match parseFieldLine l with
    | none => none
    | some f => (parseFieldLines ls).map (f :: ·)

/-! ## Lines related one by one -/

theorem each2_imp {α β : Type} {r s : α → β → Prop} (h : ∀ a b, r a b → s a b) {as : List α}
    {bs : List β} (e : Each2 r as bs) : Each2 s as bs := by
  induction e with
  | nil => exact Each2.nil
  | cons h1 _ ih => exact Each2.cons (h _ _ h1) ih

theorem each2_mem {α β : Type} {r : α → β → Prop} {as : List α} {bs : List β}
    (e : Each2 r as bs) : ∀ b ∈ bs, ∃ a, r a b := by
  induction e with
  | nil =>
    intro b hb
    cases hb
  | cons h1 _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, h1⟩
    · exact ih b hb

theorem parseFieldLines_iff (ls : List Bytes) (fs : List Field) :
    parseFieldLines ls = some fs ↔ Each2 (fun l f => parseFieldLine l = some f) ls fs := by
  induction ls generalizing fs with
  | nil =>
    constructor
    · intro h
      cases h
      exact Each2.nil
    · intro h
      cases h
      rfl
  | cons l ls ih =>
    constructor
    · intro h
      simp only [parseFieldLines] at h
      split at h
      · cases h
      · rename_i f hl
        cases hr : parseFieldLines ls with
        | none =>
          rw [hr] at h
          cases h
        | some fs' =>
          rw [hr] at h
          cases h
          exact Each2.cons hl ((ih fs').mp hr)
    · intro h
      cases h with
      | cons h1 h2 =>
        simp only [parseFieldLines, h1, (ih _).mpr h2]
        rfl

/-- A section with no obs-fold allowed: no line holds a CR or starts with
whitespace, and each is a field line. -/
theorem parseFieldsStrict_lines (fls : List Bytes) (fs : List Field) :
    parseFieldsStrict fls = some fs ↔
      (∀ l ∈ fls, l.contains bCR = false ∧ startsWs l = false) ∧
        parseFieldLines fls = some fs := by
  induction fls generalizing fs with
  | nil =>
    constructor
    · intro h
      exact ⟨(fun _ hl => nomatch hl), h⟩
    · intro h
      exact h.2
  | cons l ls ih =>
    have hpl : parsePlainLine l =
        if l.contains bCR = false ∧ startsWs l = false then parseFieldLine l else none := by
      unfold parsePlainLine
      cases l.contains bCR <;> cases startsWs l <;> rfl
    simp only [parseFieldsStrict, parseFieldLines, hpl]
    by_cases hc : l.contains bCR = false ∧ startsWs l = false
    · rw [ite_eq_left hc]
      cases parseFieldLine l with
      | none =>
        constructor
        · intro h
          cases h
        · intro h
          cases h.2
      | some f =>
        cases hr : parseFieldsStrict ls with
        | none =>
          constructor
          · intro h
            cases h
          · rintro ⟨hall, h⟩
            cases hj : parseFieldLines ls with
            | none =>
              rw [hj] at h
              cases h
            | some fs' =>
              have := (ih fs').mpr ⟨fun x hx => hall x (List.mem_cons_of_mem _ hx), hj⟩
              rw [hr] at this
              cases this
        | some fs' =>
          obtain ⟨hall, hj⟩ := (ih fs').mp hr
          rw [hj]
          constructor
          · intro h
            refine ⟨?_, h⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hc
            · exact hall x hx
          · intro h
            exact h.2
    · rw [ite_eq_right hc]
      constructor
      · intro h
        cases h
      · intro h
        exact absurd (h.1 l (List.mem_cons_self ..)) hc

/-! ## The spec's section for a recipient of the strict profile -/

theorem each2_normCR_reject {ch : Choices} (hcr : ch.bareCR = .reject) {raws norms : List Bytes} :
    Each2 (NormCR ch) raws norms ↔ norms = raws ∧ ∀ l ∈ raws, l.contains bCR = false := by
  constructor
  · intro e
    induction e with
    | nil => exact ⟨rfl, (fun _ hl => nomatch hl)⟩
    | cons h1 _ ih =>
      simp only [NormCR, hcr] at h1
      obtain ⟨hno, rfl⟩ := h1
      obtain ⟨rfl, hall⟩ := ih
      refine ⟨rfl, ?_⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · simpa using hno
      · exact hall l hl
  · rintro ⟨rfl, hall⟩
    induction norms with
    | nil => exact Each2.nil
    | cons l ls ih =>
      refine Each2.cons ?_ (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)))
      unfold NormCR
      rw [hcr]
      exact ⟨by simpa using hall l (List.mem_cons_self ..), rfl⟩

theorem dropLeadingWs_reject {ch : Choices} (hws : ch.wsAfterStartLine = .reject)
    (ls kept : List Bytes) :
    DropLeadingWs ch ls kept ↔ kept = ls ∧ ∀ r, ls.head? = some r → startsWs r = false := by
  constructor
  · rintro ⟨pre, rfl, _, hh, hi | rfl⟩
    · rw [hws] at hi
      cases hi
    · exact ⟨rfl, hh⟩
  · rintro ⟨rfl, hh⟩
    exact ⟨[], rfl, rfl, hh, Or.inr rfl⟩

/-- The first physical line of a field line does not start with whitespace. -/
theorem unfold_head {fold : Bool} {kept logical : List Bytes} (h : Unfold fold kept logical) :
    ∀ r, kept.head? = some r → startsWs r = false := by
  cases h with
  | nil =>
    intro r hr
    cases hr
  | line hl =>
    intro r hr
    cases hr
    exact hl

theorem each2_recvFieldLine (ch : Choices) (h : StrictLines ch) (ls : List Bytes)
    (fs : List Field) : Each2 (RecvFieldLine ch) ls fs ↔ parseFieldLines ls = some fs := by
  rw [parseFieldLines_iff]
  exact ⟨each2_imp (fun l f => (parseFieldLine_iff ch h.nul h.ctl l f).mp),
    each2_imp (fun l f => (parseFieldLine_iff ch h.nul h.ctl l f).mpr)⟩

/-- For a recipient of the strict profile the physical lines are the raw lines,
none holds a CR, and the logical lines are field lines. -/
theorem recvFieldSectionL_lines (ch : Choices) (h : StrictLines ch) (afterStart fold : Bool)
    (fls kept logical : List Bytes) (fs : List Field) :
    RecvFieldSectionL ch afterStart fold fls kept logical fs ↔
      kept = fls ∧ (∀ l ∈ fls, l.contains bCR = false) ∧ Unfold fold fls logical ∧
        parseFieldLines logical = some fs := by
  constructor
  · rintro ⟨norms, hn, hk, hu, hf⟩
    obtain ⟨rfl, hcr⟩ := (each2_normCR_reject h.cr).mp hn
    have hk' : kept = norms := by
      cases afterStart
      · simpa using hk
      · exact ((dropLeadingWs_reject h.ws _ _).mp (by simpa using hk)).1
    subst hk'
    exact ⟨rfl, hcr, hu, (each2_recvFieldLine ch h _ _).mp hf⟩
  · rintro ⟨rfl, hcr, hu, hf⟩
    refine ⟨kept, (each2_normCR_reject h.cr).mpr ⟨rfl, hcr⟩, ?_, hu,
      (each2_recvFieldLine ch h _ _).mpr hf⟩
    split
    · exact (dropLeadingWs_reject h.ws _ _).mpr ⟨rfl, unfold_head hu⟩
    · rfl

theorem recvFieldSection_lines (ch : Choices) (h : StrictLines ch) (afterStart fold : Bool)
    (fls : List Bytes) (fs : List Field) :
    RecvFieldSection ch afterStart fold fls fs ↔
      (∀ l ∈ fls, l.contains bCR = false) ∧
        ∃ logical, Unfold fold fls logical ∧ parseFieldLines logical = some fs := by
  constructor
  · rintro ⟨norms, kept, logical, h1, h2, h3, h4⟩
    obtain ⟨rfl, hcr, hu, hf⟩ :=
      (recvFieldSectionL_lines ch h afterStart fold fls kept logical fs).mp ⟨norms, h1, h2, h3, h4⟩
    exact ⟨hcr, logical, hu, hf⟩
  · rintro ⟨hcr, logical, hu, hf⟩
    obtain ⟨norms, h1, h2, h3, h4⟩ :=
      (recvFieldSectionL_lines ch h afterStart fold fls fls logical fs).mpr ⟨rfl, hcr, hu, hf⟩
    exact ⟨norms, fls, logical, h1, h2, h3, h4⟩

/-- With no obs-fold allowed the logical lines are the physical lines, and none
starts with whitespace. -/
theorem unfold_false_iff (kept logical : List Bytes) :
    Unfold false kept logical ↔ logical = kept ∧ ∀ l ∈ kept, startsWs l = false := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨rfl, (fun _ hl => nomatch hl)⟩
    | @line l conts rest logical ks hl hc hr hf hk hks hu ih =>
      rcases hf with hf | rfl
      · cases hf
      · cases ks with
        | cons k ks => cases hk
        | nil =>
          obtain ⟨rfl, hall⟩ := ih
          refine ⟨rfl, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hl
          · exact hall x hx
  · rintro ⟨rfl, hall⟩
    induction logical with
    | nil => exact Unfold.nil
    | cons l ls ih =>
      refine Unfold.line (conts := []) (ks := []) (hall l (List.mem_cons_self ..)) rfl ?_
        (Or.inr rfl) rfl rfl (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)))
      intro r hr
      exact hall r (List.mem_cons_of_mem _ (List.mem_of_head? hr))

/-- With no obs-fold allowed, the spec's field section is this function, for a
header section and for a trailer section alike; the physical and the logical
lines are the raw lines. -/
theorem parseFieldsStrict_iff (ch : Choices) (h : StrictLines ch) (afterStart : Bool)
    (fls kept logical : List Bytes) (fs : List Field) :
    RecvFieldSectionL ch afterStart false fls kept logical fs ↔
      kept = fls ∧ logical = fls ∧ parseFieldsStrict fls = some fs := by
  rw [recvFieldSectionL_lines ch h, unfold_false_iff, parseFieldsStrict_lines]
  constructor
  · rintro ⟨rfl, hcr, ⟨rfl, hws⟩, hf⟩
    exact ⟨rfl, rfl, fun l hl => ⟨hcr l hl, hws l hl⟩, hf⟩
  · rintro ⟨rfl, rfl, hall, hf⟩
    exact ⟨rfl, fun l hl => (hall l hl).1, ⟨rfl, fun l hl => (hall l hl).2⟩, hf⟩

theorem recvFieldSection_strict_iff (ch : Choices) (h : StrictLines ch) (afterStart : Bool)
    (fls : List Bytes) (fs : List Field) :
    RecvFieldSection ch afterStart false fls fs ↔ parseFieldsStrict fls = some fs := by
  constructor
  · rintro ⟨norms, kept, logical, h1, h2, h3, h4⟩
    exact ((parseFieldsStrict_iff ch h afterStart fls kept logical fs).mp ⟨norms, h1, h2, h3, h4⟩).2.2
  · intro hp
    obtain ⟨norms, h1, h2, h3, h4⟩ :=
      (parseFieldsStrict_iff ch h afterStart fls fls fls fs).mpr ⟨rfl, rfl, hp⟩
    exact ⟨norms, fls, fls, h1, h2, h3, h4⟩

/-- Join each line that starts with whitespace onto the line before it with one
SP in place of the obs-fold. The logical line being built is `acc ++ cur`:
`acc` is what earlier folds joined, SP included, and `cur` the last physical
line, whose closing whitespace the next fold takes. One pass. -/
def unfoldGo (acc cur : Bytes) : List Bytes → List Bytes
  | [] => [acc ++ cur]
  | l :: ls =>
    if startsWs l then unfoldGo (acc ++ dropWsRight cur ++ [bSP]) (dropWsLeft l) ls
    else (acc ++ cur) :: unfoldGo [] l ls

/-- The logical lines of a section whose obs-folds are replaced. -/
def unfoldLines : List Bytes → List Bytes
  | [] => []
  | l :: ls => unfoldGo [] l ls

/-- A field section with each obs-fold replaced by one SP. The first line may
not start with whitespace: there is no field line before it to continue. -/
def parseFieldsFold (fls : List Bytes) : Option (List Field) :=
  if fls.any (fun l => l.contains bCR) then none
  else
    match fls with
    | [] => some []
    | l :: _ => if startsWs l then none else parseFieldsStrictJoined (unfoldLines fls)
where
  parseFieldsStrictJoined : List Bytes → Option (List Field)
    | [] => some []
    | l :: ls =>
      match parseFieldLine l with
      | none => none
      | some f => (parseFieldsStrictJoined ls).map (f :: ·)

theorem parseFieldsStrictJoined_eq : ∀ ls : List Bytes,
    parseFieldsFold.parseFieldsStrictJoined ls = parseFieldLines ls
  | [] => rfl
  | l :: ls => by
    simp only [parseFieldsFold.parseFieldsStrictJoined, parseFieldLines,
      parseFieldsStrictJoined_eq ls]

/-- The function accepts when no line holds a CR, the first line does not start
with whitespace, and the joined lines are field lines. -/
theorem parseFieldsFold_lines (fls : List Bytes) (fs : List Field) :
    parseFieldsFold fls = some fs ↔
      (∀ l ∈ fls, l.contains bCR = false) ∧ (∀ r, fls.head? = some r → startsWs r = false) ∧
        parseFieldLines (unfoldLines fls) = some fs := by
  unfold parseFieldsFold
  simp only [parseFieldsStrictJoined_eq]
  cases hany : fls.any (fun l => l.contains bCR) with
  | true =>
    obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp hany
    constructor
    · intro h
      cases h
    · rintro ⟨h, _⟩
      rw [h l hl] at hc
      cases hc
  | false =>
    have hall : ∀ l ∈ fls, l.contains bCR = false := by
      intro l hl
      cases hc : l.contains bCR with
      | false => rfl
      | true =>
        have : fls.any (fun l => l.contains bCR) = true := List.any_eq_true.mpr ⟨l, hl, hc⟩
        rw [hany] at this
        cases this
    cases fls with
    | nil =>
      constructor
      · intro h
        exact ⟨hall, (fun _ hr => nomatch hr), h⟩
      · intro h
        exact h.2.2
    | cons l ls =>
      cases hw : startsWs l with
      | true =>
        constructor
        · intro h
          simp [hw] at h
        · intro h
          have := h.2.1 l rfl
          rw [hw] at this
          cases this
      | false =>
        constructor
        · intro h
          refine ⟨hall, ?_, by simpa [hw] using h⟩
          intro r hr
          cases hr
          exact hw
        · intro h
          simpa [hw] using h.2.2

/-! ## The function's joined lines are an unfolding of the spec -/

theorem dropWhile_head? {α : Type} (p : α → Bool) (l : List α) :
    ∀ r, (l.dropWhile p).head? = some r → p r = false := by
  intro r hr
  cases hd : l.dropWhile p with
  | nil =>
    rw [hd] at hr
    cases hr
  | cons x t =>
    rw [hd] at hr
    cases hr
    exact dropWhile_head p l _ _ hd

theorem replicate_one_all (n : Nat) : (List.replicate n 1).all (· ≥ 1) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ]

/-- The pass joins the lines that start with whitespace onto the current line,
one SP for each obs-fold, and starts again at the next line that does not. -/
theorem unfoldGo_append : ∀ (conts : List Bytes) (acc cur : Bytes) (rest : List Bytes),
    conts.all startsWs = true → (∀ r, rest.head? = some r → startsWs r = false) →
      unfoldGo acc cur (conts ++ rest) =
        joinFoldAcc acc cur conts (List.replicate conts.length 1) :: unfoldLines rest
  | [], _, _, [], _, _ => rfl
  | [], acc, cur, r :: rs, _, hr => by
    show (if startsWs r = true then _ else (acc ++ cur) :: unfoldGo [] r rs) =
      (acc ++ cur) :: unfoldGo [] r rs
    rw [ite_eq_right (by rw [hr r rfl]; exact Bool.false_ne_true)]
  | c :: cs, acc, cur, rest, hc, hr => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    show (if startsWs c = true then
        unfoldGo (acc ++ dropWsRight cur ++ [bSP]) (dropWsLeft c) (cs ++ rest)
      else _) = joinFoldAcc (acc ++ dropWsRight cur ++ List.replicate 1 bSP) (dropWsLeft c) cs
        (List.replicate cs.length 1) :: unfoldLines rest
    rw [ite_eq_left hc.1]
    exact unfoldGo_append cs _ _ rest hc.2 hr

/-- The joined lines are an unfolding the spec allows. -/
theorem unfold_unfoldLines : ∀ (n : Nat) (ls : List Bytes), ls.length ≤ n →
    (∀ r, ls.head? = some r → startsWs r = false) → Unfold true ls (unfoldLines ls)
  | _, [], _, _ => Unfold.nil
  | 0, _ :: _, hn, _ => by simp at hn
  | n + 1, l :: ls, hn, hh => by
    have hs := List.takeWhile_append_dropWhile (p := startsWs) (l := ls)
    have hd := dropWhile_head? startsWs ls
    have hlen := dropWhile_length_le startsWs ls
    have e := unfoldGo_append (ls.takeWhile startsWs) [] l (ls.dropWhile startsWs)
      (takeWhile_all startsWs ls) hd
    have hu := Unfold.line (allowFold := true) (l := l) (conts := ls.takeWhile startsWs)
      (rest := ls.dropWhile startsWs) (ks := List.replicate (ls.takeWhile startsWs).length 1)
      (hh l rfl) (takeWhile_all startsWs ls) hd (Or.inl rfl) List.length_replicate
      (replicate_one_all _)
      (unfold_unfoldLines n _ (by simp only [List.length_cons] at hn; omega) hd)
    rw [hs] at e hu
    show Unfold true (l :: ls) (unfoldGo [] l ls)
    rw [e]
    exact hu

/-- No line starts with whitespace: there is nothing to join. -/
theorem unfoldGo_plain : ∀ (ls : List Bytes) (cur : Bytes), (∀ l ∈ ls, startsWs l = false) →
    unfoldGo [] cur ls = cur :: ls
  | [], _, _ => rfl
  | l :: ls, cur, h => by
    show (if startsWs l = true then _ else ([] ++ cur) :: unfoldGo [] l ls) = cur :: l :: ls
    rw [ite_eq_right (by rw [h l (List.mem_cons_self ..)]; exact Bool.false_ne_true),
      unfoldGo_plain ls l (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.nil_append]

theorem unfoldLines_plain (ls : List Bytes) (h : ∀ l ∈ ls, startsWs l = false) :
    unfoldLines ls = ls := by
  cases ls with
  | nil => rfl
  | cons l ls => exact unfoldGo_plain ls l (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- What the function returns is a field section of the spec with obs-fold
replaced. -/
theorem parseFieldsFold_sound (ch : Choices) (h : StrictLines ch) (afterStart : Bool)
    (fls : List Bytes) (fs : List Field) (hp : parseFieldsFold fls = some fs) :
    RecvFieldSection ch afterStart true fls fs := by
  obtain ⟨hcr, hh, hf⟩ := (parseFieldsFold_lines fls fs).mp hp
  exact (recvFieldSection_lines ch h afterStart true fls fs).mpr
    ⟨hcr, unfoldLines fls, unfold_unfoldLines _ fls (Nat.le_refl _) hh, hf⟩

/-! ## What a field line needs, and that the length of an obs-fold's SP run does not matter -/

/-- An octet of a field value before trimming: field-vchar, SP or HTAB. -/
def valueOctet (x : Byte) : Bool := isFieldVchar x || isWsp x

/-- The line starts with a field name and a colon. -/
def hasName (a : Bytes) : Bool :=
  match a.dropWhile isTchar with
  | x :: _ => x == bColon && !(a.takeWhile isTchar).isEmpty
  | [] => false

/-- What follows the colon of a line that starts with a field name. -/
def afterColon (a : Bytes) : Bytes := (a.dropWhile isTchar).drop 1

theorem ws_valueOctet {w : Bytes} (h : w.all isWsp = true) : w.all valueOctet = true :=
  List.all_eq_true.mpr fun x hx => by
    show (isFieldVchar x || isWsp x) = true
    rw [List.all_eq_true.mp h x hx, Bool.or_true]

theorem startsWs_dropWhile (l : Bytes) : startsWs (l.dropWhile isWsp) = false := by
  cases h : l.dropWhile isWsp with
  | nil => rfl
  | cons x r => exact dropWhile_head isWsp l x r h

/-- Right trimming removes whitespace. Copied from the engine package's
`HeadParse.dropWsRight_split`. -/
theorem dropWsRight_split (l : Bytes) : ∃ W, l = dropWsRight l ++ W ∧ W.all isWsp = true := by
  refine ⟨(l.reverse.takeWhile isWsp).reverse, ?_, ?_⟩
  · unfold dropWsRight
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · rw [List.all_reverse]
    exact takeWhile_all isWsp _

theorem startsWs_dropWsRight {l : Bytes} (h : startsWs l = false) :
    startsWs (dropWsRight l) = false := by
  obtain ⟨W, hl, _⟩ := dropWsRight_split l
  cases hd : dropWsRight l with
  | nil => rfl
  | cons x r =>
    rw [hd] at hl
    rw [hl] at h
    exact h

/-- Octets of a field value that neither start nor end with whitespace are a
field-value. -/
theorem fieldValueB_of_all {v : Bytes} (hv : v.all valueOctet = true) (hs : startsWs v = false)
    (he : startsWs v.reverse = false) : fieldValueB v = true := by
  cases v with
  | nil => rfl
  | cons x r =>
    have hx : isFieldVchar x = true := by
      have h1 : (isFieldVchar x || isWsp x) = true := List.all_eq_true.mp hv x (List.mem_cons_self ..)
      have h2 : isWsp x = false := hs
      rw [h2, Bool.or_false] at h1
      exact h1
    have hr : r = [] ∨ ∃ mid z, r = mid ++ [z] := by
      cases hrev : r.reverse with
      | nil => exact .inl (List.reverse_eq_nil_iff.mp hrev)
      | cons z t =>
        refine .inr ⟨t.reverse, z, ?_⟩
        have := congrArg List.reverse hrev
        simpa using this
    rcases hr with rfl | ⟨mid, z, rfl⟩
    · simp [fieldValueB, fieldValueRest, hx]
    · have hz : isFieldVchar z = true := by
        have h1 : (isFieldVchar z || isWsp z) = true :=
          List.all_eq_true.mp hv z (by simp)
        have h2 : isWsp z = false := by simpa [startsWs] using he
        rw [h2, Bool.or_false] at h1
        exact h1
      have hm : mid.all (fun x => isWsp x || isFieldVchar x) = true :=
        List.all_eq_true.mpr fun y hy => by
          have h1 : (isFieldVchar y || isWsp y) = true := List.all_eq_true.mp hv y (by simp [hy])
          show (isWsp y || isFieldVchar y) = true
          rw [Bool.or_comm]
          exact h1
      simp [fieldValueB, hx, fieldValueRest_snoc mid z x hm hz]

theorem fieldValueB_trim {rest : Bytes} (hv : rest.all valueOctet = true) :
    fieldValueB (dropWsRight (dropWsLeft rest)) = true := by
  obtain ⟨w1, w2, hrest, _, _⟩ := trim_split rest
  refine fieldValueB_of_all ?_ (startsWs_dropWsRight (startsWs_dropWhile rest)) ?_
  · rw [hrest] at hv
    simp only [List.all_append, Bool.and_eq_true] at hv
    exact hv.1.2
  · unfold dropWsRight
    rw [List.reverse_reverse]
    exact startsWs_dropWhile _

/-- A line that parses starts with its name and a colon, and field-value octets
follow. -/
theorem parseFieldLine_shape {a : Bytes} {f : Field} (h : parseFieldLine a = some f) :
    hasName a = true ∧ (afterColon a).all valueOctet = true ∧ f.name = a.takeWhile isTchar := by
  unfold parseFieldLine at h
  unfold hasName afterColon
  generalize a.takeWhile isTchar = name at h ⊢
  generalize a.dropWhile isTchar = tail at h ⊢
  cases tail with
  | nil => cases h
  | cons x rest =>
    dsimp only at h
    split at h
    · rename_i hc
      split at h
      · rename_i hfv
        cases h
        refine ⟨hc, ?_, rfl⟩
        obtain ⟨w1, w2, hrest, h1, h2⟩ := trim_split rest
        have h3 : (dropWsRight (dropWsLeft rest)).all valueOctet = true := fieldValueB_all hfv
        show rest.all valueOctet = true
        rw [hrest]
        simp only [List.all_append, Bool.and_eq_true]
        exact ⟨⟨ws_valueOctet h1, h3⟩, ws_valueOctet h2⟩
      · cases h
    · cases h

/-- A line that starts with a name and a colon, with field-value octets after
it, parses. -/
theorem parseFieldLine_of_shape {a : Bytes} (hn : hasName a = true)
    (hv : (afterColon a).all valueOctet = true) :
    parseFieldLine a =
      some ⟨a.takeWhile isTchar, dropWsRight (dropWsLeft (afterColon a))⟩ := by
  unfold hasName at hn
  unfold afterColon at hv ⊢
  unfold parseFieldLine
  generalize a.takeWhile isTchar = name at hn ⊢
  generalize a.dropWhile isTchar = tail at hn hv ⊢
  cases tail with
  | nil => cases hn
  | cons x rest =>
    have hfv : fieldValueB (dropWsRight (dropWsLeft rest)) = true := fieldValueB_trim hv
    have hc : (x == bColon && !name.isEmpty) = true := hn
    show (if (x == bColon && !name.isEmpty) = true then
      (if fieldValueB (dropWsRight (dropWsLeft rest)) = true then
        some (Field.mk name (dropWsRight (dropWsLeft rest))) else none) else none) = _
    rw [ite_eq_left hc, ite_eq_left hfv]
    rfl

/-- A name, then octets that do not start with a name octet. -/
theorem hasName_append (n t : Bytes) (hn : n.all isTchar = true)
    (ht : ∀ x r, t = x :: r → isTchar x = false) :
    (n ++ t).takeWhile isTchar = n ∧
      hasName (n ++ t) = (match t with
        | x :: _ => x == bColon && !n.isEmpty
        | [] => false) ∧
      afterColon (n ++ t) = t.drop 1 := by
  obtain ⟨h1, h2⟩ := takeWhile_dropWhile_append isTchar t ht n hn
  refine ⟨h1, ?_, ?_⟩
  · unfold hasName
    rw [h1, h2]
    cases t <;> rfl
  · unfold afterColon
    rw [h2]

theorem wsp_not_colon : ∀ x : Byte, isWsp x = true → (x == bColon) = false := by decide

theorem replicate_sp_valueOctet (k : Nat) : (List.replicate k bSP).all valueOctet = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.all_cons, ih]
    decide

/-- Replacing an obs-fold after a line keeps whether the line starts with a
name and a colon, and keeps the name; what follows the colon is field-value
octets when it was before and the continuation line is. The number of SP, one
or more, does not matter. -/
theorem join_shape (a c : Bytes) (k : Nat) :
    hasName (dropWsRight a ++ List.replicate (k + 1) bSP ++ c) = hasName a ∧
      (hasName a = true →
        (dropWsRight a ++ List.replicate (k + 1) bSP ++ c).takeWhile isTchar =
            a.takeWhile isTchar ∧
          (afterColon (dropWsRight a ++ List.replicate (k + 1) bSP ++ c)).all valueOctet =
            ((afterColon a).all valueOctet && c.all valueOctet)) := by
  have hn := takeWhile_all isTchar a
  have ht := dropWhile_head isTchar a
  have hnt := List.takeWhile_append_dropWhile (p := isTchar) (l := a)
  obtain ⟨W, hW, hWall⟩ := dropWsRight_split a
  generalize dropWsRight a = D at hW ⊢
  generalize a.takeWhile isTchar = n at hn hnt ⊢
  generalize a.dropWhile isTchar = t at ht hnt
  subst hnt
  have hsplit : ∃ a', D = n ++ a' ∧ t = a' ++ W := by
    rcases List.append_eq_append_iff.mp hW with ⟨a', hD, htW⟩ | ⟨c', hnD, hWc⟩
    · exact ⟨a', hD, htW⟩
    · cases c' with
      | nil => exact ⟨[], by simpa using hnD.symm, by simpa using hWc.symm⟩
      | cons y ys =>
        have h1 : isTchar y = true := List.all_eq_true.mp hn y (by rw [hnD]; simp)
        have h2 : isWsp y = true := List.all_eq_true.mp hWall y (by rw [hWc]; simp)
        rw [isWsp_not_tchar y h2] at h1
        cases h1
  obtain ⟨a', rfl, rfl⟩ := hsplit
  have hh : ∀ x r, a' ++ (List.replicate (k + 1) bSP ++ c) = x :: r → isTchar x = false := by
    intro x r e
    cases a' with
    | nil =>
      rw [List.replicate_succ] at e
      cases e
      decide
    | cons y ys =>
      cases e
      exact ht _ _ rfl
  obtain ⟨_, ha2, ha3⟩ := hasName_append n (a' ++ W) hn ht
  obtain ⟨hj1, hj2, hj3⟩ := hasName_append n (a' ++ (List.replicate (k + 1) bSP ++ c)) hn hh
  have hJ : n ++ a' ++ List.replicate (k + 1) bSP ++ c =
      n ++ (a' ++ (List.replicate (k + 1) bSP ++ c)) := by
    simp only [List.append_assoc]
  rw [hJ, hj1, hj2, hj3, ha2, ha3]
  cases a' with
  | nil =>
    have e1 : (bSP == bColon) = false := by decide
    cases W with
    | nil =>
      refine ⟨?_, fun hf => by cases hf⟩
      show (bSP == bColon && !n.isEmpty) = false
      rw [e1, Bool.false_and]
    | cons w ws =>
      have e2 : (w == bColon) = false :=
        wsp_not_colon w (List.all_eq_true.mp hWall w (List.mem_cons_self ..))
      have e3 : (w == bColon && !n.isEmpty) = false := by rw [e2, Bool.false_and]
      refine ⟨?_, fun hf => ?_⟩
      · show (bSP == bColon && !n.isEmpty) = (w == bColon && !n.isEmpty)
        rw [e1, e2]
      · have hf' : (w == bColon && !n.isEmpty) = true := hf
        rw [e3] at hf'
        cases hf'
  | cons x xs =>
    refine ⟨rfl, fun _ => ⟨rfl, ?_⟩⟩
    show (xs ++ (List.replicate (k + 1) bSP ++ c)).all valueOctet =
      ((xs ++ W).all valueOctet && c.all valueOctet)
    simp only [List.all_append, replicate_sp_valueOctet, ws_valueOctet hWall, Bool.true_and,
      Bool.and_true]

/-- Two lines that are field lines together, with the same name. -/
def SameShape (a b : Bytes) : Prop :=
  hasName a = hasName b ∧
    (hasName a = true → a.takeWhile isTchar = b.takeWhile isTchar ∧
      (afterColon a).all valueOctet = (afterColon b).all valueOctet)

theorem sameShape_join {a b : Bytes} (h : SameShape a b) (c : Bytes) (k k' : Nat) :
    SameShape (dropWsRight a ++ List.replicate (k + 1) bSP ++ c)
      (dropWsRight b ++ List.replicate (k' + 1) bSP ++ c) := by
  obtain ⟨ja1, ja2⟩ := join_shape a c k
  obtain ⟨jb1, jb2⟩ := join_shape b c k'
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [ja1, jb1, h1], fun hj => ?_⟩
  rw [ja1] at hj
  obtain ⟨x1, x2⟩ := ja2 hj
  obtain ⟨y1, y2⟩ := jb2 (by rw [← h1]; exact hj)
  obtain ⟨z1, z2⟩ := h2 hj
  exact ⟨by rw [x1, y1, z1], by rw [x2, y2, z2]⟩

/-- `sameShape_join` with different octets after the SP, that are field-value
octets together. -/
theorem sameShape_join_values {a b : Bytes} (h : SameShape a b) (c c' : Bytes) (k k' : Nat)
    (hc : c.all valueOctet = c'.all valueOctet) :
    SameShape (dropWsRight a ++ List.replicate (k + 1) bSP ++ c)
      (dropWsRight b ++ List.replicate (k' + 1) bSP ++ c') := by
  obtain ⟨ja1, ja2⟩ := join_shape a c k
  obtain ⟨jb1, jb2⟩ := join_shape b c' k'
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [ja1, jb1, h1], fun hj => ?_⟩
  rw [ja1] at hj
  obtain ⟨x1, x2⟩ := ja2 hj
  obtain ⟨y1, y2⟩ := jb2 (by rw [← h1]; exact hj)
  obtain ⟨z1, z2⟩ := h2 hj
  exact ⟨by rw [x1, y1, z1], by rw [x2, y2, z2, hc]⟩

/-! ### Octets that differ only in the length of runs of SP -/

/-- Two octet strings that are the same but for the length of some runs of SP,
one or more on both sides: one field line joined with different numbers of SP
for its obs-folds. -/
inductive SpRun : Bytes → Bytes → Prop
  | nil : SpRun [] []
  | cons (x : Byte) {a b : Bytes} : SpRun a b → SpRun (x :: a) (x :: b)
  | run (k k' : Nat) {a b : Bytes} : SpRun a b →
      SpRun (List.replicate (k + 1) bSP ++ a) (List.replicate (k' + 1) bSP ++ b)

theorem SpRun.refl : ∀ a : Bytes, SpRun a a
  | [] => .nil
  | x :: a => .cons x (SpRun.refl a)

theorem SpRun.append {a b : Bytes} (h : SpRun a b) {c d : Bytes} (h' : SpRun c d) :
    SpRun (a ++ c) (b ++ d) := by
  induction h with
  | nil => simpa using h'
  | cons x _ ih => exact .cons x ih
  | run k k' _ ih => simpa [List.append_assoc] using SpRun.run k k' ih

/-- The same continuation lines joined with different numbers of SP differ only
in the length of those runs. -/
theorem joinFold_spRun (conts : List Bytes) : ∀ (l : Bytes) (ks ks' : List Nat),
    ks.length = conts.length → ks'.length = conts.length → ks.all (· ≥ 1) = true →
      ks'.all (· ≥ 1) = true → SpRun (joinFold l conts ks) (joinFold l conts ks') := by
  induction conts with
  | nil =>
    intro l ks ks' _ _ _ _
    rw [joinFold_nil, joinFold_nil]
    exact SpRun.refl l
  | cons c cs ih =>
    intro l ks ks' hl hl' hk hk'
    cases ks with
    | nil => cases hl
    | cons k ks =>
      cases ks' with
      | nil => cases hl'
      | cons k' ks' =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hk hk'
        obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
        obtain ⟨k0', rfl⟩ : ∃ k0', k' = k0' + 1 := ⟨k' - 1, by omega⟩
        rw [joinFold_cons, joinFold_cons, List.append_assoc, List.append_assoc]
        exact (SpRun.refl _).append (SpRun.run k0 k0'
          (ih _ ks ks' (Nat.succ.inj hl) (Nat.succ.inj hl') hk.2 hk'.2))

/-- A predicate SP satisfies holds of all of one exactly when of all of the other. -/
theorem SpRun.all {p : Byte → Bool} (hp : p bSP = true) {a b : Bytes} (h : SpRun a b) :
    a.all p = b.all p := by
  have hr : ∀ k, (List.replicate k bSP).all p = true := fun k =>
    List.all_eq_true.mpr fun x hx => by rw [List.eq_of_mem_replicate hx]; exact hp
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | run k k' _ ih => rw [List.all_append, List.all_append, hr, hr, ih]

/-- SP is no name octet, so the name before the first SP is the same. -/
theorem SpRun.tchar {a b : Bytes} (h : SpRun a b) :
    a.takeWhile isTchar = b.takeWhile isTchar ∧
      SpRun (a.dropWhile isTchar) (b.dropWhile isTchar) := by
  have hsp : isTchar bSP = false := by decide
  induction h with
  | nil => exact ⟨rfl, .nil⟩
  | @cons x a b h ih =>
    by_cases hx : isTchar x = true
    · simp only [List.takeWhile_cons, List.dropWhile_cons, hx, ite_true]
      exact ⟨by rw [ih.1], ih.2⟩
    · simp only [List.takeWhile_cons, List.dropWhile_cons, hx, Bool.false_eq_true, ite_false]
      exact ⟨trivial, .cons x h⟩
  | @run k k' a b h _ =>
    simp only [List.replicate_succ, List.cons_append, List.takeWhile_cons, List.dropWhile_cons,
      hsp, Bool.false_eq_true, ite_false]
    exact ⟨trivial, by simpa [List.replicate_succ] using SpRun.run k k' h⟩

/-- Whether a line starts with a name and a colon, and what follows the colon,
up to the length of runs of SP. -/
theorem SpRun.shape {a b : Bytes} (h : SpRun a b) :
    hasName a = hasName b ∧ (hasName a = true → SpRun (afterColon a) (afterColon b)) := by
  obtain ⟨ht, hd⟩ := h.tchar
  unfold hasName afterColon
  rw [ht]
  generalize b.takeWhile isTchar = n
  generalize a.dropWhile isTchar = D at hd
  generalize b.dropWhile isTchar = D' at hd
  cases hd with
  | nil => exact ⟨rfl, fun h => by cases h⟩
  | cons x h => exact ⟨rfl, fun _ => h⟩
  | run k k' h =>
    have e : (bSP == bColon) = false := by decide
    simp [List.replicate_succ, e]

theorem SpRun.sameShape {a b : Bytes} (h : SpRun a b) : SameShape a b := by
  obtain ⟨h1, h2⟩ := h.shape
  exact ⟨h1, fun hn => ⟨h.tchar.1, (h2 hn).all (by decide)⟩⟩

/-- The same continuation lines joined with different numbers of SP. -/
theorem joinFold_sameShape (conts : List Bytes) : ∀ (ks ks' : List Nat) (a b : Bytes),
    ks.length = conts.length → ks'.length = conts.length → ks.all (· ≥ 1) = true →
      ks'.all (· ≥ 1) = true → SameShape a b →
        SameShape (joinFold a conts ks) (joinFold b conts ks') := by
  cases conts with
  | nil =>
    intro ks ks' a b _ _ _ _ h
    rw [joinFold_nil, joinFold_nil]
    exact h
  | cons c cs =>
    intro ks ks' a b hl hl' hk hk' h
    cases ks with
    | nil => cases hl
    | cons k ks =>
      cases ks' with
      | nil => cases hl'
      | cons k' ks' =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hk hk'
        obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
        obtain ⟨k0', rfl⟩ : ∃ k0', k' = k0' + 1 := ⟨k' - 1, by omega⟩
        rw [joinFold_cons, joinFold_cons]
        exact sameShape_join_values h _ _ k0 k0'
          ((joinFold_spRun cs (dropWsLeft c) ks ks' (Nat.succ.inj hl) (Nat.succ.inj hl') hk.2
            hk'.2).all (by decide))

theorem parseFieldLine_sameShape {a b : Bytes} {f : Field} (h : SameShape a b)
    (hp : parseFieldLine a = some f) : ∃ f0, parseFieldLine b = some f0 ∧ f0.name = f.name := by
  obtain ⟨hn, hv, hname⟩ := parseFieldLine_shape hp
  obtain ⟨h1, h2⟩ := h
  obtain ⟨e1, e2⟩ := h2 hn
  refine ⟨_, parseFieldLine_of_shape (by rw [← h1]; exact hn) (by rw [← e2]; exact hv), ?_⟩
  show b.takeWhile isTchar = f.name
  rw [hname, e1]

/-- Field lines of any unfolding the spec allows are field lines, with the same
names, when each obs-fold becomes one SP. -/
theorem unfold_one_sp {kept logical : List Bytes} (hu : Unfold true kept logical) :
    ∀ fs, Each2 (fun l f => parseFieldLine l = some f) logical fs →
      ∃ fs0, Each2 (fun l f => parseFieldLine l = some f) (unfoldLines kept) fs0 ∧
        fs0.map Field.name = fs.map Field.name := by
  induction hu with
  | nil =>
    intro fs h
    exact ⟨fs, h, rfl⟩
  | @line l conts rest logical ks hl hc hr hf hk hks hu ih =>
    intro fs h
    cases h with
    | @cons _ f _ fs' hp hrest =>
      obtain ⟨fs0, h0, hn0⟩ := ih fs' hrest
      obtain ⟨f0, hp0, hf0⟩ := parseFieldLine_sameShape
        (joinFold_sameShape conts ks (List.replicate conts.length 1) l l hk List.length_replicate
          hks (replicate_one_all _) ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩) hp
      refine ⟨f0 :: fs0, ?_, by rw [List.map_cons, List.map_cons, hf0, hn0]⟩
      show Each2 _ (unfoldGo [] l (conts ++ rest)) _
      rw [unfoldGo_append conts [] l rest hc hr]
      exact Each2.cons hp0 h0

/-- The spec lets each obs-fold become any number of SP, so a section can decode
in several ways. They differ only in the length of those runs of SP: the names
are the same, the section decodes with one SP exactly when it decodes at all,
and the function's values are the ones with one SP. -/
theorem parseFieldsFold_complete (ch : Choices) (h : StrictLines ch) (afterStart : Bool)
    (fls : List Bytes) (fs : List Field) (hs : RecvFieldSection ch afterStart true fls fs) :
    ∃ fs0, parseFieldsFold fls = some fs0 ∧ fs0.map Field.name = fs.map Field.name := by
  obtain ⟨hcr, logical, hu, hf⟩ := (recvFieldSection_lines ch h afterStart true fls fs).mp hs
  obtain ⟨fs0, h0, hn0⟩ := unfold_one_sp hu fs ((parseFieldLines_iff _ _).mp hf)
  exact ⟨fs0, (parseFieldsFold_lines fls fs0).mpr
    ⟨hcr, unfold_head hu, (parseFieldLines_iff _ _).mpr h0⟩, hn0⟩

/-- A section that decodes with no obs-fold allowed decodes the same way when
obs-fold is replaced: there is none to replace. -/
theorem parseFieldsFold_of_strict (fls : List Bytes) (fs : List Field)
    (h : parseFieldsStrict fls = some fs) : parseFieldsFold fls = some fs := by
  obtain ⟨hall, hf⟩ := (parseFieldsStrict_lines fls fs).mp h
  refine (parseFieldsFold_lines fls fs).mpr ⟨fun l hl => (hall l hl).1,
    fun r hr => (hall r (List.mem_of_head? hr)).2, ?_⟩
  rw [unfoldLines_plain fls (fun l hl => (hall l hl).2)]
  exact hf

/-! ## Safe values (RFC 9110 5.5) -/

theorem valueOctet_safe : ∀ x : Byte, (isFieldVchar x || isWsp x) = true →
    x ≠ bCR ∧ x ≠ bLF ∧ x ≠ bNUL ∧ (!isCtl x || x == bHTAB) = true := by decide

theorem parseFieldLines_safe (defs : FieldDefs) (ls : List Bytes) (fs : List Field)
    (h : parseFieldLines ls = some fs) : FieldsSafe defs fs := by
  intro f hf
  obtain ⟨l, hl⟩ := each2_mem ((parseFieldLines_iff ls fs).mp h) f hf
  have hv := List.all_eq_true.mp (parseFieldLine_value hl)
  exact ⟨fun hm => (valueOctet_safe _ (hv _ hm)).1 rfl,
    fun hm => (valueOctet_safe _ (hv _ hm)).2.1 rfl,
    fun hm => (valueOctet_safe _ (hv _ hm)).2.2.1 rfl,
    Or.inl (List.all_eq_true.mpr fun x hx => (valueOctet_safe x (hv x hx)).2.2.2)⟩

/-- Field values a strict recipient accepts hold no control characters, so they
are safe in any context (RFC 9110 5.5). -/
theorem parseFieldsStrict_safe (defs : FieldDefs) (fls : List Bytes) (fs : List Field)
    (h : parseFieldsStrict fls = some fs) : FieldsSafe defs fs :=
  parseFieldLines_safe defs fls fs ((parseFieldsStrict_lines fls fs).mp h).2

theorem parseFieldsFold_safe (defs : FieldDefs) (fls : List Bytes) (fs : List Field)
    (h : parseFieldsFold fls = some fs) : FieldsSafe defs fs :=
  parseFieldLines_safe defs _ fs ((parseFieldsFold_lines fls fs).mp h).2.2

/-! ## Checks (RFC 9112 2.2, 5.2) -/

example : parseFieldsStrict [str "X: a", str "Y:"] = some [⟨str "X", str "a"⟩, ⟨str "Y", []⟩] := by
  decide
/-- A strict server takes no obs-fold. -/
example : parseFieldsStrict [str "X: a", str " b"] = none := by decide
/-- A bare CR. -/
example : parseFieldsStrict [str "X: a" ++ [bCR]] = none := by decide
/-- One SP for each obs-fold, whatever whitespace was around it. -/
example : parseFieldsFold [str "X: a  ", str "  b", str "Y: d"] =
    some [⟨str "X", str "a b"⟩, ⟨str "Y", str "d"⟩] := by decide
/-- A whitespace-only continuation line adds nothing to the value. -/
example : parseFieldsFold [str "X:", str " "] = some [⟨str "X", []⟩] := by decide
/-- No field line before the first line to continue. -/
example : parseFieldsFold [str " X: a"] = none := by decide
/-- The colon may not come on a continuation line. -/
example : parseFieldsFold [str "X", str " : a"] = none := by decide

end Http1Spec.Ref
