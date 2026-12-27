import Http1NumeralFacts

/-! # Chunk lines: spec-only facts

The line that starts a chunk, `chunk-size [ chunk-ext ] CRLF` (RFC 9112
7.1, 7.1.1), as a recipient reads it: BWS parsed around extensions (RFC
9110 5.6.3) and a bare CR rejected or read as SP (RFC 9112 2.2). `LineOk`
is exactly the size-line part of the spec's `RecvChunk`.

The reader is a finite automaton over `Spot`s (`adv`). `line_iff` shows
that the automaton accepts exactly the spec's `ChunkSizeLine BWS` lines and
that the size is the value of their leading hex digits; `reach` shows every
other spot but `bad` can still end a line. `St`/`step` is the whole line
reader, CR and LF included, as `chunk_line.rs` writes it, and `trace` says
what it does on any input: the first line, the first byte after which no
line can follow, or that every byte so far can still begin a line.
Imports no translation. -/

namespace Http1ChunkLineFacts

open Http1Spec

/-! ## The automaton -/

/-- Where in `chunk-size [ chunk-ext ]` the bytes read so far end. -/
inductive Spot where
  | start | size | gap | semi | extName | nameGap | equals | word | quoted | escape | closed | bad
deriving DecidableEq, Repr

/-- After a size digit, a token value or a closing quote: more of the run
(`more`), BWS, or ";". -/
def afterRun (x : Http1Spec.Byte) (more : Bool) (same : Spot) : Spot :=
  if more then same else if isWsp x then .gap else if x == bSemi then .semi else .bad

/-- The spot after the byte `x`. -/
def adv : Spot → Http1Spec.Byte → Spot
  | .start, x => if isHexdig x then .size else .bad
  | .size, x => afterRun x (isHexdig x) .size
  | .gap, x => if isWsp x then .gap else if x == bSemi then .semi else .bad
  | .semi, x => if isWsp x then .semi else if isTchar x then .extName else .bad
  | .extName, x =>
    if isTchar x then .extName else if isWsp x then .nameGap else if x == bSemi then .semi
    else if x == bEq then .equals else .bad
  | .nameGap, x =>
    if isWsp x then .nameGap else if x == bSemi then .semi else if x == bEq then .equals
    else .bad
  | .equals, x =>
    if isWsp x then .equals else if isTchar x then .word else if x == bDQUOTE then .quoted
    else .bad
  | .word, x => afterRun x (isTchar x) .word
  | .quoted, x =>
    if x == bDQUOTE then .closed else if x == bBackslash then .escape
    else if isQdtext x then .quoted else .bad
  | .escape, x => if isQuotedPairChar x then .quoted else .bad
  | .closed, x => afterRun x false .closed
  | .bad, _ => .bad

/-- Whether a line may end at a spot. -/
def ends : Spot → Bool
  | .size | .extName | .word | .closed => true
  | _ => false

def run (g : Spot) (l : Bytes) : Spot := l.foldl adv g

theorem run_nil (g : Spot) : run g [] = g := rfl

theorem run_cons (g : Spot) (x : Http1Spec.Byte) (l : Bytes) : run g (x :: l) = run (adv g x) l := rfl

theorem run_append (g : Spot) (a b : Bytes) : run g (a ++ b) = run (run g a) b := by
  simp [run, List.foldl_append]

theorem run_bad (l : Bytes) : run .bad l = .bad := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [run_cons]; exact ih

/-! ## Http1Spec.Byte classes -/

theorem all_iff_star (p : Http1Spec.Byte → Bool) (s : Bytes) : star (oneOf p) s ↔ s.all p = true :=
  ⟨fun ⟨n, h⟩ => rep_oneOf_all p n s h, star_oneOf p s⟩

theorem bws_iff (s : Bytes) : BWS s ↔ s.all isWsp = true := all_iff_star isWsp s

theorem repMin1_iff (p : Http1Spec.Byte → Bool) (s : Bytes) :
    repMin 1 (oneOf p) s ↔ s ≠ [] ∧ s.all p = true := by
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨?_, rep_oneOf_all p n s h⟩
    intro he
    subst s
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a, rest, he, ⟨b, rfl, _⟩, _⟩ := h
      cases he
  · rintro ⟨hne, hd⟩
    exact repMin1_oneOf p s hne hd

theorem token_iff (s : Bytes) : token s ↔ s ≠ [] ∧ s.all isTchar = true := repMin1_iff isTchar s

theorem cr_ws : isWsp bCR = false := by decide
theorem lf_ws : isWsp bLF = false := by decide
theorem sp_ws : isWsp bSP = true := by decide
theorem sp_hex : isHexdig bSP = false := by decide

/-- The classes `adv` tells apart, apart where the order of its tests does. -/
theorem tchar_ws (x : Http1Spec.Byte) (h : isTchar x = true) : isWsp x = false := by
  revert h; revert x; decide

theorem tchar_semi (x : Http1Spec.Byte) (h : isTchar x = true) : (x == bSemi) = false := by
  revert h; revert x; decide

theorem tchar_eq (x : Http1Spec.Byte) (h : isTchar x = true) : (x == bEq) = false := by
  revert h; revert x; decide

theorem tchar_dquote (x : Http1Spec.Byte) (h : isTchar x = true) : (x == bDQUOTE) = false := by
  revert h; revert x; decide

theorem hex_ws (x : Http1Spec.Byte) (h : isHexdig x = true) : isWsp x = false := by
  revert h; revert x; decide

theorem hex_semi (x : Http1Spec.Byte) (h : isHexdig x = true) : (x == bSemi) = false := by
  revert h; revert x; decide

theorem ws_semi (x : Http1Spec.Byte) (h : isWsp x = true) : (x == bSemi) = false := by
  revert h; revert x; decide

theorem ws_eq (x : Http1Spec.Byte) (h : isWsp x = true) : (x == bEq) = false := by
  revert h; revert x; decide

theorem ws_tchar (x : Http1Spec.Byte) (h : isWsp x = true) : isTchar x = false := by
  revert h; revert x; decide

theorem ws_hex (x : Http1Spec.Byte) (h : isWsp x = true) : isHexdig x = false := by
  revert h; revert x; decide

theorem semi_hex : isHexdig bSemi = false := by decide

theorem qdtext_dquote (x : Http1Spec.Byte) (h : isQdtext x = true) : (x == bDQUOTE) = false := by
  revert h; revert x; decide

theorem qdtext_backslash (x : Http1Spec.Byte) (h : isQdtext x = true) : (x == bBackslash) = false := by
  revert h; revert x; decide

/-! ## Extensions as one inductive language -/

/-- `[ BWS "=" BWS chunk-ext-val ]` after an extension nm (RFC 9112 7.1.1). -/
def VP (vp : Bytes) : Prop :=
  vp = [] ∨ ∃ w3 w4 raw v, vp = w3 ++ [bEq] ++ w4 ++ raw ∧ w3.all isWsp = true ∧
    w4.all isWsp = true ∧ TokenOrQuoted raw v

/-- `chunk-ext`, one item at a time. -/
inductive Exts : Bytes → Prop
  | nil : Exts []
  | item {w1 w2 nm vp rest : Bytes} : w1.all isWsp = true → w2.all isWsp = true → token nm →
      VP vp → Exts rest → Exts (w1 ++ [bSemi] ++ w2 ++ nm ++ vp ++ rest)

theorem item_of_parts {w1 w2 nm vp : Bytes} (h1 : w1.all isWsp = true)
    (h2 : w2.all isWsp = true) (hn : token nm) (hv : VP vp) :
    ∃ e, ChunkExtItem BWS (w1 ++ [bSemi] ++ w2 ++ nm ++ vp) e := by
  rcases hv with rfl | ⟨w3, w4, raw, v, rfl, h3, h4, hr⟩
  · exact ⟨⟨nm, none⟩, w1, w2, [], by simp, (bws_iff _).mpr h1, (bws_iff _).mpr h2, hn,
      Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨nm, some v⟩, w1, w2, w3 ++ [bEq] ++ w4 ++ raw, by simp,
      (bws_iff _).mpr h1, (bws_iff _).mpr h2, hn,
      Or.inr ⟨w3, w4, raw, v, rfl, (bws_iff _).mpr h3, (bws_iff _).mpr h4, hr, rfl⟩⟩

theorem parts_of_item {s : Bytes} {e : ChunkExt} (h : ChunkExtItem BWS s e) :
    ∃ w1 w2 nm vp, s = w1 ++ [bSemi] ++ w2 ++ nm ++ vp ∧ w1.all isWsp = true ∧
      w2.all isWsp = true ∧ token nm ∧ VP vp := by
  obtain ⟨w1, w2, vpart, hs, h1, h2, hn, hv⟩ := h
  refine ⟨w1, w2, e.1, vpart, hs, (bws_iff _).mp h1, (bws_iff _).mp h2, hn, ?_⟩
  rcases hv with ⟨rfl, _⟩ | ⟨w3, w4, raw, v, rfl, h3, h4, hr, _⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w3, w4, raw, v, rfl, (bws_iff _).mp h3, (bws_iff _).mp h4, hr⟩

theorem exts_iff (s : Bytes) : Exts s ↔ ∃ es, ChunkExts BWS s es := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], [], rfl, Each2.nil⟩
    | item h1 h2 hn hv _ ih =>
      obtain ⟨es, parts, hp, he⟩ := ih
      obtain ⟨e, hi⟩ := item_of_parts h1 h2 hn hv
      refine ⟨e :: es, _ :: parts, ?_, Each2.cons hi he⟩
      simp [concat, hp]
  · rintro ⟨es, parts, rfl, he⟩
    induction he with
    | nil => exact Exts.nil
    | cons hi _ ih =>
      obtain ⟨w1, w2, nm, vp, rfl, h1, h2, hn, hv⟩ := parts_of_item hi
      have := Exts.item h1 h2 hn hv ih
      simpa [concat] using this

theorem exts_head {e : Bytes} (h : Exts e) (x : Http1Spec.Byte) (hx : e.head? = some x) :
    isHexdig x = false := by
  cases h with
  | nil => cases hx
  | @item w1 w2 nm vp rest h1 _ _ _ _ =>
    cases w1 with
    | nil =>
      simp at hx
      subst hx
      exact semi_hex
    | cons y w1 =>
      simp at hx
      subst hx
      simp only [List.all_cons, Bool.and_eq_true] at h1
      exact ws_hex _ h1.1

theorem takeWhile_hex_exts (h : Bytes) {e : Bytes} (hh : h.all isHexdig = true) (he : Exts e) :
    (h ++ e).takeWhile isHexdig = h := by
  induction h with
  | nil =>
    cases hd : e with
    | nil => rfl
    | cons x t =>
      have := exts_head he x (by simp [hd])
      simp [this]
  | cons x h ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hh
    simp [hh.1, ih hh.2]

/-! ## The automaton accepts the grammar -/

theorem run_hex (h : Bytes) (hh : h.all isHexdig = true) : run .size h = .size := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hh
    rw [run_cons]
    simp only [adv, afterRun, hh.1, ↓reduceIte]
    exact ih hh.2

theorem run_ws (g : Spot) (hg : g = .gap ∨ g = .semi ∨ g = .nameGap ∨ g = .equals)
    (w : Bytes) (hw : w.all isWsp = true) : run g w = g := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hw
    rw [run_cons]
    have : adv g x = g := by
      rcases hg with rfl | rfl | rfl | rfl <;> simp [adv, hw.1]
    rw [this]
    exact ih hw.2

theorem run_tchar (g : Spot) (hg : g = .extName ∨ g = .word) (t : Bytes)
    (ht : t.all isTchar = true) : run g t = g := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ht
    rw [run_cons]
    have : adv g x = g := by
      rcases hg with rfl | rfl <;> simp [adv, afterRun, ht.1]
    rw [this]
    exact ih ht.2

theorem run_quoted {b v : Bytes} (h : QuotedBody b v) : run .quoted b = .quoted := by
  induction h with
  | nil => rfl
  | qdtext hx _ ih =>
    rw [run_cons]
    simp only [adv, qdtext_dquote _ hx, qdtext_backslash _ hx, hx]
    exact ih
  | pair hx _ ih =>
    rw [run_cons, run_cons]
    have h1 : adv .quoted bBackslash = .escape := by decide
    rw [h1]
    simp only [adv, hx, ↓reduceIte]
    exact ih

theorem run_semi (g : Spot) (hg : ends g = true) (w1 : Bytes) (h1 : w1.all isWsp = true) :
    run g (w1 ++ [bSemi]) = .semi := by
  rw [run_append]
  cases w1 with
  | nil =>
    rw [run_nil]
    cases g <;> simp_all [ends] <;> decide
  | cons x w =>
    simp only [List.all_cons, Bool.and_eq_true] at h1
    rw [run_cons g x w]
    have hx : adv g x = .gap ∨ adv g x = .nameGap := by
      cases g <;> simp_all [ends, adv, afterRun, ws_hex _ h1.1, ws_tchar _ h1.1]
    rcases hx with hx | hx
    · rw [hx, run_ws .gap (by simp) w h1.2]; decide
    · rw [hx, run_ws .nameGap (by simp) w h1.2]; decide

theorem run_token (g : Spot) (hg : g = .semi ∨ g = .equals) (t : Bytes) (ht : token t) :
    run g t = (if g = .semi then .extName else .word) := by
  obtain ⟨hne, hall⟩ := (token_iff t).mp ht
  cases t with
  | nil => exact absurd rfl hne
  | cons x t =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rw [run_cons]
    rcases hg with rfl | rfl
    · simp only [adv, tchar_ws _ hall.1, hall.1]
      exact run_tchar .extName (by simp) t hall.2
    · simp only [adv, tchar_ws _ hall.1, hall.1]
      exact run_tchar .word (by simp) t hall.2

theorem run_value {raw v : Bytes} (h : TokenOrQuoted raw v) : ends (run .equals raw) = true := by
  rcases h with ⟨ht, _⟩ | ⟨b, rfl, hb⟩
  · rw [run_token .equals (by simp) raw ht]; rfl
  · rw [run_append, run_append]
    have : run .equals [bDQUOTE] = .quoted := by decide
    rw [this, run_quoted hb]
    decide

theorem run_item (g : Spot) (hg : ends g = true) {w1 w2 nm vp : Bytes}
    (h1 : w1.all isWsp = true) (h2 : w2.all isWsp = true) (hn : token nm) (hv : VP vp) :
    ends (run g (w1 ++ [bSemi] ++ w2 ++ nm ++ vp)) = true := by
  rw [run_append, run_append, run_append, run_semi g hg w1 h1, run_ws .semi (by simp) w2 h2,
    run_token .semi (by simp) nm hn]
  simp only [↓reduceIte]
  rcases hv with rfl | ⟨w3, w4, raw, v, rfl, h3, h4, hr⟩
  · rfl
  · have he : run .extName (w3 ++ [bEq]) = .equals := by
      cases w3 with
      | nil => decide
      | cons x w =>
        simp only [List.all_cons, Bool.and_eq_true] at h3
        rw [List.cons_append, run_cons, run_append]
        have hx : adv .extName x = .nameGap := by simp [adv, ws_tchar _ h3.1, h3.1]
        rw [hx, run_ws .nameGap (by simp) w h3.2]
        decide
    rw [run_append, run_append, he, run_ws .equals (by simp) w4 h4]
    exact run_value hr

theorem run_exts (g : Spot) (hg : ends g = true) {e : Bytes} (he : Exts e) :
    ends (run g e) = true := by
  induction he generalizing g with
  | nil => exact hg
  | item h1 h2 hn hv _ ih =>
    rw [run_append]
    exact ih _ (run_item g hg h1 h2 hn hv)

/-! ## Every accepted line is in the grammar: what each spot still needs -/

/-- `EqPart`: `BWS "=" BWS chunk-ext-val`, then more extensions. -/
def EqPart (r : Bytes) : Prop :=
  ∃ w3 w4 raw v e, r = w3 ++ [bEq] ++ w4 ++ raw ++ e ∧ w3.all isWsp = true ∧
    w4.all isWsp = true ∧ TokenOrQuoted raw v ∧ Exts e

/-- After a nm: the rest of it is done; extensions or a value follow. -/
def VPL (r : Bytes) : Prop := Exts r ∨ EqPart r

/-- After ";": BWS, a nm, then the rest. -/
def AfterSemi (r : Bytes) : Prop :=
  ∃ w2 nm rest, r = w2 ++ nm ++ rest ∧ w2.all isWsp = true ∧ token nm ∧ VPL rest

/-- A nonempty `chunk-ext`. -/
def G (w : Bytes) : Prop := ∃ w1 r, w = w1 ++ [bSemi] ++ r ∧ w1.all isWsp = true ∧ AfterSemi r

theorem exts_of_G {w : Bytes} (h : G w) : Exts w := by
  obtain ⟨w1, r, rfl, h1, w2, nm, rest, rfl, h2, hn, hr⟩ := h
  rcases hr with hr | ⟨w3, w4, raw, v, e, rfl, h3, h4, hv, he⟩
  · have := Exts.item (vp := []) h1 h2 hn (Or.inl rfl) hr
    simpa using this
  · have := Exts.item (vp := w3 ++ [bEq] ++ w4 ++ raw) h1 h2 hn
      (Or.inr ⟨w3, w4, raw, v, rfl, h3, h4, hv⟩) he
    simpa using this

theorem G_ws {x : Http1Spec.Byte} (hx : isWsp x = true) {w : Bytes} (h : G w) : G (x :: w) := by
  obtain ⟨w1, r, rfl, h1, hr⟩ := h
  exact ⟨x :: w1, r, by simp, by simp [hx, h1], hr⟩

theorem G_semi {w : Bytes} (h : AfterSemi w) : G (bSemi :: w) := ⟨[], w, rfl, rfl, h⟩

theorem afterSemi_ws {x : Http1Spec.Byte} (hx : isWsp x = true) {w : Bytes} (h : AfterSemi w) :
    AfterSemi (x :: w) := by
  obtain ⟨w2, nm, rest, rfl, h2, hn, hr⟩ := h
  exact ⟨x :: w2, nm, rest, by simp, by simp [hx, h2], hn, hr⟩

theorem eqPart_ws {x : Http1Spec.Byte} (hx : isWsp x = true) {w : Bytes} (h : EqPart w) :
    EqPart (x :: w) := by
  obtain ⟨w3, w4, raw, v, e, rfl, h3, h4, hv, he⟩ := h
  exact ⟨x :: w3, w4, raw, v, e, by simp, by simp [hx, h3], h4, hv, he⟩

/-- What the bytes after a spot must be for the line to be in the grammar. -/
def R : Spot → Bytes → Prop
  | .start, w => ∃ h e, w = h ++ e ∧ h ≠ [] ∧ h.all isHexdig = true ∧ Exts e
  | .size, w => ∃ h e, w = h ++ e ∧ h.all isHexdig = true ∧ Exts e
  | .gap, w => G w
  | .semi, w => AfterSemi w
  | .extName, w => ∃ t r, w = t ++ r ∧ t.all isTchar = true ∧ VPL r
  | .nameGap, w => G w ∨ EqPart w
  | .equals, w => ∃ w4 raw v e, w = w4 ++ raw ++ e ∧ w4.all isWsp = true ∧
      TokenOrQuoted raw v ∧ Exts e
  | .word, w => ∃ t e, w = t ++ e ∧ t.all isTchar = true ∧ Exts e
  | .quoted, w => ∃ b v e, w = b ++ [bDQUOTE] ++ e ∧ QuotedBody b v ∧ Exts e
  | .escape, w => ∃ x b v e, w = x :: (b ++ [bDQUOTE] ++ e) ∧ isQuotedPairChar x = true ∧
      QuotedBody b v ∧ Exts e
  | .closed, w => Exts w
  | .bad, _ => False

theorem R_ends (g : Spot) (h : ends g = true) : R g [] := by
  cases g <;> simp [ends] at h
  · exact ⟨[], [], rfl, rfl, Exts.nil⟩
  · exact ⟨[], [], rfl, rfl, Or.inl Exts.nil⟩
  · exact ⟨[], [], rfl, rfl, Exts.nil⟩
  · exact Exts.nil

/-- After `afterRun` to `gap` or `semi`, the bytes from the run's end are
extensions. -/
theorem R_afterRun {x : Http1Spec.Byte} {w : Bytes} {more : Bool} {same : Spot} (hm : more = false)
    (h : R (afterRun x more same) w) : Exts (x :: w) := by
  subst hm
  simp only [afterRun, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hw : isWsp x = true
  · simp only [hw, ↓reduceIte, R] at h
    exact exts_of_G (G_ws hw h)
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hs : (x == bSemi) = true
    · simp only [hs, ↓reduceIte, R] at h
      have : x = bSemi := by simpa using hs
      subst this
      exact exts_of_G (G_semi h)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, R] at h

theorem R_step (g : Spot) (x : Http1Spec.Byte) (w : Bytes) (h : R (adv g x) w) : R g (x :: w) := by
  cases g with
  | start =>
    simp only [adv] at h
    by_cases hx : isHexdig x = true
    · simp only [hx, ↓reduceIte, R] at h
      obtain ⟨hs, e, rfl, hh, he⟩ := h
      exact ⟨x :: hs, e, rfl, by simp, by simp [hx, hh], he⟩
    · simp [hx, R] at h
  | size =>
    simp only [adv] at h
    by_cases hx : isHexdig x = true
    · simp only [afterRun, hx, ↓reduceIte, R] at h
      obtain ⟨hs, e, rfl, hh, he⟩ := h
      exact ⟨x :: hs, e, rfl, by simp [hx, hh], he⟩
    · exact ⟨[], x :: w, rfl, rfl, R_afterRun (by simpa using hx) h⟩
  | gap =>
    simp only [adv] at h
    by_cases hw : isWsp x = true
    · simp only [hw, ↓reduceIte, R] at h
      exact G_ws hw h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hs : (x == bSemi) = true
      · simp only [hs, ↓reduceIte, R] at h
        have : x = bSemi := by simpa using hs
        subst this
        exact G_semi h
      · simp [hs, R] at h
  | semi =>
    simp only [adv] at h
    by_cases hw : isWsp x = true
    · simp only [hw, ↓reduceIte, R] at h
      exact afterSemi_ws hw h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ht : isTchar x = true
      · simp only [ht, ↓reduceIte, R] at h
        obtain ⟨t, r, rfl, htt, hr⟩ := h
        exact ⟨[], x :: t, r, rfl, rfl, (token_iff _).mpr ⟨by simp, by simp [ht, htt]⟩, hr⟩
      · simp [ht, R] at h
  | extName =>
    simp only [adv] at h
    by_cases ht : isTchar x = true
    · simp only [ht, ↓reduceIte, R] at h
      obtain ⟨t, r, rfl, htt, hr⟩ := h
      exact ⟨x :: t, r, rfl, by simp [ht, htt], hr⟩
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hw : isWsp x = true
      · simp only [hw, ↓reduceIte, R] at h
        refine ⟨[], x :: w, rfl, rfl, ?_⟩
        rcases h with h | h
        · exact Or.inl (exts_of_G (G_ws hw h))
        · exact Or.inr (eqPart_ws hw h)
      · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hs : (x == bSemi) = true
        · simp only [hs, ↓reduceIte, R] at h
          have : x = bSemi := by simpa using hs
          subst this
          exact ⟨[], bSemi :: w, rfl, rfl, Or.inl (exts_of_G (G_semi h))⟩
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
          by_cases he : (x == bEq) = true
          · simp only [he, ↓reduceIte, R] at h
            have : x = bEq := by simpa using he
            subst this
            obtain ⟨w4, raw, v, e, rfl, h4, hv, hex⟩ := h
            exact ⟨[], _, rfl, rfl, Or.inr ⟨[], w4, raw, v, e, by simp, rfl, h4, hv, hex⟩⟩
          · simp [he, R] at h
  | nameGap =>
    simp only [adv] at h
    by_cases hw : isWsp x = true
    · simp only [hw, ↓reduceIte, R] at h
      rcases h with h | h
      · exact Or.inl (G_ws hw h)
      · exact Or.inr (eqPart_ws hw h)
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hs : (x == bSemi) = true
      · simp only [hs, ↓reduceIte, R] at h
        have : x = bSemi := by simpa using hs
        subst this
        exact Or.inl (G_semi h)
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
        by_cases he : (x == bEq) = true
        · simp only [he, ↓reduceIte, R] at h
          have : x = bEq := by simpa using he
          subst this
          obtain ⟨w4, raw, v, e, rfl, h4, hv, hex⟩ := h
          exact Or.inr ⟨[], w4, raw, v, e, by simp, rfl, h4, hv, hex⟩
        · simp [he, R] at h
  | equals =>
    simp only [adv] at h
    by_cases hw : isWsp x = true
    · simp only [hw, ↓reduceIte, R] at h
      obtain ⟨w4, raw, v, e, rfl, h4, hv, he⟩ := h
      exact ⟨x :: w4, raw, v, e, rfl, by simp [hw, h4], hv, he⟩
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ht : isTchar x = true
      · simp only [ht, ↓reduceIte, R] at h
        obtain ⟨t, e, rfl, htt, he⟩ := h
        exact ⟨[], x :: t, x :: t, e, rfl, rfl,
          Or.inl ⟨(token_iff _).mpr ⟨by simp, by simp [ht, htt]⟩, rfl⟩, he⟩
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hq : (x == bDQUOTE) = true
        · simp only [hq, ↓reduceIte, R] at h
          have : x = bDQUOTE := by simpa using hq
          subst this
          obtain ⟨b, v, e, rfl, hb, he⟩ := h
          exact ⟨[], [bDQUOTE] ++ b ++ [bDQUOTE], v, e, by simp, rfl,
            Or.inr ⟨b, rfl, hb⟩, he⟩
        · simp [hq, R] at h
  | word =>
    simp only [adv] at h
    by_cases ht : isTchar x = true
    · simp only [afterRun, ht, ↓reduceIte, R] at h
      obtain ⟨t, e, rfl, htt, he⟩ := h
      exact ⟨x :: t, e, rfl, by simp [ht, htt], he⟩
    · exact ⟨[], x :: w, rfl, rfl, R_afterRun (by simpa using ht) h⟩
  | quoted =>
    simp only [adv] at h
    by_cases hq : (x == bDQUOTE) = true
    · simp only [hq, ↓reduceIte, R] at h
      have : x = bDQUOTE := by simpa using hq
      subst this
      exact ⟨[], [], w, rfl, QuotedBody.nil, h⟩
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hb : (x == bBackslash) = true
      · simp only [hb, ↓reduceIte, R] at h
        have : x = bBackslash := by simpa using hb
        subst this
        obtain ⟨y, b, v, e, rfl, hy, hbody, he⟩ := h
        exact ⟨bBackslash :: y :: b, y :: v, e, by simp, QuotedBody.pair hy hbody, he⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hd : isQdtext x = true
        · simp only [hd, ↓reduceIte, R] at h
          obtain ⟨b, v, e, rfl, hbody, he⟩ := h
          exact ⟨x :: b, x :: v, e, by simp, QuotedBody.qdtext hd hbody, he⟩
        · simp [hd, R] at h
  | escape =>
    simp only [adv] at h
    by_cases hp : isQuotedPairChar x = true
    · simp only [hp, ↓reduceIte, R] at h
      obtain ⟨b, v, e, rfl, hbody, he⟩ := h
      exact ⟨x, b, v, e, by simp, hp, hbody, he⟩
    · simp [hp, R] at h
  | closed =>
    exact R_afterRun rfl h
  | bad => exact absurd h (by simp [adv, R])

theorem R_run (g : Spot) (w : Bytes) (h : ends (run g w) = true) : R g w := by
  induction w generalizing g with
  | nil => exact R_ends g h
  | cons x w ih => exact R_step g x w (ih _ h)

/-- The automaton accepts exactly the `chunk-size [ chunk-ext ]` lines of
RFC 9112 7.1, with BWS as a recipient parses it, and the size is the value of
the leading hex digits. -/
theorem line_iff (line : Bytes) (size : Nat) :
    (∃ exts, ChunkSizeLine BWS line size exts) ↔
      ends (run .start line) = true ∧ size = hexValue (line.takeWhile isHexdig) := by
  constructor
  · rintro ⟨exts, sz, ext, rfl, hsz, hv, hext⟩
    obtain ⟨hne, hall⟩ := (repMin1_iff isHexdig sz).mp hsz
    have he := (exts_iff ext).mpr ⟨exts, hext⟩
    refine ⟨?_, ?_⟩
    · cases sz with
      | nil => exact absurd rfl hne
      | cons x t =>
        simp only [List.all_cons, Bool.and_eq_true] at hall
        rw [List.cons_append, run_cons, run_append]
        simp only [adv, hall.1, ↓reduceIte]
        rw [run_hex t hall.2]
        exact run_exts .size rfl he
    · rw [takeWhile_hex_exts sz hall he, hv]
  · rintro ⟨hends, rfl⟩
    obtain ⟨h, e, rfl, hne, hh, he⟩ := R_run .start line hends
    obtain ⟨es, hes⟩ := (exts_iff e).mp he
    refine ⟨es, h, e, rfl, (repMin1_iff isHexdig h).mpr ⟨hne, hh⟩, ?_, hes⟩
    rw [takeWhile_hex_exts h hh he]

/-- Every spot but `bad` can still end a line, by bytes that hold no CR or
LF. -/
theorem reach (g : Spot) (hg : g ≠ .bad) :
    ∃ w, bCR ∉ w ∧ bLF ∉ w ∧ ends (run g w) = true := by
  cases g with
  | start => exact ⟨[0x30], by decide, by decide, by decide⟩
  | size => exact ⟨[], by decide, by decide, by decide⟩
  | gap => exact ⟨[bSemi, 0x61], by decide, by decide, by decide⟩
  | semi => exact ⟨[0x61], by decide, by decide, by decide⟩
  | extName => exact ⟨[], by decide, by decide, by decide⟩
  | nameGap => exact ⟨[bSemi, 0x61], by decide, by decide, by decide⟩
  | equals => exact ⟨[0x61], by decide, by decide, by decide⟩
  | word => exact ⟨[], by decide, by decide, by decide⟩
  | quoted => exact ⟨[bDQUOTE], by decide, by decide, by decide⟩
  | escape => exact ⟨[0x61, bDQUOTE], by decide, by decide, by decide⟩
  | closed => exact ⟨[], by decide, by decide, by decide⟩
  | bad => exact absurd rfl hg


end Http1ChunkLineFacts
