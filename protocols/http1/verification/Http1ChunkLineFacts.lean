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

/-! ## The size digits -/

theorem takeWhile_of_all {α : Type} (p : α → Bool) (l : List α) (h : l.all p = true) :
    l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.takeWhile_cons_of_pos h.1, ih h.2]

theorem takeWhile_length_iff {α : Type} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length = l.length ↔ l.all p = true := by
  induction l with
  | nil => simp
  | cons x xs ih => by_cases hx : p x <;> simp [hx, ih]

theorem run_start_size (l : Bytes) :
    (run .start l = .start → l = []) ∧ (run .start l = .size → l.all isHexdig = true) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | append_singleton l x ih =>
    rw [run_append, run_cons, run_nil]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases hr : run .start l <;> rw [hr] at h <;> simp [adv, afterRun] at h <;>
        (try split at h) <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
        simp_all
    · cases hr : run .start l with
      | start =>
        rw [hr] at h
        rw [ih.1 hr]
        simp only [adv] at h
        split at h <;> simp_all
      | size =>
        rw [hr] at h
        simp only [adv, afterRun] at h
        split at h
        · simp_all
        · split at h <;> (try split at h) <;> simp_all
      | bad => rw [hr] at h; cases h
      | _ =>
        rw [hr] at h
        simp only [adv, afterRun] at h
        (repeat' split at h) <;> simp_all

theorem run_hex_any (l : Bytes) (hl : l.all isHexdig = true) :
    run .start l = .start ∨ run .start l = .size := by
  cases l with
  | nil => exact Or.inl rfl
  | cons x t =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    right
    rw [run_cons]
    simp only [adv, hl.1, ↓reduceIte]
    exact run_hex t hl.2

/-- The value of the leading hex digits after one more byte: a digit taken
into the size, or nothing new. -/
theorem digits_step (l : Bytes) (x : Http1Spec.Byte) :
    hexValue ((l ++ [x]).takeWhile isHexdig) =
      if adv (run .start l) x = .size then hexValue (l.takeWhile isHexdig) * 16 + hexDigitVal x
      else hexValue (l.takeWhile isHexdig) := by
  by_cases hl : l.all isHexdig = true
  · have hw : l.takeWhile isHexdig = l := takeWhile_of_all isHexdig l hl
    by_cases hx : isHexdig x = true
    · have hs : adv (run .start l) x = .size := by
        rcases run_hex_any l hl with h | h <;> rw [h] <;> simp [adv, afterRun, hx]
      simp only [hs, ↓reduceIte]
      rw [hw, takeWhile_of_all isHexdig (l ++ [x]) (by simp [hl, hx])]
      simp [hexValue, List.foldl_append]
    · have hs : adv (run .start l) x ≠ .size := by
        rcases run_hex_any l hl with h | h <;> rw [h] <;> simp [adv, afterRun, hx]
        all_goals (repeat' split) <;> simp
      simp only [hs, ↓reduceIte]
      rw [List.takeWhile_append, hw]
      simp [hx]
  · have hs : adv (run .start l) x ≠ .size := by
      intro h
      cases hr : run .start l with
      | start => exact hl (by rw [(run_start_size l).1 hr]; rfl)
      | size => exact hl ((run_start_size l).2 hr)
      | _ => rw [hr] at h; simp [adv, afterRun] at h; try ((repeat' split at h) <;> simp_all)
    simp only [hs, ↓reduceIte]
    rw [List.takeWhile_append]
    have : (l.takeWhile isHexdig).length ≠ l.length := by
      intro he
      exact hl ((takeWhile_length_iff isHexdig l).mp he)
    simp [this]


/-! ## The line, CR and LF included -/

/-- Each bare CR read as SP (RFC 9112 2.2). -/
def norm (l : Bytes) : Bytes := l.map (fun x => if x == bCR then bSP else x)

theorem norm_append (a b : Bytes) : norm (a ++ b) = norm a ++ norm b := by simp [norm]

theorem norm_single (x : Http1Spec.Byte) (hx : x ≠ bCR) : norm [x] = [x] := by
  simp [norm, hx]

theorem norm_cr : norm [bCR] = [bSP] := by decide

theorem norm_of_no_cr (l : Bytes) (h : bCR ∉ l) : norm l = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [norm, List.map_cons] at ih ⊢
    rw [ih h.2]
    simp [Ne.symm h.1]

theorem normCR_iff (ch : Choices) (raw line : Bytes) :
    NormCR ch raw line ↔ line = norm raw ∧ (ch.bareCR = .reject → bCR ∉ raw) := by
  unfold NormCR
  cases ch.bareCR with
  | reject =>
    constructor
    · rintro ⟨h, hl⟩
      subst hl
      exact ⟨(norm_of_no_cr _ h).symm, fun _ => h⟩
    · rintro ⟨rfl, h⟩
      have h := h rfl
      exact ⟨h, norm_of_no_cr raw h⟩
  | replaceWithSP =>
    simp [norm]

/-- The size line of a chunk with its CRLF, as the spec's `RecvChunk` reads it
(RFC 9112 2.2, 7.1, 7.1.1). The last chunk's line is the case of size 0. -/
def LineOk (ch : Choices) (s : Bytes) (size : Nat) : Prop :=
  ∃ raw line exts, s = raw ++ CRLF ∧ bLF ∉ raw ∧ NormCR ch raw line ∧
    ChunkSizeLine BWS line size exts

theorem lineOk_iff (ch : Choices) (s : Bytes) (size : Nat) :
    LineOk ch s size ↔ ∃ raw, s = raw ++ CRLF ∧ bLF ∉ raw ∧ (ch.bareCR = .reject → bCR ∉ raw) ∧
      ends (run .start (norm raw)) = true ∧ size = hexValue ((norm raw).takeWhile isHexdig) := by
  constructor
  · rintro ⟨raw, line, exts, rfl, hl, hn, hc⟩
    obtain ⟨rfl, hr⟩ := (normCR_iff ch raw line).mp hn
    obtain ⟨he, hs⟩ := (line_iff _ size).mp ⟨exts, hc⟩
    exact ⟨raw, rfl, hl, hr, he, hs⟩
  · rintro ⟨raw, rfl, hl, hr, he, hs⟩
    obtain ⟨exts, hc⟩ := (line_iff _ size).mpr ⟨he, hs⟩
    exact ⟨raw, norm raw, exts, rfl, hl, (normCR_iff ch raw _).mpr ⟨rfl, hr⟩, hc⟩

theorem lineOk_lf {ch : Choices} {s : Bytes} {size : Nat} (h : LineOk ch s size) : bLF ∈ s := by
  obtain ⟨raw, _, _, rfl, _⟩ := h
  simp [CRLF]

/-- A line holds one LF, at its end: no line is a proper prefix of another. -/
theorem lineOk_prefix {ch : Choices} {a b : Bytes} {x y : Nat} (ha : LineOk ch a x)
    (hb : LineOk ch b y) (hab : a <+: b) : a = b := by
  obtain ⟨ra, _, _, rfl, hla, _⟩ := ha
  obtain ⟨rb, _, _, rfl, hlb, _⟩ := hb
  obtain ⟨t, ht⟩ := hab
  simp only [CRLF, List.append_assoc] at ht
  rcases List.append_eq_append_iff.mp ht with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · -- `rb` is `ra` and more: its LF-free bytes would hold `ra`'s LF
    cases a' with
    | nil => simp at h1; subst h1; rfl
    | cons z a' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      cases a' with
      | nil => simp at h2; exact absurd h2.1 (by decide)
      | cons w a' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, _⟩ := h2
        exact absurd (by rw [h1]; simp) hlb
  · -- `ra` is `rb` and more
    cases c' with
    | nil => simp at h1; subst h1; rfl
    | cons z c' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      cases c' with
      | nil => simp at h2
      | cons w c' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, _⟩ := h2
        exact absurd (by rw [h1]; simp) hla

/-- The size a line gives is fixed by the line. -/
theorem lineOk_size {ch : Choices} {s : Bytes} {x y : Nat} (hx : LineOk ch s x)
    (hy : LineOk ch s y) : x = y := by
  obtain ⟨ra, rfl, _, _, _, rfl⟩ := (lineOk_iff ch _ x).mp hx
  obtain ⟨rb, hrb, _, _, _, rfl⟩ := (lineOk_iff ch _ y).mp hy
  simp only [CRLF] at hrb
  have := List.append_inj_left' hrb (by rfl)
  rw [this]

/-- Bytes that some line can still start with. -/
def Viable (ch : Choices) (p : Bytes) : Prop := ∃ ext size, LineOk ch (p ++ ext) size

theorem viable_prefix {ch : Choices} {a b : Bytes} (h : Viable ch (a ++ b)) : Viable ch a := by
  obtain ⟨ext, size, h⟩ := h
  exact ⟨b ++ ext, size, by simpa using h⟩

/-- Where a line's CRLF can fall against bytes `p` that hold no LF and the
byte `x` after them. -/
theorem split3 {raw p ext : Bytes} {x : Http1Spec.Byte} (h : raw ++ CRLF = p ++ x :: ext)
    (hp : bLF ∉ p) :
    (raw = p ∧ x = bCR ∧ ext = [bLF]) ∨ (∃ r, raw = p ++ x :: r) ∨
      (p = raw ++ [bCR] ∧ x = bLF ∧ ext = []) := by
  simp only [CRLF] at h
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · cases a' with
    | nil =>
      simp at h1 h2
      exact Or.inl ⟨h1.symm, h2.1.symm, h2.2.symm⟩
    | cons z a' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      cases a' with
      | nil =>
        simp at h2
        exact Or.inr (Or.inr ⟨h1, h2.1.symm, h2.2⟩)
      | cons w a' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, _⟩ := h2
        exact absurd (by rw [h1]; simp) hp
  · cases c' with
    | nil =>
      simp at h1 h2
      exact Or.inl ⟨h1, h2.1, h2.2⟩
    | cons z c' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      exact Or.inr (Or.inl ⟨c', h1⟩)

/-! ## The reader -/

/-- Whether a bare CR is read as SP. -/
def isReplace (ch : Choices) : Bool := ch.bareCR == .replaceWithSP

theorem isReplace_iff (ch : Choices) : isReplace ch = false ↔ ch.bareCR = .reject := by
  unfold isReplace
  cases ch.bareCR <;> decide

/-- The line reader: where the bytes read end in the grammar (`g`), whether a
CR waits for the byte after it (`cr`), and the size so far (`v`); or done, with
the size; or refused. -/
inductive St where
  | running (g : Spot) (cr : Bool) (v : Nat)
  | done (v : Nat)
  | failed
deriving DecidableEq

/-- A byte with no CR waiting. -/
def fresh (ch : Choices) (g : Spot) (v : Nat) (x : Http1Spec.Byte) : St :=
  if x == bCR then
    (if ends g || (isReplace ch && adv g bSP != .bad) then .running g true v else .failed)
  else if x == bLF then .failed
  else if adv g x = .bad then .failed
  else .running (adv g x) false (if adv g x = .size then v * 16 + hexDigitVal x else v)

/-- One byte. -/
def step (ch : Choices) : St → Http1Spec.Byte → St
  | .running g true v, x =>
    if x == bLF then (if ends g then .done v else .failed)
    else if !isReplace ch then .failed
    else if adv g bSP = .bad then .failed
    else fresh ch (adv g bSP) v x
  | .running g false v, x => fresh ch g v x
  | s, _ => s

/-- The reader's start. -/
def init : St := .running .start false 0

/-- The reader takes bytes one at a time until it is done or refuses. -/
def afeed (ch : Choices) : St → Bytes → St × Bytes
  | s, [] => (s, [])
  | .running g cr v, x :: l => afeed ch (step ch (.running g cr v) x) l
  | s, x :: l => (s, x :: l)

/-- The bytes `p` read so far end at `g` with size `v`. -/
def Pre (ch : Choices) (p : Bytes) (g : Spot) (v : Nat) : Prop :=
  bLF ∉ p ∧ (ch.bareCR = .reject → bCR ∉ p) ∧ run .start (norm p) = g ∧ g ≠ .bad ∧
    v = hexValue ((norm p).takeWhile isHexdig)

/-- What the reader's state says about the bytes `p` it has read. -/
def Inv (ch : Choices) (p : Bytes) : St → Prop
  | .running g false v => Pre ch p g v ∧ p.getLast? ≠ some bCR
  | .running g true v => ∃ q, p = q ++ [bCR] ∧ Pre ch q g v ∧
      (ends g = true ∨ (isReplace ch = true ∧ adv g bSP ≠ .bad))
  | _ => False

theorem inv_init (ch : Choices) : Inv ch [] init := by
  refine ⟨⟨by simp, by simp, rfl, by decide, rfl⟩, by simp⟩

theorem inv_no_lf {ch : Choices} {p : Bytes} {s : St} (h : Inv ch p s) : bLF ∉ p := by
  match s, h with
  | .running g false v, ⟨hp, _⟩ => exact hp.1
  | .running g true v, ⟨q, hq, hp, _⟩ =>
    subst hq
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hp.1, by decide⟩

theorem inv_not_line {ch : Choices} {p : Bytes} {s : St} (h : Inv ch p s) (n : Nat) (v : Nat) :
    ¬ LineOk ch (p.take n) v := fun hl =>
  inv_no_lf h (List.mem_of_mem_take (lineOk_lf hl))

/-- Bytes the reader has read without refusing can still start a line. -/
theorem viable_of_pre {ch : Choices} {p : Bytes} {g : Spot} {v : Nat} (hp : Pre ch p g v) :
    Viable ch p := by
  obtain ⟨hlf, hcr, hg, hb, _⟩ := hp
  obtain ⟨w, hwc, hwl, hw⟩ := reach g hb
  refine ⟨w ++ CRLF, hexValue ((norm (p ++ w)).takeWhile isHexdig), ?_⟩
  refine (lineOk_iff ch _ _).mpr ⟨p ++ w, by simp, ?_, ?_, ?_, rfl⟩
  · simp [hlf, hwl]
  · intro hr
    simp [hcr hr, hwc]
  · rw [norm_append, norm_of_no_cr w hwc, run_append, hg]
    exact hw

theorem inv_viable {ch : Choices} {p : Bytes} {s : St} (h : Inv ch p s) : Viable ch p := by
  match s, h with
  | .running g false v, ⟨hp, _⟩ => exact viable_of_pre hp
  | .running g true v, ⟨q, hq, hp, hend⟩ =>
    subst hq
    obtain ⟨hlf, hcr, hg, hb, hv⟩ := hp
    rcases hend with he | ⟨hrep, hsp⟩
    · refine ⟨[bLF], v, (lineOk_iff ch _ _).mpr ⟨q, by simp [CRLF], hlf, hcr, by rw [hg]; exact he, hv⟩⟩
    · have hrej : ch.bareCR ≠ .reject := by
        intro h; rw [← isReplace_iff] at h; rw [h] at hrep; cases hrep
      have := viable_of_pre (ch := ch) (p := q ++ [bCR]) (g := adv g bSP)
        (v := hexValue ((norm (q ++ [bCR])).takeWhile isHexdig))
        ⟨by simp [hlf]; decide, fun h => absurd h hrej,
          by rw [norm_append, norm_cr, run_append, hg]; rfl, hsp, rfl⟩
      exact this

/-- What one byte after `p` leads to. -/
def StepOk (ch : Choices) (p : Bytes) (x : Http1Spec.Byte) : St → Prop
  | .done v => LineOk ch (p ++ [x]) v
  | .failed => ¬ Viable ch (p ++ [x])
  | s => Inv ch (p ++ [x]) s

theorem hex_size_step {ch : Choices} {p : Bytes} {g : Spot} {v : Nat} (hp : Pre ch p g v)
    (x : Http1Spec.Byte) (hx : x ≠ bCR) :
    hexValue ((norm (p ++ [x])).takeWhile isHexdig) =
      if adv g x = .size then v * 16 + hexDigitVal x else v := by
  obtain ⟨_, _, hg, _, hv⟩ := hp
  rw [norm_append, norm_single x hx, digits_step, hg, hv]

theorem fresh_ok {ch : Choices} {p : Bytes} {g : Spot} {v : Nat} (hp : Pre ch p g v)
    (x : Http1Spec.Byte) (hl : x = bLF → p.getLast? ≠ some bCR) :
    StepOk ch p x (fresh ch g v x) := by
  obtain ⟨hlf, hcr, hg, hb, hv⟩ := hp
  unfold fresh
  by_cases hxc : x = bCR
  · subst hxc
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hok : (ends g || (isReplace ch && adv g bSP != .bad)) = true
    · simp only [hok, ↓reduceIte, StepOk, Inv]
      refine ⟨p, rfl, ⟨hlf, hcr, hg, hb, hv⟩, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
      exact hok
    · simp only [hok, Bool.false_eq_true, ↓reduceIte, StepOk]
      rintro ⟨ext, size, hline⟩
      obtain ⟨raw, hs, hrl, hrc, he, _⟩ := (lineOk_iff ch _ _).mp hline
      simp only [List.append_assoc, List.singleton_append] at hs
      rcases split3 hs.symm hlf with ⟨rfl, _, _⟩ | ⟨r, rfl⟩ | ⟨_, h, _⟩
      · rw [hg] at he
        simp [he] at hok
      · simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, not_or, not_and,
          Decidable.not_not] at hok
        by_cases hrep : isReplace ch = true
        · rw [norm_append, List.singleton_append.symm.trans rfl, norm_append, norm_cr,
            run_append, run_append, hg, run_cons, run_nil, hok.2 hrep, run_bad] at he
          · cases he
        · rw [Bool.not_eq_true, isReplace_iff] at hrep
          exact hrc hrep (by simp)
      · exact absurd h (by decide)
  · have hxc' : (x == bCR) = false := by simpa using hxc
    simp only [hxc', Bool.false_eq_true, ↓reduceIte]
    by_cases hxl : x = bLF
    · subst hxl
      simp only [beq_self_eq_true, ↓reduceIte, StepOk]
      rintro ⟨ext, size, hline⟩
      obtain ⟨raw, hs, hrl, _, _, _⟩ := (lineOk_iff ch _ _).mp hline
      simp only [List.append_assoc, List.singleton_append] at hs
      rcases split3 hs.symm hlf with ⟨_, h, _⟩ | ⟨r, rfl⟩ | ⟨rfl, _, _⟩
      · exact absurd h (by decide)
      · exact hrl (by simp)
      · exact hl rfl (by simp)
    · have hxl' : (x == bLF) = false := by simpa using hxl
      simp only [hxl', Bool.false_eq_true, ↓reduceIte]
      by_cases hbad : adv g x = .bad
      · simp only [hbad, ↓reduceIte, StepOk]
        rintro ⟨ext, size, hline⟩
        obtain ⟨raw, hs, hrl, _, he, _⟩ := (lineOk_iff ch _ _).mp hline
        simp only [List.append_assoc, List.singleton_append] at hs
        rcases split3 hs.symm hlf with ⟨_, h, _⟩ | ⟨r, rfl⟩ | ⟨_, h, _⟩
        · exact hxc h
        · rw [norm_append, ← List.singleton_append, norm_append, norm_single x hxc,
            run_append, run_append, hg, run_cons, run_nil, hbad, run_bad] at he
          cases he
        · exact hxl h
      · simp only [hbad, ↓reduceIte, StepOk, Inv]
        refine ⟨⟨by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hlf, fun h => hxl h.symm⟩,
          fun h => by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hcr h, fun h => hxc h.symm⟩,
          ?_, hbad, ?_⟩, by simp [hxc]⟩
        · rw [norm_append, norm_single x hxc, run_append, hg, run_cons, run_nil]
        · exact (hex_size_step ⟨hlf, hcr, hg, hb, hv⟩ x hxc).symm

theorem step_ok {ch : Choices} {p : Bytes} {s : St} (h : Inv ch p s) (x : Http1Spec.Byte) :
    StepOk ch p x (step ch s x) := by
  match s, h with
  | .running g false v, ⟨hp, hlast⟩ =>
    exact fresh_ok hp x (fun _ => hlast)
  | .running g true v, ⟨q, hq, hp, hend⟩ =>
    subst hq
    obtain ⟨hlf, hcr, hg, hb, hv⟩ := hp
    unfold step
    by_cases hxl : x = bLF
    · subst hxl
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases he : ends g = true
      · simp only [he, ↓reduceIte, StepOk]
        exact (lineOk_iff ch _ _).mpr ⟨q, by simp [CRLF], hlf, hcr, by rw [hg]; exact he, hv⟩
      · simp only [he, Bool.false_eq_true, ↓reduceIte, StepOk]
        rintro ⟨ext, size, hline⟩
        obtain ⟨raw, hs, hrl, _, hre, _⟩ := (lineOk_iff ch _ _).mp hline
        simp only [List.append_assoc, List.singleton_append] at hs
        rcases split3 hs.symm hlf with ⟨rfl, _, _⟩ | ⟨r, rfl⟩ | ⟨_, h, _⟩
        · rw [hg] at hre; exact he hre
        · simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
            List.cons.injEq, true_and] at hs
          cases r with
          | nil => simp [CRLF] at hs; exact absurd hs.1 (by decide)
          | cons y r =>
            simp only [List.cons_append, CRLF, List.cons.injEq] at hs
            obtain ⟨rfl, _⟩ := hs
            exact hrl (by simp)
        · exact absurd h (by decide)
    · have hxl' : (x == bLF) = false := by simpa using hxl
      simp only [hxl', Bool.false_eq_true, ↓reduceIte]
      have hnot : ∀ ext size, LineOk ch (q ++ [bCR] ++ [x] ++ ext) size →
          ∃ r, ∃ raw, raw = q ++ bCR :: r ∧ LineOk ch (q ++ [bCR] ++ [x] ++ ext) size ∧
            (ch.bareCR = .reject → bCR ∉ raw) ∧ ends (run .start (norm raw)) = true := by
        intro ext size hline
        obtain ⟨raw, hs, hrl, hrc, hre, _⟩ := (lineOk_iff ch _ _).mp hline
        have hs' : raw ++ CRLF = q ++ bCR :: (x :: ext) := by simpa using hs.symm
        rcases split3 hs' hlf with ⟨_, _, h⟩ | ⟨r, rfl⟩ | ⟨_, h, _⟩
        · simp at h; exact absurd h.1 hxl
        · exact ⟨r, _, rfl, hline, hrc, hre⟩
        · exact absurd h (by decide)
      by_cases hrep : isReplace ch = true
      · simp only [hrep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hsp : adv g bSP = .bad
        · simp only [hsp, ↓reduceIte, StepOk]
          rintro ⟨ext, size, hline⟩
          obtain ⟨r, raw, rfl, _, _, hre⟩ := hnot ext size (by simpa using hline)
          rw [norm_append, ← List.singleton_append, norm_append, norm_cr, run_append,
            run_append, hg, run_cons, run_nil, hsp, run_bad] at hre
          cases hre
        · simp only [hsp, ↓reduceIte]
          have hrej : ch.bareCR ≠ .reject := by
            intro h; rw [← isReplace_iff] at h; rw [h] at hrep; cases hrep
          have hpre : Pre ch (q ++ [bCR]) (adv g bSP)
              (hexValue ((norm (q ++ [bCR])).takeWhile isHexdig)) :=
            ⟨by simp [hlf]; decide, fun h => absurd h hrej,
              by rw [norm_append, norm_cr, run_append, hg]; rfl, hsp, rfl⟩
          have hv' : hexValue ((norm (q ++ [bCR])).takeWhile isHexdig) = v := by
            rw [norm_append, norm_cr, digits_step, hg, ← hv]
            have : adv g bSP ≠ .size := by cases g <;> decide
            simp [this]
          rw [hv'] at hpre
          exact fresh_ok hpre x (fun h => absurd h hxl)
      · simp only [Bool.not_eq_true] at hrep
        simp only [hrep, Bool.not_false, ↓reduceIte, StepOk]
        rintro ⟨ext, size, hline⟩
        obtain ⟨r, raw, rfl, _, hrc, _⟩ := hnot ext size (by simpa using hline)
        exact hrc ((isReplace_iff ch).mp hrep) (by simp)

/-! ## What the reader does on any input -/

/-- The reader on the bytes `l` after `p`: the first line, the first byte
after which no line can follow, or that every byte can still begin a line. -/
def Trace (ch : Choices) (p l : Bytes) : St × Bytes → Prop
  | (.done v, rest) => ∃ k, k ≤ l.length ∧ rest = l.drop k ∧ LineOk ch (p ++ l.take k) v ∧
      ∀ j < k, ∀ w, ¬ LineOk ch (p ++ l.take j) w
  | (.failed, rest) => ∃ k, 0 < k ∧ k ≤ l.length ∧ rest = l.drop k ∧
      Viable ch (p ++ l.take (k - 1)) ∧ ¬ Viable ch (p ++ l.take k) ∧
      ∀ j < k, ∀ w, ¬ LineOk ch (p ++ l.take j) w
  | (s, rest) => rest = [] ∧ Inv ch (p ++ l) s

theorem afeed_stop (ch : Choices) (s : St) (hs : ∀ g cr v, s ≠ .running g cr v) (l : Bytes) :
    afeed ch s l = (s, l) := by
  cases l with
  | nil => rfl
  | cons x l =>
    cases s with
    | running g cr v => exact absurd rfl (hs g cr v)
    | done v => rfl
    | failed => rfl

theorem trace {ch : Choices} {p : Bytes} {s : St} (h : Inv ch p s) (l : Bytes) :
    Trace ch p l (afeed ch s l) := by
  induction l generalizing p s with
  | nil =>
    match s, h with
    | .running g cr v, h => exact ⟨rfl, by simpa using h⟩
  | cons x l ih =>
    match s, h with
    | .running g cr v, h =>
      have hstep := step_ok h x
      have hrun : afeed ch (.running g cr v) (x :: l) = afeed ch (step ch (.running g cr v) x) l :=
        rfl
      rw [hrun]
      have hj0 : ∀ w, ¬ LineOk ch p w := fun w hl => inv_not_line h p.length w (by simpa using hl)
      cases hs : step ch (.running g cr v) x with
      | done w =>
        rw [hs] at hstep
        rw [afeed_stop ch _ (by simp) l]
        refine ⟨1, by simp, rfl, by simpa [StepOk] using hstep, fun j hj w' => ?_⟩
        have : j = 0 := by omega
        subst this
        simpa using hj0 w'
      | failed =>
        rw [hs] at hstep
        rw [afeed_stop ch _ (by simp) l]
        refine ⟨1, by simp, by simp, rfl, by simpa using inv_viable h, by simpa [StepOk] using hstep,
          fun j hj w' => ?_⟩
        have : j = 0 := by omega
        subst this
        simpa using hj0 w'
      | running g' cr' v' =>
        rw [hs] at hstep
        have hinv : Inv ch (p ++ [x]) (.running g' cr' v') := hstep
        have := ih hinv
        cases hr : afeed ch (.running g' cr' v') l with
        | mk s' rest =>
          rw [hr] at this
          cases s' with
          | done w =>
            obtain ⟨k, hk, hrest, hline, hbefore⟩ := this
            refine ⟨k + 1, by simp [hk], by simp [hrest], by simpa using hline, fun j hj w' => ?_⟩
            cases j with
            | zero => simpa using hj0 w'
            | succ j => simpa using hbefore j (by omega) w'
          | failed =>
            obtain ⟨k, hk0, hk, hrest, hv, hnv, hbefore⟩ := this
            refine ⟨k + 1, by omega, by simp [hk], by simp [hrest], ?_, by simpa using hnv,
              fun j hj w' => ?_⟩
            · have : k + 1 - 1 = (k - 1) + 1 := by omega
              rw [this]
              simpa using hv
            · cases j with
              | zero => simpa using hj0 w'
              | succ j => simpa using hbefore j (by omega) w'
          | running g'' cr'' v'' =>
            obtain ⟨hrest, hinv'⟩ := this
            exact ⟨hrest, by simpa using hinv'⟩

theorem afeed_suffix (ch : Choices) (s : St) (l : Bytes) :
    ∃ k, k ≤ l.length ∧ (afeed ch s l).2 = l.drop k := by
  induction l generalizing s with
  | nil => exact ⟨0, le_refl _, rfl⟩
  | cons x l ih =>
    cases s with
    | running g cr v =>
      obtain ⟨k, hk, he⟩ := ih (step ch (.running g cr v) x)
      exact ⟨k + 1, by simp [hk], he⟩
    | done v => exact ⟨0, by simp, rfl⟩
    | failed => exact ⟨0, by simp, rfl⟩

/-! ## The reader's verdict, in the spec's terms -/

/-- What some bytes are to a chunk-line reader: a line of `n` bytes with its
size, the first `n` bytes refused, or bytes that can still start a line. -/
inductive Outcome where
  | line (n size : Nat)
  | broken (n : Nat)
  | viable

open Classical in
/-- The outcome of the bytes `l`, from the spec alone: the line they start with,
if any; else, if they can still start one, that; else the shortest prefix
that cannot. -/
noncomputable def outcome (ch : Choices) (l : Bytes) : Outcome :=
  if h : ∃ n size, n ≤ l.length ∧ LineOk ch (l.take n) size then
    .line (choose h) (choose (choose_spec h))
  else if hv : Viable ch l then .viable
  else .broken (Nat.find (p := fun k => ¬ Viable ch (l.take k)) ⟨l.length, by simpa using hv⟩)

theorem line_unique {ch : Choices} {l : Bytes} {n m x y : Nat} (hn : n ≤ l.length)
    (hm : m ≤ l.length) (hx : LineOk ch (l.take n) x) (hy : LineOk ch (l.take m) y) :
    n = m ∧ x = y := by
  have heq : l.take n = l.take m := by
    rcases Nat.le_total n m with h | h
    · exact lineOk_prefix hx hy (List.take_prefix_take_left h)
    · exact (lineOk_prefix hy hx (List.take_prefix_take_left h)).symm
  have hlen := congrArg List.length heq
  simp only [List.length_take] at hlen
  refine ⟨by omega, ?_⟩
  rw [heq] at hx
  exact lineOk_size hx hy

open Classical in
/-- The reader's verdict on any input is `outcome`: the spec's first line,
first refusal, or still viable. -/
theorem afeed_outcome (ch : Choices) (l : Bytes) :
    outcome ch l = match afeed ch init l with
      | (.done v, rest) => .line (l.length - rest.length) v
      | (.failed, rest) => .broken (l.length - rest.length)
      | (.running _ _ _, _) => .viable := by
  have ht := trace (inv_init ch) l
  cases hf : afeed ch init l with
  | mk s rest =>
    rw [hf] at ht
    cases s with
    | done v =>
      simp only [Trace, List.nil_append] at ht
      obtain ⟨k, hk, rfl, hline, _⟩ := ht
      have hex : ∃ n size, n ≤ l.length ∧ LineOk ch (l.take n) size := ⟨k, v, hk, hline⟩
      simp only [outcome, hex, dite_true, List.length_drop]
      have hs := Classical.choose_spec (Classical.choose_spec hex)
      obtain ⟨h1, h2⟩ := line_unique hs.1 hk hs.2 hline
      simp only [Outcome.line.injEq]
      exact ⟨by omega, h2⟩
    | failed =>
      simp only [Trace, List.nil_append] at ht
      obtain ⟨k, hk0, hk, rfl, hv, hnv, hbefore⟩ := ht
      have hno : ¬ ∃ n size, n ≤ l.length ∧ LineOk ch (l.take n) size := by
        rintro ⟨n, size, hn, hline⟩
        by_cases hnk : n < k
        · exact hbefore n hnk size hline
        · have hpre : l.take k <+: l.take n := List.take_prefix_take_left (by omega)
          obtain ⟨t, ht⟩ := hpre
          exact hnv (viable_prefix (b := t) ⟨[], size, by rw [ht]; simpa using hline⟩)
      have hnl : ¬ Viable ch l := by
        intro hl
        apply hnv
        have : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
        rw [this] at hl
        exact viable_prefix hl
      simp only [outcome, hno, dite_false, hnl, List.length_drop]
      have hk' : l.length - (l.length - k) = k := by omega
      rw [hk', Outcome.broken.injEq, Nat.find_eq_iff]
      refine ⟨hnv, fun j hj => ?_⟩
      intro hnj
      apply hnj
      have hpre : l.take j <+: l.take (k - 1) := List.take_prefix_take_left (by omega)
      obtain ⟨t, ht⟩ := hpre
      exact viable_prefix (b := t) (by rw [ht]; exact hv)
    | running g cr v =>
      simp only [Trace, List.nil_append] at ht
      obtain ⟨_, hinv⟩ := ht
      have hno : ¬ ∃ n size, n ≤ l.length ∧ LineOk ch (l.take n) size := by
        rintro ⟨n, size, _, hline⟩
        exact inv_not_line hinv n size hline
      simp only [outcome, hno, inv_viable hinv, ↓reduceDIte]

/-- Bytes read without a CR waiting have left the start once there is one. -/
theorem inv_start {ch : Choices} {p : Bytes} {g : Spot} {cr : Bool} {v : Nat}
    (h : Inv ch p (.running g cr v)) (hp : p ≠ []) : cr = true ∨ g ≠ .start := by
  cases cr with
  | true => exact Or.inl rfl
  | false =>
    right
    obtain ⟨⟨_, _, hg, _, _⟩, _⟩ := h
    intro hs
    rw [hs] at hg
    have := (run_start_size (norm p)).1 hg
    simp [norm] at this
    exact hp this

#print axioms line_iff
#print axioms trace
#print axioms afeed_outcome

end Http1ChunkLineFacts
