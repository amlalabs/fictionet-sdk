import Http1BridgeLinesLemmas
import Http1Reference

/-! # The lines of a request head, in the words of the RFC spec: the bridge

`Http1BridgeLinesFacts.ref` with the bounds `decoder.rs` gives the scanner for
a request head (`srvLB`), set against the reference of the RFC package
(`headOf`, `headFieldBytes`, `fieldLineTooLongB`). This file relates the
reference's lines (`split`) to the head the RFC reference reads from the same
octets. -/

namespace Http1Rfc.Lines

open Http1Spec Http1Spec.Ref Http1Spec.Ref.HeadFacts Http1BridgeLinesFacts

set_option autoImplicit false

/-- The bounds `decoder.rs` gives the scanner for a request head (`fn bounds` with server and head true). -/
def srvLB (lim : Limits) : LB :=
  ⟨true, 1, true, lim.maxMethod, lim.maxTarget, false, lim.maxHeader, true, lim.maxFieldLine, false⟩

/-- How many octets of `w` the reference reads before its verdict: the shortest settled prefix, or all of them. -/
def settledAt (B : LB) (w : Bytes) : Nat :=
  match first B w with
  | some (k, _) => k
  | none => w.length

@[simp] theorem srv_startLine (lim : Limits) : (srvLB lim).startLine = true := rfl
@[simp] theorem srv_empties (lim : Limits) : (srvLB lim).empties = 1 := rfl
@[simp] theorem srv_words (lim : Limits) : (srvLB lim).words = true := rfl
@[simp] theorem srv_maxMethod (lim : Limits) : (srvLB lim).maxMethod = lim.maxMethod := rfl
@[simp] theorem srv_maxTarget (lim : Limits) : (srvLB lim).maxTarget = lim.maxTarget := rfl
@[simp] theorem srv_whole (lim : Limits) : (srvLB lim).whole = false := rfl
@[simp] theorem srv_maxSection (lim : Limits) : (srvLB lim).maxSection = lim.maxHeader := rfl
@[simp] theorem srv_countsEnd (lim : Limits) : (srvLB lim).countsEnd = true := rfl
@[simp] theorem srv_maxLine (lim : Limits) : (srvLB lim).maxLine = lim.maxFieldLine := rfl
@[simp] theorem srv_lfFirst (lim : Limits) : (srvLB lim).lfFirst = false := rfl

/-! ## The empty line ignored before the request-line -/

theorem skipped_nil (lim : Limits) : skipped (srvLB lim) [] = 0 := by
  simp [skipped, srvLB]

theorem skipped_empty (lim : Limits) (ls : List Bytes) : skipped (srvLB lim) ([] :: ls) = 1 := by
  simp [skipped, srvLB]

theorem skipped_line (lim : Limits) (l : Bytes) (ls : List Bytes) (hl : l ≠ []) :
    skipped (srvLB lim) (l :: ls) = 0 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => simp [skipped, srvLB]

theorem started_srv (lim : Limits) (ls : List Bytes) :
    started (srvLB lim) ls = decide (skipped (srvLB lim) ls < ls.length) := by
  simp [started, srvLB]

theorem fieldLines_srv (lim : Limits) (ls : List Bytes) :
    fieldLines (srvLB lim) ls = ls.drop (skipped (srvLB lim) ls + 1) := by
  simp [fieldLines, srvLB]

/-- The lines after the ignored empty line: the start-line and the field lines,
once the start-line is in. -/
theorem drop_skipped_started (lim : Limits) (ls : List Bytes)
    (h : started (srvLB lim) ls = true) :
    ls.drop (skipped (srvLB lim) ls) =
      ls.getD (skipped (srvLB lim) ls) [] :: fieldLines (srvLB lim) ls := by
  rw [started_srv, decide_eq_true_eq] at h
  rw [fieldLines_srv]
  generalize skipped (srvLB lim) ls = s at h ⊢
  induction ls generalizing s with
  | nil => simp at h
  | cons a ls ih =>
    cases s with
    | zero => simp
    | succ s =>
      simp only [List.drop_succ_cons, List.getD_cons_succ]
      exact ih s (by simp at h; omega)

theorem drop_skipped_not_started (lim : Limits) (ls : List Bytes)
    (h : started (srvLB lim) ls = false) : ls.drop (skipped (srvLB lim) ls) = [] := by
  rw [started_srv] at h
  simp only [decide_eq_false_iff_not, Nat.not_lt] at h
  exact List.drop_of_length_le h

/-- The empty line a strict server ignores before the request-line. -/
theorem drop_server (lim : Limits) (ch : Choices) (hS : StrictServer ch) (ls : List Bytes)
    (X : Bytes) (hl : ∀ l ∈ ls, bLF ∉ l) (hX : ls = [] → (X.take 2 == CRLF) = false) :
    dropEmptyLines ch ch.emptyLinesBeforeRequest (joinLines ls ++ X) =
      joinLines (ls.drop (skipped (srvLB lim) ls)) ++ X := by
  rw [hS.empties]
  have hlf := hS.lf
  match ls, hl, hX with
  | [], _, hX =>
    rw [skipped_nil]
    simp [dropEmptyLines, hX rfl, hlf, joinLines_nil]
  | [] :: ls, _, _ =>
    rw [skipped_empty]
    simp [dropEmptyLines, joinLines_cons, CRLF]
  | (a :: l) :: ls, hl, _ =>
    rw [skipped_line lim _ _ (by simp)]
    have ha : bLF ∉ a :: l := hl _ (List.mem_cons_self ..)
    have h2 : ((joinLines ((a :: l) :: ls) ++ X).take 2 == CRLF) = false := by
      cases l with
      | nil =>
        have : bCR ≠ bLF := by decide
        simp [joinLines_cons, CRLF, this]
      | cons b l =>
        have hb : b ≠ bLF := fun e => ha (by simp [e])
        simp [joinLines_cons, CRLF, hb]
    simp [dropEmptyLines, h2, hlf]

/-! ## The field-line scanner over whole lines -/

theorem scanFieldLines_lines (start : Bytes) : ∀ (ls : List Bytes) (fuel : Nat) (acc : List Bytes)
    (X : Bytes), GoodLines ls → ls.length < fuel →
    scanFieldLines start fuel acc (joinLines ls ++ X) =
      scanFieldLines start (fuel - ls.length) (ls.reverse ++ acc) X
  | [], fuel, acc, X, _, _ => by simp [joinLines_nil]
  | l :: ls, fuel, acc, X, hg, hf => by
    obtain ⟨⟨hne, hl⟩, hg'⟩ := goodLines_cons.mp hg
    cases fuel with
    | zero => simp at hf
    | succ f =>
      have hr : readLine (joinLines (l :: ls) ++ X) = .line l (joinLines ls ++ X) := by
        rw [joinLines_cons, List.append_assoc, List.cons_append, List.cons_append]
        exact readLine_crlf _ hl
      simp only [scanFieldLines, hr, List.isEmpty_iff, hne, ↓reduceIte]
      rw [scanFieldLines_lines start ls f (l :: acc) X hg' (by simp at hf; omega)]
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      omega

theorem scanFieldLines_open (start : Bytes) (fuel : Nat) (acc : List Bytes) (t : Bytes)
    (ht : bLF ∉ t) : scanFieldLines start (fuel + 1) acc t = .inFields start acc.reverse t := by
  simp [scanFieldLines, readLine_noLF ht]

theorem scanFieldLines_bareLF (start : Bytes) (fuel : Nat) (acc : List Bytes) (t : Bytes)
    (ht : bLF ∉ t) (hc : t.getLast? ≠ some bCR) :
    scanFieldLines start (fuel + 1) acc (t ++ [bLF]) = .bareLF := by
  have hc' : (t.getLast? == some bCR) = false := by simpa using hc
  simp [scanFieldLines, readLine_split [] ht, hc']

theorem scanFieldLines_end (start : Bytes) (fuel : Nat) (acc : List Bytes) (r : Bytes) :
    scanFieldLines start (fuel + 1) acc (bCR :: bLF :: r) = .complete start acc.reverse r := by
  have : readLine (bCR :: bLF :: r) = .line [] r := readLine_crlf (l := []) r (by simp)
  simp [scanFieldLines, this]

theorem goodLines_length_le (ls : List Bytes) (hg : GoodLines ls) :
    ls.length ≤ (joinLines ls).length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [joinLines_cons]
    have := ih (goodLines_cons.mp hg).2
    simp only [List.length_cons, List.length_append]
    omega

/-- The head the RFC reference reads from a start-line, whole field lines and
more octets. -/
theorem scanHead_lines (st : Bytes) (fls : List Bytes) (X : Bytes) (hst : bLF ∉ st)
    (hg : GoodLines fls) :
    scanHead (joinLines (st :: fls) ++ X) =
      scanFieldLines st ((joinLines fls ++ X).length + 1 - fls.length) fls.reverse X := by
  rw [joinLines_cons, List.append_assoc, List.cons_append, List.cons_append]
  simp only [scanHead, readLine_crlf _ hst]
  have hle := goodLines_length_le fls hg
  rw [scanFieldLines_lines st fls _ [] X hg (by simp; omega)]
  simp

theorem afterLF_lines (st : Bytes) (fls : List Bytes) (X : Bytes) (hst : bLF ∉ st) :
    ((joinLines (st :: fls) ++ X).dropWhile (· != bLF)).drop 1 = joinLines fls ++ X := by
  rw [joinLines_cons, List.append_assoc, List.cons_append, List.cons_append]
  exact afterLF_crlf _ hst

/-! ## Field lines over their limit -/

/-- A line over the field-line limit, after field lines `seen` says hold a
proper field line or not. -/
def lineOverS (max : Nat) (seen : Bool) (l : Bytes) : Bool :=
  decide (clean l > max) && (seen || !startsWs l)

/-- A field line with no CR that does not start with whitespace. -/
def proper1 (l : Bytes) : Bool := !l.contains bCR && !startsWs l

/-- Some line of `ls` is over the limit, each judged after the lines before it. -/
def overLines (max : Nat) : Bool → List Bytes → Bool
  | _, [] => false
  | seen, l :: ls => lineOverS max seen l || overLines max (seen || proper1 l) ls

theorem overLines_snoc (max : Nat) : ∀ (seen : Bool) (ls : List Bytes) (l : Bytes),
    overLines max seen (ls ++ [l]) = (overLines max seen ls || lineOverS max (seen || ls.any proper1) l)
  | seen, [], l => by simp [overLines]
  | seen, a :: ls, l => by
    simp only [List.cons_append, overLines, overLines_snoc max _ ls l, List.any_cons, Bool.or_assoc]

theorem lineOver_eq (lim : Limits) (ls : List Bytes) (l : Bytes) :
    lineOver (srvLB lim) ls l =
      lineOverS lim.maxFieldLine ((fieldLines (srvLB lim) ls).any proper1) l := rfl

theorem tw_clean : ∀ (l r : Bytes), bLF ∉ l → (r = [] ∨ r.head? = some bCR ∨ r.head? = some bLF) →
    (l ++ r).takeWhile (fun x => x != bCR && x != bLF) = l.takeWhile (· != bCR)
  | [], r, _, hr => by
    rcases hr with rfl | hr | hr
    · rfl
    · cases r with
      | nil => rfl
      | cons y r => simp at hr; subst hr; simp
    · cases r with
      | nil => rfl
      | cons y r => simp at hr; subst hr; simp
  | x :: l, r, hl, hr => by
    simp only [List.mem_cons, not_or] at hl
    by_cases hx : x = bCR
    · subst hx; simp
    · have hx' : x ≠ bLF := Ne.symm hl.1
      simp [hx, hx', tw_clean l r hl.2 hr]

theorem go_check (max : Nat) (seen : Bool) (l r : Bytes) (hl : bLF ∉ l)
    (hr : r = [] ∨ r.head? = some bCR ∨ r.head? = some bLF) :
    (decide (((l ++ r).takeWhile (fun x => x != bCR && x != bLF)).length > max) &&
      (seen || !startsWs ((l ++ r).takeWhile (fun x => x != bCR && x != bLF)))) =
      lineOverS max seen l := by
  rw [tw_clean l r hl hr]
  unfold lineOverS clean
  by_cases hc : (l.takeWhile (· != bCR)).length > max
  · have hne : l.takeWhile (· != bCR) ≠ [] := by
      intro e; rw [e] at hc; simp at hc
    have e : startsWs l = startsWs (l.takeWhile (· != bCR)) := by
      conv => lhs; rw [← List.takeWhile_append_dropWhile (p := (· != bCR)) (l := l)]
      exact startsWs_append _ hne
    rw [e]
  · have hc' : decide ((l.takeWhile (· != bCR)).length > max) = false := by simpa using hc
    rw [hc']
    rfl

theorem go_lines (max : Nat) : ∀ (fls : List Bytes) (seen : Bool) (X : Bytes) (fuel : Nat),
    GoodLines fls → (joinLines fls ++ X).length < fuel →
    fieldLineTooLongGo max fuel seen (joinLines fls ++ X) =
      (overLines max seen fls || fieldLineTooLongGo max (fuel - fls.length) (seen || fls.any proper1) X)
  | [], seen, X, fuel, _, _ => by simp [joinLines_nil, overLines]
  | l :: fls, seen, X, fuel, hg, hf => by
    obtain ⟨⟨hne, hl⟩, hg'⟩ := goodLines_cons.mp hg
    cases fuel with
    | zero => simp at hf
    | succ f =>
      have e : joinLines (l :: fls) ++ X = l ++ (bCR :: bLF :: (joinLines fls ++ X)) := by
        simp [joinLines_cons]
      rw [tooLongGo_succ, e, go_check max seen l _ hl (Or.inr (Or.inl rfl)),
        readLine_crlf _ hl]
      simp only [List.isEmpty_iff, hne, ↓reduceIte]
      rw [go_lines max fls _ X f hg' (by rw [e] at hf; simp at hf ⊢; omega)]
      simp only [overLines, List.any_cons, List.length_cons, proper1]
      have hfu : f - fls.length = f + 1 - (fls.length + 1) := by omega
      rw [hfu]
      cases lineOverS max seen l <;> simp [Bool.or_assoc]

theorem go_open (max fuel : Nat) (seen : Bool) (t : Bytes) (ht : bLF ∉ t) :
    fieldLineTooLongGo max (fuel + 1) seen t = lineOverS max seen t := by
  rw [tooLongGo_succ]
  have := go_check max seen t [] ht (Or.inl rfl)
  rw [List.append_nil] at this
  rw [this, readLine_noLF ht]
  cases lineOverS max seen t <;> rfl

theorem go_bare (max fuel : Nat) (seen : Bool) (t : Bytes) (ht : bLF ∉ t)
    (hc : t.getLast? ≠ some bCR) :
    fieldLineTooLongGo max (fuel + 1) seen (t ++ [bLF]) = lineOverS max seen t := by
  rw [tooLongGo_succ, go_check max seen t [bLF] ht (Or.inr (Or.inr rfl))]
  have hc' : (t.getLast? == some bCR) = false := by simpa using hc
  rw [readLine_split [] ht, hc']
  cases lineOverS max seen t <;> rfl

theorem go_end (max fuel : Nat) (seen : Bool) (r : Bytes) :
    fieldLineTooLongGo max (fuel + 1) seen (bCR :: bLF :: r) = false := by
  rw [tooLongGo_succ]
  have : readLine (bCR :: bLF :: r) = .line [] r := readLine_crlf (l := []) r (by simp)
  simp [this]

/-- The field-line check of the RFC reference on whole field lines and more octets. -/
theorem fieldLineTooLongB_lines (max : Nat) (fls : List Bytes) (X : Bytes) (hg : GoodLines fls) :
    fieldLineTooLongB max (joinLines fls ++ X) =
      (overLines max false fls ||
        fieldLineTooLongGo max ((joinLines fls ++ X).length + 1 - fls.length) (fls.any proper1) X) := by
  unfold fieldLineTooLongB
  rw [go_lines max fls false X _ hg (Nat.lt_succ_self _)]
  simp

theorem fuel_pos (fls : List Bytes) (X : Bytes) (hg : GoodLines fls) :
    ∃ f, (joinLines fls ++ X).length + 1 - fls.length = f + 1 := by
  have := goodLines_length_le fls hg
  exact ⟨(joinLines fls ++ X).length - fls.length, by simp; omega⟩

/-! ## Offsets and sizes -/

theorem off_eq_join (ls : List Bytes) (k : Nat) : off ls k = (joinLines (ls.take k)).length := by
  rw [← off_length_eq]
  unfold off
  rw [List.take_length]

theorem join_take_drop (ls : List Bytes) (k : Nat) :
    (joinLines ls).length = (joinLines (ls.take k)).length + (joinLines (ls.drop k)).length := by
  conv => lhs; rw [← List.take_append_drop k ls]
  rw [joinLines_append, List.length_append]

theorem skipped_lt (lim : Limits) (ls : List Bytes) (h : started (srvLB lim) ls = true) :
    skipped (srvLB lim) ls + 1 ≤ ls.length := by
  rw [started_srv, decide_eq_true_eq] at h
  omega

theorem sec_srv (lim : Limits) (ls : List Bytes) :
    sec (srvLB lim) ls = off ls (skipped (srvLB lim) ls + 1) := by
  simp [sec, fieldStart, srvLB]

/-- The octets the section limit counts, once the start-line is in: the field
lines and the unfinished line. -/
theorem size_srv (lim : Limits) (ls : List Bytes) (t : Bytes) (h : started (srvLB lim) ls = true) :
    size (srvLB lim) ls t = (joinLines (fieldLines (srvLB lim) ls)).length + t.length := by
  have hk := skipped_lt lim ls h
  unfold size
  rw [sec_srv, off_length_eq, off_eq_join, join_take_drop ls (skipped (srvLB lim) ls + 1),
    fieldLines_srv]
  simp [srvLB]
  omega

theorem sec_le (lim : Limits) (ls : List Bytes) :
    off ls ls.length = sec (srvLB lim) ls + (joinLines (fieldLines (srvLB lim) ls)).length := by
  rw [sec_srv, off_length_eq, off_eq_join, join_take_drop ls (skipped (srvLB lim) ls + 1),
    fieldLines_srv]

/-! ## The head the RFC reference reads from the reference's lines -/

theorem good_fieldLines (lim : Limits) (ls : List Bytes) (hl : ∀ l ∈ ls, bLF ∉ l)
    (hfl : ∀ l ∈ fieldLines (srvLB lim) ls, l ≠ []) : GoodLines (fieldLines (srvLB lim) ls) := by
  intro l h
  refine ⟨hfl l h, hl l ?_⟩
  rw [fieldLines_srv] at h
  exact List.mem_of_mem_drop h

theorem startLine_noLF (lim : Limits) (ls : List Bytes) (hl : ∀ l ∈ ls, bLF ∉ l) :
    bLF ∉ ls.getD (skipped (srvLB lim) ls) [] := by
  rw [List.getD_eq_getElem?_getD]
  cases h : ls[skipped (srvLB lim) ls]? with
  | none => simp
  | some l => exact hl l (List.mem_of_getElem? h)

theorem headOf_lines (lim : Limits) (ch : Choices) (hS : StrictServer ch) (ls : List Bytes)
    (X : Bytes) (hl : ∀ l ∈ ls, bLF ∉ l) (hX : ls = [] → (X.take 2 == CRLF) = false) :
    headOf ch true (joinLines ls ++ X) =
        scanHead (joinLines (ls.drop (skipped (srvLB lim) ls)) ++ X) ∧
      headFieldBytes ch (joinLines ls ++ X) =
        ((joinLines (ls.drop (skipped (srvLB lim) ls)) ++ X).dropWhile (· != bLF)).drop 1 := by
  rw [headOf_server, headFieldBytes_eq, drop_server lim ch hS ls X hl hX]
  exact ⟨rfl, rfl⟩

theorem take2_noLF {t : Bytes} (ht : bLF ∉ t) : (t.take 2 == CRLF) = false := by
  match t with
  | [] => rfl
  | [_] => simp [CRLF]
  | a :: b :: r =>
    have hb : b ≠ bLF := fun e => ht (by simp [e])
    simp [CRLF, hb]

/-- An unfinished head: the start-line not in yet, or in with the field lines
read so far. -/
theorem bridge_open (lim : Limits) (ch : Choices) (hS : StrictServer ch) {q : Bytes}
    {ls : List Bytes} {t : Bytes} (hsp : split q = some (ls, t))
    (hfl : ∀ l ∈ fieldLines (srvLB lim) ls, l ≠ []) :
    (started (srvLB lim) ls = false → headOf ch true q = .inStart t ∧ headFieldBytes ch q = []) ∧
    (started (srvLB lim) ls = true →
      headOf ch true q = .inFields (ls.getD (skipped (srvLB lim) ls) []) (fieldLines (srvLB lim) ls) t ∧
      headFieldBytes ch q = joinLines (fieldLines (srvLB lim) ls) ++ t) := by
  obtain ⟨rfl, ht, hl⟩ := split_shape q ls t hsp
  obtain ⟨hh, hb⟩ := headOf_lines lim ch hS ls t hl (fun _ => take2_noLF ht)
  rw [hh, hb]
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · rw [drop_skipped_not_started lim ls hs, joinLines_nil, List.nil_append]
    exact ⟨scanHead_noLF ht, afterLF_noLF ht⟩
  · rw [drop_skipped_started lim ls hs]
    have hg := good_fieldLines lim ls hl hfl
    have hst := startLine_noLF lim ls hl
    rw [scanHead_lines _ _ _ hst hg, afterLF_lines _ _ _ hst]
    obtain ⟨f, hf⟩ := fuel_pos (fieldLines (srvLB lim) ls) t hg
    rw [hf, scanFieldLines_open _ _ _ _ ht, List.reverse_reverse]
    exact ⟨rfl, rfl⟩

/-- An LF with no CR before it, in a head not complete before it. -/
theorem bridge_bare (lim : Limits) (ch : Choices) (hS : StrictServer ch) {q : Bytes}
    {ls : List Bytes} {t : Bytes} (hsp : split q = some (ls, t)) (hc : t.getLast? ≠ some bCR)
    (hfl : ∀ l ∈ fieldLines (srvLB lim) ls, l ≠ []) :
    headOf ch true (q ++ [bLF]) = .bareLF ∧
    (started (srvLB lim) ls = false → headFieldBytes ch (q ++ [bLF]) = []) ∧
    (started (srvLB lim) ls = true →
      headFieldBytes ch (q ++ [bLF]) = joinLines (fieldLines (srvLB lim) ls) ++ (t ++ [bLF])) := by
  obtain ⟨rfl, ht, hl⟩ := split_shape q ls t hsp
  have hX : ls = [] → ((t ++ [bLF]).take 2 == CRLF) = false := by
    intro _
    match t, ht, hc with
    | [], _, _ => simp [CRLF]
    | [a], _, hc =>
      have ha : a ≠ bCR := fun e => hc (by simp [e])
      simp [CRLF, ha]
    | a :: b :: r, ht, _ =>
      have hb : b ≠ bLF := fun e => ht (by simp [e])
      simp [CRLF, hb]
  obtain ⟨hh, hb⟩ := headOf_lines lim ch hS ls (t ++ [bLF]) hl hX
  rw [List.append_assoc, hh, hb]
  have hc' : (t.getLast? == some bCR) = false := by simpa using hc
  cases hs : started (srvLB lim) ls with
  | false =>
    rw [drop_skipped_not_started lim ls hs, joinLines_nil, List.nil_append]
    refine ⟨?_, fun _ => ?_, fun h => by cases h⟩
    · simp [scanHead, readLine_split [] ht, hc']
    · rw [dropWhile_neLF_append [] ht]; rfl
  | true =>
    rw [drop_skipped_started lim ls hs]
    have hg := good_fieldLines lim ls hl hfl
    have hst := startLine_noLF lim ls hl
    rw [scanHead_lines _ _ _ hst hg, afterLF_lines _ _ _ hst]
    obtain ⟨f, hf⟩ := fuel_pos (fieldLines (srvLB lim) ls) (t ++ [bLF]) hg
    rw [hf, scanFieldLines_bareLF _ _ _ _ ht hc]
    simp

/-- The empty line that ends the head. -/
theorem bridge_done (lim : Limits) (ch : Choices) (hS : StrictServer ch) {q : Bytes}
    {ls : List Bytes} (hsp : split q = some (ls, [bCR])) (hs : started (srvLB lim) ls = true)
    (hfl : ∀ l ∈ fieldLines (srvLB lim) ls, l ≠ []) :
    headOf ch true (q ++ [bLF]) =
        .complete (ls.getD (skipped (srvLB lim) ls) []) (fieldLines (srvLB lim) ls) [] ∧
      headFieldBytes ch (q ++ [bLF]) = joinLines (fieldLines (srvLB lim) ls) ++ [bCR, bLF] := by
  obtain ⟨rfl, _, hl⟩ := split_shape q ls [bCR] hsp
  have hne : ls ≠ [] := by
    intro e; subst e; rw [started_srv, skipped_nil] at hs; simp at hs
  obtain ⟨hh, hb⟩ := headOf_lines lim ch hS ls [bCR, bLF] hl (fun e => absurd e hne)
  rw [List.append_assoc, List.singleton_append, hh, hb]
  rw [drop_skipped_started lim ls hs]
  have hg := good_fieldLines lim ls hl hfl
  have hst := startLine_noLF lim ls hl
  rw [scanHead_lines _ _ _ hst hg, afterLF_lines _ _ _ hst]
  obtain ⟨f, hf⟩ := fuel_pos (fieldLines (srvLB lim) ls) [bCR, bLF] hg
  rw [hf, scanFieldLines_end, List.reverse_reverse]
  exact ⟨rfl, rfl⟩

/-! ## A prefix no shorter prefix of which settles the head -/

theorem not_started_fieldLines (lim : Limits) (ls : List Bytes)
    (h : started (srvLB lim) ls = false) : fieldLines (srvLB lim) ls = [] := by
  rw [fieldLines_srv]
  rw [started_srv] at h
  simp only [decide_eq_false_iff_not, Nat.not_lt] at h
  exact List.drop_of_length_le (by omega)

/-- What holds of octets no prefix of which settles the head: they cut into
lines, no field line is empty, and once the start-line is in, the field lines
and the unfinished line are within the section limit and no field line is
over its own. -/
def St (lim : Limits) (q : Bytes) : Prop :=
  ∃ ls t, split q = some (ls, t) ∧ (∀ l ∈ fieldLines (srvLB lim) ls, l ≠ []) ∧
    (started (srvLB lim) ls = true → size (srvLB lim) ls t ≤ lim.maxHeader ∧
      overLines lim.maxFieldLine false (fieldLines (srvLB lim) ls) = false)

theorem st_nil (lim : Limits) : St lim [] := by
  refine ⟨[], [], split_nil, ?_, ?_⟩
  · intro l hl; rw [not_started_fieldLines lim [] (by rw [started_srv, skipped_nil]; rfl)] at hl
    cases hl
  · intro h; rw [started_srv, skipped_nil] at h; cases h

theorem st_snoc (lim : Limits) (q : Bytes) (x : Byte) (h : St lim q)
    (hv : verdictAt (srvLB lim) (q ++ [x]) = none) : St lim (q ++ [x]) := by
  obtain ⟨ls, t, hsp, hfl, hst⟩ := h
  by_cases hx : x = bLF
  · subst hx
    by_cases hc : t.getLast? = some bCR
    · rw [verdictAt_crlf _ q ls t hsp hc] at hv
      have hsp' : split (q ++ [bLF]) = some (ls ++ [t.dropLast], []) := by
        rw [split_snoc, hsp, splitStep_crlf _ _ hc]
      refine ⟨_, _, hsp', ?_⟩
      cases hs : started (srvLB lim) ls with
      | false =>
        by_cases hs2 : started (srvLB lim) (ls ++ [t.dropLast]) = true
        · have hl : ¬ (t.dropLast = [] ∧ ls.length < (srvLB lim).empties) := by
            rintro ⟨h1, h2⟩
            rw [h1, (skip_snoc _ ls hs h2).2] at hs2
            cases hs2
          rw [(start_snoc _ ls _ hs hl).2.2]
          refine ⟨by simp, fun _ => ⟨?_, rfl⟩⟩
          rw [size_srv lim _ _ hs2, (start_snoc _ ls _ hs hl).2.2]
          simp [joinLines_nil]
        · have hs2' : started (srvLB lim) (ls ++ [t.dropLast]) = false := by simpa using hs2
          rw [not_started_fieldLines lim _ hs2']
          exact ⟨by simp, fun h => by rw [hs2'] at h; cases h⟩
      | true =>
        have hfs := fieldLines_snoc _ ls t.dropLast hs
        have hs' := started_snoc _ ls t.dropLast hs
        unfold closeVerdict at hv
        rw [hs] at hv
        simp only [↓reduceIte] at hv
        cases he : t.dropLast.isEmpty
        · rw [he] at hv
          cases ho : lineOver (srvLB lim) ls t.dropLast
          · rw [ho] at hv
            by_cases hz : size (srvLB lim) (ls ++ [t.dropLast]) [] > (srvLB lim).maxSection
            · simp only [hz, ↓reduceIte] at hv; cases hv
            · rw [hfs]
              refine ⟨?_, fun _ => ⟨by simpa [srvLB] using hz, ?_⟩⟩
              · intro l hl
                rcases List.mem_append.mp hl with hl | hl
                · exact hfl l hl
                · simp only [List.mem_singleton] at hl
                  subst hl
                  simpa using he
              · rw [overLines_snoc, (hst hs).2]
                rw [lineOver_eq] at ho
                simpa using ho
          · rw [ho] at hv; simp at hv
        · rw [he] at hv; simp at hv
    · rw [verdictAt_bare _ q ls t hsp hc] at hv
      cases hv
  · rw [verdictAt_other _ q x ls t hsp hx] at hv
    refine ⟨ls, t ++ [x], by rw [split_snoc, hsp, splitStep_other _ _ _ hx], hfl, fun hs => ?_⟩
    refine ⟨?_, (hst hs).2⟩
    unfold openVerdict at hv
    rw [hs] at hv
    simp only [Bool.true_or, ↓reduceIte] at hv
    by_cases hz : size (srvLB lim) ls (t ++ [x]) > (srvLB lim).maxSection
    · simp only [hz, ↓reduceIte] at hv; cases hv
    · simpa [srvLB] using hz

theorem take_succ_eq (w : Bytes) (n : Nat) (h : n < w.length) :
    w.take (n + 1) = w.take n ++ [w[n]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  rfl

theorem st_take (lim : Limits) (w : Bytes) : ∀ n, n ≤ w.length → NoDec (srvLB lim) w n →
    St lim (w.take n)
  | 0, _, _ => by simpa using st_nil lim
  | n + 1, hn, hd => by
    have ih := st_take lim w n (by omega) (fun k h1 h2 => hd k h1 (by omega))
    rw [take_succ_eq w n (by omega)]
    exact st_snoc lim _ _ ih (by
      have := hd (n + 1) (by omega) (Nat.le_refl _)
      rwa [take_succ_eq w n (by omega)] at this)

/-! ## The octet that settles the head -/

theorem flaw_nil (lim : Limits) : flaw (srvLB lim) [] = none := by
  simp [flaw]

theorem open_nil : open_ [] = [] := rfl

/-- Before the start-line is in, an unsettled prefix has no flaw in its
unfinished line. -/
theorem flaw_open_none (lim : Limits) {q : Bytes} {ls : List Bytes} {t : Bytes}
    (hsp : split q = some (ls, t)) (hs : started (srvLB lim) ls = false)
    (hq : q ≠ [] → verdictAt (srvLB lim) q = none) : flaw (srvLB lim) (open_ t) = none := by
  cases t with
  | nil => exact flaw_nil lim
  | cons y t =>
    have hne : q ≠ [] := by
      intro e; subst e; rw [split_nil] at hsp; cases hsp
    have h := hq hne
    unfold verdictAt at h
    rw [hsp] at h
    simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    unfold openVerdict at h
    rw [hs] at h
    simp only [srv_whole, srv_words, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Option.map_eq_none_iff] at h
    exact h

theorem open_crlf {t : Bytes} (hc : t.getLast? = some bCR) : open_ t = t.dropLast := by
  simp [open_, hc]

theorem open_other {t : Bytes} (hc : t.getLast? ≠ some bCR) : open_ t = t := by
  have : (t.getLast? == some bCR) = false := by simpa using hc
  simp [open_, this]

/-- How the octet after an unsettled prefix settles the head. -/
theorem step (lim : Limits) {q : Bytes} {x : Byte} {v : Out} {ls : List Bytes} {t : Bytes}
    (hsp : split q = some (ls, t)) (hq : q ≠ [] → verdictAt (srvLB lim) q = none)
    (hv : verdictAt (srvLB lim) (q ++ [x]) = some v) :
    (x ≠ bLF ∧ started (srvLB lim) ls = true ∧ v = .tooLarge ∧
      size (srvLB lim) ls (t ++ [x]) > lim.maxHeader) ∨
    (x ≠ bLF ∧ started (srvLB lim) ls = false ∧ ∃ f, v = .start f ∧
      flaw (srvLB lim) (open_ (t ++ [x])) = some f ∧ flaw (srvLB lim) (open_ t) = none) ∨
    (x = bLF ∧ t = [bCR] ∧ started (srvLB lim) ls = true ∧
      ((v = .done (q.length + 1) ∧
          ¬ (joinLines (fieldLines (srvLB lim) ls)).length + 2 > lim.maxHeader) ∨
        (v = .doneOver (q.length + 1) ∧
          (joinLines (fieldLines (srvLB lim) ls)).length + 2 > lim.maxHeader))) ∨
    (x = bLF ∧ t.getLast? = some bCR ∧ t.dropLast ≠ [] ∧ started (srvLB lim) ls = true ∧
      v = .tooLarge ∧ (lineOver (srvLB lim) ls t.dropLast = true ∨
        size (srvLB lim) (ls ++ [t.dropLast]) [] > lim.maxHeader)) ∨
    (x = bLF ∧ t.getLast? ≠ some bCR ∧ started (srvLB lim) ls = false ∧ v = .bareLF) ∨
    (x = bLF ∧ t.getLast? ≠ some bCR ∧ started (srvLB lim) ls = true ∧
      (v = .bareLFOver ↔
        ((joinLines (fieldLines (srvLB lim) ls)).length + t.length + 1 > lim.maxHeader ∨
          lineOver (srvLB lim) ls t = true)) ∧
      (v = .bareLFOver ∨ v = .bareLF)) := by
  by_cases hx : x = bLF
  · subst hx
    by_cases hc : t.getLast? = some bCR
    · rw [verdictAt_crlf _ q ls t hsp hc] at hv
      unfold closeVerdict at hv
      cases hs : started (srvLB lim) ls with
      | false =>
        exfalso
        have hf := flaw_open_none lim hsp hs hq
        rw [open_crlf hc] at hf
        rw [hs] at hv
        simp only [Bool.false_eq_true, ↓reduceIte] at hv
        by_cases hs2 : started (srvLB lim) (ls ++ [t.dropLast]) = true
        · simp [hs2, hf] at hv
        · simp [hs2] at hv
      | true =>
        rw [hs] at hv
        simp only [↓reduceIte] at hv
        cases he : t.dropLast.isEmpty
        · rw [he] at hv
          simp only [Bool.false_eq_true, ↓reduceIte] at hv
          right; right; right; left
          refine ⟨rfl, hc, by simpa using he, rfl, ?_⟩
          cases ho : lineOver (srvLB lim) ls t.dropLast
          · rw [ho] at hv
            by_cases hz : size (srvLB lim) (ls ++ [t.dropLast]) [] > (srvLB lim).maxSection
            · simp only [hz, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at hv
              exact ⟨hv.symm, Or.inr (by simpa [srvLB] using hz)⟩
            · simp at hz hv; omega
          · rw [ho] at hv
            simp only [↓reduceIte, Option.some.injEq] at hv
            exact ⟨hv.symm, Or.inl rfl⟩
        · rw [he] at hv
          simp only [↓reduceIte, Option.some.injEq] at hv
          right; right; left
          have ht : t = [bCR] := by
            obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hc
            simp only [List.dropLast_concat, List.isEmpty_iff] at he
            subst he; rfl
          subst ht
          refine ⟨rfl, rfl, rfl, ?_⟩
          have hlen := split_length q ls [bCR] hsp
          have hsec := sec_le lim ls
          have hcnt : q.length + 1 - sec (srvLB lim) ls =
              (joinLines (fieldLines (srvLB lim) ls)).length + 2 := by
            simp at hlen; omega
          simp only [srv_countsEnd, srv_whole, srv_maxSection, Bool.not_false, Bool.true_and,
            ↓reduceIte] at hv
          rw [hcnt] at hv
          by_cases hz : (joinLines (fieldLines (srvLB lim) ls)).length + 2 > lim.maxHeader
          · simp only [hz, decide_true, ↓reduceIte] at hv
            exact Or.inr ⟨hv.symm, hz⟩
          · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hv
            exact Or.inl ⟨hv.symm, hz⟩
    · rw [verdictAt_bare _ q ls t hsp hc] at hv
      simp only [Option.some.injEq] at hv
      unfold bareVerdict at hv
      cases hs : started (srvLB lim) ls with
      | false =>
        right; right; right; right; left
        refine ⟨rfl, hc, rfl, ?_⟩
        have hf := flaw_open_none lim hsp hs hq
        rw [open_other hc] at hf
        rw [hs] at hv
        simp only [srv_startLine, srv_words, Bool.not_false, Bool.and_self, ↓reduceIte, hf] at hv
        exact hv.symm
      | true =>
        right; right; right; right; right
        refine ⟨rfl, hc, rfl, ?_⟩
        rw [hs] at hv
        have hsec := sec_le lim ls
        have hcnt : off ls ls.length + t.length + 1 - sec (srvLB lim) ls =
            (joinLines (fieldLines (srvLB lim) ls)).length + t.length + 1 := by omega
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.true_and, srv_lfFirst, Bool.not_false] at hv
        rw [hcnt] at hv
        by_cases hz : (joinLines (fieldLines (srvLB lim) ls)).length + t.length + 1 > lim.maxHeader
        · have hz' : (joinLines (fieldLines (srvLB lim) ls)).length + t.length + 1 >
              (srvLB lim).maxSection := hz
          simp only [hz', decide_true, Bool.true_or, ↓reduceIte] at hv
          subst hv
          exact ⟨by simp [hz], Or.inl rfl⟩
        · have hz' : ¬ (joinLines (fieldLines (srvLB lim) ls)).length + t.length + 1 >
              (srvLB lim).maxSection := hz
          cases ho : lineOver (srvLB lim) ls t
          · simp only [hz', decide_false, ho, Bool.or_false,
              Bool.false_eq_true, ↓reduceIte] at hv
            subst hv
            exact ⟨by simp [hz], Or.inr rfl⟩
          · simp only [ho, Bool.or_true, ↓reduceIte] at hv
            subst hv
            exact ⟨by simp, Or.inl rfl⟩
  · rw [verdictAt_other _ q x ls t hsp hx] at hv
    unfold openVerdict at hv
    cases hs : started (srvLB lim) ls with
    | true =>
      left
      refine ⟨hx, rfl, ?_⟩
      rw [hs] at hv
      simp only [Bool.true_or, ↓reduceIte] at hv
      by_cases hz : size (srvLB lim) ls (t ++ [x]) > (srvLB lim).maxSection
      · simp only [hz, ↓reduceIte, Option.some.injEq] at hv
        exact ⟨hv.symm, hz⟩
      · simp at hz hv; omega
    | false =>
      right; left
      refine ⟨hx, rfl, ?_⟩
      rw [hs] at hv
      simp only [srv_whole, srv_words, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hv
      cases hf : flaw (srvLB lim) (open_ (t ++ [x])) with
      | none => rw [hf] at hv; cases hv
      | some f =>
        refine ⟨f, ?_, rfl, flaw_open_none lim hsp hs hq⟩
        rw [hf] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        exact hv.symm

end Http1Rfc.Lines

#print axioms Http1Rfc.Lines.st_take
#print axioms Http1Rfc.Lines.bridge_open
#print axioms Http1Rfc.Lines.bridge_bare
#print axioms Http1Rfc.Lines.bridge_done
#print axioms Http1Rfc.Lines.step
