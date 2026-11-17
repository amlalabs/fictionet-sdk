import Http1Satisfiable.Whole

/-!
# Every parse of a response head has the same status code and field names

`respHeadDecodes` reads a head as lines (RFC 9112 2.1, 2.2), a status-line
(RFC 9112 4) and field lines with obs-fold replaced (RFC 9112 5, 5.2). The
lines are fixed by the octets; the status code is fixed by the status-line; a
field name is the token before the first colon of its first physical line, so
obs-fold replacement cannot change it.
-/

namespace Http1Spec

set_option autoImplicit false

/-! ## Lines -/

theorem lineEnd_shape {ch : Choices} {l t : Bytes} (h : LineEnd ch l t) :
    t = CRLF ∨ (t = [bLF] ∧ l.getLast? ≠ some bCR) := by
  rcases h with h | ⟨_, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨h1, h2⟩

theorem takeWhile_crlf (x : Bytes) : (CRLF ++ x).takeWhile (· != bLF) = [bCR] := by
  show List.takeWhile _ (bCR :: bLF :: x) = [bCR]
  rw [List.takeWhile_cons, ite_eq_left (by decide), List.takeWhile_cons, ite_eq_right (by decide)]

theorem takeWhile_lf (x : Bytes) : ([bLF] ++ x).takeWhile (· != bLF) = [] := by
  show List.takeWhile _ (bLF :: x) = []
  rw [List.takeWhile_cons, ite_eq_right (by decide)]

theorem noLF_pos {a : Bytes} (ha : bLF ∉ a) : ∀ c ∈ a, (c != bLF) = true :=
  fun _ hc => bne_iff_ne.mpr (fun he => ha (he ▸ hc))

theorem line_unique {ch : Choices} {a t x a' t' x' : Bytes} (ha : bLF ∉ a) (ha' : bLF ∉ a')
    (ht : LineEnd ch a t) (ht' : LineEnd ch a' t') (h : a ++ t ++ x = a' ++ t' ++ x') :
    a = a' ∧ t = t' ∧ x = x' := by
  have key := congrArg (List.takeWhile (· != bLF)) h
  simp only [List.append_assoc] at key
  rw [List.takeWhile_append_of_pos (noLF_pos ha), List.takeWhile_append_of_pos (noLF_pos ha')] at key
  rcases lineEnd_shape ht with rfl | ⟨rfl, hl⟩ <;> rcases lineEnd_shape ht' with rfl | ⟨rfl, hl'⟩
  · rw [takeWhile_crlf, takeWhile_crlf] at key
    have := List.append_cancel_right key
    subst this
    exact ⟨rfl, rfl, by simpa using h⟩
  · rw [takeWhile_crlf, takeWhile_lf, List.append_nil] at key
    subst key
    simp at hl'
  · rw [takeWhile_lf, takeWhile_crlf, List.append_nil] at key
    subst key
    simp at hl
  · rw [takeWhile_lf, takeWhile_lf, List.append_nil, List.append_nil] at key
    subst key
    exact ⟨rfl, rfl, by simpa using h⟩

theorem concat_cons (e : Bytes) (es : List Bytes) : concat (e :: es) = e ++ concat es := rfl

/-- The empty lines before a start-line and the start-line are fixed by the octets. -/
theorem start_unique {ch : Choices} {es es' : List Bytes} {st stT R st' stT' R' : Bytes}
    (hes : ∀ e ∈ es, LineEnd ch [] e) (hes' : ∀ e ∈ es', LineEnd ch [] e)
    (hst : st ≠ []) (hst' : st' ≠ []) (hlf : bLF ∉ st) (hlf' : bLF ∉ st')
    (hT : LineEnd ch st stT) (hT' : LineEnd ch st' stT')
    (h : concat es ++ st ++ stT ++ R = concat es' ++ st' ++ stT' ++ R') :
    st = st' ∧ stT = stT' ∧ R = R' := by
  induction es generalizing es' with
  | nil =>
    cases es' with
    | nil =>
      simp only [concat, List.foldr_nil, List.nil_append] at h
      exact line_unique hlf hlf' hT hT' h
    | cons e' es'' =>
      have h2 : st ++ stT ++ R = [] ++ e' ++ (concat es'' ++ st' ++ stT' ++ R') := by
        simpa [concat_cons, concat, List.append_assoc] using h
      exact absurd (line_unique hlf (by simp) hT (hes' e' List.mem_cons_self) h2).1 hst
  | cons e es ih =>
    cases es' with
    | nil =>
      have h2 : [] ++ e ++ (concat es ++ st ++ stT ++ R) = st' ++ stT' ++ R' := by
        simpa [concat_cons, concat, List.append_assoc] using h
      exact absurd (line_unique (by simp) hlf' (hes e List.mem_cons_self) hT' h2).1.symm hst'
    | cons e' es'' =>
      have h2 : [] ++ e ++ (concat es ++ st ++ stT ++ R) = [] ++ e' ++ (concat es'' ++ st' ++ stT' ++ R') := by
        simpa [concat_cons, concat, List.append_assoc] using h
      obtain ⟨_, _, h3⟩ := line_unique (by simp) (by simp) (hes e List.mem_cons_self)
        (hes' e' List.mem_cons_self) h2
      exact ih (fun x hx => hes x (List.mem_cons_of_mem _ hx))
        (es' := es'') (fun x hx => hes' x (List.mem_cons_of_mem _ hx)) h3

/-- The field lines up to the empty line are fixed by the octets. -/
theorem lines_unique {ch : Choices} {ls ls' endT endT' R R' : Bytes} {fls fls' : List Bytes}
    (hl : Lines ch ls fls) (hl' : Lines ch ls' fls') (he : LineEnd ch [] endT)
    (he' : LineEnd ch [] endT') (h : ls ++ endT ++ R = ls' ++ endT' ++ R') : fls = fls' ∧ R = R' := by
  induction hl generalizing ls' fls' with
  | nil =>
    cases hl' with
    | nil =>
      simp only [List.nil_append] at h
      exact ⟨rfl, (line_unique (a := []) (a' := []) (by simp) (by simp) he he' (by simpa using h)).2.2⟩
    | @cons l' t' rest' ls'' hn' hf' ht' _ =>
      have h2 : [] ++ endT ++ R = l' ++ t' ++ (rest' ++ endT' ++ R') := by
        simpa [List.append_assoc] using h
      exact absurd (line_unique (by simp) hf' he ht' h2).1.symm hn'
  | @cons l t rest ls hn hf ht _ ih =>
    cases hl' with
    | nil =>
      have h2 : l ++ t ++ (rest ++ endT ++ R) = [] ++ endT' ++ R' := by
        simpa [List.append_assoc] using h
      exact absurd (line_unique hf (by simp) ht he' h2).1 hn
    | @cons l' t' rest' ls'' hn' hf' ht' hl'' =>
      have h2 : l ++ t ++ (rest ++ endT ++ R) = l' ++ t' ++ (rest' ++ endT' ++ R') := by
        simpa [List.append_assoc] using h
      obtain ⟨rfl, _, h3⟩ := line_unique hf hf' ht ht' h2
      obtain ⟨rfl, hR⟩ := ih hl'' h3
      exact ⟨rfl, hR⟩

/-- A header section is split into the same start-line and field lines by every
reading. -/
theorem headSplit_unique {ch : Choices} {srv : Bool} {s st rest st' rest' : Bytes}
    {fls fls' : List Bytes} (h : HeadSplit ch srv s st fls rest)
    (h' : HeadSplit ch srv s st' fls' rest') : st = st' ∧ fls = fls' := by
  obtain ⟨⟨es, _, stT, ls, endT, hs, _, _, hes, _, hlf, hT, hl, he⟩, hst⟩ := h
  obtain ⟨⟨es', _, stT', ls', endT', hs', _, _, hes', _, hlf', hT', hl', he'⟩, hst'⟩ := h'
  have h2 : concat es ++ st ++ stT ++ (ls ++ endT ++ rest) =
      concat es' ++ st' ++ stT' ++ (ls' ++ endT' ++ rest') := by
    simpa [List.append_assoc] using hs.symm.trans hs'
  obtain ⟨rfl, _, h3⟩ := start_unique hes hes' hst hst' hlf hlf' hT hT' h2
  exact ⟨rfl, (lines_unique hl hl' he he' h3).1⟩

/-! ## The status code -/

/-- The three octets after the HTTP-version of a status-line, with the
whitespace a lenient parse skips (RFC 9112 4). -/
def codeAt (raw : Bytes) : Bytes :=
  (((raw.dropWhile isLenientWs).drop 8).dropWhile isLenientWs).take 3

theorem digit_facts (d : Nat) (hd : d < 10) :
    isLenientWs (0x30 + d).toUInt8 = false ∧ (0x30 + d).toUInt8 ≠ bSP ∧
      (0x30 + d).toUInt8 ≠ bCR := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨
    d = 9) with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem version_render (v : Version) :
    v.render = [0x48, 0x54, 0x54, 0x50, 0x2F, (0x30 + v.major).toUInt8, bDot,
      (0x30 + v.minor).toUInt8] := by
  unfold Version.render
  rfl

theorem code3_shape (c : Nat) :
    ∃ a b d, code3 c = [a, b, d] ∧ isLenientWs a = false ∧ a ≠ bSP ∧ a ≠ bCR ∧
      b ≠ bSP ∧ b ≠ bCR ∧ d ≠ bSP ∧ d ≠ bCR := by
  obtain ⟨h1, h2, h3⟩ := digit_facts (c / 100 % 10) (Nat.mod_lt _ (by decide))
  obtain ⟨_, h5, h6⟩ := digit_facts (c / 10 % 10) (Nat.mod_lt _ (by decide))
  obtain ⟨_, h8, h9⟩ := digit_facts (c % 10) (Nat.mod_lt _ (by decide))
  exact ⟨_, _, _, rfl, h1, h2, h3, h5, h6, h8, h9⟩

theorem codeAt_render (v : Version) (c : Nat) (rest : Bytes) :
    codeAt (v.render ++ [bSP] ++ code3 c ++ rest) = code3 c := by
  obtain ⟨a, b, d, hc, ha, _⟩ := code3_shape c
  unfold codeAt
  rw [version_render, hc]
  simp only [List.cons_append, List.nil_append]
  rw [List.dropWhile_cons, ite_eq_right (by decide)]
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [List.dropWhile_cons, ite_eq_left (by decide), List.dropWhile_cons, ite_eq_right (by rw [ha]; decide)]
  rfl

theorem codeAt_lenient (w0 vt w1 ct tail : Bytes) (v : Version) (c : Nat)
    (hw0 : w0.all isLenientWs = true) (hw1 : w1.all isLenientWs = true)
    (hvt : vt = v.render) (hct : ct = code3 c) :
    codeAt (w0 ++ vt ++ w1 ++ ct ++ tail) = code3 c := by
  obtain ⟨a, b, d, hc, ha, _⟩ := code3_shape c
  unfold codeAt
  subst hvt hct
  have hpos : ∀ x ∈ w0, isLenientWs x = true := by
    intro x hx; exact List.all_eq_true.mp hw0 x hx
  have hpos1 : ∀ x ∈ w1, isLenientWs x = true := by
    intro x hx; exact List.all_eq_true.mp hw1 x hx
  simp only [List.append_assoc]
  rw [List.dropWhile_append_of_pos hpos, version_render]
  simp only [List.cons_append]
  rw [List.dropWhile_cons, ite_eq_right (by decide)]
  simp only [List.drop_succ_cons, List.drop_zero, List.nil_append]
  rw [List.dropWhile_append_of_pos hpos1, hc]
  simp only [List.cons_append]
  rw [List.dropWhile_cons, ite_eq_right (by rw [ha]; decide)]
  rfl

def crToSp (x : Byte) : Byte := if x == bCR then bSP else x

theorem lenient_crToSp (x : Byte) : isLenientWs (crToSp x) = isLenientWs x := by
  unfold crToSp
  split
  · rename_i h; simp at h; subst h; decide
  · rfl

theorem codeAt_map (raw : Bytes) : codeAt (raw.map crToSp) = (codeAt raw).map crToSp := by
  unfold codeAt
  rw [List.dropWhile_map, ← List.map_drop, List.dropWhile_map, ← List.map_take]
  have : (isLenientWs ∘ crToSp) = isLenientWs := funext lenient_crToSp
  rw [this]

theorem map_crToSp_eq {X Y : Bytes} (hY : ∀ y ∈ Y, y ≠ bSP) (h : X.map crToSp = Y) : X = Y := by
  induction X generalizing Y with
  | nil => exact h
  | cons x xs ih =>
    cases Y with
    | nil => cases h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hy := hY y List.mem_cons_self
      have hx : crToSp x = x := by
        unfold crToSp
        split
        · rename_i hc; rw [← h1] at hy; unfold crToSp at hy; rw [ite_eq_left hc] at hy; exact absurd rfl hy
        · rfl
      rw [← h1, hx, ih (fun z hz => hY z (List.mem_cons_of_mem _ hz)) h2]

theorem recvStatusLine_code {ch : Choices} {raw : Bytes} {sl : StatusLine}
    (h : RecvStatusLine ch raw sl) : codeAt raw = code3 sl.code := by
  obtain ⟨_, ⟨norm, hn, hr⟩ | ⟨_, w0, w1, vt, ct, tail, rfl, hw0, _, hw1, hvt, hct, _⟩⟩ := h
  · have hrender : codeAt norm = code3 sl.code := by
      rw [hr]; unfold StatusLine.render
      simpa [List.append_assoc] using codeAt_render sl.version sl.code ([bSP] ++ sl.reason)
    unfold NormCR at hn
    split at hn
    · obtain ⟨_, rfl⟩ := hn; exact hrender
    · have hmap : raw.map crToSp = norm := by rw [hn]; rfl
      rw [← hmap, codeAt_map] at hrender
      refine map_crToSp_eq ?_ hrender
      obtain ⟨a, b, d, hc, _, h2, _, h4, _, h6, _⟩ := code3_shape sl.code
      rw [hc]; intro y hy; simp at hy; rcases hy with rfl | rfl | rfl <;> assumption
  · exact codeAt_lenient w0 vt w1 ct tail sl.version sl.code hw0 hw1 hvt hct

theorem digit_inj {x y : Nat} (hx : x < 10) (hy : y < 10)
    (h : (0x30 + x).toUInt8 = (0x30 + y).toUInt8) : x = y := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨
    x = 9) with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx <;>
  rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨
    y = 9) with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
  subst hx hy <;> first | rfl | (exfalso; revert h; decide)

theorem code3_inj {c c' : Nat} (hc : c < 1000) (hc' : c' < 1000) (h : code3 c = code3 c') :
    c = c' := by
  unfold code3 at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := digit_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h1
  have e2 := digit_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h2
  have e3 := digit_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h3
  omega

/-! ## Field names -/

theorem normCR_unique {ch : Choices} {raw n n' : Bytes} (h : NormCR ch raw n) (h' : NormCR ch raw n') :
    n = n' := by
  unfold NormCR at h h'
  split at h
  · rename_i hb; rw [hb] at h'; exact h.2.trans h'.2.symm
  · rename_i hb; rw [hb] at h'; exact h.trans h'.symm

theorem each2_normCR_unique {ch : Choices} {raws ns ns' : List Bytes}
    (h : Each2 (NormCR ch) raws ns) (h' : Each2 (NormCR ch) raws ns') : ns = ns' := by
  induction h generalizing ns' with
  | nil => cases h'; rfl
  | cons ha _ ih =>
    cases h' with
    | cons ha' hr' => rw [normCR_unique ha ha', ih hr']

theorem dropLeadingWs_eq {ch : Choices} {ls kept : List Bytes} (h : DropLeadingWs ch ls kept) :
    kept = ls.dropWhile startsWs := by
  obtain ⟨pre, rfl, hpre, hk, _⟩ := h
  rw [List.dropWhile_append_of_pos (fun x hx => List.all_eq_true.mp hpre x hx)]
  cases kept with
  | nil => rfl
  | cons r rs =>
    have := hk r rfl
    rw [List.dropWhile_cons, ite_eq_right (by rw [this]; decide)]

theorem dropWhile_head_not {p : Byte → Bool} (l : Bytes) :
    l.dropWhile p = [] ∨ ∃ x rest, l.dropWhile p = x :: rest ∧ p x = false := by
  induction l with
  | nil => exact .inl rfl
  | cons x xs ih =>
    rw [List.dropWhile_cons]
    cases hp : p x
    · exact .inr ⟨x, xs, rfl, hp⟩
    · simp only [ite_true]; exact ih

theorem dropWhile_nil_all {p : Byte → Bool} {l : Bytes} (h : l.dropWhile p = []) :
    ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    rw [List.dropWhile_cons] at h
    cases hp : p y
    · rw [hp] at h; simp at h
    · rw [hp] at h; simp only [ite_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · exact ih h x hx

theorem dropWhile_idem {p : Byte → Bool} (l : Bytes) : (l.dropWhile p).dropWhile p = l.dropWhile p := by
  rcases dropWhile_head_not (p := p) l with h | ⟨x, rest, h, hx⟩ <;> rw [h]
  · rfl
  · rw [List.dropWhile_cons, hx]; rfl

theorem takeWhile_mem {p : Byte → Bool} {l : Bytes} {x : Byte} (h : x ∈ l.takeWhile p) :
    p x = true := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    rw [List.takeWhile_cons] at h
    cases hp : p y
    · rw [hp] at h; simp at h
    · rw [hp] at h
      simp only [ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact hp
      · exact ih h

theorem dropWsRight_split (l : Bytes) : ∃ W, l = dropWsRight l ++ W ∧ W.all isWsp = true := by
  refine ⟨(l.reverse.takeWhile isWsp).reverse, ?_, ?_⟩
  · unfold dropWsRight
    have h := @List.takeWhile_append_dropWhile _ isWsp l.reverse
    calc l = l.reverse.reverse := (List.reverse_reverse l).symm
      _ = (l.reverse.takeWhile isWsp ++ l.reverse.dropWhile isWsp).reverse := by rw [h]
      _ = _ := by rw [List.reverse_append]
  · rw [List.all_eq_true]
    intro x hx
    rw [List.mem_reverse] at hx
    exact takeWhile_mem hx

theorem dropWsRight_append_ws (A W : Bytes) (hW : W.all isWsp = true) :
    dropWsRight (A ++ W) = dropWsRight A := by
  unfold dropWsRight
  rw [List.reverse_append, List.dropWhile_append_of_pos]
  intro x hx
  rw [List.mem_reverse] at hx
  exact List.all_eq_true.mp hW x hx

theorem dropWsRight_append_nonws (A E : Bytes) (hE : ∃ x ∈ E, isWsp x = false) :
    dropWsRight (A ++ E) = A ++ dropWsRight E := by
  unfold dropWsRight
  rw [List.reverse_append, List.dropWhile_append]
  have hne : (E.reverse.dropWhile isWsp).isEmpty = false := by
    cases h : E.reverse.dropWhile isWsp with
    | nil =>
      obtain ⟨x, hx, hw⟩ := hE
      have := dropWhile_nil_all h x (List.mem_reverse.mpr hx)
      rw [hw] at this; cases this
    | cons _ _ => rfl
  rw [hne]
  simp [List.reverse_append]

theorem dropWsRight_idem (A : Bytes) : dropWsRight (dropWsRight A) = dropWsRight A := by
  unfold dropWsRight
  rw [List.reverse_reverse, dropWhile_idem]

theorem dropWsLeft_cases (c : Bytes) :
    dropWsLeft c = [] ∨ ∃ x rest, dropWsLeft c = x :: rest ∧ isWsp x = false :=
  dropWhile_head_not c

theorem replicate_sp_all (k : Nat) : (List.replicate k bSP).all isWsp = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, isWsp, bSP]

/-- A field line with continuation lines starts with its first line, right
trimmed, then nothing or a space. -/
theorem joinFold_shape : ∀ (conts : List Bytes) (ks : List Nat) (l : Bytes), conts ≠ [] →
    ks.length = conts.length → ks.all (· ≥ 1) = true →
    ∃ Y, joinFold l conts ks = dropWsRight l ++ Y ∧ (Y = [] ∨ ∃ Y', Y = bSP :: Y')
  | [], _, _, h, _, _ => absurd rfl h
  | c :: cs, [], _, _, hl, _ => by simp at hl
  | c :: cs, k :: ks, l, _, hl, hk => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨hk1, hks⟩ := hk
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hrep : List.replicate k bSP = bSP :: List.replicate (k - 1) bSP := by
      cases k with
      | zero => omega
      | succ k => simp [List.replicate_succ]
    cases cs with
    | nil =>
      cases ks with
      | cons _ _ => simp at hl
      | nil =>
        refine ⟨List.replicate k bSP ++ dropWsLeft c, ?_, .inr ⟨_, by rw [hrep]; rfl⟩⟩
        simp [joinFold, List.append_assoc]
    | cons c2 cs2 =>
      have hj : joinFold l (c :: c2 :: cs2) (k :: ks) =
          joinFold (dropWsRight l ++ List.replicate k bSP ++ dropWsLeft c) (c2 :: cs2) ks := rfl
      obtain ⟨Y1, hY1, hY1s⟩ := joinFold_shape (c2 :: cs2) ks
        (dropWsRight l ++ List.replicate k bSP ++ dropWsLeft c) (by simp) hl hks
      rw [hj, hY1]
      rcases dropWsLeft_cases c with he | ⟨x, rest, he, hx⟩
      · rw [he, List.append_nil, dropWsRight_append_ws _ _ (replicate_sp_all k), dropWsRight_idem]
        exact ⟨Y1, rfl, hY1s⟩
      · rw [he, dropWsRight_append_nonws _ _ ⟨x, List.mem_cons_self, hx⟩]
        refine ⟨List.replicate k bSP ++ dropWsRight (x :: rest) ++ Y1, by simp [List.append_assoc],
          .inr ⟨_, by rw [hrep]; rfl⟩⟩

theorem tchar_not_colon_sp (x : Byte) (h : isTchar x = true) : x ≠ bColon ∧ x ≠ bSP := by
  revert h; revert x; decide

theorem token_all {s : Bytes} (h : token s) : s ≠ [] ∧ s.all isTchar = true := by
  obtain ⟨n, hn, hr⟩ := h
  induction n generalizing s with
  | zero => cases hn
  | succ k ih =>
    obtain ⟨x, y, rfl, ⟨c, rfl, hc⟩, hy⟩ := hr
    refine ⟨by simp, ?_⟩
    cases k with
    | zero =>
      have : y = [] := hy
      subst this; simp [hc]
    | succ k =>
      have := (ih (by omega) hy).2
      simp [hc, this]

/-- The name of a logical field line is the token before the first colon of
its first physical line (RFC 9112 5, 5.2). -/
theorem fieldLine_name {ch : Choices} {l : Bytes} {conts : List Bytes} {ks : List Nat} {f : Field}
    (hks : ks.length = conts.length) (hk : ks.all (· ≥ 1) = true)
    (h : RecvFieldLine ch (joinFold l conts ks) f) : f.name = l.takeWhile (· != bColon) := by
  obtain ⟨w1, raw, w2, hs, hname, _⟩ := h
  have hnall := (token_all hname).2
  have hnpos : ∀ x ∈ f.name, (x != bColon) = true := by
    intro x hx
    exact bne_iff_ne.mpr (tchar_not_colon_sp x (List.all_eq_true.mp hnall x hx)).1
  have htw : (joinFold l conts ks).takeWhile (· != bColon) = f.name := by
    rw [hs]
    simp only [List.append_assoc]
    rw [List.takeWhile_append_of_pos hnpos, List.cons_append, List.takeWhile_cons,
      ite_eq_right (by decide), List.append_nil]
  cases conts with
  | nil =>
    have : joinFold l [] ks = l := by cases ks <;> rfl
    rw [this] at htw; exact htw.symm
  | cons c cs =>
    obtain ⟨Y, hY, hYs⟩ := joinFold_shape (c :: cs) ks l (by simp) hks hk
    obtain ⟨W, hW, _⟩ := dropWsRight_split l
    rw [hY] at htw hs
    by_cases hall : ∀ x ∈ dropWsRight l, (x != bColon) = true
    · rw [List.takeWhile_append_of_pos hall] at htw
      exfalso
      rcases hYs with rfl | ⟨Y', rfl⟩
      · -- the line has no colon
        have hcolon : bColon ∈ dropWsRight l ++ [] := by rw [hs]; simp
        simp at hcolon
        have := hall _ hcolon
        simp at this
      · rw [List.takeWhile_cons, ite_eq_left (by decide)] at htw
        have hsp : bSP ∈ f.name := by rw [← htw]; simp
        exact (tchar_not_colon_sp bSP (List.all_eq_true.mp hnall bSP hsp)).2 rfl
    · have hex : (List.takeWhile (· != bColon) (dropWsRight l)).length ≠ (dropWsRight l).length := by
        intro hlen
        apply hall
        intro x hx
        have htake : List.takeWhile (· != bColon) (dropWsRight l) = dropWsRight l :=
          List.IsPrefix.eq_of_length (List.takeWhile_prefix _) hlen
        rw [← htake] at hx
        exact takeWhile_mem (p := fun y => y != bColon) hx
      rw [List.takeWhile_append, ite_eq_right hex] at htw
      conv => rhs; rw [hW]
      rw [List.takeWhile_append, ite_eq_right hex]
      exact htw.symm

/-- The names of a field section are fixed by its physical lines. -/
theorem unfold_names {ch : Choices} {kept logical : List Bytes} {fs : List Field}
    (hu : Unfold true kept logical) (he : Each2 (RecvFieldLine ch) logical fs) :
    fs.map Field.name = (kept.filter (fun l => !startsWs l)).map (·.takeWhile (· != bColon)) := by
  induction hu generalizing fs with
  | nil => cases he; rfl
  | @line l conts rest logical ks hl hconts _ _ hks hk1 _ ih =>
    cases he with
    | cons hf hr =>
      have hc : conts.filter (fun l => !startsWs l) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have := List.all_eq_true.mp hconts x hx
        simp [this]
      simp only [List.map_cons, List.filter_cons, hl, Bool.not_false, ite_true, List.filter_append,
        hc, List.nil_append]
      rw [fieldLine_name hks hk1 hf, ih hr]

theorem fieldSection_names {ch : Choices} {fls : List Bytes} {fs fs' : List Field}
    (h : RecvFieldSection ch true true fls fs) (h' : RecvFieldSection ch true true fls fs') :
    fs.map Field.name = fs'.map Field.name := by
  obtain ⟨norms, kept, logical, hn, hd, hu, he⟩ := h
  obtain ⟨norms', kept', logical', hn', hd', hu', he'⟩ := h'
  simp only [ite_true] at hd hd'
  rw [← each2_normCR_unique hn hn'] at hd'
  rw [dropLeadingWs_eq hd] at hu
  rw [dropLeadingWs_eq hd'] at hu'
  rw [unfold_names hu he, unfold_names hu' he']

theorem valuesOf_nil_of_names {fs fs' : List Field} {n : Bytes}
    (h : fs.map Field.name = fs'.map Field.name) : valuesOf fs n = [] ↔ valuesOf fs' n = [] := by
  rw [valuesOf_eq_nil, valuesOf_eq_nil]
  have e1 : (∀ f ∈ fs, ciEq f.name n = false) ↔ ∀ x ∈ fs.map Field.name, ciEq x n = false :=
    (List.forall_mem_map (P := fun x => ciEq x n = false)).symm
  have e2 : (∀ f ∈ fs', ciEq f.name n = false) ↔ ∀ x ∈ fs'.map Field.name, ciEq x n = false :=
    (List.forall_mem_map (P := fun x => ciEq x n = false)).symm
  rw [e1, e2, h]

/-- Two readings of a response head agree on the status code and on whether a
Transfer-Encoding field is present. -/
theorem respHeadDecodes_agree {ch : Choices} {input ah ah' : Bytes} {sl sl' : StatusLine}
    {fs fs' : List Field} (h : respHeadDecodes ch input sl fs ah)
    (h' : respHeadDecodes ch input sl' fs' ah') :
    sl'.code = sl.code ∧ (valuesOf fs nameTE = [] ↔ valuesOf fs' nameTE = []) := by
  obtain ⟨start, fls, hs, hst, hfs⟩ := h
  obtain ⟨start', fls', hs', hst', hfs'⟩ := h'
  obtain ⟨rfl, rfl⟩ := headSplit_unique hs hs'
  refine ⟨?_, valuesOf_nil_of_names (fieldSection_names hfs hfs')⟩
  have c1 := recvStatusLine_code hst
  have c2 := recvStatusLine_code hst'
  exact code3_inj hst'.1.2.1 hst.1.2.1 (c2.symm.trans c1)

end Http1Spec
