import Http1Reference.Version
import Http1Reference.FieldSection

/-!
# Facts the server decoder's head theorems rest on (RFC 9112 2.2, 3)

Lists only: where the first SP or the first CRLF of some octets is, what the
head scanner returns once more octets follow an unfinished head, and the shape
of a request-line that reads as three words. `Server.lean` imports this file.
-/

namespace Http1Spec.Ref

open HeadFacts

set_option autoImplicit false

namespace ServerFacts

/-! ## The first octet of a kind -/

/-- Two ways to cut the same octets at the first `x` are the same cut. -/
theorem split_first {p : Byte → Bool} {x : Byte} (hx : p x = false) :
    ∀ {a c b d : Bytes}, a.all p = true → c.all p = true →
      a ++ x :: b = c ++ x :: d → a = c ∧ b = d
  | [], [], _, _, _, _, h => by simpa using h
  | [], y :: c, _, _, _, hc, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    simp only [List.all_cons, Bool.and_eq_true] at hc
    rw [← h.1, hx] at hc
    exact absurd hc.1 (by simp)
  | y :: a, [], _, _, ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    simp only [List.all_cons, Bool.and_eq_true] at ha
    rw [h.1, hx] at ha
    exact absurd ha.1 (by simp)
  | y :: a, z :: c, _, _, ha, hc, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    simp only [List.all_cons, Bool.and_eq_true] at ha hc
    obtain ⟨rfl, hb⟩ := split_first hx ha.2 hc.2 h.2
    exact ⟨by rw [h.1], hb⟩

/-- Octets with no `x` at the front of octets cut at their first `x`: they are
the front of the part before it. -/
theorem prefix_first {p : Byte → Bool} {x : Byte} (hx : p x = false) {a b c d : Bytes}
    (ha : a.all p = true) (h : a ++ b = c ++ x :: d) : ∃ e, c = a ++ e ∧ b = e ++ x :: d := by
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, rfl⟩ | ⟨c', rfl, hc⟩
  · exact ⟨a', rfl, rfl⟩
  · cases c' with
    | nil => exact ⟨[], by simp, by simpa using hc.symm⟩
    | cons y c' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      simp only [List.all_append, List.all_cons, Bool.and_eq_true] at ha
      rw [← hc.1, hx] at ha
      exact absurd ha.2.1 (by simp)

theorem allNe_of_notMem {x : Byte} {l : Bytes} (h : x ∉ l) : l.all (· != x) = true := by
  simp only [List.all_eq_true, bne_iff_ne, ne_eq]
  intro y hy e
  exact h (e ▸ hy)

theorem notMem_of_allNe {x : Byte} {l : Bytes} (h : l.all (· != x) = true) : x ∉ l := by
  simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h
  intro hx
  exact h x hx rfl

/-- A line and what follows its CRLF are determined by the octets. -/
theorem line_inj {l l' X Y : Bytes} (hl : bLF ∉ l) (hl' : bLF ∉ l')
    (h : l ++ bCR :: bLF :: X = l' ++ bCR :: bLF :: Y) : l = l' ∧ X = Y := by
  have hcr : bLF ∉ [bCR] := by decide
  have h1 : (l ++ [bCR]).all (· != bLF) = true :=
    allNe_of_notMem (by simp only [List.mem_append, not_or]; exact ⟨hl, hcr⟩)
  have h2 : (l' ++ [bCR]).all (· != bLF) = true :=
    allNe_of_notMem (by simp only [List.mem_append, not_or]; exact ⟨hl', hcr⟩)
  obtain ⟨e, rfl⟩ := split_first (p := (· != bLF)) (x := bLF) (by simp) h1 h2
    (by simpa using h)
  exact ⟨List.append_cancel_right e, rfl⟩

/-! ## The scanner on an unfinished head with more octets -/

/-- A head with no field lines. -/
theorem scanHead_bare {s : Bytes} (r : Bytes) (hs : bLF ∉ s) :
    scanHead (s ++ bCR :: bLF :: bCR :: bLF :: r) = .complete s [] r :=
  (scanHead_complete_iff _ _ _ _).mpr ⟨hs, goodLines_nil, by simp [joinLines_nil]⟩

/-- The start-line of a head that octets with no LF grow into: those octets and
more, or those octets without their last CR. -/
theorem scanHead_ext {D ext start : Bytes} {fls : List Bytes} {rest : Bytes} (hD : bLF ∉ D)
    (h : scanHead (D ++ ext) = .complete start fls rest) :
    (∃ e, start = D ++ e) ∨ D = start ++ [bCR] := by
  obtain ⟨_, _, he⟩ := (scanHead_complete_iff _ _ _ _).mp h
  rcases List.append_eq_append_iff.mp he with ⟨a', rfl, _⟩ | ⟨c', rfl, hc⟩
  · exact Or.inl ⟨a', rfl⟩
  · match c', hc with
    | [], _ => exact Or.inl ⟨[], by simp⟩
    | [y], hc =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hc
      rw [← hc.1]
      exact Or.inr rfl
    | y :: z :: c', hc =>
      simp only [List.cons_append, List.cons.injEq] at hc
      exact absurd (by rw [← hc.2.1]; simp) hD

theorem concat_snoc (es : List Bytes) (x X : Bytes) :
    concat (es ++ [x]) ++ X = concat es ++ (x ++ X) := by
  induction es with
  | nil => simp [concat]
  | cons a es ih =>
    simp only [concat, List.cons_append, List.foldr_cons, List.append_assoc] at ih ⊢
    rw [ih]

/-- More octets after an unfinished start-line: the scanner reads the octets
after the ignored empty lines with the new ones, except when those octets can
still turn into another ignored empty line (nothing yet, or a lone CR). Then
some octets `pre` make them one, and what follows is read from its start. -/
theorem dropEmpty_ext (ch : Choices) (n : Nat) (input : Bytes)
    (hD : bLF ∉ dropEmptyLines ch n input) :
    (∀ ext, dropEmptyLines ch n (input ++ ext) = dropEmptyLines ch n input ++ ext) ∨
      ((dropEmptyLines ch n input = [] ∨ dropEmptyLines ch n input = [bCR]) ∧
        ∃ pre, ∀ ext, Stops ch ext → dropEmptyLines ch n (input ++ (pre ++ ext)) = ext) := by
  obtain ⟨es, hin, hle, hall, hs⟩ := dropEmptyLines_split ch n input
  generalize dropEmptyLines ch n input = D at hin hD hs ⊢
  have key : ∀ ext, (es.length = n ∨ Stops ch (D ++ ext)) →
      dropEmptyLines ch n (input ++ ext) = D ++ ext := by
    intro ext h
    have := dropEmptyLines_concat ch (D ++ ext) es n hall hle h
    rw [← List.append_assoc, ← hin] at this
    exact this
  by_cases hn : es.length = n
  · exact Or.inl (fun ext => key ext (Or.inl hn))
  · have hst : Stops ch D := hs.resolve_left hn
    match D, hD, hst, hin, key with
    | [], _, _, hin, _ =>
      refine Or.inr ⟨Or.inl rfl, [], fun ext he => ?_⟩
      have := dropEmptyLines_concat ch ext es n hall hle (Or.inr he)
      rw [hin]
      simpa using this
    | [x], hD, hst, hin, key =>
      by_cases hx : x = bCR
      · subst hx
        refine Or.inr ⟨Or.inr rfl, [bLF], fun ext he => ?_⟩
        have hall' : ∀ e ∈ es ++ [CRLF], LineEnd ch [] e := by
          intro e he'
          rcases List.mem_append.mp he' with he' | he'
          · exact hall e he'
          · simp only [List.mem_singleton] at he'
            exact Or.inl he'
        have := dropEmptyLines_concat ch ext (es ++ [CRLF]) n hall'
          (by simp only [List.length_append, List.length_singleton]; omega) (Or.inr he)
        have e : input ++ ([bLF] ++ ext) = concat (es ++ [CRLF]) ++ ext := by
          rw [hin, concat_snoc]
          simp [CRLF]
        rw [e]
        exact this
      · refine Or.inl (fun ext => key ext (Or.inr ⟨?_, ?_⟩))
        · cases ext <;> simp [CRLF, hx]
        · have hx' : x ≠ bLF := fun e => hD (by simp [e])
          simp [hx']
    | x :: y :: D, _, hst, _, key => exact Or.inl (fun ext => key ext (Or.inr hst))

/-- `dropEmpty_ext` for the head scanner. -/
theorem inStart_ext (ch : Choices) (isServer : Bool) (input tail : Bytes)
    (hs : headOf ch isServer input = .inStart tail) :
    bLF ∉ tail ∧
      ((∀ ext, headOf ch isServer (input ++ ext) = scanHead (tail ++ ext)) ∨
        ((tail = [] ∨ tail = [bCR]) ∧
          ∃ pre, ∀ ext, Stops ch ext → headOf ch isServer (input ++ (pre ++ ext)) = scanHead ext)) := by
  unfold headOf at hs
  obtain ⟨rfl, hD⟩ := scanHead_eq_inStart hs
  refine ⟨hD, ?_⟩
  rcases dropEmpty_ext ch _ input hD with h | ⟨h1, pre, h2⟩
  · exact Or.inl (fun ext => by unfold headOf; rw [h ext])
  · exact Or.inr ⟨h1, pre, fun ext he => by unfold headOf; rw [h2 ext he]⟩

/-- An unfinished start-line completes to a head with no field lines. -/
theorem inStart_complete (ch : Choices) (isServer : Bool) (input tail : Bytes)
    (hs : headOf ch isServer input = .inStart tail) :
    headOf ch isServer (input ++ [bSP, bCR, bLF, bCR, bLF]) = .complete (tail ++ [bSP]) [] [] := by
  unfold headOf at hs ⊢
  obtain ⟨rfl, hD⟩ := scanHead_eq_inStart hs
  rw [dropEmptyLines_append ch _ input _ (Or.inr (Or.inr ⟨_, _, rfl, by decide, by decide⟩))]
  have := scanHead_bare (s := dropEmptyLines ch (ch.emptyLinesBefore isServer) input ++ [bSP]) []
    (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hD, by decide⟩)
  simpa using this

/-- The field lines of a head are determined by the octets, line by line. -/
theorem joinLines_prefix : ∀ (lines fls : List Bytes) (X Y : Bytes), GoodLines lines →
    GoodLines fls → joinLines lines ++ X = joinLines fls ++ bCR :: bLF :: Y →
    ∃ more, fls = lines ++ more
  | [], fls, _, _, _, _, _ => ⟨fls, rfl⟩
  | l :: ls, [], X, Y, hg, _, h => by
    obtain ⟨⟨hne, hl⟩, _⟩ := goodLines_cons.mp hg
    rw [joinLines_cons, joinLines_nil] at h
    have := line_inj (l := l) (l' := []) hl (by simp) (by simpa using h)
    exact absurd this.1 hne
  | l :: ls, l' :: ls', X, Y, hg, hg', h => by
    obtain ⟨⟨_, hl⟩, hgs⟩ := goodLines_cons.mp hg
    obtain ⟨⟨_, hl'⟩, hgs'⟩ := goodLines_cons.mp hg'
    rw [joinLines_cons, joinLines_cons] at h
    obtain ⟨rfl, h2⟩ := line_inj hl hl' (by simpa using h)
    obtain ⟨more, rfl⟩ := joinLines_prefix ls ls' X Y hgs hgs' h2
    exact ⟨more, rfl⟩

/-- Once the start-line is in, every head the octets grow into has that
start-line and the field lines read so far. -/
theorem inFields_ext (ch : Choices) (isServer : Bool) (input start : Bytes) (lines : List Bytes)
    (p : Bytes) (hs : headOf ch isServer input = .inFields start lines p) (ext start' : Bytes)
    (fls : List Bytes) (rest : Bytes)
    (hc : headOf ch isServer (input ++ ext) = .complete start' fls rest) :
    start' = start ∧ ∃ more, fls = lines ++ more := by
  unfold headOf at hs hc
  obtain ⟨hst, hg, hD, _⟩ := scanHead_eq_inFields hs
  rw [dropEmptyLines_append ch _ input ext (Or.inl (by rw [hD]; simp; omega))] at hc
  obtain ⟨hst', hg', hD'⟩ := (scanHead_complete_iff _ _ _ _).mp hc
  rw [hD] at hD'
  obtain ⟨rfl, h2⟩ := line_inj hst hst' (by simpa using hD')
  exact ⟨rfl, joinLines_prefix lines fls (p ++ ext) rest hg hg' (by simpa using h2)⟩

/-- Once the start-line is in, a bare CR in the unfinished line completes the
head with a last line that holds a CR. -/
theorem inFields_complete (ch : Choices) (isServer : Bool) (input start : Bytes)
    (lines : List Bytes) (p : Bytes) (hs : headOf ch isServer input = .inFields start lines p) :
    headOf ch isServer (input ++ [bCR, bSP, bCR, bLF, bCR, bLF]) =
      .complete start (lines ++ [p ++ [bCR, bSP]]) [] := by
  unfold headOf at hs ⊢
  obtain ⟨hst, hg, hD, hp⟩ := scanHead_eq_inFields hs
  rw [dropEmptyLines_append ch _ input _ (Or.inl (by rw [hD]; simp; omega))]
  refine (scanHead_complete_iff _ _ _ _).mpr ⟨hst, goodLines_append.mpr ⟨hg, ?_⟩, ?_⟩
  · refine goodLines_cons.mpr ⟨⟨by simp, ?_⟩, goodLines_nil⟩
    simp only [List.mem_append, not_or]
    exact ⟨hp, by decide⟩
  · rw [hD]
    simp [joinLines_append, joinLines_cons, joinLines_nil]

/-- A complete head is the same head in every extension. -/
theorem complete_ext (ch : Choices) (isServer : Bool) (input start : Bytes) (fls : List Bytes)
    (rest : Bytes) (hs : headOf ch isServer input = .complete start fls rest) (ext start' : Bytes)
    (fls' : List Bytes) (rest' : Bytes)
    (hc : headOf ch isServer (input ++ ext) = .complete start' fls' rest') :
    start' = start ∧ fls' = fls ∧ rest' = rest ++ ext := by
  rw [headOf_complete_append ch isServer input ext start fls rest hs] at hc
  cases hc
  exact ⟨rfl, rfl, rfl⟩

/-! ## A request-line that reads as three words -/

theorem tchar_not_sp : isTchar bSP = false := by decide
theorem tchar_not_cr : isTchar bCR = false := by decide
theorem digit_not_ctl : ∀ x : Byte, isDigit x = true → x ≠ bSP ∧ x ≠ bCR ∧ x ≠ bLF := by decide

theorem token_all {m : Bytes} (h : token m) : m ≠ [] ∧ m.all isTchar = true := by
  have := (tokenB_iff m).mpr h
  simp only [tokenB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
  exact this

theorem token_of_all {m : Bytes} (h1 : m ≠ []) (h2 : m.all isTchar = true) : token m := by
  refine (tokenB_iff m).mp ?_
  simp only [tokenB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  exact ⟨h1, h2⟩

theorem token_no {x : Byte} (hx : isTchar x = false) {m : Bytes} (h : token m) :
    m.all (· != x) = true := by
  have h2 := (token_all h).2
  simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h2 ⊢
  intro y hy e
  have := h2 x (e ▸ hy)
  rw [hx] at this
  cases this

/-- A valid HTTP-version: eight octets, the two digits free. -/
theorem version_shape {v : Version} (h : v.Valid) :
    ∃ a b, isDigit a = true ∧ isDigit b = true ∧
      v.render = [0x48, 0x54, 0x54, 0x50, 0x2F, a, 0x2E, b] := by
  rw [version_render]
  exact ⟨_, _, (digit_enc (Nat.lt_succ_of_le h.1)).1, (digit_enc (Nat.lt_succ_of_le h.2)).1, rfl⟩

theorem version_of_shape {a b : Byte} (ha : isDigit a = true) (hb : isDigit b = true) :
    ∃ v : Version, v.Valid ∧ v.render = [0x48, 0x54, 0x54, 0x50, 0x2F, a, 0x2E, b] := by
  refine ⟨⟨digitVal a, digitVal b⟩, (parseVersion_iff _ _).mp ?_⟩
  simp [parseVersion, ha, hb]

theorem http11_valid : http11.Valid := by
  unfold Version.Valid
  decide

theorem version_length {v : Version} : v.render.length = 8 := by
  rw [version_render]
  rfl

theorem version_no {v : Version} (h : v.Valid) :
    bSP ∉ v.render ∧ bCR ∉ v.render ∧ bLF ∉ v.render := by
  obtain ⟨a, b, ha, hb, e⟩ := version_shape h
  obtain ⟨a1, a2, a3⟩ := digit_not_ctl a ha
  obtain ⟨b1, b2, b3⟩ := digit_not_ctl b hb
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] <;>
    refine ⟨by decide, by decide, by decide, by decide, by decide, Ne.symm ?_, by decide,
      Ne.symm ?_⟩ <;> assumption

/-- The three words of a request-line, as `parseRequestWords_iff` gives them. -/
def Words (s m t : Bytes) (v : Version) : Prop :=
  token m ∧ t ≠ [] ∧ v.Valid ∧ t.all (fun x => x != bSP) = true ∧ bCR ∉ t ∧
    s = m ++ [bSP] ++ t ++ [bSP] ++ v.render

/-- No request-line holds a CR. -/
theorem words_noCR {s m t : Bytes} {v : Version} (h : Words s m t v) : bCR ∉ s := by
  obtain ⟨hm, _, hv, _, ht, rfl⟩ := h
  have hm' := notMem_of_allNe (token_no tchar_not_cr hm)
  have hsp : bCR ≠ bSP := by decide
  simp only [List.mem_append, List.mem_singleton, not_or]
  exact ⟨⟨⟨⟨hm', hsp⟩, ht⟩, hsp⟩, (version_no hv).2.1⟩

theorem words_ne_nil {s m t : Bytes} {v : Version} (h : Words s m t v) : s ≠ [] := by
  obtain ⟨hm, _, _, _, _, rfl⟩ := h
  have := (token_all hm).1
  simp [this]

/-- The words of a request-line are determined by its octets. -/
theorem words_cut {a b c : Bytes} {m t : Bytes} {v : Version}
    (ha : a.all (· != bSP) = true) (hb : b.all (· != bSP) = true)
    (h : Words (a ++ bSP :: (b ++ bSP :: c)) m t v) : m = a ∧ t = b ∧ v.render = c := by
  obtain ⟨hm, _, _, ht, _, e⟩ := h
  have hsp : ((fun x : Byte => x != bSP) bSP) = false := by simp
  obtain ⟨rfl, e2⟩ := split_first (p := (· != bSP)) hsp ha (token_no tchar_not_sp hm)
    (by simpa using e)
  obtain ⟨rfl, e3⟩ := split_first (p := (· != bSP)) hsp hb ht e2
  exact ⟨rfl, rfl, e3.symm⟩

/-- The method of a request-line is the octets before its first SP. -/
theorem words_method {a r m t : Bytes} {v : Version} (ha : a.all (· != bSP) = true)
    (h : Words (a ++ bSP :: r) m t v) : m = a ∧ r = t ++ bSP :: v.render := by
  obtain ⟨hm, _, _, _, _, e⟩ := h
  have hsp : ((fun x : Byte => x != bSP) bSP) = false := by simp
  obtain ⟨rfl, e2⟩ := split_first (p := (· != bSP)) hsp ha (token_no tchar_not_sp hm)
    (by simpa using e)
  exact ⟨rfl, e2⟩

/-- Cut at the first SP. -/
theorem cut_sp (s : Bytes) :
    s = s.takeWhile (· != bSP) ++ s.dropWhile (· != bSP) ∧
      (s.takeWhile (· != bSP)).all (· != bSP) = true :=
  ⟨List.takeWhile_append_dropWhile.symm, takeWhile_all_self _ s⟩

theorem dropWhile_sp_head (s : Bytes) (x : Byte) (r : Bytes)
    (h : s.dropWhile (· != bSP) = x :: r) : x = bSP := by
  have := dropWhile_head? (· != bSP) s
  rw [h] at this
  simpa using this

theorem takeWhile_self_of_all {p : Byte → Bool} : ∀ {a : Bytes}, a.all p = true → a.takeWhile p = a
  | [], _ => rfl
  | y :: a, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, takeWhile_self_of_all h.2]

theorem dropWhile_nil_of_all {p : Byte → Bool} : ∀ {a : Bytes}, a.all p = true → a.dropWhile p = []
  | [], _ => rfl
  | y :: a, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, dropWhile_nil_of_all h.2]

theorem takeWhile_cut {p : Byte → Bool} {x : Byte} (hx : p x = false) (t : Bytes) :
    ∀ {a : Bytes}, a.all p = true → (a ++ x :: t).takeWhile p = a
  | [], _ => by simp [hx]

  | y :: a, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, takeWhile_cut hx t h.2]

theorem dropWhile_cut {p : Byte → Bool} {x : Byte} (hx : p x = false) (t : Bytes) :
    ∀ {a : Bytes}, a.all p = true → (a ++ x :: t).dropWhile p = x :: t
  | [], _ => by simp [hx]
  | y :: a, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, dropWhile_cut hx t h.2]


theorem sp_stop : ((fun x : Byte => x != bSP) bSP) = false := by simp

/-! The same facts for the first SP, the stop the request-line scanners use. -/

theorem sp_takeWhile {a : Bytes} (t : Bytes) (ha : a.all (· != bSP) = true) :
    (a ++ bSP :: t).takeWhile (· != bSP) = a :=
  takeWhile_cut (p := (· != bSP)) sp_stop t ha

theorem sp_dropWhile {a : Bytes} (t : Bytes) (ha : a.all (· != bSP) = true) :
    (a ++ bSP :: t).dropWhile (· != bSP) = bSP :: t :=
  dropWhile_cut (p := (· != bSP)) sp_stop t ha

theorem nosp_takeWhile {a : Bytes} (ha : a.all (· != bSP) = true) :
    a.takeWhile (· != bSP) = a :=
  takeWhile_self_of_all ha

theorem nosp_dropWhile {a : Bytes} (ha : a.all (· != bSP) = true) :
    a.dropWhile (· != bSP) = [] :=
  dropWhile_nil_of_all ha

theorem sp_split {a c b d : Bytes} (ha : a.all (· != bSP) = true)
    (hc : c.all (· != bSP) = true) (h : a ++ bSP :: b = c ++ bSP :: d) : a = c ∧ b = d :=
  split_first (p := (· != bSP)) sp_stop ha hc h

theorem sp_prefix {a b c d : Bytes} (ha : a.all (· != bSP) = true)
    (h : a ++ b = c ++ bSP :: d) : ∃ e, c = a ++ e ∧ b = e ++ bSP :: d :=
  prefix_first (p := (· != bSP)) sp_stop ha h

/-- Octets hold no SP, or are cut at their first SP. -/
theorem cut_cases (s : Bytes) :
    s.all (· != bSP) = true ∨ ∃ a r, s = a ++ bSP :: r ∧ a.all (· != bSP) = true := by
  obtain ⟨hcut, ha⟩ := cut_sp s
  cases hd : s.dropWhile (· != bSP) with
  | nil =>
    rw [hd, List.append_nil] at hcut
    rw [hcut]
    exact Or.inl ha
  | cons x r =>
    have hx := dropWhile_sp_head s x r hd
    subst hx
    rw [hd] at hcut
    exact Or.inr ⟨_, r, hcut, ha⟩

/-- `split_first` with two stops: the octets stop at the same place. -/
theorem split_first2 {p : Byte → Bool} {x y : Byte} (hx : p x = false) (hy : p y = false) :
    ∀ {a c b d : Bytes}, a.all p = true → c.all p = true →
      a ++ x :: b = c ++ y :: d → a = c ∧ x = y
  | [], [], _, _, _, _, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.1⟩
  | [], z :: c, _, _, _, hc, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    simp only [List.all_cons, Bool.and_eq_true] at hc
    rw [← h.1, hx] at hc
    exact absurd hc.1 (by simp)
  | z :: a, [], _, _, ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    simp only [List.all_cons, Bool.and_eq_true] at ha
    rw [h.1, hy] at ha
    exact absurd ha.1 (by simp)
  | z :: a, w :: c, _, _, ha, hc, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    simp only [List.all_cons, Bool.and_eq_true] at ha hc
    obtain ⟨rfl, hb⟩ := split_first2 hx hy ha.2 hc.2 h.2
    exact ⟨by rw [h.1], hb⟩

theorem tchar_not_lf : isTchar bLF = false := by decide

/-- A head with no field lines whose start-line is the octets and more. -/
theorem scanHead_cand {tail e : Bytes} (h : bLF ∉ tail ++ e) :
    scanHead (tail ++ (e ++ [bCR, bLF, bCR, bLF])) = .complete (tail ++ e) [] [] := by
  have := scanHead_bare [] h
  simpa using this

/-- Any method and version make a request-line with the target `/`. -/
theorem words_slash {m : Bytes} {v : Version} (hm : token m) (hv : v.Valid) :
    Words (m ++ [bSP] ++ [bSlash] ++ [bSP] ++ v.render) m [bSlash] v ∧
      bLF ∉ m ++ [bSP] ++ [bSlash] ++ [bSP] ++ v.render := by
  refine ⟨⟨hm, by simp, hv, by decide, by decide, rfl⟩, ?_⟩
  have hm' := notMem_of_allNe (token_no tchar_not_lf hm)
  have h1 : bLF ≠ bSP := by decide
  have h2 : bLF ≠ bSlash := by decide
  simp only [List.mem_append, List.mem_singleton, not_or]
  exact ⟨⟨⟨⟨hm', h1⟩, h2⟩, h1⟩, (version_no hv).2.2⟩

/-! ## Field lines -/

/-- Lines none of which starts with whitespace are their own logical lines. -/
theorem unfold_plain {fold : Bool} {kept logical : List Bytes} (h : Unfold fold kept logical) :
    (∀ l ∈ kept, startsWs l = false) → logical = kept := by
  induction h with
  | nil => exact fun _ => rfl
  | @line l conts rest logical ks hl hconts _ _ _ _ _ ih =>
    intro hp
    cases conts with
    | nil =>
      have := ih (fun x hx => hp x (by simp [hx]))
      rw [this]
      cases ks <;> simp [joinFold]
    | cons c cs =>
      simp only [List.all_cons, Bool.and_eq_true] at hconts
      have := hp c (by simp)
      rw [hconts.1] at this
      cases this

theorem unfold_mono {kept logical : List Bytes} (h : Unfold false kept logical) :
    Unfold true kept logical := by
  induction h with
  | nil => exact .nil
  | line h1 h2 h3 _ h5 h6 _ ih => exact .line h1 h2 h3 (Or.inl rfl) h5 h6 ih

/-- A line with a CR is not a field line with whitespace before its colon. -/
theorem wsColonLine_cr {l : Bytes} (h : bCR ∈ l) : wsColonLine l = false := by
  have : l.contains bCR = true := by simpa using h
  simp only [wsColonLine, this, Bool.not_true, Bool.false_and]

/-- The field a line reads as, also when read for framing only. -/
theorem framing_unique (ch : Choices) (hnul : ch.nul = .reject) (hctl : ch.otherCtl = .reject)
    {s : Bytes} {f f' : Field} (h : RecvFieldLine ch s f) (h' : RecvFieldLineFraming ch s f') :
    f' = f := by
  rcases h' with h' | ⟨w, tail, hs, hw, hrf⟩
  · have e1 := (parseFieldLine_iff ch hnul hctl s f).mp h
    have e2 := (parseFieldLine_iff ch hnul hctl s f').mp h'
    rw [e1] at e2
    cases e2
    rfl
  · exfalso
    obtain ⟨w1, raw, w2, e, hname, _⟩ := h
    obtain ⟨w1', raw', w2', e', hname', _⟩ := hrf
    obtain ⟨hwne, hwall⟩ := (rws_iff w).mp hw
    cases w with
    | nil => exact hwne rfl
    | cons x w =>
      simp only [List.all_cons, Bool.and_eq_true] at hwall
      have hx : isTchar x = false := isWsp_not_isTchar x hwall.1
      have hcol : isTchar bColon = false := by decide
      have := split_first2 hx hcol (token_all hname').2 (token_all hname).2
        (b := w ++ tail) (d := w1 ++ raw ++ w2) (by simpa using hs.symm.trans e)
      have hc : isWsp bColon = false := by decide
      rw [← this.2, hwall.1] at hc
      cases hc

theorem each2_framing_unique (ch : Choices) (hnul : ch.nul = .reject)
    (hctl : ch.otherCtl = .reject) {ls : List Bytes} {fs : List Field}
    (h : Each2 (RecvFieldLine ch) ls fs) :
    ∀ {fs' : List Field}, Each2 (RecvFieldLineFraming ch) ls fs' → fs' = fs := by
  induction h with
  | nil =>
    intro fs' h'
    cases h'
    rfl
  | cons h1 _ ih =>
    intro fs' h'
    cases h' with
    | cons h1' h2' =>
      rw [framing_unique ch hnul hctl h1 h1', ih h2']

end ServerFacts

end Http1Spec.Ref
