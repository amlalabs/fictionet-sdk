import Http1Reference.ChunkedFacts

/-!
# Lines of a trailer section and the line scanner (RFC 9112 2.2, 7.1.2)

For a strict recipient every line ends with CRLF. The octets after the
last-chunk line then have exactly one of three shapes: a section of lines and
the empty line, a section of lines and an unfinished line, or a section of
lines and an LF with no CR before it. `scanFieldLines` tells them apart.
-/

namespace Http1Spec.Ref.ChunkedFacts

set_option autoImplicit false

/-! ## Lists -/

/-- The first place an element occurs. -/
theorem first_split {α : Type} [DecidableEq α] (a : α) : ∀ l : List α,
    a ∉ l ∨ ∃ q r, l = q ++ a :: r ∧ a ∉ q
  | [] => Or.inl (by simp)
  | x :: l => by
    by_cases hx : x = a
    · exact Or.inr ⟨[], l, by simp [hx], by simp⟩
    · rcases first_split a l with h | ⟨q, r, rfl, hq⟩
      · exact Or.inl (by simp [h, Ne.symm hx])
      · exact Or.inr ⟨x :: q, r, rfl, by simp [hq, Ne.symm hx]⟩

/-- The first occurrence is in one place. -/
theorem first_unique {α : Type} (a : α) : ∀ (q q' r r' : List α), a ∉ q → a ∉ q' →
    q ++ a :: r = q' ++ a :: r' → q = q' ∧ r = r'
  | [], [], _, _, _, _, h => by simpa using h
  | [], y :: q', _, _, _, h', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (by simp [h.1]) h'
  | x :: q, [], _, _, hq, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (by simp [h.1]) hq
  | x :: q, y :: q', r, r', hq, hq', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := first_unique a q q' r r' (fun m => hq (List.mem_cons_of_mem _ m))
      (fun m => hq' (List.mem_cons_of_mem _ m)) h.2
    exact ⟨by rw [h.1, h1], h2⟩

theorem all_notLF {l : Bytes} (h : bLF ∉ l) : l.all (fun x => x != bLF) = true :=
  List.all_eq_true.mpr (fun _ hx => bne_iff_ne.mpr (fun e => h (e ▸ hx)))

theorem notLF_snoc_cr {l : Bytes} (h : bLF ∉ l) : bLF ∉ l ++ [bCR] := by
  intro m
  rcases List.mem_append.mp m with m | m
  · exact h m
  · exact absurd (List.mem_singleton.mp m) (by decide)

/-! ## The strict profile -/

theorem lineEnd_strict {ch : Choices} (h : StrictLines ch) {l t : Bytes} (he : LineEnd ch l t) :
    t = CRLF := by
  rcases he with he | ⟨hl, _⟩
  · exact he
  · rw [h.lf] at hl
    cases hl

theorem normCR_strict {ch : Choices} (h : StrictLines ch) {raw norm : Bytes} :
    NormCR ch raw norm ↔ bCR ∉ raw ∧ norm = raw := by
  simp only [NormCR, h.cr]

/-! ## Lines -/

theorem lines_nil_inv {ch : Choices} {s : Bytes} (hl : Lines ch s []) : s = [] := by
  cases hl
  rfl

theorem lines_cons_inv {ch : Choices} (h : StrictLines ch) {s l : Bytes} {ls : List Bytes}
    (hl : Lines ch s (l :: ls)) :
    ∃ rest, s = l ++ bCR :: bLF :: rest ∧ l ≠ [] ∧ bLF ∉ l ∧ Lines ch rest ls := by
  cases hl with
  | cons h1 h2 h3 h4 =>
    rw [lineEnd_strict h h3]
    exact ⟨_, by simp [CRLF], h1, h2, h4⟩

theorem lines_cons_mk {ch : Choices} {l rest : Bytes} {ls : List Bytes} (h1 : l ≠ [])
    (h2 : bLF ∉ l) (h4 : Lines ch rest ls) : Lines ch (l ++ bCR :: bLF :: rest) (l :: ls) := by
  have := Lines.cons (ch := ch) (t := CRLF) h1 h2 (Or.inl rfl) h4
  simpa [CRLF] using this

theorem lines_len {ch : Choices} {s : Bytes} {ls : List Bytes} (hl : Lines ch s ls) :
    ls.length ≤ s.length := by
  induction hl with
  | nil => simp
  | @cons l t rest ls h1 _ _ _ ih =>
    have : 1 ≤ l.length := by
      cases l with
      | nil => exact absurd rfl h1
      | cons _ _ => simp
    simp only [List.length_append, List.length_cons]
    omega

theorem lines_append {ch : Choices} {a b : Bytes} {la lb : List Bytes} (ha : Lines ch a la)
    (hb : Lines ch b lb) : Lines ch (a ++ b) (la ++ lb) := by
  induction ha with
  | nil => simpa using hb
  | @cons l t rest ls h1 h2 h3 _ ih =>
    have := Lines.cons h1 h2 h3 ih
    simpa [List.append_assoc] using this

/-- The lines before one line of a section are a section. -/
theorem lines_split {ch : Choices} : ∀ (pre : List Bytes) {sect l : Bytes} {post : List Bytes},
    Lines ch sect (pre ++ l :: post) →
    ∃ before after, sect = before ++ l ++ after ∧ Lines ch before pre
  | [], _, _, _, hl => by
    cases hl with
    | @cons _ t rest _ _ _ _ _ => exact ⟨[], t ++ rest, by simp, Lines.nil⟩
  | p :: pre, _, _, _, hl => by
    cases hl with
    | @cons _ t rest _ h1 h2 h3 h4 =>
      obtain ⟨before, after, rfl, hb⟩ := lines_split pre h4
      exact ⟨p ++ t ++ before, after, by simp, Lines.cons h1 h2 h3 hb⟩

/-! ## Reading one line -/

theorem readLine_line {l : Bytes} (hl : bLF ∉ l) (r : Bytes) :
    readLine (l ++ bCR :: bLF :: r) = .line l r := by
  have hall : (l ++ [bCR]).all (fun x => x != bLF) = true := by
    rw [List.all_append, all_notLF hl]
    decide
  obtain ⟨h1, h2⟩ := takeWhile_dropWhile_append (fun x : Byte => x != bLF) (bLF :: r)
    (by intro x t e; cases e; decide) (l ++ [bCR]) hall
  have e : l ++ bCR :: bLF :: r = (l ++ [bCR]) ++ bLF :: r := by simp
  unfold readLine
  rw [e]
  simp only [h1, h2]
  simp

theorem readLine_empty (r : Bytes) : readLine (bCR :: bLF :: r) = .line [] r := by
  simpa using readLine_line (l := []) (by simp) r

theorem readLine_unfinished {p : Bytes} (hp : bLF ∉ p) : readLine p = .unfinished p := by
  have h2 : p.dropWhile (fun x => x != bLF) = [] := dropWhile_all_nil _ p (all_notLF hp)
  have h1 : p.takeWhile (fun x => x != bLF) = p := by
    have := List.takeWhile_append_dropWhile (p := fun x : Byte => x != bLF) (l := p)
    rw [h2, List.append_nil] at this
    exact this
  unfold readLine
  simp only [h1, h2]

theorem readLine_bare {q : Bytes} (hq : bLF ∉ q) (hcr : q.getLast? ≠ some bCR) (r : Bytes) :
    readLine (q ++ bLF :: r) = .bareLF := by
  obtain ⟨h1, h2⟩ := takeWhile_dropWhile_append (fun x : Byte => x != bLF) (bLF :: r)
    (by intro x t e; cases e; decide) q (all_notLF hq)
  unfold readLine
  simp only [h1, h2]
  simp [hcr]

/-! ## The scanner on each shape -/

theorem scan_skip {ch : Choices} (h : StrictLines ch) (st : Bytes) {sect : Bytes}
    {ls : List Bytes} (hl : Lines ch sect ls) : ∀ (k : Nat) (acc : List Bytes) (x : Bytes),
    scanFieldLines st (k + ls.length) acc (sect ++ x) =
      scanFieldLines st k (ls.reverse ++ acc) x := by
  induction hl with
  | nil => intro k acc x; simp
  | @cons l t rest ls h1 h2 h3 _ ih =>
    intro k acc x
    rw [lineEnd_strict h h3]
    have e : l ++ CRLF ++ rest ++ x = l ++ bCR :: bLF :: (rest ++ x) := by simp [CRLF]
    have hne : l.isEmpty = false := by
      cases l with
      | nil => exact absurd rfl h1
      | cons _ _ => rfl
    rw [e, List.length_cons, ← Nat.add_assoc, scanFieldLines, readLine_line h2]
    simp only [hne, Bool.false_eq_true, ite_false, ih]
    simp

theorem scan_complete {ch : Choices} (h : StrictLines ch) {sect : Bytes} {ls : List Bytes}
    (hl : Lines ch sect ls) (rest : Bytes) :
    scanFieldLines [] ((sect ++ bCR :: bLF :: rest).length + 1) [] (sect ++ bCR :: bLF :: rest) =
      .complete [] ls rest := by
  have hlen := lines_len hl
  have e : (sect ++ bCR :: bLF :: rest).length + 1 =
      (sect.length - ls.length + rest.length + 2) + 1 + ls.length := by
    simp only [List.length_append, List.length_cons]
    omega
  rw [e, scan_skip h [] hl, scanFieldLines, readLine_empty]
  simp

theorem scan_unfinished {ch : Choices} (h : StrictLines ch) {sect : Bytes} {ls : List Bytes}
    (hl : Lines ch sect ls) {tail : Bytes} (ht : bLF ∉ tail) :
    scanFieldLines [] ((sect ++ tail).length + 1) [] (sect ++ tail) = .inFields [] ls tail := by
  have hlen := lines_len hl
  have e : (sect ++ tail).length + 1 = (sect.length - ls.length + tail.length) + 1 + ls.length := by
    simp only [List.length_append]
    omega
  rw [e, scan_skip h [] hl, scanFieldLines, readLine_unfinished ht]
  simp

theorem scan_bare {ch : Choices} (h : StrictLines ch) {sect : Bytes} {ls : List Bytes}
    (hl : Lines ch sect ls) {q : Bytes} (hq : bLF ∉ q) (hcr : q.getLast? ≠ some bCR) (r : Bytes) :
    scanFieldLines [] ((sect ++ (q ++ bLF :: r)).length + 1) [] (sect ++ (q ++ bLF :: r)) =
      .bareLF := by
  have hlen := lines_len hl
  have e : (sect ++ (q ++ bLF :: r)).length + 1 =
      (sect.length - ls.length + (q ++ bLF :: r).length) + 1 + ls.length := by
    simp only [List.length_append]
    omega
  rw [e, scan_skip h [] hl, scanFieldLines, readLine_bare hq hcr]

/-- Every octet string has one of the three shapes. -/
theorem lines_cases (ch : Choices) : ∀ (n : Nat) (t : Bytes), t.length ≤ n →
    (∃ sect ls rest, t = sect ++ bCR :: bLF :: rest ∧ Lines ch sect ls) ∨
    (∃ sect ls tail, t = sect ++ tail ∧ Lines ch sect ls ∧ bLF ∉ tail) ∨
    (∃ sect ls q r, t = sect ++ (q ++ bLF :: r) ∧ Lines ch sect ls ∧ bLF ∉ q ∧
      q.getLast? ≠ some bCR)
  | n, t, hn => by
    rcases first_split bLF t with hno | ⟨q, r, rfl, hq⟩
    · exact Or.inr (Or.inl ⟨[], [], t, rfl, Lines.nil, hno⟩)
    · by_cases hcr : q.getLast? = some bCR
      · obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hcr
        have hl : bLF ∉ l := fun m => hq (List.mem_append_left _ m)
        cases l with
        | nil => exact Or.inl ⟨[], [], r, rfl, Lines.nil⟩
        | cons y l =>
          cases n with
          | zero => simp at hn
          | succ n =>
            have hr : r.length ≤ n := by
              simp only [List.length_append, List.length_cons] at hn
              omega
            have e : ∀ z : Bytes, (y :: l ++ [bCR]) ++ bLF :: z = (y :: l) ++ bCR :: bLF :: z := by
              intro z; simp
            rcases lines_cases ch n r hr with ⟨sect, ls, rest, rfl, h1⟩ |
              ⟨sect, ls, tail, rfl, h1, h2⟩ | ⟨sect, ls, q', r', rfl, h1, h2, h3⟩
            · exact Or.inl ⟨(y :: l) ++ bCR :: bLF :: sect, (y :: l) :: ls, rest, by simp,
                lines_cons_mk (by simp) hl h1⟩
            · exact Or.inr (Or.inl ⟨(y :: l) ++ bCR :: bLF :: sect, (y :: l) :: ls, tail, by simp,
                lines_cons_mk (by simp) hl h1, h2⟩)
            · exact Or.inr (Or.inr ⟨(y :: l) ++ bCR :: bLF :: sect, (y :: l) :: ls, q', r', by simp,
                lines_cons_mk (by simp) hl h1, h2, h3⟩)
      · exact Or.inr (Or.inr ⟨[], [], q, r, rfl, Lines.nil, hq, hcr⟩)

/-! ## Each shape is read one way -/

theorem complete_unique {ch : Choices} (h : StrictLines ch) {sect sect' rest rest' : Bytes}
    {ls ls' : List Bytes} (hl : Lines ch sect ls) (hl' : Lines ch sect' ls')
    (he : sect ++ bCR :: bLF :: rest = sect' ++ bCR :: bLF :: rest') :
    sect = sect' ∧ ls = ls' ∧ rest = rest' := by
  have a := scan_complete h hl rest
  have b := scan_complete h hl' rest'
  rw [he, b] at a
  injection a with _ h2 h3
  subst h2 h3
  exact ⟨List.append_cancel_right he, rfl, rfl⟩

theorem unfinished_unique {ch : Choices} (h : StrictLines ch) {sect sect' tail tail' : Bytes}
    {ls ls' : List Bytes} (hl : Lines ch sect ls) (hl' : Lines ch sect' ls') (ht : bLF ∉ tail)
    (ht' : bLF ∉ tail') (he : sect ++ tail = sect' ++ tail') :
    sect = sect' ∧ ls = ls' ∧ tail = tail' := by
  have a := scan_unfinished h hl ht
  have b := scan_unfinished h hl' ht'
  rw [he, b] at a
  injection a with _ h2 h3
  subst h2 h3
  exact ⟨List.append_cancel_right he, rfl, rfl⟩

theorem complete_not_unfinished {ch : Choices} (h : StrictLines ch) {sect sect' rest tail : Bytes}
    {ls ls' : List Bytes} (hl : Lines ch sect ls) (hl' : Lines ch sect' ls') (ht : bLF ∉ tail)
    (he : sect ++ bCR :: bLF :: rest = sect' ++ tail) : False := by
  have a := scan_complete h hl rest
  have b := scan_unfinished h hl' ht
  rw [he, b] at a
  cases a

theorem complete_not_bare {ch : Choices} (h : StrictLines ch) {sect sect' rest q r : Bytes}
    {ls ls' : List Bytes} (hl : Lines ch sect ls) (hl' : Lines ch sect' ls') (hq : bLF ∉ q)
    (hcr : q.getLast? ≠ some bCR) (he : sect ++ bCR :: bLF :: rest = sect' ++ (q ++ bLF :: r)) :
    False := by
  have a := scan_complete h hl rest
  have b := scan_bare h hl' hq hcr r
  rw [he, b] at a
  cases a

theorem unfinished_not_bare {ch : Choices} (h : StrictLines ch) {sect sect' tail q r : Bytes}
    {ls ls' : List Bytes} (hl : Lines ch sect ls) (hl' : Lines ch sect' ls') (ht : bLF ∉ tail)
    (hq : bLF ∉ q) (hcr : q.getLast? ≠ some bCR) (he : sect ++ tail = sect' ++ (q ++ bLF :: r)) :
    False := by
  have a := scan_unfinished h hl ht
  have b := scan_bare h hl' hq hcr r
  rw [he, b] at a
  cases a

/-! ## A section inside a longer one -/

/-- No line starts where the empty line is. -/
theorem no_line_at_end {l x rest : Bytes} (h1 : l ≠ []) (h2 : bLF ∉ l) :
    l ++ bCR :: bLF :: x ≠ bCR :: bLF :: rest := by
  intro e
  cases l with
  | nil => exact h1 rfl
  | cons y l =>
    cases l with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      exact absurd e.2.1 (by decide)
    | cons z l =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact h2 (by simp [e.2.1])

theorem no_line_in_tail {l x b : Bytes} (hb : bLF ∉ b) : l ++ bCR :: bLF :: x ≠ b := by
  rintro rfl
  exact hb (by simp)

/-- The lines of a section are the first lines of whatever the same octets, with
more after them, are read as. -/
theorem lines_common {ch : Choices} (h : StrictLines ch) {sect : Bytes} {ls : List Bytes}
    (hl : Lines ch sect ls) : ∀ {sect' : Bytes} {ls' : List Bytes} {a b : Bytes},
    Lines ch sect' ls' → (∀ l x, l ≠ [] → bLF ∉ l → l ++ bCR :: bLF :: x ≠ b) →
    sect ++ a = sect' ++ b →
    ∃ sect2 more, ls' = ls ++ more ∧ a = sect2 ++ b ∧ Lines ch sect2 more := by
  induction hl with
  | nil =>
    intro sect' ls' a b hl' _ he
    exact ⟨sect', ls', rfl, by simpa using he, hl'⟩
  | @cons l t rest ls h1 h2 h3 _ ih =>
    intro sect' ls' a b hl' hb he
    rw [lineEnd_strict h h3] at he
    cases ls' with
    | nil =>
      have := lines_nil_inv hl'
      subst this
      exact absurd (by simpa [CRLF] using he) (hb l (rest ++ a) h1 h2)
    | cons l2 ls2 =>
      obtain ⟨rest2, rfl, h1', h2', h4'⟩ := lines_cons_inv h hl'
      have e : (l ++ [bCR]) ++ bLF :: (rest ++ a) = (l2 ++ [bCR]) ++ bLF :: (rest2 ++ b) := by
        simpa [CRLF] using he
      obtain ⟨e1, e2⟩ := first_unique bLF _ _ _ _
        (notLF_snoc_cr h2) (notLF_snoc_cr h2') e
      have e1 : l = l2 := List.append_cancel_right e1
      subst e1
      obtain ⟨sect2, more, rfl, ha, hm⟩ := ih h4' hb e2
      exact ⟨sect2, more, rfl, ha, hm⟩

/-- An unfinished line and the line it becomes. -/
theorem tail_line {tail ext l z : Bytes} (ht : bLF ∉ tail)
    (he : tail ++ ext = l ++ bCR :: bLF :: z) : (∃ x, l = tail ++ x) ∨ tail = l ++ [bCR] := by
  rcases List.append_eq_append_iff.mp he with ⟨as, h1, _⟩ | ⟨bs, h1, h2⟩
  · exact Or.inl ⟨as, h1⟩
  · cases bs with
    | nil => exact Or.inl ⟨[], by simp [h1]⟩
    | cons c1 bs =>
      cases bs with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
        exact Or.inr (by rw [h1, ← h2.1])
      | cons c2 bs =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact absurd (by simp [h1, ← h2.2.1]) ht

/-- An unfinished line where the empty line turns out to be. -/
theorem tail_end {tail ext rest : Bytes} (ht : bLF ∉ tail)
    (he : tail ++ ext = bCR :: bLF :: rest) : tail = [] ∨ tail = [bCR] := by
  cases tail with
  | nil => exact Or.inl rfl
  | cons x t1 =>
    cases t1 with
    | nil =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact Or.inr (by rw [he.1])
    | cons y t2 =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact absurd (by simp [he.2.1]) ht

end Http1Spec.Ref.ChunkedFacts
