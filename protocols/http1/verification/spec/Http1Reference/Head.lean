import Http1Reference.Lang

/-!
# Finding the head (RFC 9112 2.1, 2.2)

The head of a message is its start-line and field lines, up to the first empty
line. A strict recipient ends every line with CRLF. This file finds the head in
one pass over lines, and says what an unfinished head already amounts to.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-- One line read from the front of the octets. -/
inductive LineRead where
  /-- A line ended by CRLF: its octets (no LF; a CR in them is a bare CR), and
  what follows the CRLF. -/
  | line (l rest : Bytes)
  /-- No LF yet: the octets so far. -/
  | unfinished (p : Bytes)
  /-- An LF with no CR before it. No line of a strict recipient holds one. -/
  | bareLF
deriving DecidableEq, Repr

/-- Read to the first LF. -/
def readLine (s : Bytes) : LineRead :=
  let l := s.takeWhile (· != bLF)
  match s.dropWhile (· != bLF) with
  | [] => .unfinished l
  | _ :: rest => if l.getLast? == some bCR then .line l.dropLast rest else .bareLF

/-- What the octets read so far hold of a head. -/
inductive HeadScan where
  /-- The whole head: start-line (empty when more empty lines came than the
  recipient ignores), field lines, and what follows the empty line. -/
  | complete (start : Bytes) (lines : List Bytes) (rest : Bytes)
  /-- The start-line and these field lines are in; `tail` is the unfinished line. -/
  | inFields (start : Bytes) (lines : List Bytes) (tail : Bytes)
  /-- The start-line is unfinished. -/
  | inStart (tail : Bytes)
  /-- An LF with no CR before it: no further octets make this a head. -/
  | bareLF
deriving DecidableEq, Repr

/-- Field lines up to the empty line. `acc` holds the lines read, newest first. -/
def scanFieldLines (start : Bytes) : Nat → List Bytes → Bytes → HeadScan
  | 0, _, _ => .bareLF
  | fuel + 1, acc, s =>
    match readLine s with
    | .line l rest =>
      if l.isEmpty then .complete start acc.reverse rest
      else scanFieldLines start fuel (l :: acc) rest
    | .unfinished p => .inFields start acc.reverse p
    | .bareLF => .bareLF

/-- The head at the front of `s`, after the empty lines the recipient ignores. -/
def scanHead (s : Bytes) : HeadScan :=
  match readLine s with
  | .line start rest => scanFieldLines start (rest.length + 1) [] rest
  | .unfinished p => .inStart p
  | .bareLF => .bareLF

/-- The head of the message a recipient reads at the front of `input`
(`isServer`: a request). -/
def headOf (ch : Choices) (isServer : Bool) (input : Bytes) : HeadScan :=
  scanHead (dropEmptyLines ch (ch.emptyLinesBefore isServer) input)

namespace HeadFacts

/-! ## Reading one line -/

theorem takeWhile_neLF_append {p : Bytes} (r : Bytes) (h : bLF ∉ p) :
    (p ++ bLF :: r).takeWhile (· != bLF) = p := by
  induction p with
  | nil => simp
  | cons x p ih =>
    simp only [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, ih h.2]

theorem dropWhile_neLF_append {p : Bytes} (r : Bytes) (h : bLF ∉ p) :
    (p ++ bLF :: r).dropWhile (· != bLF) = bLF :: r := by
  induction p with
  | nil => simp
  | cons x p ih =>
    simp only [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, ih h.2]

theorem takeWhile_neLF_of_not_mem {s : Bytes} (h : bLF ∉ s) : s.takeWhile (· != bLF) = s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, ih h.2]

theorem dropWhile_neLF_of_not_mem {s : Bytes} (h : bLF ∉ s) : s.dropWhile (· != bLF) = [] := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, ih h.2]

/-- Octets hold no LF, or split at their first LF. -/
theorem split_LF (s : Bytes) : bLF ∉ s ∨ ∃ p r, s = p ++ bLF :: r ∧ bLF ∉ p := by
  induction s with
  | nil => left; simp
  | cons x s ih =>
    by_cases hx : x = bLF
    · right; exact ⟨[], s, by simp [hx], by simp⟩
    · rcases ih with h | ⟨p, r, rfl, hp⟩
      · left; simp [Ne.symm hx, h]
      · right; exact ⟨x :: p, r, rfl, by simp [Ne.symm hx, hp]⟩

theorem readLine_noLF {s : Bytes} (h : bLF ∉ s) : readLine s = .unfinished s := by
  simp only [readLine, takeWhile_neLF_of_not_mem h, dropWhile_neLF_of_not_mem h]

theorem readLine_split {p : Bytes} (r : Bytes) (h : bLF ∉ p) :
    readLine (p ++ bLF :: r) =
      if p.getLast? == some bCR then .line p.dropLast r else .bareLF := by
  simp only [readLine, takeWhile_neLF_append r h, dropWhile_neLF_append r h]

theorem readLine_crlf {l : Bytes} (r : Bytes) (h : bLF ∉ l) :
    readLine (l ++ bCR :: bLF :: r) = .line l r := by
  have h' : bLF ∉ l ++ [bCR] := by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨h, by decide⟩
  have := readLine_split r h'
  simpa [List.append_assoc] using this

theorem readLine_eq_line {s l r : Bytes} (h : readLine s = .line l r) :
    s = l ++ bCR :: bLF :: r ∧ bLF ∉ l := by
  rcases split_LF s with hn | ⟨p, r', rfl, hp⟩
  · rw [readLine_noLF hn] at h; cases h
  · rw [readLine_split r' hp] at h
    split at h
    · rename_i hc
      have hc' : p.getLast? = some bCR := by simpa using hc
      obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp hc'
      simp only [List.dropLast_concat] at h
      cases h
      simp only [List.mem_append, not_or] at hp
      exact ⟨by simp, hp.1⟩
    · cases h

theorem readLine_eq_unfinished {s p : Bytes} (h : readLine s = .unfinished p) :
    p = s ∧ bLF ∉ s := by
  rcases split_LF s with hn | ⟨q, r, rfl, hq⟩
  · rw [readLine_noLF hn] at h; cases h; exact ⟨rfl, hn⟩
  · rw [readLine_split r hq] at h
    split at h <;> cases h

theorem readLine_bareLF_mem {s : Bytes} (h : readLine s = .bareLF) : bLF ∈ s := by
  rcases split_LF s with hn | ⟨q, r, rfl, _⟩
  · rw [readLine_noLF hn] at h; cases h
  · simp

theorem readLine_bareLF_append {s : Bytes} (m : Bytes) (h : readLine s = .bareLF) :
    readLine (s ++ m) = .bareLF := by
  rcases split_LF s with hn | ⟨p, r, rfl, hp⟩
  · rw [readLine_noLF hn] at h; cases h
  · rw [readLine_split r hp] at h
    rw [List.append_assoc, List.cons_append, readLine_split _ hp]
    split at h
    · cases h
    · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem readLine_line_append {s l r : Bytes} (m : Bytes) (h : readLine s = .line l r) :
    readLine (s ++ m) = .line l (r ++ m) := by
  obtain ⟨rfl, hl⟩ := readLine_eq_line h
  rw [List.append_assoc, List.cons_append, List.cons_append]
  exact readLine_crlf _ hl

/-! ## Lines ended by CRLF -/

/-- Lines a strict recipient reads: none empty, none with an LF. -/
def GoodLines (ls : List Bytes) : Prop := ∀ l ∈ ls, l ≠ [] ∧ bLF ∉ l

theorem goodLines_nil : GoodLines [] := fun _ h => by cases h

theorem goodLines_cons {l : Bytes} {ls : List Bytes} :
    GoodLines (l :: ls) ↔ (l ≠ [] ∧ bLF ∉ l) ∧ GoodLines ls := by
  simp [GoodLines]

theorem goodLines_append {a b : List Bytes} :
    GoodLines (a ++ b) ↔ GoodLines a ∧ GoodLines b := by
  simp only [GoodLines, List.mem_append]
  exact ⟨fun h => ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩,
    fun h l hl => hl.elim (h.1 l) (h.2 l)⟩

theorem joinLines_nil : joinLines [] = [] := rfl

theorem joinLines_cons (l : Bytes) (ls : List Bytes) :
    joinLines (l :: ls) = l ++ bCR :: bLF :: joinLines ls := by
  simp [joinLines, CRLF]

theorem joinLines_append (a b : List Bytes) :
    joinLines (a ++ b) = joinLines a ++ joinLines b := by
  induction a with
  | nil => rfl
  | cons l a ih => simp [joinLines_cons, ih]

theorem lines_joinLines (ch : Choices) : ∀ (ls : List Bytes), GoodLines ls →
    Lines ch (joinLines ls) ls
  | [], _ => Lines.nil
  | l :: ls, h =>
    Lines.cons (h l (List.mem_cons_self ..)).1 (h l (List.mem_cons_self ..)).2 (Or.inl rfl)
      (lines_joinLines ch ls (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem lineEnd_strict {ch : Choices} (hlf : ch.lfAlone = false) {l t : Bytes}
    (h : LineEnd ch l t) : t = CRLF := by
  rcases h with h | ⟨h, _⟩
  · exact h
  · rw [hlf] at h; cases h

theorem lines_strict {ch : Choices} (hlf : ch.lfAlone = false) {s : Bytes} {ls : List Bytes}
    (h : Lines ch s ls) : s = joinLines ls ∧ GoodLines ls := by
  induction h with
  | nil => exact ⟨rfl, goodLines_nil⟩
  | cons hne hl ht _ ih =>
    cases lineEnd_strict hlf ht
    obtain ⟨rfl, hg⟩ := ih
    exact ⟨rfl, goodLines_cons.mpr ⟨⟨hne, hl⟩, hg⟩⟩

/-! ## The field-line scanner -/

theorem scanFieldLines_complete (start : Bytes) : ∀ (ls : List Bytes) (fuel : Nat)
    (acc : List Bytes) (rest : Bytes), GoodLines ls →
    (joinLines ls ++ bCR :: bLF :: rest).length < fuel →
    scanFieldLines start fuel acc (joinLines ls ++ bCR :: bLF :: rest) =
      .complete start (acc.reverse ++ ls) rest
  | [], fuel, acc, rest, _, hf => by
    cases fuel with
    | zero => simp at hf
    | succ f =>
      have : readLine (bCR :: bLF :: rest) = .line [] rest :=
        readLine_crlf (l := []) rest (by simp)
      simp [scanFieldLines, joinLines_nil, this]
  | l :: ls, fuel, acc, rest, hg, hf => by
    cases fuel with
    | zero => simp at hf
    | succ f =>
      obtain ⟨⟨hne, hl⟩, hg'⟩ := goodLines_cons.mp hg
      have hr : readLine (joinLines (l :: ls) ++ bCR :: bLF :: rest) =
          .line l (joinLines ls ++ bCR :: bLF :: rest) := by
        rw [joinLines_cons, List.append_assoc, List.cons_append, List.cons_append]
        exact readLine_crlf _ hl
      have ih := scanFieldLines_complete start ls f (l :: acc) rest hg' (by
        simp only [joinLines_cons, List.length_append, List.length_cons] at hf ⊢; omega)
      simp [scanFieldLines, hr, hne, ih]

theorem scanFieldLines_eq_complete (start : Bytes) : ∀ (fuel : Nat) (acc : List Bytes)
    (s st : Bytes) (fls : List Bytes) (rest : Bytes),
    scanFieldLines start fuel acc s = .complete st fls rest →
    st = start ∧ ∃ ls, fls = acc.reverse ++ ls ∧ GoodLines ls ∧
      s = joinLines ls ++ bCR :: bLF :: rest
  | 0, _, _, _, _, _, h => by simp [scanFieldLines] at h
  | f + 1, acc, s, st, fls, rest, h => by
    simp only [scanFieldLines] at h
    cases hr : readLine s with
    | line l r =>
      rw [hr] at h
      obtain ⟨rfl, hl⟩ := readLine_eq_line hr
      by_cases he : l = []
      · subst he
        simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, [], by simp, goodLines_nil, by simp [joinLines_nil]⟩
      · simp only [List.isEmpty_iff, he, ↓reduceIte] at h
        obtain ⟨rfl, ls, rfl, hg, rfl⟩ :=
          scanFieldLines_eq_complete start f (l :: acc) r st fls rest h
        exact ⟨rfl, l :: ls, by simp, goodLines_cons.mpr ⟨⟨he, hl⟩, hg⟩,
          by simp [joinLines_cons]⟩
    | unfinished p => rw [hr] at h; cases h
    | bareLF => rw [hr] at h; cases h

theorem scanFieldLines_eq_inFields (start : Bytes) : ∀ (fuel : Nat) (acc : List Bytes)
    (s st : Bytes) (fls : List Bytes) (p : Bytes),
    scanFieldLines start fuel acc s = .inFields st fls p →
    st = start ∧ ∃ ls, fls = acc.reverse ++ ls ∧ GoodLines ls ∧ s = joinLines ls ++ p ∧ bLF ∉ p
  | 0, _, _, _, _, _, h => by simp [scanFieldLines] at h
  | f + 1, acc, s, st, fls, p, h => by
    simp only [scanFieldLines] at h
    cases hr : readLine s with
    | line l r =>
      rw [hr] at h
      obtain ⟨rfl, hl⟩ := readLine_eq_line hr
      by_cases he : l = []
      · subst he
        simp at h
      · simp only [List.isEmpty_iff, he, ↓reduceIte] at h
        obtain ⟨rfl, ls, rfl, hg, rfl, hp⟩ :=
          scanFieldLines_eq_inFields start f (l :: acc) r st fls p h
        exact ⟨rfl, l :: ls, by simp, goodLines_cons.mpr ⟨⟨he, hl⟩, hg⟩,
          by simp [joinLines_cons], hp⟩
    | unfinished q =>
      rw [hr] at h
      obtain ⟨rfl, hq⟩ := readLine_eq_unfinished hr
      cases h
      exact ⟨rfl, [], by simp, goodLines_nil, by simp [joinLines_nil], hq⟩
    | bareLF => rw [hr] at h; cases h

theorem scanFieldLines_bareLF_append (start : Bytes) : ∀ (fuel : Nat) (acc : List Bytes)
    (s : Bytes), s.length < fuel → scanFieldLines start fuel acc s = .bareLF →
    ∀ (fuel' : Nat) (m : Bytes), scanFieldLines start fuel' acc (s ++ m) = .bareLF
  | 0, _, _, hf, _, _, _ => by simp at hf
  | f + 1, acc, s, hf, h, fuel', m => by
    cases fuel' with
    | zero => rfl
    | succ f' =>
      simp only [scanFieldLines] at h ⊢
      cases hr : readLine s with
      | line l r =>
        rw [hr] at h
        rw [readLine_line_append m hr]
        obtain ⟨rfl, hl⟩ := readLine_eq_line hr
        by_cases he : l = []
        · subst he
          simp at h
        · simp only [List.isEmpty_iff, he, ↓reduceIte] at h ⊢
          exact scanFieldLines_bareLF_append start f (l :: acc) r (by
            simp only [List.length_append, List.length_cons] at hf; omega) h f' m
      | unfinished q => rw [hr] at h; cases h
      | bareLF => rw [readLine_bareLF_append m hr]

theorem scanFieldLines_ne_inStart (start : Bytes) : ∀ (fuel : Nat) (acc : List Bytes)
    (s p : Bytes), scanFieldLines start fuel acc s ≠ .inStart p
  | 0, _, _, _ => by simp [scanFieldLines]
  | f + 1, acc, s, p => by
    simp only [scanFieldLines]
    cases hr : readLine s with
    | line l r =>
      by_cases he : l.isEmpty = true <;> simp [he, scanFieldLines_ne_inStart start f]
    | unfinished q => simp
    | bareLF => simp

/-! ## The head scanner -/

/-- The scanner returns a complete head exactly on a start-line, field lines
and an empty line, each ended by CRLF. -/
theorem scanHead_complete_iff (D start : Bytes) (fls : List Bytes) (rest : Bytes) :
    scanHead D = .complete start fls rest ↔
      bLF ∉ start ∧ GoodLines fls ∧
        D = start ++ bCR :: bLF :: (joinLines fls ++ bCR :: bLF :: rest) := by
  constructor
  · intro h
    simp only [scanHead] at h
    cases hr : readLine D with
    | line st r =>
      rw [hr] at h
      obtain ⟨rfl, hst⟩ := readLine_eq_line hr
      obtain ⟨rfl, ls, rfl, hg, rfl⟩ := scanFieldLines_eq_complete st _ [] r start fls rest h
      exact ⟨hst, by simpa using hg, by simp⟩
    | unfinished p => rw [hr] at h; cases h
    | bareLF => rw [hr] at h; cases h
  · rintro ⟨hst, hg, rfl⟩
    simp only [scanHead, readLine_crlf _ hst]
    simpa using scanFieldLines_complete start fls _ [] rest hg (Nat.lt_succ_self _)

theorem scanHead_noLF {D : Bytes} (h : bLF ∉ D) : scanHead D = .inStart D := by
  simp only [scanHead, readLine_noLF h]

theorem scanHead_eq_inFields {D st : Bytes} {fls : List Bytes} {p : Bytes}
    (h : scanHead D = .inFields st fls p) :
    bLF ∉ st ∧ GoodLines fls ∧ D = st ++ bCR :: bLF :: (joinLines fls ++ p) ∧ bLF ∉ p := by
  simp only [scanHead] at h
  cases hr : readLine D with
  | line s r =>
    rw [hr] at h
    obtain ⟨rfl, hst⟩ := readLine_eq_line hr
    obtain ⟨rfl, ls, rfl, hg, rfl, hp⟩ := scanFieldLines_eq_inFields s _ [] r st fls p h
    exact ⟨hst, by simpa using hg, by simp, hp⟩
  | unfinished q => rw [hr] at h; cases h
  | bareLF => rw [hr] at h; cases h

theorem scanHead_eq_inStart {D p : Bytes} (h : scanHead D = .inStart p) : p = D ∧ bLF ∉ D := by
  simp only [scanHead] at h
  cases hr : readLine D with
  | line s r =>
    rw [hr] at h
    exact absurd h (scanFieldLines_ne_inStart s _ [] r p)
  | unfinished q =>
    rw [hr] at h
    obtain ⟨rfl, hq⟩ := readLine_eq_unfinished hr
    cases h
    exact ⟨rfl, hq⟩
  | bareLF => rw [hr] at h; cases h

theorem scanHead_bareLF_mem {D : Bytes} (h : scanHead D = .bareLF) : bLF ∈ D := by
  rcases split_LF D with hn | ⟨p, r, rfl, _⟩
  · rw [scanHead_noLF hn] at h; cases h
  · simp

theorem scanHead_bareLF_append {D : Bytes} (m : Bytes) (h : scanHead D = .bareLF) :
    scanHead (D ++ m) = .bareLF := by
  simp only [scanHead] at h ⊢
  cases hr : readLine D with
  | line st r =>
    rw [hr] at h
    rw [readLine_line_append m hr]
    exact scanFieldLines_bareLF_append st _ [] r (Nat.lt_succ_self _) h _ m
  | unfinished p => rw [hr] at h; cases h
  | bareLF => rw [readLine_bareLF_append m hr]

/-! ## Empty lines before the start-line -/

/-- The octets do not start with an empty line the recipient would drop. -/
def Stops (ch : Choices) (D : Bytes) : Prop :=
  (D.take 2 == CRLF) = false ∧ (ch.lfAlone && D.head? == some bLF) = false

theorem dropEmptyLines_stops {ch : Choices} {D : Bytes} (n : Nat) (h : Stops ch D) :
    dropEmptyLines ch n D = D := by
  cases n with
  | zero => rfl
  | succ n => simp only [dropEmptyLines, h.1, h.2, Bool.false_eq_true, ↓reduceIte]

theorem stops_append {ch : Choices} {D : Bytes} (m : Bytes) (h : Stops ch D)
    (hd : 2 ≤ D.length ∨ D.head? = some bLF ∨ ∃ x e, m = x :: e ∧ x ≠ bCR ∧ x ≠ bLF) :
    Stops ch (D ++ m) := by
  match D, h, hd with
  | _ :: _ :: _, h, _ => exact h
  | [a], h, hd =>
    refine ⟨?_, h.2⟩
    rcases hd with hd | hd | ⟨x, e, rfl, _, hx⟩
    · simp at hd
    · simp only [List.head?_cons, Option.some.injEq] at hd
      subst hd
      have hne : bLF ≠ bCR := by decide
      cases m <;> simp [CRLF, hne]
    · simp [CRLF, hx]
  | [], h, hd =>
    rcases hd with hd | hd | ⟨x, e, rfl, hx1, hx2⟩
    · simp at hd
    · simp at hd
    · refine ⟨?_, by simp [hx2]⟩
      cases e <;> simp [CRLF, hx1]

theorem stops_prefix {ch : Choices} {c : Bytes} (rest : Bytes) (hc : 2 ≤ c.length)
    (h : Stops ch (c ++ rest)) : Stops ch c := by
  match c, hc, h with
  | _ :: _ :: _, _, h => exact h

theorem stops_of_start {ch : Choices} {start : Bytes} (t : Bytes) (hne : start ≠ [])
    (hlf : bLF ∉ start) : Stops ch (start ++ bCR :: bLF :: t) := by
  match start, hne, hlf with
  | [a], _, hlf =>
    have ha : a ≠ bLF := fun e => hlf (by simp [e])
    exact ⟨by simp [CRLF]; intro _; decide, by simp [ha]⟩
  | a :: b :: s, _, hlf =>
    have ha : a ≠ bLF := fun e => hlf (by simp [e])
    have hb : b ≠ bLF := fun e => hlf (by simp [e])
    exact ⟨by simp [CRLF, hb], by simp [ha]⟩

theorem mem_LF_shape {D : Bytes} (m : Bytes) (h : bLF ∈ D) :
    2 ≤ D.length ∨ D.head? = some bLF ∨ ∃ x e, m = x :: e ∧ x ≠ bCR ∧ x ≠ bLF := by
  match D, h with
  | [a], h => right; left; simpa using Eq.symm (by simpa using h)
  | _ :: _ :: _, _ => left; simp

theorem dropEmptyLines_concat (ch : Choices) (X : Bytes) : ∀ (empties : List Bytes) (n : Nat),
    (∀ e ∈ empties, LineEnd ch [] e) → empties.length ≤ n →
    (empties.length = n ∨ Stops ch X) → dropEmptyLines ch n (concat empties ++ X) = X
  | [], n, _, _, h => by
    rcases h with h | h
    · cases h; rfl
    · exact dropEmptyLines_stops n h
  | e :: es, n, he, hn, h => by
    cases n with
    | zero => simp at hn
    | succ n =>
      have ih := dropEmptyLines_concat ch X es n (fun x hx => he x (List.mem_cons_of_mem _ hx))
        (by simpa using hn) (by simpa using h)
      rcases he e (List.mem_cons_self ..) with rfl | ⟨hlf, rfl, _⟩
      · show dropEmptyLines ch (n + 1) (bCR :: bLF :: (concat es ++ X)) = X
        simpa [dropEmptyLines, CRLF] using ih
      · show dropEmptyLines ch (n + 1) (bLF :: (concat es ++ X)) = X
        have h1 : ((bLF :: (concat es ++ X)).take 2 == CRLF) = false := by
          have hne : bLF ≠ bCR := by decide
          cases (concat es ++ X) <;> simp [CRLF, hne]
        simp only [dropEmptyLines, h1, hlf]
        simpa using ih

theorem dropEmptyLines_split (ch : Choices) : ∀ (n : Nat) (input : Bytes),
    ∃ empties, input = concat empties ++ dropEmptyLines ch n input ∧ empties.length ≤ n ∧
      (∀ e ∈ empties, LineEnd ch [] e) ∧
      (empties.length = n ∨ Stops ch (dropEmptyLines ch n input))
  | 0, input => ⟨[], rfl, Nat.le_refl _, by simp, Or.inl rfl⟩
  | n + 1, input => by
    by_cases h1 : (input.take 2 == CRLF) = true
    · obtain ⟨es, he, hl, hall, hs⟩ := dropEmptyLines_split ch n (input.drop 2)
      have hd : dropEmptyLines ch (n + 1) input = dropEmptyLines ch n (input.drop 2) := by
        simp only [dropEmptyLines, h1, ↓reduceIte]
      have hin : input = CRLF ++ input.drop 2 := by
        have := List.take_append_drop 2 input
        rw [show input.take 2 = CRLF by simpa using h1] at this
        exact this.symm
      refine ⟨CRLF :: es, ?_, by simpa using hl, ?_, ?_⟩
      · rw [hd]
        show input = CRLF ++ (concat es ++ _)
        rw [← he]; exact hin
      · intro e hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inl rfl
        · exact hall e hm
      · rw [hd]; simpa using hs
    · by_cases h2 : (ch.lfAlone && input.head? == some bLF) = true
      · obtain ⟨es, he, hl, hall, hs⟩ := dropEmptyLines_split ch n (input.drop 1)
        have hd : dropEmptyLines ch (n + 1) input = dropEmptyLines ch n (input.drop 1) := by
          simp only [dropEmptyLines, h1, h2, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        have hin : input = [bLF] ++ input.drop 1 := by
          match input, h2.2 with
          | x :: t, hx => simp at hx; simp [hx]
        refine ⟨[bLF] :: es, ?_, by simpa using hl, ?_, ?_⟩
        · rw [hd]
          show input = [bLF] ++ (concat es ++ _)
          rw [← he]; exact hin
        · intro e hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact Or.inr ⟨h2.1, rfl, by simp⟩
          · exact hall e hm
        · rw [hd]; simpa using hs
      · have hd : dropEmptyLines ch (n + 1) input = input := by
          simp only [dropEmptyLines, h1, h2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨[], by rw [hd]; rfl, by simp, by simp, Or.inr ?_⟩
        rw [hd]
        exact ⟨by simpa using h1, by simpa using h2⟩

/-- More octets leave the dropped empty lines the same, once the octets after
them cannot turn into another empty line. -/
theorem dropEmptyLines_append (ch : Choices) (n : Nat) (input more : Bytes)
    (hd : 2 ≤ (dropEmptyLines ch n input).length ∨
      (dropEmptyLines ch n input).head? = some bLF ∨
      ∃ x e, more = x :: e ∧ x ≠ bCR ∧ x ≠ bLF) :
    dropEmptyLines ch n (input ++ more) = dropEmptyLines ch n input ++ more := by
  obtain ⟨es, hin, hle, hall, hs⟩ := dropEmptyLines_split ch n input
  have := dropEmptyLines_concat ch (dropEmptyLines ch n input ++ more) es n hall hle
    (hs.imp id (fun s => stops_append more s hd))
  rw [← List.append_assoc, ← hin] at this
  exact this

theorem dropEmptyLines_prefix (ch : Choices) (n : Nat) (input c rest : Bytes)
    (hD : dropEmptyLines ch n input = c ++ rest) (hc : 2 ≤ c.length) :
    ∃ pre, input = pre ++ c ++ rest ∧ dropEmptyLines ch n (pre ++ c) = c := by
  obtain ⟨es, hin, hle, hall, hs⟩ := dropEmptyLines_split ch n input
  refine ⟨concat es, by rw [List.append_assoc, ← hD]; exact hin, ?_⟩
  exact dropEmptyLines_concat ch c es n hall hle
    (hs.imp id (fun s => stops_prefix rest hc (hD ▸ s)))

end HeadFacts

open HeadFacts

/-! ## What the scanner finds is the spec's head split -/

/-- A strict recipient's complete head is what the scanner returns. -/
theorem headOf_complete_iff (ch : Choices) (hlf : ch.lfAlone = false) (isServer : Bool)
    (input start : Bytes) (fls : List Bytes) (rest : Bytes) :
    headOf ch isServer input = .complete start fls rest ↔
      HeadSplitAny ch isServer input start fls rest := by
  unfold headOf
  rw [scanHead_complete_iff]
  constructor
  · rintro ⟨hst, hg, hD⟩
    obtain ⟨es, hin, hle, hall, hs⟩ :=
      dropEmptyLines_split ch (ch.emptyLinesBefore isServer) input
    refine ⟨es, es.length, CRLF, joinLines fls, CRLF, ?_, rfl, hle, hall, ?_, hst, Or.inl rfl,
      lines_joinLines ch _ hg, Or.inl rfl⟩
    · rw [hD] at hin
      rw [hin]; simp [CRLF]
    · intro h0
      rcases hs with hs | hs
      · exact hs
      · rw [hD, h0] at hs
        exact absurd hs.1 (by simp [CRLF])
  · rintro ⟨es, ts, startT, lines, endT, rfl, rfl, hle, hall, h0, hst, hsT, hlines, heT⟩
    cases lineEnd_strict hlf hsT
    cases lineEnd_strict hlf heT
    obtain ⟨rfl, hg⟩ := lines_strict hlf hlines
    have hX := dropEmptyLines_concat ch
      (start ++ bCR :: bLF :: (joinLines fls ++ bCR :: bLF :: rest)) es _ hall hle (by
        by_cases h : start = []
        · exact Or.inl (h0 h)
        · exact Or.inr (stops_of_start _ h hst))
    refine ⟨hst, hg, ?_⟩
    have e : concat es ++ start ++ CRLF ++ joinLines fls ++ CRLF ++ rest =
        concat es ++ (start ++ bCR :: bLF :: (joinLines fls ++ bCR :: bLF :: rest)) := by
      simp [CRLF]
    rw [e]; exact hX

/-- A complete head stays the same head when more octets follow. -/
theorem headOf_complete_append (ch : Choices) (isServer : Bool) (input more start : Bytes)
    (fls : List Bytes) (rest : Bytes) (h : headOf ch isServer input = .complete start fls rest) :
    headOf ch isServer (input ++ more) = .complete start fls (rest ++ more) := by
  unfold headOf at h ⊢
  obtain ⟨hst, hg, hD⟩ := (scanHead_complete_iff _ _ _ _).mp h
  rw [dropEmptyLines_append ch _ input more (Or.inl (by rw [hD]; simp; omega))]
  exact (scanHead_complete_iff _ _ _ _).mpr ⟨hst, hg, by rw [hD]; simp⟩

/-- Some further octets complete the head, unless an LF came with no CR before it. -/
theorem headOf_completable_iff (ch : Choices) (hlf : ch.lfAlone = false) (isServer : Bool)
    (input : Bytes) :
    (∃ ext start fls rest, HeadSplitAny ch isServer (input ++ ext) start fls rest) ↔
      headOf ch isServer input ≠ .bareLF := by
  constructor
  · rintro ⟨ext, start, fls, rest, hs⟩ hb
    have hc := (headOf_complete_iff ch hlf isServer _ _ _ _).mpr hs
    unfold headOf at hb hc
    rw [dropEmptyLines_append ch _ input ext (mem_LF_shape ext (scanHead_bareLF_mem hb)),
      scanHead_bareLF_append ext hb] at hc
    cases hc
  · intro hne
    have hx : ∀ e : Bytes, ∃ x e', bSP :: e = x :: e' ∧ x ≠ bCR ∧ x ≠ bLF :=
      fun e => ⟨_, _, rfl, by decide, by decide⟩
    cases hsc : scanHead (dropEmptyLines ch (ch.emptyLinesBefore isServer) input) with
    | complete st fls rest =>
      refine ⟨[], st, fls, rest, (headOf_complete_iff ch hlf isServer _ _ _ _).mp ?_⟩
      rw [List.append_nil]; exact hsc
    | inFields st fls p =>
      obtain ⟨hst, hg, hD, hp⟩ := scanHead_eq_inFields hsc
      refine ⟨[bSP, bCR, bLF, bCR, bLF], st, fls ++ [p ++ [bSP]], [],
        (headOf_complete_iff ch hlf isServer _ _ _ _).mp ?_⟩
      unfold headOf
      rw [dropEmptyLines_append ch _ input _ (Or.inr (Or.inr (hx _)))]
      refine (scanHead_complete_iff _ _ _ _).mpr ⟨hst, goodLines_append.mpr ⟨hg, ?_⟩, ?_⟩
      · refine goodLines_cons.mpr ⟨⟨by simp, ?_⟩, goodLines_nil⟩
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hp, by decide⟩
      · rw [hD]; simp [joinLines_append, joinLines_cons, joinLines_nil]
    | inStart p =>
      obtain ⟨rfl, hD⟩ := scanHead_eq_inStart hsc
      refine ⟨[bSP, bCR, bLF, bCR, bLF],
        dropEmptyLines ch (ch.emptyLinesBefore isServer) input ++ [bSP], [], [],
        (headOf_complete_iff ch hlf isServer _ _ _ _).mp ?_⟩
      unfold headOf
      rw [dropEmptyLines_append ch _ input _ (Or.inr (Or.inr (hx _)))]
      refine (scanHead_complete_iff _ _ _ _).mpr ⟨?_, goodLines_nil, ?_⟩
      · simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hD, by decide⟩
      · simp [joinLines_nil]
    | bareLF => exact absurd hsc hne

/-- The octets of a complete head: everything before what follows it. -/
theorem headOf_complete_length (ch : Choices) (isServer : Bool) (input start : Bytes)
    (fls : List Bytes) (rest : Bytes) (h : headOf ch isServer input = .complete start fls rest) :
    ∃ head, input = head ++ rest ∧ headOf ch isServer head = .complete start fls [] := by
  unfold headOf at h
  obtain ⟨hst, hg, hD⟩ := (scanHead_complete_iff _ _ _ _).mp h
  obtain ⟨pre, hin, hpre⟩ := dropEmptyLines_prefix ch _ input
    (start ++ bCR :: bLF :: (joinLines fls ++ [bCR, bLF])) rest (by rw [hD]; simp)
    (by simp only [List.length_append, List.length_cons]; omega)
  refine ⟨_, hin, ?_⟩
  unfold headOf
  rw [hpre]
  exact (scanHead_complete_iff _ _ _ _).mpr ⟨hst, hg, rfl⟩

/-! ## Field-line shapes a strict server answers with 400 -/

/-- A line with whitespace between its name and the colon: `token RWS ":"`, and
no CR (RFC 9112 5.1). -/
def wsColonLine (l : Bytes) : Bool :=
  !l.contains bCR && !(l.takeWhile isTchar).isEmpty &&
    match l.dropWhile isTchar with
    | x :: r => isWsp x && (r.dropWhile isWsp).head? == some bColon
    | [] => false

namespace HeadFacts

theorem isWsp_not_isTchar : ∀ x : Byte, isWsp x = true → isTchar x = false := by decide

theorem takeWhile_all_append (p : Byte → Bool) : ∀ (a : Bytes) (x : Byte) (t : Bytes),
    a.all p = true → p x = false →
    (a ++ x :: t).takeWhile p = a ∧ (a ++ x :: t).dropWhile p = x :: t
  | [], x, t, _, hx => by simp [hx]
  | y :: a, x, t, ha, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    have := takeWhile_all_append p a x t ha.2 hx
    simp [ha.1, this.1, this.2]

theorem mem_takeWhile_true (p : Byte → Bool) : ∀ (l : Bytes) (x : Byte),
    x ∈ l.takeWhile p → p x = true
  | [], _, h => by cases h
  | y :: l, x, h => by
    by_cases hy : p y = true
    · simp only [List.takeWhile_cons, hy, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact hy
      · exact mem_takeWhile_true p l x h
    · simp [hy] at h

theorem takeWhile_all_self (p : Byte → Bool) : ∀ l : Bytes, (l.takeWhile p).all p = true
  | [] => rfl
  | x :: l => by
    by_cases hx : p x = true
    · simp only [List.takeWhile_cons, hx, ↓reduceIte, List.all_cons, Bool.true_and]
      exact takeWhile_all_self p l
    · simp [hx]

/-- With bare CR rejected, a line passes `NormCR` unchanged when it holds no CR. -/
theorem normCR_reject {ch : Choices} (hcr : ch.bareCR = .reject) (raw norm : Bytes) :
    NormCR ch raw norm ↔ bCR ∉ raw ∧ norm = raw := by
  simp only [NormCR, hcr]

end HeadFacts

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
      refine ⟨by cases ks <;> simp [joinFold], ?_⟩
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
