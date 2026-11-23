import Http1BridgeLinesFacts

/-! # The lines of a section: facts about the reference

How `split`, `verdictAt` and `ref` of `Http1BridgeLinesFacts` change when one
more octet, or a run of octets, is read. Imports no translation. -/

namespace Http1BridgeLinesFacts

open Http1Spec Http1Spec.Ref

set_option autoImplicit false

/-- Induction on a list from its end. -/
theorem snoc_ind {α : Type} {P : List α → Prop} (h0 : P [])
    (h1 : ∀ s x, P s → P (s ++ [x])) (s : List α) : P s := by
  rw [← List.reverse_reverse s]
  generalize s.reverse = r
  induction r with
  | nil => exact h0
  | cons x r ih => rw [List.reverse_cons]; exact h1 _ _ ih

/-! ## Splitting -/

theorem split_nil : split [] = some ([], []) := rfl

theorem split_snoc (s : Bytes) (x : Byte) : split (s ++ [x]) = splitStep (split s) x := by
  simp [split, List.foldl_append]

theorem splitStep_none (x : Byte) : splitStep none x = none := rfl

theorem split_append_none (s u : Bytes) (h : split s = none) : split (s ++ u) = none := by
  induction u using snoc_ind with
  | h0 => simpa using h
  | h1 u x ih =>
    rw [← List.append_assoc, split_snoc, ih]
    rfl

theorem splitStep_other (ls : List Bytes) (t : Bytes) (x : Byte) (hx : x ≠ bLF) :
    splitStep (some (ls, t)) x = some (ls, t ++ [x]) := by
  simp [splitStep, hx]

theorem splitStep_crlf (ls : List Bytes) (t : Bytes) (ht : t.getLast? = some bCR) :
    splitStep (some (ls, t)) bLF = some (ls ++ [t.dropLast], []) := by
  simp [splitStep, ht]

theorem splitStep_bare (ls : List Bytes) (t : Bytes) (ht : t.getLast? ≠ some bCR) :
    splitStep (some (ls, t)) bLF = none := by
  simp [splitStep, ht]

/-- Octets with no LF are added to the unfinished line. -/
theorem split_append_run (s u : Bytes) (ls : List Bytes) (t : Bytes) (h : split s = some (ls, t))
    (hu : bLF ∉ u) : split (s ++ u) = some (ls, t ++ u) := by
  induction u using snoc_ind with
  | h0 => simpa using h
  | h1 u x ih =>
    have hu' : bLF ∉ u := fun hm => hu (List.mem_append_left _ hm)
    have hx : x ≠ bLF := fun he => hu (by simp [he])
    rw [← List.append_assoc, split_snoc, ih hu', splitStep_other _ _ _ hx, List.append_assoc]

theorem joinLines_app (a b : List Bytes) : joinLines (a ++ b) = joinLines a ++ joinLines b := by
  induction a with
  | nil => rfl
  | cons l a ih =>
    simp only [List.cons_append, joinLines, List.foldr_cons] at ih ⊢
    rw [ih]
    simp

/-- What `split` gives is a cut of the octets into lines and the rest. -/
theorem split_shape (s : Bytes) (ls : List Bytes) (t : Bytes) (h : split s = some (ls, t)) :
    s = joinLines ls ++ t ∧ bLF ∉ t ∧ ∀ l ∈ ls, bLF ∉ l := by
  induction s using snoc_ind generalizing ls t with
  | h0 =>
    simp [split_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [joinLines]
  | h1 s x ih =>
    rw [split_snoc] at h
    cases hs : split s with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨ls0, t0⟩ := p
      obtain ⟨e0, n0, a0⟩ := ih ls0 t0 hs
      rw [hs] at h
      by_cases hx : x = bLF
      · subst hx
        by_cases hc : t0.getLast? = some bCR
        · rw [splitStep_crlf _ _ hc] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨ys, rfl⟩ : ∃ ys, t0 = ys ++ [bCR] := List.getLast?_eq_some_iff.mp hc
          rw [List.dropLast_concat]
          refine ⟨?_, by simp, ?_⟩
          · have hj : joinLines (ls0 ++ [ys]) = joinLines ls0 ++ (ys ++ CRLF) := by
              rw [joinLines_app]; simp [joinLines]
            rw [hj, e0]
            simp [CRLF]
          · intro l hl
            rcases List.mem_append.mp hl with hl | hl
            · exact a0 l hl
            · simp only [List.mem_singleton] at hl
              subst hl
              exact fun hm => n0 (List.mem_append_left _ hm)
        · rw [splitStep_bare _ _ hc] at h
          cases h
      · rw [splitStep_other _ _ _ hx] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by rw [e0, List.append_assoc], ?_, a0⟩
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨n0, fun he => hx he.symm⟩

/-- Where the unfinished line starts. -/
theorem off_length_eq (ls : List Bytes) : off ls ls.length = (joinLines ls).length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [off, List.take_length, joinLines, List.foldr_cons, List.map_cons, List.sum_cons,
      List.length_append] at ih ⊢
    rw [ih]
    simp [CRLF]

theorem split_length (s : Bytes) (ls : List Bytes) (t : Bytes) (h : split s = some (ls, t)) :
    s.length = off ls ls.length + t.length := by
  rw [off_length_eq, (split_shape s ls t h).1, List.length_append]

theorem off_snoc (ls : List Bytes) (l : Bytes) (i : Nat) (hi : i ≤ ls.length) :
    off (ls ++ [l]) i = off ls i := by
  simp [off, List.take_append_of_le_length hi]

theorem off_snoc_length (ls : List Bytes) (l : Bytes) :
    off (ls ++ [l]) (ls.length + 1) = off ls ls.length + l.length + 2 := by
  unfold off
  rw [List.take_of_length_le (by simp), List.take_of_length_le (Nat.le_refl _)]
  simp [List.sum_append]
  omega

theorem off_mono (ls : List Bytes) (i j : Nat) (h : i ≤ j) : off ls i ≤ off ls j := by
  unfold off
  have : ls.take i = (ls.take j).take i := by
    rw [List.take_take]; congr 1; omega
  rw [this]
  generalize ls.take j = l
  clear this h
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; have := ih i; omega


theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem takeWhile_length_le {α : Type} (p : α → Bool) (l : List α) : (l.takeWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases ha : p a = true <;> simp [ha] <;> omega

/-! ## One octet more -/

theorem verdictAt_other (B : LB) (q : Bytes) (x : Byte) (ls : List Bytes) (t : Bytes)
    (h : split q = some (ls, t)) (hx : x ≠ bLF) :
    verdictAt B (q ++ [x]) = openVerdict B ls (t ++ [x]) := by
  unfold verdictAt
  rw [split_snoc, h, splitStep_other _ _ _ hx]
  simp

theorem verdictAt_crlf (B : LB) (q : Bytes) (ls : List Bytes) (t : Bytes)
    (h : split q = some (ls, t)) (ht : t.getLast? = some bCR) :
    verdictAt B (q ++ [bLF]) = closeVerdict B ls t.dropLast (q.length + 1) := by
  unfold verdictAt
  rw [split_snoc, h, splitStep_crlf _ _ ht]
  simp

theorem verdictAt_bare (B : LB) (q : Bytes) (ls : List Bytes) (t : Bytes)
    (h : split q = some (ls, t)) (ht : t.getLast? ≠ some bCR) :
    verdictAt B (q ++ [bLF]) = some (bareVerdict B ls t) := by
  unfold verdictAt
  rw [split_snoc, h, splitStep_bare _ _ ht]
  simp [h]

/-! ## The shortest settled prefix -/

/-- No prefix of `s` of length 1 to `n` settles the section. -/
def NoDec (B : LB) (s : Bytes) (n : Nat) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → verdictAt B (s.take k) = none

theorem firstFrom_some (B : LB) (s : Bytes) :
    ∀ (fuel k : Nat), s.length + 1 < fuel + k →
      ∀ j v, firstFrom B s fuel k = some (j, v) ↔
        (k ≤ j ∧ j ≤ s.length ∧ verdictAt B (s.take j) = some v ∧
          ∀ i, k ≤ i → i < j → verdictAt B (s.take i) = none) := by
  intro fuel
  induction fuel with
  | zero => intro k hk j v; simp only [firstFrom, reduceCtorEq, false_iff]; omega
  | succ fuel ih =>
    intro k hk j v
    unfold firstFrom
    by_cases hks : k > s.length
    · simp only [hks, ↓reduceIte, reduceCtorEq, false_iff]
      omega
    · simp only [hks, ↓reduceIte]
      cases hv : verdictAt B (s.take k) with
      | some w =>
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨Nat.le_refl _, by omega, hv, fun i h1 h2 => by omega⟩
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hjk : j = k
          · subst hjk
            rw [hv] at h3
            exact ⟨rfl, (Option.some.inj h3)⟩
          · have := h4 k (Nat.le_refl _) (by omega)
            rw [hv] at this
            cases this
      | none =>
        simp only
        rw [ih (k + 1) (by omega) j v]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨by omega, h2, h3, fun i hi1 hi2 => ?_⟩
          by_cases hik : i = k
          · subst hik; exact hv
          · exact h4 i (by omega) hi2
        · rintro ⟨h1, h2, h3, h4⟩
          have hjk : j ≠ k := by
            intro hjk; subst hjk; rw [hv] at h3; cases h3
          exact ⟨by omega, h2, h3, fun i hi1 hi2 => h4 i (by omega) hi2⟩

theorem firstFrom_none (B : LB) (s : Bytes) :
    ∀ (fuel k : Nat), s.length + 1 < fuel + k →
      (firstFrom B s fuel k = none ↔ ∀ i, k ≤ i → i ≤ s.length → verdictAt B (s.take i) = none) := by
  intro fuel
  induction fuel with
  | zero => intro k hk; simp only [firstFrom, true_iff]; intro i h1 h2; omega
  | succ fuel ih =>
    intro k hk
    unfold firstFrom
    by_cases hks : k > s.length
    · simp only [hks, ↓reduceIte, true_iff]
      intro i h1 h2; omega
    · simp only [hks, ↓reduceIte]
      cases hv : verdictAt B (s.take k) with
      | some w =>
        simp only [reduceCtorEq, false_iff]
        intro hall; have := hall k (Nat.le_refl _) (by omega); rw [hv] at this; cases this
      | none =>
        simp only
        rw [ih (k + 1) (by omega)]
        constructor
        · intro h i h1 h2
          by_cases hik : i = k
          · subst hik; exact hv
          · exact h i (by omega) h2
        · intro h i h1 h2
          exact h i (by omega) h2

theorem first_some_iff (B : LB) (s : Bytes) (j : Nat) (v : Out) :
    first B s = some (j, v) ↔
      (1 ≤ j ∧ j ≤ s.length ∧ verdictAt B (s.take j) = some v ∧
        ∀ i, 1 ≤ i → i < j → verdictAt B (s.take i) = none) :=
  firstFrom_some B s (s.length + 1) 1 (by omega) j v

theorem first_none_iff (B : LB) (s : Bytes) : first B s = none ↔ NoDec B s s.length :=
  firstFrom_none B s (s.length + 1) 1 (by omega)

/-- The shortest settled prefix of a prefix is the shortest of the whole. -/
theorem first_take (B : LB) (s : Bytes) (n j : Nat) (v : Out)
    (h : first B (s.take n) = some (j, v)) : first B s = some (j, v) := by
  rw [first_some_iff] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hn : j ≤ n := by simp at h2; omega
  rw [List.take_take, Nat.min_eq_left hn] at h3
  refine ⟨h1, by simp at h2; omega, h3, fun i hi1 hi2 => ?_⟩
  have := h4 i hi1 hi2
  rwa [List.take_take, Nat.min_eq_left (by omega)] at this

/-- The first settled prefix, once none before it is. -/
theorem first_of_noDec (B : LB) (s : Bytes) (n : Nat) (v : Out) (hn : NoDec B s n)
    (hlt : n < s.length) (hv : verdictAt B (s.take (n + 1)) = some v) :
    first B s = some (n + 1, v) := by
  rw [first_some_iff]
  exact ⟨by omega, by omega, hv, fun i h1 h2 => hn i h1 (by omega)⟩

theorem noDec_succ (B : LB) (s : Bytes) (n : Nat) (hn : NoDec B s n)
    (hv : verdictAt B (s.take (n + 1)) = none) : NoDec B s (n + 1) := by
  intro k h1 h2
  by_cases hk : k = n + 1
  · subst hk; exact hv
  · exact hn k h1 (by omega)

theorem noDec_zero (B : LB) (s : Bytes) : NoDec B s 0 := by
  intro k h1 h2; omega

theorem noDec_take (B : LB) (s : Bytes) (n m : Nat) (hm : m ≤ n) :
    NoDec B (s.take n) m ↔ NoDec B s m := by
  constructor
  · intro h k h1 h2
    have := h k h1 h2
    rwa [List.take_take, Nat.min_eq_left (by omega)] at this
  · intro h k h1 h2
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact h k h1 h2

/-! ## Request-line flaws -/

theorem takeWhile_append_of_not_all (p : Byte → Bool) (w u : Bytes) (h : ∃ x ∈ w, p x = false) :
    (w ++ u).takeWhile p = w.takeWhile p := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    by_cases ha : p a = true
    · have h' : ∃ x ∈ w, p x = false := by
        obtain ⟨x, hx, hp⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [ha] at hp; cases hp
        · exact ⟨x, hx, hp⟩
      simp [ha, ih h']
    · simp [ha]

theorem dropWhile_append_of_not_all (p : Byte → Bool) (w u : Bytes) (h : ∃ x ∈ w, p x = false) :
    (w ++ u).dropWhile p = w.dropWhile p ++ u := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    by_cases ha : p a = true
    · have h' : ∃ x ∈ w, p x = false := by
        obtain ⟨x, hx, hp⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [ha] at hp; cases hp
        · exact ⟨x, hx, hp⟩
      simp [ha, ih h']
    · simp [ha]

theorem takeWhile_append_length_ge (p : Byte → Bool) (w u : Bytes) :
    (w.takeWhile p).length ≤ ((w ++ u).takeWhile p).length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases ha : p a = true
    · simp [ha]; exact ih
    · simp [ha]

theorem dropWhile_cons_mem (p : Byte → Bool) (w : Bytes) (y : Byte) (r : Bytes)
    (h : w.dropWhile p = y :: r) : ∃ x ∈ w, p x = false := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    by_cases ha : p a = true
    · simp [ha] at h
      obtain ⟨x, hx, hp⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hp⟩
    · exact ⟨a, List.mem_cons_self .., by simpa using ha⟩

theorem takeWhile_length_lt_of_dropWhile (p : Byte → Bool) (w : Bytes) (y : Byte) (r : Bytes)
    (h : w.dropWhile p = y :: r) : w.length = (w.takeWhile p).length + 1 + r.length := by
  have := List.takeWhile_append_dropWhile (p := p) (l := w)
  have hl := congrArg List.length this
  rw [h] at hl
  simp at hl
  omega

/-- A flaw stays when more octets come: whatever follows, the request-line
has it. -/
theorem flaw_append (B : LB) (w u : Bytes) (f : Flaw) (h : flaw B w = some f) :
    flaw B (w ++ u) = some f := by
  unfold flaw at h ⊢
  simp only at h ⊢
  have hm := takeWhile_append_length_ge (· != bSP) w u
  by_cases hM : (w.takeWhile (· != bSP)).length > B.maxMethod
  · rw [ite_t hM] at h
    rw [ite_t (by omega)]
    have hw : B.maxMethod + 1 ≤ w.length :=
      Nat.lt_of_lt_of_le hM (takeWhile_length_le _ w)
    rw [List.take_append_of_le_length hw]
    exact h
  · rw [ite_f hM] at h
    cases hd : w.dropWhile (· != bSP) with
    | nil => rw [hd] at h; cases h
    | cons y r1 =>
      rw [hd] at h
      have hex := dropWhile_cons_mem _ w y r1 hd
      have ht := takeWhile_append_of_not_all _ w u hex
      have hdu := dropWhile_append_of_not_all _ w u hex
      rw [ht, ite_f hM, hdu, hd, List.cons_append]
      simp only at h ⊢
      have hlen := takeWhile_length_lt_of_dropWhile _ w y r1 hd
      have ht2 := takeWhile_append_length_ge (· != bSP) r1 u
      by_cases hT : (r1.takeWhile (· != bSP)).length > B.maxTarget
      · rw [ite_t hT] at h
        rw [ite_t (by omega)]
        have hr1 : (r1.takeWhile (· != bSP)).length ≤ r1.length := takeWhile_length_le _ _
        have htake : (w ++ u).take ((w.takeWhile (· != bSP)).length + B.maxTarget + 2) =
            w.take ((w.takeWhile (· != bSP)).length + B.maxTarget + 2) := by
          rw [List.take_append_of_le_length (by omega)]
        rw [htake]
        exact h
      · rw [ite_f hT] at h
        cases hd2 : r1.dropWhile (· != bSP) with
        | nil => rw [hd2] at h; cases h
        | cons z v =>
          rw [hd2] at h
          have hex2 := dropWhile_cons_mem _ r1 z v hd2
          rw [takeWhile_append_of_not_all _ r1 u hex2, ite_f hT,
            dropWhile_append_of_not_all _ r1 u hex2, hd2, List.cons_append]
          simp only at h ⊢
          by_cases hv : v.length > 8
          · rw [ite_t hv] at h
            rw [ite_t (by simp; omega)]
            exact h
          · rw [ite_f hv] at h; cases h

/-- A request-line this long has a flaw whatever its octets. -/
theorem flaw_long (B : LB) (w : Bytes) (h : B.maxMethod + B.maxTarget + 11 ≤ w.length) :
    flaw B w ≠ none := by
  unfold flaw
  simp only
  by_cases hM : (w.takeWhile (· != bSP)).length > B.maxMethod
  · rw [ite_t hM]; split <;> simp
  · rw [ite_f hM]
    cases hd : w.dropWhile (· != bSP) with
    | nil =>
      have := List.takeWhile_append_dropWhile (p := (· != bSP)) (l := w)
      rw [hd, List.append_nil] at this
      rw [this] at hM
      omega
    | cons y r1 =>
      simp only
      have hlen := takeWhile_length_lt_of_dropWhile _ w y r1 hd
      by_cases hT : (r1.takeWhile (· != bSP)).length > B.maxTarget
      · rw [ite_t hT]; split <;> simp
      · rw [ite_f hT]
        cases hd2 : r1.dropWhile (· != bSP) with
        | nil =>
          have := List.takeWhile_append_dropWhile (p := (· != bSP)) (l := r1)
          rw [hd2, List.append_nil] at this
          have := congrArg List.length this
          omega
        | cons z v =>
          simp only
          have hlen2 := takeWhile_length_lt_of_dropWhile _ r1 z v hd2
          rw [ite_t (by omega)]
          simp


/-! ## The roles of the lines -/

theorem lead_le (ls : List Bytes) : (ls.takeWhile (fun l => l.isEmpty)).length ≤ ls.length :=
  takeWhile_length_le _ ls

theorem skipped_le (B : LB) (ls : List Bytes) : skipped B ls ≤ ls.length := by
  unfold skipped
  split
  · have := lead_le ls; omega
  · omega

theorem started_false_iff (B : LB) (ls : List Bytes) :
    started B ls = false ↔ B.startLine = true ∧ skipped B ls = ls.length := by
  have := skipped_le B ls
  unfold started
  cases hs : B.startLine <;> simp <;> omega

theorem lead_snoc_of_lt (ls : List Bytes) (l : Bytes)
    (h : (ls.takeWhile (fun l => l.isEmpty)).length < ls.length) :
    ((ls ++ [l]).takeWhile (fun l => l.isEmpty)).length = (ls.takeWhile (fun l => l.isEmpty)).length := by
  induction ls with
  | nil => simp at h
  | cons a ls ih =>
    by_cases ha : a.isEmpty = true
    · simp only [List.cons_append, List.takeWhile_cons, ha, ↓reduceIte, List.length_cons] at h ⊢
      have := ih (by omega)
      omega
    · simp [ha]

theorem lead_all (ls : List Bytes) (h : (ls.takeWhile (fun l => l.isEmpty)).length = ls.length) :
    ∀ l ∈ ls, l = [] := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    by_cases ha : a.isEmpty = true
    · simp only [List.takeWhile_cons, ha, ↓reduceIte, List.length_cons] at h
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · simpa using ha
      · exact ih (by omega) l hl
    · simp [ha] at h

theorem lead_snoc_all (ls : List Bytes) (l : Bytes) (h : ∀ x ∈ ls, x = []) :
    ((ls ++ [l]).takeWhile (fun l => l.isEmpty)).length = ls.length + (if l = [] then 1 else 0) := by
  induction ls with
  | nil => cases l <;> simp
  | cons a ls ih =>
    have ha : a = [] := h a (List.mem_cons_self ..)
    subst ha
    simp only [List.cons_append, List.takeWhile_cons, List.isEmpty_nil, ↓reduceIte,
      List.length_cons]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    omega

/-- A line after the start-line leaves the empty lines ignored as they were. -/
theorem skipped_snoc_of_started (B : LB) (ls : List Bytes) (l : Bytes) (h : started B ls = true) :
    skipped B (ls ++ [l]) = skipped B ls := by
  unfold started at h
  unfold skipped at h ⊢
  cases hs : B.startLine
  · rfl
  · simp only [hs, ↓reduceIte, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h ⊢
    by_cases hl : (ls.takeWhile (fun l => l.isEmpty)).length < ls.length
    · rw [lead_snoc_of_lt ls l hl]
    · have hle := lead_le ls
      have heq : (ls.takeWhile (fun l => l.isEmpty)).length = ls.length := by omega
      rw [lead_snoc_all ls l (lead_all ls heq)]
      rw [heq] at h ⊢
      split <;> omega

theorem started_snoc (B : LB) (ls : List Bytes) (l : Bytes) (h : started B ls = true) :
    started B (ls ++ [l]) = true := by
  have hs := skipped_snoc_of_started B ls l h
  unfold started at h ⊢
  rw [hs]
  cases hb : B.startLine <;> simp_all
  omega

theorem fieldLines_snoc (B : LB) (ls : List Bytes) (l : Bytes) (h : started B ls = true) :
    fieldLines B (ls ++ [l]) = fieldLines B ls ++ [l] := by
  have hs := skipped_snoc_of_started B ls l h
  unfold fieldLines
  rw [hs]
  split
  · have : skipped B ls + 1 ≤ ls.length := by
      unfold started at h
      rename_i hb
      simp [hb] at h
      omega
    rw [List.drop_append_of_le_length this]
  · rfl

theorem sec_snoc (B : LB) (ls : List Bytes) (l : Bytes) (h : started B ls = true) :
    sec B (ls ++ [l]) = sec B ls := by
  have hs := skipped_snoc_of_started B ls l h
  have hle : skipped B ls + 1 ≤ ls.length ∨ B.startLine = false := by
    unfold started at h
    cases hb : B.startLine
    · right; rfl
    · left; simp [hb] at h; omega
  unfold sec fieldStart
  rw [hs]
  rcases hle with hle | hb
  · rw [off_snoc _ _ _ hle, off_snoc _ _ _ (by omega)]
  · simp [hb]

theorem proper_snoc (B : LB) (ls : List Bytes) (l : Bytes) (h : started B ls = true) :
    proper B (ls ++ [l]) = (proper B ls || (!l.contains bCR && !startsWs l)) := by
  unfold proper
  rw [fieldLines_snoc B ls l h, List.any_append]
  simp

/-- Before the start-line, the lines are empty lines, all ignored. -/
theorem not_started_shape (B : LB) (ls : List Bytes) (h : started B ls = false) :
    B.startLine = true ∧ skipped B ls = ls.length ∧ ls.length ≤ B.empties ∧ ∀ l ∈ ls, l = [] := by
  obtain ⟨hb, hs⟩ := (started_false_iff B ls).mp h
  refine ⟨hb, hs, ?_, ?_⟩
  · unfold skipped at hs; simp [hb] at hs; omega
  · unfold skipped at hs
    simp [hb] at hs
    have hle := lead_le ls
    exact lead_all ls (by omega)

/-- An empty line ignored before the start-line. -/
theorem skip_snoc (B : LB) (ls : List Bytes) (h : started B ls = false)
    (hlt : ls.length < B.empties) :
    skipped B (ls ++ [[]]) = ls.length + 1 ∧ started B (ls ++ [[]]) = false := by
  obtain ⟨hb, hs, hle, hall⟩ := not_started_shape B ls h
  have hl := lead_snoc_all ls [] hall
  simp only [↓reduceIte] at hl
  have hsk : skipped B (ls ++ [[]]) = ls.length + 1 := by
    unfold skipped; rw [hb, hl]; simp; omega
  refine ⟨hsk, ?_⟩
  unfold started
  rw [hsk, hb]
  simp

/-- The start-line: the first line that is not an ignored empty line. -/
theorem start_snoc (B : LB) (ls : List Bytes) (l : Bytes) (h : started B ls = false)
    (hl : ¬ (l = [] ∧ ls.length < B.empties)) :
    skipped B (ls ++ [l]) = ls.length ∧ started B (ls ++ [l]) = true ∧
      fieldLines B (ls ++ [l]) = [] := by
  obtain ⟨hb, hs, hle, hall⟩ := not_started_shape B ls h
  have hlead := lead_snoc_all ls l hall
  have hsk : skipped B (ls ++ [l]) = ls.length := by
    unfold skipped; rw [hb, hlead]
    by_cases hl0 : l = []
    · simp [hl0] at hl ⊢; omega
    · simp [hl0]; omega
  refine ⟨hsk, ?_, ?_⟩
  · unfold started; rw [hsk, hb]; simp
  · unfold fieldLines; rw [hsk, hb]; simp

end Http1BridgeLinesFacts
