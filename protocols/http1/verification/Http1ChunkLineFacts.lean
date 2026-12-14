import Http1ChunkLineFacts.Automaton

namespace Http1ChunkLineFacts

open Http1Spec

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
