module

public import Library

@[expose] public section

/-! # Reading a translated `for` loop

Aeneas writes a Rust `for i in from..n` loop as a function of the index. Two
shapes occur:

* a search, which stops at the first index that hits and otherwise moves
  on: `loopSearch_iff` states its run as `LoopFirst`, the first index in
  `[from, n)` that hits with every index before it skipped, or the default
  when every index skips;
* a fold, which carries a value through every index: `loopFold_iff` states
  its run as `LoopFold`, the relation of its rounds, and
  `loopFoldOut_iff` the same for a loop that answers part of the value.

An effect file proves one round of its loop (`done` past the bound, `step`
below it) and gets the run of the whole loop from these lemmas, so no
caller names the loop. The induction on the indices left is written here
once. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Loop

/-- The run of a search over `[start, n)` that answered `r`: some index `i`
hits with `r`, every index before it skipped; or every index skipped and `r`
is `dflt`. -/
inductive LoopFirst {β : Type _} (n : Usize) (Skip : Usize → Prop) (Hit : Usize → β → Prop)
    (dflt : β) (start : Usize) : β → Prop
  | hit {i : Usize} {r : β} (from_start : start.val ≤ i.val) (below : i.val < n.val)
      (before : ∀ j : Usize, start.val ≤ j.val → j.val < i.val → Skip j) (at_i : Hit i r) :
      LoopFirst n Skip Hit dflt start r
  | none (all : ∀ j : Usize, start.val ≤ j.val → j.val < n.val → Skip j) :
      LoopFirst n Skip Hit dflt start dflt

/-- The next index of a loop below its bound. -/
theorem loopIndex_next (i n : Usize) (h : i.val < n.val) :
    ∃ i1, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- A search loop, from its iterations: past the bound it answers `dflt`;
below it, it answers `r` when the index hits with `r`, or when it skips and
the next index answers `r`. -/
theorem loopSearch_iff {β : Type _} (loop : Usize → Result β) (n : Usize)
    (Skip : Usize → Prop) (Hit : Usize → β → Prop) (dflt : β)
    (done : ∀ i r, ¬ i.val < n.val → (loop i = ok r ↔ r = dflt))
    (step : ∀ i i1 r, i.val < n.val → i + 1#usize = ok i1 →
      (loop i = ok r ↔ Hit i r ∨ (Skip i ∧ loop i1 = ok r))) :
    ∀ start r, loop start = ok r ↔ LoopFirst n Skip Hit dflt start r := by
  intro start r
  generalize hk : n.val - start.val = k
  induction k generalizing start with
  | zero =>
    have hge : ¬ start.val < n.val := by omega
    rw [done start r hge]
    constructor
    · rintro rfl; exact .none (fun j h1 h2 => absurd h2 (by omega))
    · intro h
      cases h with
      | hit h1 h2 => omega
      | none => rfl
  | succ k ih =>
    have hlt : start.val < n.val := by omega
    obtain ⟨i1, hi1, hv⟩ := loopIndex_next start n hlt
    rw [step start i1 r hlt hi1, ih i1 (by omega)]
    constructor
    · rintro (hit | ⟨sk, rest⟩)
      · exact .hit (le_refl _) hlt (fun j h1 h2 => absurd h2 (by omega)) hit
      · cases rest with
        | hit h1 h2 hb hh =>
          refine .hit (by omega) h2 (fun j hj1 hj2 => ?_) hh
          by_cases hj : j.val = start.val
          · rw [UScalar.eq_of_val_eq hj]; exact sk
          · exact hb j (by omega) hj2
        | none hall =>
          refine .none (fun j hj1 hj2 => ?_)
          by_cases hj : j.val = start.val
          · rw [UScalar.eq_of_val_eq hj]; exact sk
          · exact hall j (by omega) hj2
    · intro h
      cases h with
      | hit h1 h2 hb hh =>
        rename_i i
        by_cases hi : i.val = start.val
        · rw [UScalar.eq_of_val_eq hi] at hh; exact Or.inl hh
        · exact Or.inr ⟨hb start (le_refl _) (by omega),
            .hit (by omega) h2 (fun j hj1 hj2 => hb j (by omega) hj2) hh⟩
      | none hall =>
        exact Or.inr ⟨hall start (le_refl _) hlt, .none (fun j hj1 hj2 => hall j (by omega) hj2)⟩

/-- The run of a fold over `[i, n)` from the value `acc` to the answer `r`:
each index below `n` takes the value one `Step` further. -/
inductive LoopFold {α : Type _} (n : Usize) (Step : Usize → α → α → Prop) :
    Usize → α → α → Prop
  | done {i : Usize} {acc : α} (past : ¬ i.val < n.val) : LoopFold n Step i acc acc
  | step {i i1 : Usize} {acc acc' r : α} (below : i.val < n.val) (st : Step i acc acc')
      (inc : i + 1#usize = ok i1) (rest : LoopFold n Step i1 acc' r) : LoopFold n Step i acc r

/-- A fold loop, from its iterations: past the bound it answers its value;
below it, it takes one `Step` and goes on from the next index. -/
theorem loopFold_iff {α : Type _} (loop : α → Usize → Result α) (n : Usize)
    (Step : Usize → α → α → Prop)
    (done : ∀ acc i r, ¬ i.val < n.val → (loop acc i = ok r ↔ r = acc))
    (step : ∀ acc i i1 r, i.val < n.val → i + 1#usize = ok i1 →
      (loop acc i = ok r ↔ ∃ acc', Step i acc acc' ∧ loop acc' i1 = ok r)) :
    ∀ i acc r, loop acc i = ok r ↔ LoopFold n Step i acc r := by
  intro i acc r
  generalize hk : n.val - i.val = k
  induction k generalizing i acc with
  | zero =>
    have hge : ¬ i.val < n.val := by omega
    rw [done acc i r hge]
    constructor
    · rintro rfl; exact .done hge
    · intro h
      cases h with
      | done => rfl
      | step below => exact absurd below hge
  | succ k ih =>
    have hlt : i.val < n.val := by omega
    obtain ⟨i1, hi1, hv⟩ := loopIndex_next i n hlt
    rw [step acc i i1 r hlt hi1]
    constructor
    · rintro ⟨acc', st, rest⟩
      exact .step hlt st hi1 ((ih i1 acc' (by omega)).mp rest)
    · intro h
      cases h with
      | done past => exact absurd hlt past
      | step below st inc rest =>
        rw [hi1] at inc
        cases Library.ok_inj inc
        exact ⟨_, st, (ih i1 _ (by omega)).mpr rest⟩

/-- A fold loop that answers `out` of its value rather than the value
itself (it carries more than it answers): past the bound it answers `out`
of its value; below it, it takes one `Step` and goes on from the next index. -/
theorem loopFoldOut_iff {α β : Type _} (loop : α → Usize → Result β) (n : Usize)
    (Step : Usize → α → α → Prop) (out : α → β)
    (done : ∀ acc i r, ¬ i.val < n.val → (loop acc i = ok r ↔ r = out acc))
    (step : ∀ acc i i1 r, i.val < n.val → i + 1#usize = ok i1 →
      (loop acc i = ok r ↔ ∃ acc', Step i acc acc' ∧ loop acc' i1 = ok r)) :
    ∀ i acc r, loop acc i = ok r ↔ ∃ last, LoopFold n Step i acc last ∧ r = out last := by
  intro i acc r
  generalize hk : n.val - i.val = k
  induction k generalizing i acc with
  | zero =>
    have hge : ¬ i.val < n.val := by omega
    rw [done acc i r hge]
    constructor
    · intro h; exact ⟨acc, .done hge, h⟩
    · rintro ⟨last, run, rfl⟩
      cases run with
      | done => rfl
      | step below => exact absurd below hge
  | succ k ih =>
    have hlt : i.val < n.val := by omega
    obtain ⟨i1, hi1, hv⟩ := loopIndex_next i n hlt
    rw [step acc i i1 r hlt hi1]
    constructor
    · rintro ⟨acc', st, rest⟩
      obtain ⟨last, run, hr⟩ := (ih i1 acc' (by omega)).mp rest
      exact ⟨last, .step hlt st hi1 run, hr⟩
    · rintro ⟨last, run, hr⟩
      cases run with
      | done past => exact absurd hlt past
      | step below st inc rest =>
        rw [hi1] at inc
        cases Library.ok_inj inc
        exact ⟨_, st, (ih i1 _ (by omega)).mpr ⟨last, rest, hr⟩⟩

/-- A search loop over `[start, n)` returns whenever every index in `[start, n)`
either skips or hits. -/
theorem LoopFirst.exists_of_step {β : Type _} {n : Usize} {Skip : Usize → Prop}
    {Hit : Usize → β → Prop} {dflt : β} {start : Usize}
    (hstep : ∀ j : Usize, start.val ≤ j.val → j.val < n.val → Skip j ∨ ∃ r, Hit j r) :
    ∃ r, LoopFirst n Skip Hit dflt start r := by
  generalize hk : n.val - start.val = k
  induction k generalizing start with
  | zero =>
    exact ⟨dflt, .none (fun j h1 h2 => by omega)⟩
  | succ k ih =>
    have hlt : start.val < n.val := by omega
    rcases hstep start (le_refl _) hlt with hsk | ⟨r, hhit⟩
    · obtain ⟨i1, _, hi1v⟩ := loopIndex_next start n hlt
      obtain ⟨r, hrest⟩ := ih (start := i1) (fun j hj1 hj2 => hstep j (by omega) hj2) (by omega)
      match hrest with
      | .none (all := hall) =>
        refine ⟨dflt, .none (fun j hj1 hj2 => ?_)⟩
        by_cases hj : j.val = start.val
        · rw [UScalar.eq_of_val_eq hj]; exact hsk
        · exact hall j (by omega) hj2
      | .hit (from_start := hfs) (below := hbl) (before := hbef) (at_i := hat) =>
        refine ⟨r, .hit (by omega) hbl (fun j hj1 hj2 => ?_) hat⟩
        by_cases hj : j.val = start.val
        · rw [UScalar.eq_of_val_eq hj]; exact hsk
        · exact hbef j (by omega) hj2
    · exact ⟨r, .hit (le_refl _) hlt (fun j hj1 hj2 => by omega) hhit⟩

/-- A fold over `[i, n)` reaches a final state satisfying `Post` whenever `Inv`
holds at `i`, every step below `n` advances `Inv`, and `Inv` implies `Post`
once the index reaches `n`. -/
theorem LoopFold.exists_of_invariant {α : Type _} {n : Usize}
    {Step : Usize → α → α → Prop} (Inv : Usize → α → Prop) (Post : α → Prop)
    {i : Usize} {s : α}
    (hinv : Inv i s)
    (hstep : ∀ j j1 a, j.val < n.val → j + 1#usize = ok j1 → Inv j a →
      ∃ a', Step j a a' ∧ Inv j1 a')
    (hpost : ∀ j a, ¬ j.val < n.val → Inv j a → Post a) :
    ∃ r, LoopFold n Step i s r ∧ Post r := by
  generalize hk : n.val - i.val = k
  induction k generalizing i s with
  | zero =>
    have hge : ¬ i.val < n.val := by omega
    exact ⟨s, .done hge, hpost i s hge hinv⟩
  | succ k ih =>
    have hlt : i.val < n.val := by omega
    obtain ⟨i1, hi1, hi1v⟩ := loopIndex_next i n hlt
    obtain ⟨a', hst, hinv'⟩ := hstep i i1 s hlt hi1 hinv
    obtain ⟨r, hrest, hp⟩ := ih (i := i1) (s := a') hinv' (by omega)
    exact ⟨r, .step hlt hst hi1 hrest, hp⟩

private theorem LoopFold.imp_of_inv {α : Type _} {n : Usize}
    {Step1 Step2 : Usize → α → α → Prop} (P : α → Prop)
    (hpres : ∀ j a a', j.val < n.val → P a → Step1 j a a' → P a')
    (himp : ∀ j a a', j.val < n.val → P a → Step1 j a a' → Step2 j a a')
    {i : Usize} {s r : α} (hp : P s) (h : LoopFold n Step1 i s r) :
    LoopFold n Step2 i s r :=
  match h with
  | .done (past := past) => .done past
  | .step (below := below) (st := st) (inc := inc) (rest := rest) =>
    .step below (himp _ _ _ below hp st) inc
      (LoopFold.imp_of_inv P hpres himp (hpres _ _ _ below hp st) rest)

/-- Two folds whose step relations agree on states satisfying an invariant `P`
preserved by the first step have the same runs from any state satisfying `P`. -/
theorem LoopFold.congr_of_inv {α : Type _} {n : Usize}
    {Step1 Step2 : Usize → α → α → Prop} (P : α → Prop)
    (hpres : ∀ j a a', j.val < n.val → P a → Step1 j a a' → P a')
    (hiff : ∀ j a a', j.val < n.val → P a → (Step1 j a a' ↔ Step2 j a a'))
    {i : Usize} {s r : α} (hp : P s) :
    LoopFold n Step1 i s r ↔ LoopFold n Step2 i s r :=
  ⟨LoopFold.imp_of_inv P hpres (fun j a a' hj ha h => (hiff j a a' hj ha).1 h) hp,
   LoopFold.imp_of_inv P
     (fun j a a' hj ha h => hpres j a a' hj ha ((hiff j a a' hj ha).2 h))
     (fun j a a' hj ha h => (hiff j a a' hj ha).2 h) hp⟩

/-- An index that reads is below the array's length. -/
theorem loopIndex_lt {α : Type _} {N : Usize} {a : Std.Array α N} {i : Usize} {x : α}
    (h : Std.Array.index_usize a i = ok x) : i.val < N.val := by
  have hget : a.val[i.val]? = some x := by
    simp only [Std.Array.index_usize] at h
    split at h <;> simp_all
  have := (List.getElem?_eq_some_iff.mp hget).1
  have hl : a.val.length = N.val := a.property
  omega

/-- An index below the array's length reads. -/
theorem loopIndex_ok {α : Type _} {N : Usize} (a : Std.Array α N) (i : Usize)
    (h : i.val < N.val) : ∃ x, Std.Array.index_usize a i = ok x := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  exact ⟨a.val[i.val], by simp [Std.Array.index_usize, List.getElem?_eq_getElem hl]⟩

/-- An index that reads answers the array's element there. -/
theorem loopIndex_get {α : Type _} {N : Usize} {a : Std.Array α N} {i : Usize} {x : α}
    (h : Std.Array.index_usize a i = ok x) :
    ∃ hi : i.val < N.val, x = a.val[i.val]'(by rw [a.property]; exact hi) := by
  have hi := loopIndex_lt h
  have hl : i.val < a.val.length := by rw [a.property]; exact hi
  have hidx : Std.Array.index_usize a i = ok (a.val[i.val]'hl) := by
    simp [Std.Array.index_usize, List.getElem?_eq_getElem hl]
  rw [hidx] at h
  exact ⟨hi, (Library.ok_inj h).symm⟩

end Loop
