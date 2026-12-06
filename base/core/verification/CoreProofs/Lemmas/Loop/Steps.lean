module

public import CoreProofs.Lemmas.Loop.For

@[expose] public section

/-! # Reading a translated `for` loop with its step count

The forms of `For.lean` with the work the loop does as part of its run, for
work bounds that read step counts from effect files. The count is the one
the effect files use: each round is `1` plus what its body did (`w`), and
the check that ends the loop is `1`.

* `loopFoldSteps_iff`: a fold, as `LoopFoldSteps`; it rests on
  `loopFold_iff`. `LoopFoldSteps.det` gives determinism from a deterministic
  step, and `LoopFoldSteps.exists_of_invariant` constructs a run from a loop
  invariant.
* `loopSearchSteps_iff`: a search, as `LoopSearchSteps`: the rounds it
  skipped, then the round that hit, or every round skipped and the default.
  `LoopSearchSteps.det` gives determinism from deterministic, disjoint steps,
  `LoopSearchSteps.toFirst` / `ofFirst` bridge to `LoopFirst`, and
  `LoopSearchSteps.total` builds a run when every index hits or skips. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Loop

/-- The run of a fold over `[i, n)` from `acc` to `r` in `w` steps: each index
below `n` takes the value one `Step` further, in the steps its body took. -/
inductive LoopFoldSteps {α : Type _} (n : Usize) (Step : Usize → α → α → Nat → Prop) :
    Usize → α → α → Nat → Prop
  | done {i : Usize} {acc : α} (past : ¬ i.val < n.val) : LoopFoldSteps n Step i acc acc 1
  | step {i i1 : Usize} {acc acc' r : α} {w wr : Nat} (below : i.val < n.val)
      (st : Step i acc acc' w) (inc : i + 1#usize = ok i1) (rest : LoopFoldSteps n Step i1 acc' r wr) :
      LoopFoldSteps n Step i acc r (1 + w + wr)

/-- A fold run with a deterministic step produces the same value and step count. -/
theorem LoopFoldSteps.det {α : Type _} {n : Usize} {Step : Usize → α → α → Nat → Prop}
    {i : Usize} {acc out1 out2 : α} {s1 s2 : Nat}
    (r1 : LoopFoldSteps n Step i acc out1 s1)
    (r2 : LoopFoldSteps n Step i acc out2 s2)
    (hStep : ∀ i acc out1 s1 out2 s2,
      Step i acc out1 s1 → Step i acc out2 s2 → out1 = out2 ∧ s1 = s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .done (past := _), .done (past := _) => exact ⟨rfl, rfl⟩
  | .done (past := hge1), .step (below := hlt2) .. => exact absurd hlt2 hge1
  | .step (below := hlt1) .., .done (past := hge2) => exact absurd hlt1 hge2
  | .step (below := _) (st := st1) (inc := inc1) (rest := rest1),
    .step (below := _) (st := st2) (inc := inc2) (rest := rest2) =>
    obtain ⟨rfl, rfl⟩ := hStep _ _ _ _ _ _ st1 st2
    rw [inc1] at inc2
    cases Library.ok_inj inc2
    obtain ⟨rfl, rfl⟩ := LoopFoldSteps.det rest1 rest2 hStep
    exact ⟨rfl, rfl⟩

/-- A fold run exists and meets `Post` whenever an invariant `Inv` holds at
the start, is preserved by every `Step` below `n`, and implies `Post` once
the index reaches or passes `n`. -/
theorem LoopFoldSteps.exists_of_invariant {α : Type _} {n : Usize}
    {Step : Usize → α → α → Nat → Prop} (Inv : Usize → α → Prop) (Post : α → Prop)
    (hDone : ∀ (i : Usize) (acc : α), ¬ i.val < n.val → Inv i acc → Post acc)
    (hStep : ∀ (i i1 : Usize) (acc : α), i.val < n.val → i + 1#usize = ok i1 →
      i1.val = i.val + 1 → Inv i acc → ∃ acc' w, Step i acc acc' w ∧ Inv i1 acc')
    {i : Usize} {acc : α} (hInit : Inv i acc) :
    ∃ out steps, LoopFoldSteps n Step i acc out steps ∧ Post out := by
  generalize hk : n.val - i.val = k
  induction k generalizing i acc with
  | zero =>
    have hge : ¬ i.val < n.val := by omega
    exact ⟨acc, 1, .done hge, hDone i acc hge hInit⟩
  | succ k ih =>
    have hlt : i.val < n.val := by omega
    obtain ⟨i1, hi1, hv⟩ := loopIndex_next i n hlt
    obtain ⟨acc', w, st, hInv'⟩ := hStep i i1 acc hlt hi1 hv hInit
    obtain ⟨out, wr, rest, hPost⟩ := ih hInv' (by omega)
    exact ⟨out, 1 + w + wr, .step hlt st hi1 rest, hPost⟩

/-- A fold's run, with the steps of each round forgotten, is its `LoopFold`. -/
theorem loopFold_steps {α : Type _} {n : Usize} {Step : Usize → α → α → Nat → Prop}
    {i : Usize} {acc r : α} :
    LoopFold n (fun i acc acc' => ∃ w, Step i acc acc' w) i acc r ↔
      ∃ w, LoopFoldSteps n Step i acc r w := by
  constructor
  · intro run
    induction run with
    | done past => exact ⟨1, .done past⟩
    | step below st inc _ ih =>
      obtain ⟨w, st⟩ := st
      obtain ⟨wr, rest⟩ := ih
      exact ⟨1 + w + wr, .step below st inc rest⟩
  · rintro ⟨w, run⟩
    induction run with
    | done past => exact .done past
    | step below st inc _ ih => exact .step below ⟨_, st⟩ inc ih

/-- A fold loop with its steps, from its rounds: past the bound it answers its
value; below it, it takes one `Step` and goes on from the next index. -/
theorem loopFoldSteps_iff {α : Type _} (loop : α → Usize → Result α) (n : Usize)
    (Step : Usize → α → α → Nat → Prop)
    (done : ∀ acc i r, ¬ i.val < n.val → (loop acc i = ok r ↔ r = acc))
    (step : ∀ acc i i1 r, i.val < n.val → i + 1#usize = ok i1 →
      (loop acc i = ok r ↔ ∃ acc', (∃ w, Step i acc acc' w) ∧ loop acc' i1 = ok r)) :
    ∀ i acc r, loop acc i = ok r ↔ ∃ w, LoopFoldSteps n Step i acc r w := by
  intro i acc r
  rw [loopFold_iff loop n (fun i acc acc' => ∃ w, Step i acc acc' w) done step i acc r]
  exact loopFold_steps

/-- The run of a search from `i` that answered `r` in `w` steps: past the bound
it answers `dflt`; below it, the index hits with `r`, or it skips and the
next index answers `r`. -/
inductive LoopSearchSteps {β : Type _} (n : Usize) (Skip : Usize → Nat → Prop)
    (Hit : Usize → β → Nat → Prop) (dflt : β) : Usize → β → Nat → Prop
  | none {i : Usize} (past : ¬ i.val < n.val) : LoopSearchSteps n Skip Hit dflt i dflt 1
  | hit {i : Usize} {r : β} {w : Nat} (below : i.val < n.val) (at_i : Hit i r w) :
      LoopSearchSteps n Skip Hit dflt i r (1 + w)
  | skip {i i1 : Usize} {r : β} {w wr : Nat} (below : i.val < n.val) (skip : Skip i w)
      (inc : i + 1#usize = ok i1) (rest : LoopSearchSteps n Skip Hit dflt i1 r wr) :
      LoopSearchSteps n Skip Hit dflt i r (1 + w + wr)

/-- A search loop with its steps, from its rounds: past the bound it answers
`dflt`; below it, it answers `r` when the index hits with `r`, or when it
skips and the next index answers `r`. -/
theorem loopSearchSteps_iff {β : Type _} (loop : Usize → Result β) (n : Usize)
    (Skip : Usize → Nat → Prop) (Hit : Usize → β → Nat → Prop) (dflt : β)
    (done : ∀ i r, ¬ i.val < n.val → (loop i = ok r ↔ r = dflt))
    (step : ∀ i i1 r, i.val < n.val → i + 1#usize = ok i1 →
      (loop i = ok r ↔ (∃ w, Hit i r w) ∨ ((∃ w, Skip i w) ∧ loop i1 = ok r))) :
    ∀ start r, loop start = ok r ↔ ∃ w, LoopSearchSteps n Skip Hit dflt start r w := by
  intro start r
  generalize hk : n.val - start.val = k
  induction k generalizing start with
  | zero =>
    have hge : ¬ start.val < n.val := by omega
    rw [done start r hge]
    constructor
    · rintro rfl
      exact ⟨1, .none hge⟩
    · rintro ⟨w, run⟩
      cases run with
      | none => rfl
      | hit below => exact absurd below hge
      | skip below => exact absurd below hge
  | succ k ih =>
    have hlt : start.val < n.val := by omega
    obtain ⟨i1, hi1, hv⟩ := loopIndex_next start n hlt
    rw [step start i1 r hlt hi1, ih i1 (by omega)]
    constructor
    · rintro (⟨w, hit⟩ | ⟨⟨w, skip⟩, ⟨wr, rest⟩⟩)
      · exact ⟨1 + w, .hit hlt hit⟩
      · exact ⟨1 + w + wr, .skip hlt skip hi1 rest⟩
    · rintro ⟨w, run⟩
      cases run with
      | none past => exact absurd hlt past
      | hit below at_i => exact .inl ⟨_, at_i⟩
      | skip below skip inc rest =>
        rw [hi1] at inc
        cases Library.ok_inj inc
        have hsk : ∃ w, Skip start w := ⟨_, skip⟩
        have hre : ∃ w, LoopSearchSteps n Skip Hit dflt i1 r w := ⟨_, rest⟩
        exact Or.inr (And.intro hsk hre)

/-- A search run with deterministic, disjoint `Skip` and `Hit` steps produces
the same answer and step count. -/
theorem LoopSearchSteps.det {β : Type _} {n : Usize}
    {Skip : Usize → Nat → Prop} {Hit : Usize → β → Nat → Prop} {dflt : β}
    {i : Usize} {out1 out2 : β} {s1 s2 : Nat}
    (r1 : LoopSearchSteps n Skip Hit dflt i out1 s1)
    (r2 : LoopSearchSteps n Skip Hit dflt i out2 s2)
    (hSkip : ∀ i w1 w2, Skip i w1 → Skip i w2 → w1 = w2)
    (hHit : ∀ i r1 w1 r2 w2,
      Hit i r1 w1 → Hit i r2 w2 → r1 = r2 ∧ w1 = w2)
    (hDisj : ∀ i r ws wh, Skip i ws → Hit i r wh → False) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .none (past := _), .none (past := _) => exact ⟨rfl, rfl⟩
  | .none (past := hge), .hit (below := hlt) .. => exact absurd hlt hge
  | .none (past := hge), .skip (below := hlt) .. => exact absurd hlt hge
  | .hit (below := hlt) .., .none (past := hge) => exact absurd hlt hge
  | .skip (below := hlt) .., .none (past := hge) => exact absurd hlt hge
  | .hit (below := _) (at_i := hh1), .hit (below := _) (at_i := hh2) =>
    obtain ⟨rfl, rfl⟩ := hHit _ _ _ _ _ hh1 hh2
    exact ⟨rfl, rfl⟩
  | .hit (below := _) (at_i := hh), .skip (below := _) (skip := hs) .. =>
    exact False.elim (hDisj _ _ _ _ hs hh)
  | .skip (below := _) (skip := hs) .., .hit (below := _) (at_i := hh) =>
    exact False.elim (hDisj _ _ _ _ hs hh)
  | .skip (below := _) (skip := hs1) (inc := inc1) (rest := rest1),
    .skip (below := _) (skip := hs2) (inc := inc2) (rest := rest2) =>
    have hws := hSkip _ _ _ hs1 hs2
    subst hws
    rw [inc1] at inc2
    cases Library.ok_inj inc2
    obtain ⟨rfl, rfl⟩ := LoopSearchSteps.det rest1 rest2 hSkip hHit hDisj
    exact ⟨rfl, rfl⟩

/-- A search run, with its step count forgotten, is a `LoopFirst` witness
identifying either the first hitting index or that every index skipped. -/
theorem LoopSearchSteps.toFirst {β : Type _} {n : Usize}
    {Skip : Usize → Nat → Prop} {Hit : Usize → β → Nat → Prop} {dflt : β}
    {start : Usize} {r : β} {w : Nat}
    (run : LoopSearchSteps n Skip Hit dflt start r w) :
    LoopFirst n (fun i => ∃ ws, Skip i ws) (fun i r => ∃ wh, Hit i r wh) dflt start r := by
  match run with
  | .none (past := past) =>
    exact .none (fun _ hj1 hj2 => absurd hj2 (by omega))
  | .hit (below := below) (at_i := at_i) =>
    exact .hit (le_refl _) below (fun _ hj1 hj2 => absurd hj2 (by omega)) ⟨_, at_i⟩
  | .skip (i := i) (below := below) (skip := hskip) (inc := inc) (rest := rest) =>
    obtain ⟨i1', hi1', hv⟩ := loopIndex_next i n below
    rw [inc] at hi1'
    cases Library.ok_inj hi1'
    match rest.toFirst with
    | .hit (from_start := h1) (below := h2) (before := hb) (at_i := hh) =>
      refine .hit (by omega) h2 (fun j hj1 hj2 => ?_) hh
      by_cases hj : j.val = i.val
      · rw [UScalar.eq_of_val_eq hj]; exact ⟨_, hskip⟩
      · exact hb j (by omega) hj2
    | .none (all := hall) =>
      refine .none (fun j hj1 hj2 => ?_)
      by_cases hj : j.val = i.val
      · rw [UScalar.eq_of_val_eq hj]; exact ⟨_, hskip⟩
      · exact hall j (by omega) hj2

/-- Every `LoopFirst` witness over step-counted `Skip` and `Hit` yields a
`LoopSearchSteps` run. -/
theorem LoopSearchSteps.ofFirst {β : Type _} {n : Usize}
    {Skip : Usize → Nat → Prop} {Hit : Usize → β → Nat → Prop} {dflt : β}
    {start : Usize} {r : β}
    (run : LoopFirst n (fun i => ∃ ws, Skip i ws) (fun i r => ∃ wh, Hit i r wh) dflt start r) :
    ∃ w, LoopSearchSteps n Skip Hit dflt start r w := by
  generalize hk : n.val - start.val = k
  induction k generalizing start with
  | zero =>
    have hge : ¬ start.val < n.val := by omega
    match run with
    | .hit (from_start := h1) (below := h2) .. => omega
    | .none .. => exact ⟨1, .none hge⟩
  | succ k ih =>
    have hlt : start.val < n.val := by omega
    obtain ⟨i1, hi1, hv⟩ := loopIndex_next start n hlt
    match run with
    | .hit (i := idx) (from_start := h1) (below := h2) (before := hb) (at_i := hh) =>
      by_cases hi : idx.val = start.val
      · rw [UScalar.eq_of_val_eq hi] at hh
        obtain ⟨w, hhit⟩ := hh
        exact ⟨1 + w, .hit hlt hhit⟩
      · obtain ⟨ws, hsk⟩ := hb start (le_refl _) (by omega)
        have hrest : LoopFirst n (fun i => ∃ ws, Skip i ws) (fun i r => ∃ wh, Hit i r wh)
            dflt i1 r :=
          .hit (by omega) h2 (fun j hj1 hj2 => hb j (by omega) hj2) hh
        obtain ⟨wr, rest⟩ := ih hrest (by omega)
        exact ⟨1 + ws + wr, .skip hlt hsk hi1 rest⟩
    | .none (all := hall) =>
      obtain ⟨ws, hsk⟩ := hall start (le_refl _) hlt
      have hrest : LoopFirst n (fun i => ∃ ws, Skip i ws) (fun i r => ∃ wh, Hit i r wh)
          dflt i1 dflt :=
        .none (fun j hj1 hj2 => hall j (by omega) hj2)
      obtain ⟨wr, rest⟩ := ih hrest (by omega)
      exact ⟨1 + ws + wr, .skip hlt hsk hi1 rest⟩

/-- A search run exists whenever every index in `[start, n)` either hits or
skips. -/
theorem LoopSearchSteps.total {β : Type _} {n : Usize}
    {Skip : Usize → Nat → Prop} {Hit : Usize → β → Nat → Prop} {dflt : β}
    {start : Usize}
    (hStep : ∀ (i : Usize), start.val ≤ i.val → i.val < n.val →
      (∃ r w, Hit i r w) ∨ (∃ w, Skip i w)) :
    ∃ r w, LoopSearchSteps n Skip Hit dflt start r w := by
  generalize hk : n.val - start.val = k
  induction k generalizing start with
  | zero =>
    have hge : ¬ start.val < n.val := by omega
    exact ⟨dflt, 1, .none hge⟩
  | succ k ih =>
    have hlt : start.val < n.val := by omega
    obtain ⟨i1, hi1, hv⟩ := loopIndex_next start n hlt
    exact (hStep start (le_refl _) hlt).elim
      (fun h => by
        obtain ⟨r, wh, hhit⟩ := h
        exact ⟨r, 1 + wh, .hit hlt hhit⟩)
      (fun h => by
        obtain ⟨ws, hskip⟩ := h
        obtain ⟨r, wr, rest⟩ :=
          ih (start := i1) (fun j hj1 hj2 => hStep j (by omega) hj2) (by omega)
        exact ⟨r, 1 + ws + wr, .skip hlt hskip hi1 rest⟩)

end Loop
