module

public import CoreProofs.Lemmas.Loop.For

@[expose] public section

/-! # Reading a translated `for` loop with its step count

The forms of `For.lean` with the work the loop does as part of its run, for
work bounds that read step counts from effect files. The count is the one
the effect files use: each round is `1` plus what its body did (`w`), and
the check that ends the loop is `1`.

* `loopFoldSteps_iff`: a fold, as `LoopFoldSteps`; it rests on
  `loopFold_iff`.
* `loopSearchSteps_iff`: a search, as `LoopSearchSteps`: the rounds it
  skipped, then the round that hit, or every round skipped and the default. -/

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
        exact .inr ⟨⟨_, skip⟩, ⟨_, rest⟩⟩

end Loop
