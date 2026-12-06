module

public import Library

@[expose] public section

/-! # Reading a translated loop over `chunks_exact`

Aeneas writes `for chunk in bytes.chunks_exact(n)` as a function of the
iterator and the value the loop carries: each round asks the iterator for
its next chunk (`IteratorChunksExact.next`) and stops when there is none.
`loopChunks_iff` states every run of such a loop as `LoopChunks`, with its
step count (each round `1` plus what its body did, the round that finds no
chunk `1`), from one round of the loop; `loopChunksIter_iff` handles loops
that also return the spent iterator, and `LoopChunks.det` gives determinism
from a deterministic step. The induction on the chunks left is written here
once. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Loop

/-- The run of a loop over the chunks of `it` from `acc` to `r` in `w` steps:
no chunk left, or the next chunk takes the value one `Step` further and the
loop goes on with the rest. -/
inductive LoopChunks {α σ : Type} (Step : Slice α → σ → σ → Nat → Prop) :
    core.slice.iter.ChunksExact α → σ → σ → Nat → Prop
  | done {it it1 : core.slice.iter.ChunksExact α} {acc : σ}
      (next : core.slice.iter.IteratorChunksExact.next it = ok (none, it1)) :
      LoopChunks Step it acc acc 1
  | step {it it1 : core.slice.iter.ChunksExact α} {chunk : Slice α} {acc acc' r : σ} {w wr : Nat}
      (next : core.slice.iter.IteratorChunksExact.next it = ok (some chunk, it1))
      (st : Step chunk acc acc' w) (rest : LoopChunks Step it1 acc' r wr) :
      LoopChunks Step it acc r (1 + w + wr)

/-- A loop over `chunks_exact`, from its rounds: with no chunk left it answers
its value; with a chunk, it takes one `Step` and goes on with the rest. -/
theorem loopChunks_iff {α σ : Type} (loop : core.slice.iter.ChunksExact α → σ → Result σ)
    (Step : Slice α → σ → σ → Nat → Prop)
    (done : ∀ it it1 acc r, core.slice.iter.IteratorChunksExact.next it = ok (none, it1) →
      (loop it acc = ok r ↔ r = acc))
    (step : ∀ it it1 chunk acc r,
      core.slice.iter.IteratorChunksExact.next it = ok (some chunk, it1) →
      (loop it acc = ok r ↔ ∃ acc', (∃ w, Step chunk acc acc' w) ∧ loop it1 acc' = ok r)) :
    ∀ it acc r, loop it acc = ok r ↔ ∃ w, LoopChunks Step it acc r w := by
  intro it acc r
  generalize hk : it.chunks.length = k
  induction k generalizing it acc with
  | zero =>
    have hnext := Library.chunks_exact_next_nil it (List.eq_nil_of_length_eq_zero hk)
    rw [done it it acc r hnext]
    constructor
    · rintro rfl
      exact ⟨1, .done hnext⟩
    · rintro ⟨w, run⟩
      cases run with
      | done _ => rfl
      | step next =>
        rw [hnext] at next
        cases (Library.ok_pair_inj next).1
  | succ k ih =>
    cases hcs : it.chunks with
    | nil =>
      rw [hcs] at hk
      simp at hk
    | cons chunk rest =>
      have hnext := Library.chunks_exact_next_cons it chunk rest hcs
      have hlen : ({ it with chunks := rest } : core.slice.iter.ChunksExact α).chunks.length = k := by
        rw [hcs] at hk
        simpa using hk
      rw [step it _ chunk acc r hnext]
      constructor
      · rintro ⟨acc', ⟨w, st⟩, h⟩
        obtain ⟨wr, rest'⟩ := (ih _ acc' hlen).mp h
        exact ⟨1 + w + wr, .step hnext st rest'⟩
      · rintro ⟨w, run⟩
        cases run with
        | done next =>
          rw [hnext] at next
          cases (Library.ok_pair_inj next).1
        | step next st rest' =>
          rw [hnext] at next
          obtain ⟨hchunk, hit⟩ := Library.ok_pair_inj next
          cases hchunk
          subst hit
          exact ⟨_, ⟨_, st⟩, (ih _ _ hlen).mpr ⟨_, rest'⟩⟩

/-- A chunks loop run with a deterministic step produces the same value and
step count. -/
theorem LoopChunks.det {α σ : Type} {Step : Slice α → σ → σ → Nat → Prop}
    {it : core.slice.iter.ChunksExact α} {acc out1 out2 : σ} {s1 s2 : Nat}
    (r1 : LoopChunks Step it acc out1 s1)
    (r2 : LoopChunks Step it acc out2 s2)
    (hStep : ∀ chunk acc out1 s1 out2 s2,
      Step chunk acc out1 s1 → Step chunk acc out2 s2 → out1 = out2 ∧ s1 = s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .done (next := _), .done (next := _) => exact ⟨rfl, rfl⟩
  | .done (next := hn1), .step (next := hn2) .. =>
    rw [hn1] at hn2
    cases (Library.ok_pair_inj hn2).1
  | .step (next := hn1) .., .done (next := hn2) =>
    rw [hn1] at hn2
    cases (Library.ok_pair_inj hn2).1
  | .step (next := hn1) (st := st1) (rest := rest1),
    .step (next := hn2) (st := st2) (rest := rest2) =>
    rw [hn1] at hn2
    obtain ⟨hopt, rfl⟩ := Library.ok_pair_inj hn2
    injection hopt with hchunk
    subst hchunk
    obtain ⟨rfl, rfl⟩ := hStep _ _ _ _ _ _ st1 st2
    obtain ⟨rfl, rfl⟩ := LoopChunks.det rest1 rest2 hStep
    exact ⟨rfl, rfl⟩

/-- A loop over `chunks_exact` that returns the spent iterator alongside its
final value: with no chunk left it returns the spent iterator and its value;
with a chunk, it takes one `Step` and goes on with the rest. -/
theorem loopChunksIter_iff {α σ : Type}
    (loop : core.slice.iter.ChunksExact α → σ → Result (core.slice.iter.ChunksExact α × σ))
    (Step : Slice α → σ → σ → Nat → Prop)
    (done : ∀ it it1 acc out, core.slice.iter.IteratorChunksExact.next it = ok (none, it1) →
      (loop it acc = ok out ↔ out = (it1, acc)))
    (step : ∀ it it1 chunk acc out,
      core.slice.iter.IteratorChunksExact.next it = ok (some chunk, it1) →
      (loop it acc = ok out ↔ ∃ acc', (∃ w, Step chunk acc acc' w) ∧ loop it1 acc' = ok out)) :
    ∀ it acc out,
      loop it acc = ok out ↔
        out.1 = { it with chunks := [] } ∧ ∃ w, LoopChunks Step it acc out.2 w := by
  intro it acc out
  rcases out with ⟨it', r⟩
  dsimp only
  generalize hk : it.chunks.length = k
  induction k generalizing it acc with
  | zero =>
    have hnil : it.chunks = [] := List.eq_nil_of_length_eq_zero hk
    have hnext := Library.chunks_exact_next_nil it hnil
    have hit : it = { it with chunks := [] } := by
      cases it
      simp only at hnil
      subst hnil
      rfl
    rw [done it it acc (it', r) hnext]
    constructor
    · intro h
      cases h
      exact ⟨hit, 1, .done hnext⟩
    · rintro ⟨h1, _, run⟩
      match run with
      | .done (next := _) =>
        rw [h1, ← hit]
      | .step (next := next) .. =>
        rw [hnext] at next
        cases (Library.ok_pair_inj next).1
  | succ k ih =>
    cases hcs : it.chunks with
    | nil =>
      rw [hcs] at hk
      simp at hk
    | cons chunk rest =>
      have hnext := Library.chunks_exact_next_cons it chunk rest hcs
      have hlen : ({ it with chunks := rest } : core.slice.iter.ChunksExact α).chunks.length = k := by
        rw [hcs] at hk
        simpa using hk
      have hrem : ({ ({ it with chunks := rest } : core.slice.iter.ChunksExact α) with chunks := [] }) =
          { it with chunks := [] } := rfl
      rw [step it _ chunk acc (it', r) hnext]
      constructor
      · rintro ⟨acc', ⟨w, st⟩, h⟩
        obtain ⟨h1, wr, rest'⟩ := (ih _ acc' hlen).mp h
        exact ⟨h1.trans hrem, 1 + w + wr, .step hnext st rest'⟩
      · rintro ⟨h1, _, run⟩
        match run with
        | .done (next := next) =>
          rw [hnext] at next
          cases (Library.ok_pair_inj next).1
        | .step (next := next) (st := st) (rest := rest') =>
          rw [hnext] at next
          obtain ⟨hchunk, hit⟩ := Library.ok_pair_inj next
          cases hchunk
          subst hit
          exact ⟨_, ⟨_, st⟩, (ih _ _ hlen).mpr ⟨h1.trans hrem.symm, _, rest'⟩⟩

end Loop
