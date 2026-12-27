module
public import FictionetCore
public import LayerRfc
@[expose] public section

/-! # No hangs: within `N` ticks the layer sends or is quiet

`LayerRfc.lean`'s `MeetsRfc.progress` bounds what one layer does alone. This
file states the same of any layer, a join of layers included, in the terms a
driver sees: the calls it makes at one time `now` with no input between
them.

* `Step m now s sent s'`: one call pair that does something the layer owes:
  `pull` took or handed up a record, or `prepare` answered an output and
  `emit` wrote it, `unsent` dropped it, or `deferred` marked it waiting.
  `sent` says whether a record went up or a frame went down.
* `Rest m now s s'`: a poll that found nothing: `prepare` answered no output
  and `pull` nothing.
* `Silent m now s n s'`: `n` moves at `now` in a row that sent nothing, each
  a silent `Step`, or a `Rest` after which the wake has already come (the
  layer asks to be polled again at once; `U64.max` is never).
* `NoHangs m P ticks`, on the states `P` holds of, at every time `now`
  before `U64.max / 2` (the clock bound `MeetsRfc.progress` uses):
  * `silent`: no more than `ticks` silent moves in a row at one time. So
    within `ticks` ticks of any input the layer sends, or rests with its
    wake after `now`.
  * `ends`: every move at one time lowers a measure of that time, so the
    moves at one time end.
  * `wakes`: a layer that was due, sent nothing while the layer below
    decided nothing (`Quiet`: no `unsent`, no `deferred`), and rests with
    a later wake has no wake left or a lower rank, and no silent move of a
    due layer raises the rank. So only finitely many wakes in a row do
    nothing, unless the layer below keeps answering "later" or "never":
    IP and the link offer a deferred output again at the next time, and
    the link tries a refused DAD solicitation again `RetransTimer` later
    (RFC 4862 section 5.4.2), so a layer below that does so for ever keeps
    them waking (`crates/layers/ip/tests/suite/no_hangs.rs`,
    `crates/layers/link/tests/suite/no_hangs.rs`).

The measure of `ends` depends on the time, and the rank of `wakes` is kept
only by the moves of a due layer: a layer may hold an output back until
the time moves on (UDP marks a socket the layer below deferred, and a new
time clears the mark), so a poll at a later time may start the work
again.

A top theorem states it of the whole stack on every state its calls reach:
`∀ s, Reach m api backUp s₀ sized s → P s`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section NoHangs

variable {S Bl Ab Rq Rd Rf Ur N K : Type}

/-- One call pair at `now` that does something the layer owes with no
input. `sent`: a record went up or a frame went down. -/
inductive Step (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (now : U64) : S → Bool → S → Prop
  /-- `pull` took a record owed up on the way. -/
  | taken {s s' : S} : m.pull s now = ok (.Taken, s') → Step m now s false s'
  /-- `pull` handed a record up. -/
  | up {s s' : S} {x : Ab} : m.pull s now = ok (.Up x, s') → Step m now s true s'
  /-- `prepare` answered an output and `emit` wrote it. -/
  | emit {s s₁ s' : S} {hd : layer.Header Rd} {out out' : Slice U8} :
      m.LayerInst.prepare s now = ok (some hd, s₁) → out.length = hd.len.val →
      m.LayerInst.emit s₁ now out = ok (s', out') → Step m now s true s'
  /-- `prepare` answered an output the layer below can never send. -/
  | unsent {s s₁ s' : S} {hd : layer.Header Rd} {f : N} :
      m.LayerInst.prepare s now = ok (some hd, s₁) →
      m.LayerInst.unsent s₁ now f = ok s' → Step m now s false s'
  /-- `prepare` answered an output the layer below cannot send yet. -/
  | deferred {s s₁ s' : S} {hd : layer.Header Rd} :
      m.LayerInst.prepare s now = ok (some hd, s₁) →
      m.LayerInst.deferred s₁ now = ok s' → Step m now s false s'

/-- A poll at `now` that found nothing: no output and nothing owed up. -/
def Rest (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (now : U64) (s s' : S) : Prop :=
  ∃ s₁, m.LayerInst.prepare s now = ok (none, s₁) ∧ m.pull s₁ now = ok (.Nothing, s')

/-- `n` moves at `now` in a row that sent nothing: silent steps, and polls
that found nothing and left a wake that has already come. -/
inductive Silent (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (now : U64) : S → Nat → S → Prop
  | nil (s : S) : Silent m now s 0 s
  | step {s s₁ s' : S} {n : Nat} :
      Step m now s false s₁ → Silent m now s₁ n s' → Silent m now s (n + 1) s'
  | rest {s s₁ s' : S} {n : Nat} {w : U64} :
      Rest m now s s₁ → m.LayerInst.wake s₁ = ok w → w.val ≤ now.val → w.val ≠ U64.max →
      Silent m now s₁ n s' → Silent m now s (n + 1) s'

/-- `n` moves at `now` in a row that sent nothing and in which the layer
below decided nothing: pulls that took a record, and polls that found
nothing and left a wake that has already come. A `Silent` run with no
`unsent` and no `deferred`. -/
inductive Quiet (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (now : U64) : S → Nat → S → Prop
  | nil (s : S) : Quiet m now s 0 s
  | taken {s s₁ s' : S} {n : Nat} :
      m.pull s now = ok (.Taken, s₁) → Quiet m now s₁ n s' → Quiet m now s (n + 1) s'
  | rest {s s₁ s' : S} {n : Nat} {w : U64} :
      Rest m now s s₁ → m.LayerInst.wake s₁ = ok w → w.val ≤ now.val → w.val ≠ U64.max →
      Quiet m now s₁ n s' → Quiet m now s (n + 1) s'

/-- A quiet run is a silent run. -/
theorem Quiet.silent {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {now : U64} {s s' : S} {n : Nat}
    (run : Quiet m now s n s') : Silent m now s n s' := by
  induction run with
  | nil s => exact .nil s
  | taken e _ ih => exact .step (.taken e) ih
  | rest re ew le ne _ ih => exact .rest re ew le ne ih

/-- **No hangs.** On the states `P` holds of, the layer `m`, polled with no
input at a time before `U64.max / 2`, sends or is quiet within `ticks`
moves, ends its work at each time, and does not wake for nothing for ever
unless the layer below keeps refusing or deferring what it offers. -/
structure NoHangs (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (P : S → Prop) (ticks : Nat) :
    Prop where
  /-- The moves keep `P`. -/
  keepsStep : ∀ {now : U64} {s s' : S} {sent : Bool}, P s → Step m now s sent s' → P s'
  keepsRest : ∀ {now : U64} {s s' : S}, P s → Rest m now s s' → P s'
  /-- No more than `ticks` moves in a row at one time send nothing. -/
  silent : ∀ {now : U64} {s s' : S}, now.val < U64.max / 2 → P s →
    ¬ Silent m now s (ticks + 1) s'
  /-- Every move at one time lowers a measure of that time. -/
  ends : ∃ work : U64 → S → Nat,
    (∀ {now : U64} {s s' : S} {sent : Bool}, now.val < U64.max / 2 → P s →
      Step m now s sent s' → work now s' < work now s) ∧
    ∀ {now : U64} {s s' : S} {w : U64}, now.val < U64.max / 2 → P s → Rest m now s s' →
      m.LayerInst.wake s' = ok w → w.val ≤ now.val → w.val ≠ U64.max → work now s' < work now s
  /-- A layer that was due at `now`, sent nothing while the layer below
  decided nothing, and rests with a later wake has no wake left or a lower
  rank; no silent move of a due layer raises the rank. -/
  wakes : ∃ rank : S → Nat,
    (∀ {now : U64} {s s' : S} {w : U64}, now.val < U64.max / 2 → P s →
      m.LayerInst.wake s = ok w → w.val ≤ now.val → Step m now s false s' → rank s' ≤ rank s) ∧
    (∀ {now : U64} {s s' : S} {w : U64}, now.val < U64.max / 2 → P s →
      m.LayerInst.wake s = ok w → w.val ≤ now.val → Rest m now s s' → rank s' ≤ rank s) ∧
    ∀ {now : U64} {s s₁ s' : S} {n : Nat} {w w' : U64}, now.val < U64.max / 2 → P s →
      m.LayerInst.wake s = ok w → w.val ≤ now.val →
      Quiet m now s n s₁ → Rest m now s₁ s' →
      m.LayerInst.wake s' = ok w' → now.val < w'.val →
      w'.val = U64.max ∨ rank s' < rank s

end NoHangs

/-! ## What the form rejects, and a layer that meets it -/

section Examples

variable {S Bl Ab Rq Rd Rf Ur N : Type}

/-- The layer that does nothing and asks to be polled at `wake`, a time that
comes, hangs: polled at `wake` it rests and asks for `wake` again. -/
theorem nothing_hangs (wake : U64) (early : wake.val < U64.max / 2) (P : S → Prop) (ticks : Nat)
    (s : S) (p : P s) : ¬ NoHangs (nothing S Bl Ab Rf Ur Rq Rd N wake) P ticks := by
  have finite : wake.val ≠ U64.max := by omega
  intro h
  have spin : ∀ n, Silent (nothing S Bl Ab Rf Ur Rq Rd N wake) wake s n s := by
    intro n
    induction n with
    | zero => exact .nil s
    | succ n ih => exact .rest ⟨s, rfl, rfl⟩ rfl (Nat.le_refl _) finite ih
  exact h.silent early p (spin (ticks + 1))

/-- A layer that answers the same output again each time it is told the
output cannot go yet hangs: `deferred` after `deferred`, nothing sent. -/
theorem defer_loop_hangs (req : Rd) (P : S → Prop) (ticks : Nat) (s : S) (p : P s) :
    ¬ NoHangs (emitLoop S Bl Ab Rf Ur Rq Rd N req) P ticks := by
  intro h
  have spin : ∀ n, Silent (emitLoop S Bl Ab Rf Ur Rq Rd N req) 0#u64 s n s := by
    intro n
    induction n with
    | zero => exact .nil s
    | succ n ih => exact .step (.deferred (hd := _) rfl rfl) ih
  exact h.silent (by simp [U64.max, U64.numBits]) p (spin (ticks + 1))

/-- The layer that does nothing and never asks to be polled meets the form
with no tick at all. -/
theorem nothing_quiet (wake : U64) (never : wake.val = U64.max) :
    NoHangs (nothing S Bl Ab Rf Ur Rq Rd N wake) (fun _ => True) 0 := by
  have noStep : ∀ {now : U64} {s s' : S} {sent : Bool},
      ¬ Step (nothing S Bl Ab Rf Ur Rq Rd N wake) now s sent s' := by
    intro now s s' sent st
    cases st with
    | taken e => simp [nothing] at e
    | up e => simp [nothing] at e
    | emit e _ _ => simp [nothing] at e
    | unsent e _ => simp [nothing] at e
    | deferred e _ => simp [nothing] at e
  have wakeIs : ∀ {s : S} {w : U64},
      (nothing S Bl Ab Rf Ur Rq Rd N wake).LayerInst.wake s = ok w → w.val = U64.max := by
    intro s w e
    simp only [nothing, ok.injEq] at e
    subst e
    exact never
  refine ⟨fun _ st => (noStep st).elim, fun _ _ => trivial, ?_, ⟨fun _ _ => 0, ?_, ?_⟩,
    ⟨fun _ => 0, ?_, ?_, ?_⟩⟩
  · intro now s s' _ _ run
    cases run with
    | step st _ => exact noStep st
    | rest _ ew _ ne _ => exact ne (wakeIs ew)
  · intro now s s' sent _ _ st
    exact (noStep st).elim
  · intro now s s' w _ _ _ ew _ ne
    exact (ne (wakeIs ew)).elim
  · intro now s s' _ _ _ _ _ st
    exact (noStep st).elim
  · intro now s s' _ _ _ _ _ _
    exact Nat.le_refl _
  · intro now s s₁ s' n w w' _ _ _ _ _ _ ew' _
    exact Or.inl (wakeIs ew')

end Examples

#print axioms nothing_hangs
#print axioms defer_loop_hangs
#print axioms nothing_quiet

end Calls
end Machines
