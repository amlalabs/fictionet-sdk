import LayerNoHangs

/-! # `NoHangs` with more ticks

A silent run of `n` moves starts with a silent run of every `k ≤ n` moves
(`Silent.prefix`), so a layer with no more than `ticks` silent moves in a
row has no more than any larger number (`NoHangs.mono`). -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

variable {S Bl Ab Rq Rd Rf Ur N K : Type}

/-- A silent run of `n` moves starts with a silent run of `k ≤ n` moves. -/
theorem silent_prefix {m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K} {now : U64}
    {s s' : S} {n : Nat} (run : Silent m now s n s') :
    ∀ k, k ≤ n → ∃ s'', Silent m now s k s'' := by
  induction run with
  | nil s =>
    intro k hk
    exact ⟨s, by rw [Nat.le_zero.mp hk]; exact .nil s⟩
  | step st _ ih =>
    intro k hk
    cases k with
    | zero => exact ⟨_, .nil _⟩
    | succ j =>
      obtain ⟨s'', r⟩ := ih j (by omega)
      exact ⟨s'', .step st r⟩
  | rest re ew le ne _ ih =>
    intro k hk
    cases k with
    | zero => exact ⟨_, .nil _⟩
    | succ j =>
      obtain ⟨s'', r⟩ := ih j (by omega)
      exact ⟨s'', .rest re ew le ne r⟩

/-- **`NoHangs` at `ticks` holds at every larger number.** -/
theorem NoHangs.mono {m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K} {P : S → Prop}
    {ticks ticks' : Nat} (h : NoHangs m P ticks) (le : ticks ≤ ticks') :
    NoHangs m P ticks' :=
  { h with
    silent := fun early p run => by
      obtain ⟨_, r⟩ := silent_prefix run (ticks + 1) (by omega)
      exact h.silent early p r }

end LinkNoHangs
