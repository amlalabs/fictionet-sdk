import CoreProofs.Lemmas.CountedBound

/-! # Taking a counted run apart, branch by branch

`run_walk_split h` pushes each bind of `h`'s twin into the branches of an
`if` it binds, then takes the run apart with `run_walk`: each branch of such
an `if` becomes a branch of the run, with what the branch answered known.
`run_walk` stops after a fixed number of steps in all, so the walk is
resumed on each branch left until the run is taken apart. -/

/-- `run_walk`, the binds of an `if` pushed into its branches first. -/
macro "run_walk_split " h:ident : tactic =>
  `(tactic| (
    (try simp only [Counted.c_bind_std, Counted.c_bind_ite, Counted.c_bind_assoc,
      Counted.c_pure_bind_explicit, Counted.c_pure_bind_value] at $h:ident)
    run_walk $h:ident
    all_goals run_walk $h:ident
    all_goals run_walk $h:ident
    all_goals run_walk $h:ident))

/-- Close a branch of a walked run: the answer is what its `pure` gives, the
facts the rules in context give (`bound_sat3`), then arithmetic. -/
macro "run_leaf " h:ident : tactic =>
  `(tactic| first
    | (obtain ⟨he, -⟩ := Counted.run_pure_value_ok $h:ident
       subst he
       first
       | rfl
       | (bound_sat3
          first | (dsimp only; scalar_tac) | scalar_tac))
    | (bound_sat3
       scalar_tac))

namespace Counted

/-- A `Result` lifted into `Result` (what `run_walk` leaves of a lifted
step) answers what it answers. -/
theorem result_monadLift_ok {α : Type} {m : Aeneas.Std.Result α} {a : α}
    (h : (monadLift m : Aeneas.Std.Result α) = Aeneas.Std.Result.ok a) :
    m = Aeneas.Std.Result.ok a :=
  h

end Counted
