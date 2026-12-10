import Library

/-! # Walking a translated call to its exits

A proof that every exit of a translated call keeps a fact walks the call's
`do` block from `h : <block> = ok r`: each bind answered a value
(`Library.bind_ok_inv`), each conditional took a branch (`ite_cases`), and a
pair a bind answered is split into its two parts (`split_pairs`). -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace TcpLayerWalk

/-- A conditional that answered `r` took one of its branches. -/
theorem ite_cases {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬ c ∧ b = r) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by simpa [hc] using h⟩
  · exact Or.inr ⟨hc, by simpa [hc] using h⟩

end TcpLayerWalk

open Lean Elab Tactic Meta in
/-- Split every pair in the context into its two parts. -/
elab "split_pairs" : tactic => do
  let rec loop (fuel : Nat) : TacticM Unit := do
    match fuel with
    | 0 => pure ()
    | fuel + 1 =>
      let g ← getMainGoal
      let found ← g.withContext do
        for ldecl in (← getLCtx) do
          if ldecl.isImplementationDetail then continue
          let ty ← instantiateMVars ldecl.type
          if ty.isAppOfArity ``Prod 2 then return some ldecl.fvarId
        return none
      match found with
      | none => pure ()
      | some fv =>
        let subgoals ← g.cases fv
        replaceMainGoal (subgoals.toList.map (·.mvarId))
        loop fuel
  loop 16
