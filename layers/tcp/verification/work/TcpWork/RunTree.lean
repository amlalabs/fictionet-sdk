import CoreProofs.Lemmas.CountedBound

/-! # Taking a large counted run apart

`run_walk` splits an `if` or a `match` with `split`, which rewrites the whole
hypothesis with `simp`: on a large twin (`output.Conn.sent`) that runs past
`simp`'s step limit. `run_tree h` takes the run `h` apart without `simp`: a
bind by `run_bind_inv_explicit`, an `if` by `run_ite_inv` (or `run_dite_inv`),
a `match` by casing its discriminant, and the head of the action reduced
(beta, `let`, a `match` on a constructor) before each step. Each branch of the
run becomes a goal, with what each lifted step or callback answered kept as
`hpart`. -/

open Aeneas Aeneas.Std Result

namespace Counted

universe u

theorem run_ite_inv {α : Type u} {p : Prop} [Decidable p] {a b : C α} {x : α} {c : Nat}
    (h : (if p then a else b).run = ok (x, c)) :
    (p ∧ a.run = ok (x, c)) ∨ (¬p ∧ b.run = ok (x, c)) := by
  by_cases hp : p
  · exact Or.inl ⟨hp, by simpa only [hp, ↓reduceIte] using h⟩
  · exact Or.inr ⟨hp, by simpa only [hp, ↓reduceIte] using h⟩

theorem run_dite_inv {α : Type u} {p : Prop} [Decidable p] {a : p → C α} {b : ¬p → C α}
    {x : α} {c : Nat} (h : (if hp : p then a hp else b hp).run = ok (x, c)) :
    (∃ hp : p, (a hp).run = ok (x, c)) ∨ (∃ hp : ¬p, (b hp).run = ok (x, c)) := by
  by_cases hp : p
  · exact Or.inl ⟨hp, by simpa only [hp, ↓reduceDIte] using h⟩
  · exact Or.inr ⟨hp, by simpa only [hp, ↓reduceDIte] using h⟩

end Counted

open Lean Meta Elab Tactic in
/-- Take the counted run `h` apart, branch by branch, without `simp`. -/
elab "run_tree " h:ident : tactic => do
  let hn := h.getId
  let hi := mkIdent hn
  let mut todo : List MVarId := [← getMainGoal]
  let mut out : Array MVarId := #[]
  let mut fuel := 4000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | g :: rest =>
      todo := rest
      -- The action `h` runs, its head reduced, and what kind of step it is.
      let found ← g.withContext do
        let some decl := (← getLCtx).findFromUserName? hn | return none
        let ty ← instantiateMVars decl.type
        let some (_, lhs, rhs) := ty.eq? | return none
        unless lhs.isAppOfArity ``Counted.C.run 2 do return none
        let act := lhs.getArg! 1
        let act' ← whnfCore act
        let g' ← if act' == act then pure g else do
          let lhs' := mkAppN lhs.getAppFn ((lhs.getAppArgs).set! 1 act')
          g.replaceLocalDeclDefEq decl.fvarId (mkAppN ty.getAppFn #[ty.getArg! 0, lhs', rhs])
        return some (g', act')
      let some (g, act) := found | out := out.push g; continue
      let env ← getEnv
      let kind : Option String :=
        if act.isAppOfArity ``Counted.C.bind 4 then some "bind"
        else if act.isAppOfArity ``Bind.bind 6 then some "bindStd"
        else if act.isAppOfArity ``ite 5 then some "ite"
        else if act.isAppOfArity ``dite 5 then some "dite"
        else if (isMatcherAppCore? env act).isSome then some "match"
        else none
      let some k := kind | out := out.push g; continue
      setGoals [g]
      let s ← saveState
      try
        match k with
        | "bind" | "bindStd" =>
          if k == "bind" then
            evalTactic (← `(tactic| obtain ⟨_, _, _, hpart, $hi:ident, -⟩ :=
              Counted.run_bind_inv_explicit $hi:ident))
          else
            evalTactic (← `(tactic| obtain ⟨_, _, _, hpart, $hi:ident, -⟩ :=
              Counted.run_bind_inv $hi:ident))
          for g' in (← getGoals) do
            setGoals [g']
            try evalTactic (← `(tactic| replace hpart := Counted.run_lift_ok hpart)) catch _ =>
              try evalTactic (← `(tactic| replace hpart := Counted.run_storage_ok hpart)) catch _ =>
                pure ()
            todo := todo ++ (← getGoals)
        | "ite" =>
          evalTactic (← `(tactic| rcases Counted.run_ite_inv $hi:ident with
            ⟨_, $hi:ident⟩ | ⟨_, $hi:ident⟩))
          todo := todo ++ (← getGoals)
        | "dite" =>
          evalTactic (← `(tactic| rcases Counted.run_dite_inv $hi:ident with
            ⟨_, $hi:ident⟩ | ⟨_, $hi:ident⟩))
          todo := todo ++ (← getGoals)
        | _ =>
          -- A `match`: case on its first discriminant that is not a constructor.
          let some info := isMatcherAppCore? env act | throwError "not a match"
          let discrs := (act.getAppArgs.extract info.getFirstDiscrPos
            (info.getFirstDiscrPos + info.numDiscrs))
          let mut done := false
          for d in discrs do
            if done then break
            let d ← instantiateMVars d
            let dty ← whnfR (← g.withContext (inferType d))
            if dty.isAppOf ``UScalar || dty.isAppOf ``IScalar then
              evalTactic (← `(tactic| split at $hi:ident))
              todo := todo ++ (← getGoals)
              done := true
            else if d.isFVar then
              let subgoals ← g.cases d.fvarId!
              todo := todo ++ (subgoals.toList.map (·.mvarId))
              done := true
            else if !(← g.withContext (whnfR d)).isApp || d.getAppFn.isConst &&
                !(← isConstructorApp d) then
              let (fvs, g') ← g.generalize #[{ expr := d, xName? := `d }]
              let subgoals ← g'.cases fvs[0]!
              todo := todo ++ (subgoals.toList.map (·.mvarId))
              done := true
          unless done do throwError "no discriminant to case"
      catch _ =>
        s.restore
        out := out.push g
  setGoals (out.toList ++ todo)
