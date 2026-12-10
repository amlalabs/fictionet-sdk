import CoreProofs.Lemmas.CountedBound

/-! # Taking a large counted run apart

`run_walk` splits an `if` or a `match` with `split`, which rewrites the whole
hypothesis with `simp`: on a large twin (`output.Conn.sent`) that runs past
`simp`'s step limit, and an `if` a bind runs (`let x ← if …`) is left whole.
`run_tree h` takes the run `h` apart without `simp`, down every branch: an
`if` (or a bound `if`) by `run_ite_inv` (`run_bind_ite_inv`), a bind of a
bind or of a `pure` by reassociating, a `match` by casing its discriminant,
any other bind by `run_bind_inv_explicit`, keeping what the bound step
answered as `hpart`; the head of the action is reduced (beta, `let`, a
`match` on a constructor) before each step. Each branch of the run becomes a
goal. -/

open Aeneas Aeneas.Std Result

namespace Counted

universe u v w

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

theorem run_bind_ite_inv {α : Type u} {β : Type v} {p : Prop} [Decidable p] {a b : C α}
    {k : α → C β} {x : β} {c : Nat} (h : (C.bind (if p then a else b) k).run = ok (x, c)) :
    (p ∧ (C.bind a k).run = ok (x, c)) ∨ (¬p ∧ (C.bind b k).run = ok (x, c)) := by
  rw [c_bind_ite] at h
  exact run_ite_inv h

theorem run_bind_dite_inv {α : Type u} {β : Type v} {p : Prop} [Decidable p] {a : p → C α}
    {b : ¬p → C α} {k : α → C β} {x : β} {c : Nat}
    (h : (C.bind (if hp : p then a hp else b hp) k).run = ok (x, c)) :
    (∃ hp : p, (C.bind (a hp) k).run = ok (x, c)) ∨
      (∃ hp : ¬p, (C.bind (b hp) k).run = ok (x, c)) := by
  by_cases hp : p
  · exact Or.inl ⟨hp, by simpa only [hp, ↓reduceDIte] using h⟩
  · exact Or.inr ⟨hp, by simpa only [hp, ↓reduceDIte] using h⟩

theorem run_bind_assoc_inv {α : Type u} {β : Type v} {γ : Type w} {m : C α} {f : α → C β}
    {g : β → C γ} {x : γ} {c : Nat} (h : (C.bind (C.bind m f) g).run = ok (x, c)) :
    (C.bind m (fun a => C.bind (f a) g)).run = ok (x, c) := by
  rwa [c_bind_assoc] at h

theorem run_bind_pure_inv {α : Type u} {β : Type v} {a : α} {k : α → C β} {x : β} {c : Nat}
    (h : (C.bind (C.pure a) k).run = ok (x, c)) : (k a).run = ok (x, c) := by
  rwa [c_pure_bind_value] at h

end Counted

open Lean Meta Elab Tactic in
/-- Take the counted run `h` apart, down every branch, without `simp`. -/
elab "run_tree " h:ident : tactic => do
  let hn := h.getId
  let hi := mkIdent hn
  let mut todo : List MVarId := [← getMainGoal]
  let mut out : Array MVarId := #[]
  let mut fuel := 6000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | g :: rest =>
      todo := rest
      -- The action `h` runs and, for a bind, the step it binds, heads reduced.
      let found ← g.withContext do
        let some decl := (← getLCtx).findFromUserName? hn | return none
        let ty ← instantiateMVars decl.type
        let some (_, lhs, rhs) := ty.eq? | return none
        unless lhs.isAppOfArity ``Counted.C.run 2 do return none
        let act := lhs.getArg! 1
        let mut act' ← whnfCore act
        if act'.isAppOfArity ``Counted.C.bind 4 then
          let m' ← whnfCore (act'.getArg! 2)
          act' := mkAppN act'.getAppFn ((act'.getAppArgs).set! 2 m')
        let g' ← if act' == act then pure g else do
          let lhs' := mkAppN lhs.getAppFn ((lhs.getAppArgs).set! 1 act')
          g.replaceLocalDeclDefEq decl.fvarId (mkAppN ty.getAppFn #[ty.getArg! 0, lhs', rhs])
        return some (g', act')
      let some (g, act) := found | out := out.push g; continue
      -- The run before this step, cleared from the goals the step makes (a
      -- large run hypothesis kept in every branch slows what reads them).
      let old ← g.withContext do
        return ((← getLCtx).findFromUserName? hn).map (·.fvarId)
      let env ← getEnv
      -- The term whose `match` to case, if the step is one.
      let (kind, matchTerm) : String × Expr :=
        if act.isAppOfArity ``Counted.C.bind 4 then
          let m := act.getArg! 2
          if m.isAppOfArity ``ite 5 then ("bindIte", m)
          else if m.isAppOfArity ``dite 5 then ("bindDite", m)
          else if m.isAppOfArity ``Counted.C.bind 4 then ("bindBind", m)
          else if m.isAppOfArity ``Counted.C.pure 2 then ("bindPure", m)
          else if (isMatcherAppCore? env m).isSome then ("match", m)
          else ("bind", m)
        else if act.isAppOfArity ``ite 5 then ("ite", act)
        else if act.isAppOfArity ``dite 5 then ("dite", act)
        else if (isMatcherAppCore? env act).isSome then ("match", act)
        else ("leaf", act)
      if kind == "leaf" then
        out := out.push g
        continue
      setGoals [g]
      let s ← saveState
      let before := todo.length
      try
        match kind with
        | "bind" =>
          evalTactic (← `(tactic| obtain ⟨_, _, _, hpart, $hi:ident, -⟩ :=
            Counted.run_bind_inv_explicit $hi:ident))
          for g' in (← getGoals) do
            setGoals [g']
            try evalTactic (← `(tactic| replace hpart := Counted.run_lift_ok hpart)) catch _ =>
              try evalTactic (← `(tactic| replace hpart := Counted.run_storage_ok hpart)) catch _ =>
                pure ()
            todo := todo ++ (← getGoals)
        | "bindIte" =>
          evalTactic (← `(tactic| rcases Counted.run_bind_ite_inv $hi:ident with
            ⟨_, $hi:ident⟩ | ⟨_, $hi:ident⟩))
          todo := todo ++ (← getGoals)
        | "bindDite" =>
          evalTactic (← `(tactic| rcases Counted.run_bind_dite_inv $hi:ident with
            ⟨_, $hi:ident⟩ | ⟨_, $hi:ident⟩))
          todo := todo ++ (← getGoals)
        | "bindBind" =>
          evalTactic (← `(tactic| replace $hi:ident := Counted.run_bind_assoc_inv $hi:ident))
          todo := todo ++ (← getGoals)
        | "bindPure" =>
          evalTactic (← `(tactic| replace $hi:ident := Counted.run_bind_pure_inv $hi:ident))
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
          let some info := isMatcherAppCore? env matchTerm | throwError "not a match"
          let discrs := matchTerm.getAppArgs.extract info.getFirstDiscrPos
            (info.getFirstDiscrPos + info.numDiscrs)
          let mut done := false
          for d in discrs do
            if done then break
            let d ← instantiateMVars d
            let dty ← g.withContext (do whnfR (← inferType d))
            if dty.isAppOf ``UScalar || dty.isAppOf ``IScalar then
              evalTactic (← `(tactic| split at $hi:ident))
              todo := todo ++ (← getGoals)
              done := true
            else if d.isFVar then
              let subgoals ← g.cases d.fvarId!
              todo := todo ++ (subgoals.toList.map (·.mvarId))
              done := true
            else if !(← g.withContext (isConstructorApp d)) then
              -- The run is a hypothesis: revert it, so that the discriminant is
              -- generalized in it too, case, and take it back.
              let some decl := (← g.withContext getLCtx).findFromUserName? hn
                | throwError "no run"
              let (_, g1) ← g.revert #[decl.fvarId] (preserveOrder := true)
              let (fvs, g2) ← g1.generalize #[{ expr := d, xName? := `d }]
              let subgoals ← g2.cases fvs[0]!
              for sg in subgoals do
                let (_, sg') ← sg.mvarId.intro hn
                todo := todo ++ [sg']
              done := true
          unless done do throwError "no discriminant to case"
        -- Clear the old run from the goals this step added (at the end of `todo`).
        if let some fv := old then
          let (keep, added) := todo.splitAt before
          let added ← added.mapM fun g' => do
            try g'.clear fv catch _ => pure g'
          todo := keep ++ added
      catch _ =>
        s.restore
        out := out.push g
  setGoals (out.toList ++ todo)
