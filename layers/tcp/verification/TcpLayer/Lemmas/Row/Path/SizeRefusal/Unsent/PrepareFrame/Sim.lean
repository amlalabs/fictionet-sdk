import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim

/-! # Stepping two runs of a row function that differ in the path MSS

`frame_sim pm` is `path_sim pm` (`SentFrame/Sim.lean`) with two more steps:
a bind of a call that answers a pair whose second (`mapSnd`) or middle
(`mapMid`) component is the row, and a `match` on any value both runs read
alike (a field of the row other than its path MSS, or a value both runs
bound): the value is generalized on both sides and split into its cases.
-/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace TcpLayerSentFrame

/-- The second component mapped by `h`, the first kept. -/
@[reducible] def mapSnd {α β β' : Type} (h : β' → β) (p : α × β') : α × β := (p.1, h p.2)

/-- The middle component of a triple mapped by `h`, the others kept. -/
@[reducible] def mapMid {α β β' γ : Type} (h : β' → β) (p : α × β' × γ) : α × β × γ :=
  (p.1, h p.2.1, p.2.2)

macro_rules
  | `(tactic| path_bind $pm) => `(tactic| refine bind_sim (mapSnd (setPath $pm)) ?_ (fun _ => ?_))

macro_rules
  | `(tactic| path_bind $pm) => `(tactic| refine bind_sim (mapMid (setPath $pm)) ?_ (fun _ => ?_))

macro_rules
  | `(tactic| path_bind $pm) => `(tactic| refine bind_sim (mapFst (setCold $pm)) ?_ (fun _ => ?_))

open Lean Elab Tactic Meta in
/-- Splits a `match` at the head of the left side whose discriminants both
sides read alike: each discriminant of the left side is replaced by the
right side's (they agree up to unfolding), generalized, and split. -/
def frameMatch (lhs rhs : Expr) (info : MatcherInfo) : TacticM Unit := do
  let some rx := (if rhs.isAppOfArity ``Functor.map 6 then some rhs.appArg! else none)
    | throwError "frame_sim: the right side is not a map"
  let rx := rx.cleanupAnnotations.headBeta
  unless rx.getAppFn.constName? == lhs.getAppFn.constName? do
    throwError "frame_sim: the two sides match differently"
  let ls := lhs.getAppArgs[info.getFirstDiscrPos:info.getFirstDiscrPos + info.numDiscrs].toArray
  let rs := rx.getAppArgs[info.getFirstDiscrPos:info.getFirstDiscrPos + info.numDiscrs].toArray
  let mut goal ← getMainGoal
  let rest := (← getGoals).drop 1
  for i in [0:ls.size] do
    let d := ls[i]!
    let d' := rs[i]!
    let g0 := goal
    goal ← g0.withContext do
      let tgt ← instantiateMVars (← g0.getType)
      let some (ty, l, r) := tgt.eq? | throwError "frame_sim: not an equation"
      -- the left discriminant read as the right one
      let l' ← if d == d' then pure l else do
        unless ← isDefEq d d' do throwError "frame_sim: the discriminants differ"
        let abst ← kabstract l d
        pure (abst.instantiate1 d')
      let _ := ty
      let g1 ← g0.replaceTargetDefEq (← mkEq l' r)
      if d'.isFVar then return g1
      let (_, g2) ← g1.generalize #[{ expr := d', xName? := `dsc }]
      return g2
  replaceMainGoal [goal]
  -- split every generalized or bound discriminant
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, l, _) := tgt.eq? | throwError "frame_sim: not an equation"
  let l := l.cleanupAnnotations.headBeta
  let ds := l.getAppArgs[info.getFirstDiscrPos:info.getFirstDiscrPos + info.numDiscrs].toArray
  let mut goals : List MVarId := [goal]
  for d in ds do
    unless d.isFVar do continue
    let mut next : List MVarId := []
    for g1 in goals do
      let found ← g1.withContext do
        let ty ← whnf (← d.fvarId!.getType)
        if ty.getAppFn.constName? == some ``Prod then
          return [← splitTuple g1 d.fvarId!]
        else
          let subs ← g1.cases d.fvarId!
          return subs.toList.map (·.mvarId)
      next := next ++ found
    goals := next
  setGoals goals
  evalTactic (← `(tactic| all_goals (try dsimp only [mapFst, mapSnd, mapMid])))
  setGoals ((← getGoals) ++ rest)

open Lean Elab Tactic Meta in
/-- `path_sim pm`, with a `match` on values both runs read alike split
(`frameMatch`). -/
elab "frame_sim " pm:term : tactic => do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (_, lhs, rhs) := tgt.eq? | throwError "frame_sim: the goal is not an equation"
  let lhs := lhs.cleanupAnnotations.headBeta
  -- both sides read alike already
  let closed ← try
      evalTactic (← `(tactic| with_reducible exact same_sim rfl))
      pure true
    catch _ => pure false
  if closed then return
  if let some c := lhs.getAppFn.constName? then
    if ← isMatcher c then
      let some info ← getMatcherInfo? c | throwError "frame_sim: no matcher info"
      frameMatch lhs rhs.cleanupAnnotations info
      return
  evalTactic (← `(tactic| path_sim $pm))

end TcpLayerSentFrame
