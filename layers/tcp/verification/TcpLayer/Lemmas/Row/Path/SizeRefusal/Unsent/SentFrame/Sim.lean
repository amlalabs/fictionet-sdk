import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.SetPath

/-! # Carrying a map through a `Result` computation

Two runs of the same code, one on a row and one on the row with its path MSS
set, agree step by step: each bound value of the first is the second's value
under a map (`id` when the step reads no row, `setPath pm` when it makes a
row). `path_sim pm` takes one such step; `path_call` closes a call whose
frame lemma is proved and `path_read` a bind of a value a call reads from the
row (each frame file adds its lemma with `macro_rules`); `path_bind` takes a
bind whose map a file names itself. `path_aux` proves a goal as a theorem of
its own, so the kernel checks a long proof in parts.
-/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace TcpLayerSentFrame

section Sim

variable {α α' β β' : Type}

theorem map_ok' (g : α → β) (x : α) : g <$> (ok x : Result α) = ok (g x) := by
  rw [map_eq_pure_bind]; exact bind_tc_ok _ _

theorem ok_sim {g : β' → β} {y : β} {y' : β'} (h : y = g y') :
    (ok y : Result β) = g <$> ok y' := by
  rw [map_ok', h]

theorem bind_same {x : Result α} {f : α → Result β} {f' : α → Result β'} {g : β' → β}
    (hf : ∀ a, f a = g <$> f' a) :
    Aeneas.Std.bind x f = g <$> Aeneas.Std.bind x f' := by
  show x >>= f = g <$> (x >>= f')
  rw [map_bind]; exact congrArg (x >>= ·) (funext hf)

theorem bind_sim {x : Result α} {x' : Result α'} {f : α → Result β} {f' : α' → Result β'}
    {g : β' → β} (h : α' → α) (hx : x = h <$> x') (hf : ∀ a, f (h a) = g <$> f' a) :
    Aeneas.Std.bind x f = g <$> Aeneas.Std.bind x' f' := by
  show x >>= f = g <$> (x' >>= f')
  rw [hx, bind_map_left, map_bind]; exact congrArg (x' >>= ·) (funext hf)

theorem uncurry_sim {γ γ' : Type} {f : α → β → Result γ} {f' : α' → β' → Result γ'} {g : γ' → γ}
    {p : α × β} {p' : α' × β'} (h : f p.1 p.2 = g <$> f' p'.1 p'.2) :
    uncurry f p = g <$> uncurry f' p' := h

theorem uncurry_pair_sim {γ γ' : Type} {f : α → β → Result γ} {f' : α' → β' → Result γ'}
    {g : γ' → γ} {u : α} {v : β} {u' : α'} {v' : β'} (h : f u v = g <$> f' u' v') :
    uncurry f (u, v) = g <$> uncurry f' (u', v') := h

/-- The first component mapped by `h`, the second kept. -/
@[reducible] def mapFst {γ : Type} (h : α' → α) (p : α' × γ) : α × γ := (h p.1, p.2)

theorem same_sim {x x' : Result α} (h : x = x') : x = id <$> x' := by
  rw [h, id_map]

theorem ite_sim {c : Prop} [Decidable c] {a b : Result β} {a' b' : Result β'} {g : β' → β}
    (ha : c → a = g <$> a') (hb : ¬c → b = g <$> b') :
    (if c then a else b) = g <$> (if c then a' else b') := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem bind_eq {x x' : Result α} {f : α → Result β} {f' : α → Result β'} {g : β' → β}
    (hx : x = x') (hf : ∀ a, f a = g <$> f' a) :
    Aeneas.Std.bind x f = g <$> Aeneas.Std.bind x' f' := by
  subst hx; exact bind_same hf

/-- A run that answers `r` gives the mapped run `g r`. -/
theorem ok_of_sim {x : Result β} {x' : Result β'} {g : β' → β} (hx : x = g <$> x')
    {r : β'} (h : x' = ok r) : x = ok (g r) := by
  rw [hx, h, map_ok']

end Sim

/-- Closes a call `F x = setPath pm <$> F y` by its frame lemma; frame files add cases. -/
syntax "path_call" : tactic

macro_rules
  | `(tactic| path_call) => `(tactic| fail "no path frame for this call")

/-- A bind of a value read from the row by a call whose frame lemma is proved
(`F x = F y` when `x` is `y` with the path MSS set); files add cases. -/
syntax "path_read" : tactic

macro_rules
  | `(tactic| path_read) => `(tactic| fail "no read frame for this bind")

/-- A bind whose bound value needs a map not listed in `path_sim`; files add cases. -/
syntax "path_bind " term : tactic

macro_rules
  | `(tactic| path_bind $_) => `(tactic| fail "no map for this bind")

syntax "send_call " term : tactic
syntax "send_read " term : tactic
syntax "send_bind " term : tactic

open Lean Elab Tactic Meta in
/-- One step of two runs that differ only in the row's path MSS, chosen by the
head of the left side: a bind, an `if`, an `ok`, a `match` on a bound tuple,
or a call with a frame lemma. -/
private def runSendFrame (row cold inc : TSyntax `term)
    (read bind call : TSyntax `tactic) : TacticM Unit := do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (_, lhs, _) := tgt.eq? | throwError "path_sim: the goal is not an equation"
  let lhs := lhs.cleanupAnnotations.headBeta
  let fn := lhs.getAppFn
  match fn.constName? with
  | some ``Bind.bind | some ``Aeneas.Std.bind =>
    evalTactic (← `(tactic| first
      | with_reducible_and_instances refine bind_same (fun _ => ?_)
      | refine bind_sim $row ?_ (fun _ => ?_)
      | refine bind_sim $cold ?_ (fun _ => ?_)
      | refine bind_sim (mapFst $row) ?_ (fun _ => ?_)
      | refine bind_sim (mapFst $inc) ?_ (fun _ => ?_)
      | ($bind:tactic)
      | ($read:tactic)
      | refine bind_sim id ?_ (fun _ => ?_)))
  | some ``Aeneas.Std.uncurry =>
    evalTactic (← `(tactic| first | refine uncurry_pair_sim ?_ | refine uncurry_sim ?_))
  | some ``ite => evalTactic (← `(tactic| refine ite_sim (fun _ => ?_) (fun _ => ?_)))
  | some ``Result.ok =>
    evalTactic (← `(tactic| first | with_reducible_and_instances exact ok_sim rfl | exact ok_sim rfl))
  | some c =>
    if ← isMatcher c then
      let info ← getMatcherInfo? c
      let some info := info | throwError "path_sim: no matcher info"
      let args := lhs.getAppArgs
      let discrs := args[info.getFirstDiscrPos:info.getFirstDiscrPos + info.numDiscrs]
      let mut done := false
      for d in discrs do
        let (_, fvs) ← d.collectFVars.run {}
        for fv in fvs.fvarIds do
          let ty ← whnf (← fv.getType)
          if ty.getAppFn.constName? == some ``Prod then
            liftMetaTactic fun g => do
              let gs ← g.cases fv
              return gs.toList.map (·.mvarId)
            done := true
            break
        if done then break
      if done then
        evalTactic (← `(tactic| dsimp only [mapFst]))
      else
        throwError "path_sim: a match on no bound tuple"
    else
      try evalTactic call
      catch _ =>
        try evalTactic (← `(tactic| with_reducible_and_instances exact same_sim rfl))
        catch _ => throwError "path_sim: no step for a call of {c}" 
  | none => throwError "path_sim: no head constant"

open Lean Elab Tactic in
elab "path_sim " pm:term : tactic => do
  runSendFrame (← `(term| setPath $pm)) (← `(term| setCold $pm)) (← `(term| setInc $pm))
    (← `(tactic| path_read)) (← `(tactic| path_bind $pm)) (← `(tactic| path_call))

open Lean Elab Tactic in
elab "send_sim " fields:term : tactic => do
  runSendFrame (← `(term| SendFields.row $fields)) (← `(term| SendFields.cold $fields))
    (← `(term| SendFields.incarnation $fields))
    (← `(tactic| send_read $fields)) (← `(tactic| send_bind $fields))
    (← `(tactic| send_call $fields))

open Lean Meta in
/-- Splits the bound tuple `fv` into all its components. -/
partial def splitTuple (g : MVarId) (fv : FVarId) : MetaM MVarId := do
  let subs ← g.cases fv
  let some s := subs[0]? | throwError "path_split: no case"
  let some snd := s.fields[1]? | throwError "path_split: no second component"
  let more ← s.mvarId.withContext do
    let ty ← whnf (← inferType snd)
    return ty.getAppFn.constName? == some ``Prod
  if more then splitTuple s.mvarId snd.fvarId! else return s.mvarId

open Lean Elab Tactic Meta in
/-- Splits the last bound tuple of the goal into all its components. -/
elab "path_split" : tactic => do
  let g ← getMainGoal
  let fv? ← g.withContext do
    let mut r : Option FVarId := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← whnf d.type
      if ty.getAppFn.constName? == some ``Prod then r := some d.fvarId
    return r
  let some fv := fv? | throwError "path_split: no bound tuple"
  replaceMainGoal [← splitTuple g fv]

open Lean Elab Tactic Meta in
/-- Proves the main goal by `tac` as an auxiliary theorem of its own, so that
the kernel checks that part apart from the rest of the proof. -/
elab "path_aux " tac:tacticSeq : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let pf ← mkFreshExprSyntheticOpaqueMVar ty
    let saved ← getGoals
    setGoals [pf.mvarId!]
    evalTactic tac
    let rest ← getGoals
    unless rest.isEmpty do throwError "path_aux: goals remain"
    setGoals saved
    let v ← instantiateMVars pf
    let es := ShareCommon.shareCommon' #[ty, v]
    let c ← mkAuxTheorem es[0]! es[1]!
    g.assign c
  replaceMainGoal []

end TcpLayerSentFrame
