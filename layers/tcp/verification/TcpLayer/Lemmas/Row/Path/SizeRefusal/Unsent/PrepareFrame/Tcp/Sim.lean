import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Tcp.Rel
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.PrepareFrame.Sim

/-! # Stepping two host runs whose tables differ in one row's path MSS

`rel_sim pm` takes one step of a goal `RelOk R x y`, chosen by the head of
`x`: a bind whose bound values agree (`relOk_bind_same`), are related by a
host lemma (`rel_bind`, which files extend), or are the same up to a map
(`relOk_bind_map`, the map shown by `frame_sim`); an `if`; a `match` on
values both runs read alike; an answer (`rel_close`); or a call related by
a host lemma (`rel_call`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerSentFrame

set_option autoImplicit false

namespace TcpLayerPrepareFrame

/-- A bind whose bound values a host lemma relates; files add cases. -/
syntax "rel_bind " term:max term:max term:max : tactic

macro_rules
  | `(tactic| rel_bind $_ $_ $_) => `(tactic| fail "no relation for this bind")

/-- A call a host lemma relates; files add cases. -/
syntax "rel_call " term:max term:max term:max : tactic

macro_rules
  | `(tactic| rel_call $_ $_ $_) => `(tactic| fail "no relation for this call")

/-- Closes the relation of two answers; files add cases. -/
syntax "rel_close" : tactic

macro_rules
  | `(tactic| rel_close) => `(tactic| fail "no closing step")

open Lean Elab Tactic Meta in
/-- Runs `tac` on the main goal alone and fails unless it closes it. -/
def closeMain (tac : TSyntax `tactic) : TacticM Unit := do
  let g :: rest ← getGoals | throwError "rel_sim: no goals"
  setGoals [g]
  evalTactic tac
  unless (← getGoals).isEmpty do throwError "rel_sim: goal left open"
  setGoals rest

open Lean Elab Tactic Meta in
/-- A bind of two computations the same up to the map `m` on the answer. -/
def relBindMap (pm : TSyntax `term) (m : TSyntax `term) : TacticM Unit := do
  let saved ← saveState
  try
    evalTactic (← `(tactic| refine relOk_bind_map (h := $m) ?_ (fun _ => ?_)))
    closeMain (← `(tactic| repeat frame_sim $pm))
  catch e =>
    saved.restore
    throw e

open Lean Elab Tactic Meta in
/-- A `match` on values both runs read alike: the second run's discriminants
are read as the first run's, generalized and split. A bound tuple is split
into its components. -/
def relMatch (x y : Expr) (info : MatcherInfo) : TacticM Unit := do
  let y := y.cleanupAnnotations.headBeta
  let rest := (← getGoals).drop 1
  let lo := info.getFirstDiscrPos
  let ls := x.getAppArgs[lo:lo + info.numDiscrs].toArray
  -- split bound tuples first
  let tupleFVars ← (← getMainGoal).withContext do
    ls.filterMapM fun d => do
      if d.isFVar then
        let ty ← whnf (← d.fvarId!.getType)
        if ty.getAppFn.constName? == some ``Prod then return some d.fvarId! else return none
      else return none
  if !tupleFVars.isEmpty then
    let mut g ← getMainGoal
    for fv in tupleFVars do
      g ← splitTuple g fv
    setGoals [g]
    evalTactic (← `(tactic| try dsimp only [mapFst, mapSnd, mapMid]))
    setGoals ((← getGoals) ++ rest)
    return
  unless y.getAppFn.constName? == x.getAppFn.constName? do
    throwError "rel_sim: the two runs match differently"
  let mut goal ← getMainGoal
  for i in [0:info.numDiscrs] do
    let g0 := goal
    goal ← g0.withContext do
      let tgt ← instantiateMVars (← g0.getType)
      let tgt := tgt.cleanupAnnotations
      let xa := (tgt.getArg! 3).cleanupAnnotations.headBeta
      let ya := (tgt.getArg! 4).cleanupAnnotations.headBeta
      let d := xa.getArg! (lo + i)
      let d' := ya.getArg! (lo + i)
      if d.isFVar && d == d' then return g0
      unless ← isDefEq d d' do throwError "rel_sim: the discriminants differ"
      -- `∀ v, d = v → goal` with the discriminant of both matches read as `v`
      let ty ← inferType d
      let fn := tgt.getAppFn
      let args := tgt.getAppArgs
      let body ← withLocalDeclD `dsc ty fun v => do
        let xv := mkAppN xa.getAppFn (xa.getAppArgs.set! (lo + i) v)
        let yv := mkAppN ya.getAppFn (ya.getAppArgs.set! (lo + i) v)
        let t := mkAppN fn ((args.set! 3 xv).set! 4 yv)
        let e ← mkEq d v
        mkForallFVars #[v] (← mkArrow e t)
      let g1 ← mkFreshExprSyntheticOpaqueMVar body
      g0.assign (mkApp2 g1 d (← mkEqRefl d))
      let (_, g2) ← g1.mvarId!.introNP 2
      return g2
  let tgt ← instantiateMVars (← goal.getType)
  let x' := (tgt.getAppArgs[3]!).cleanupAnnotations.headBeta
  let ds := x'.getAppArgs[lo:lo + info.numDiscrs].toArray
  let mut goals : List MVarId := [goal]
  for d in ds do
    unless d.isFVar do continue
    let mut next : List MVarId := []
    for g1 in goals do
      let found ← g1.withContext do
        let subs ← g1.cases d.fvarId!
        return subs.toList.map (·.mvarId)
      next := next ++ found
    goals := next
  setGoals goals
  evalTactic (← `(tactic| all_goals (try dsimp only [mapFst, mapSnd, mapMid])))
  setGoals ((← getGoals) ++ rest)

open Lean Elab Tactic Meta in
/-- One step of two host runs whose tables differ in the path MSS of one row. -/
elab "rel_sim " mm:term:max ix:term:max pm:term:max : tactic => do
  let tgt ← instantiateMVars (← getMainTarget)
  let tgt := tgt.cleanupAnnotations
  unless tgt.isAppOfArity ``RelOk 5 do throwError "rel_sim: not a `RelOk` goal"
  let x := (tgt.getArg! 3).cleanupAnnotations.headBeta
  let y := tgt.getArg! 4
  if x.isLet || x.isAppOf ``letFun then
    evalTactic (← `(tactic| dsimp only))
    return
  match x.getAppFn.constName? with
  | some ``Bind.bind | some ``Aeneas.Std.bind =>
    let tries : List (TacticM Unit) := [
      evalTactic (← `(tactic| with_reducible_and_instances refine relOk_bind_same' (fun _ _ => ?_))),
      evalTactic (← `(tactic| rel_bind $mm $ix $pm)),
      relBindMap pm (← `(term| setPath $pm)),
      relBindMap pm (← `(term| mapFst (setPath $pm))),
      relBindMap pm (← `(term| mapSnd (setPath $pm))),
      relBindMap pm (← `(term| mapMid (setPath $pm))),
      relBindMap pm (← `(term| id)),
      evalTactic (← `(tactic| refine relOk_bind_eq' (by rfl) (fun _ _ => ?_)))]
    let mut done := false
    for t in tries do
      let saved ← saveState
      try
        t
        done := true
        break
      catch _ => saved.restore
    unless done do throwError "rel_sim: no step for this bind"
  | some ``ite => evalTactic (← `(tactic| refine relOk_ite (fun _ => ?_) (fun _ => ?_)))
  | some ``Aeneas.Std.uncurry =>
    -- a bound tuple: split it, then read both runs' components
    let p := x.appArg!
    if p.isFVar then
      let ty ← whnf (← (← getMainGoal).withContext (p.fvarId!.getType))
      if ty.getAppFn.constName? == some ``Prod then
        let rest := (← getGoals).drop 1
        let g ← splitTuple (← getMainGoal) p.fvarId!
        setGoals (g :: rest)
    evalTactic (← `(tactic| dsimp only [Aeneas.Std.uncurry, mapFst, mapSnd, mapMid]))
  | some ``Result.ok => evalTactic (← `(tactic| (refine relOk_ok ?_); rel_close))
  | some c =>
    if ← isMatcher c then
      let some info ← getMatcherInfo? c | throwError "rel_sim: no matcher info"
      -- a match on constructors on both sides reduces
      let before ← getMainGoal
      let reduced ← try
          evalTactic (← `(tactic| dsimp only))
          pure ((← getGoals).head? != some before)
        catch _ => pure false
      unless reduced do relMatch x y info
    else
      evalTactic (← `(tactic| rel_call $mm $ix $pm))
  | none => throwError "rel_sim: no head constant"

open Lean Elab Tactic in
/-- `rel_sim pm` on every goal, again and again, until no goal moves. -/
elab "rel_run " mm:term:max ix:term:max pm:term:max : tactic => do
  repeat
    let before ← getGoals
    evalTactic (← `(tactic| all_goals (try rel_sim $mm $ix $pm)))
    if (← getGoals) == before then break

theorem usize_add_ok {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem usize_succ_ok {x z : Usize} (h : x + 1#usize = ok z) : z.val = x.val + 1 :=
  usize_add_ok h

open Lean Elab Tactic Meta in
/-- Adds `z.val = x.val + y.val` for every hypothesis `x + y = ok z` on
`Usize`, then closes the goal by `omega`. -/
elab "usize_omega" : tactic => do
  let g ← getMainGoal
  let mut g := g
  let hyps ← g.withContext do
    let mut out := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if let some (_, l, _) := ty.eq? then
        if l.isAppOf ``HAdd.hAdd then out := out.push d.fvarId
    return out
  for h in hyps do
    try
      let pf ← g.withContext (do
        try mkAppM ``usize_succ_ok #[mkFVar h] catch _ => mkAppM ``usize_add_ok #[mkFVar h])
      let ty ← g.withContext (inferType pf)
      let (_, g') ← (← g.assert `hadd ty pf).intro1P
      g := g'
    catch _ => pure ()
  replaceMainGoal [g]
  evalTactic (← `(tactic| (try simp only [UScalar.lt_equiv, UScalar.le_equiv, gt_iff_lt, ge_iff_le] at *); omega))

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Two hosts alike but for their tables, which differ as `RowsPath`. -/
def HostPath (at_ : Usize) (pm : U64) (s s' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) : Prop :=
  s' = { s with rows := s'.rows } ∧ RowsPath mem at_ pm s.rows s'.rows

/-- An answer and a host: the same answer, the hosts as `HostPath`. -/
def PairR {α : Type} (at_ : Usize) (pm : U64) (p p' : α × fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) : Prop :=
  p'.1 = p.1 ∧ HostPath mem at_ pm p.2 p'.2

/-- A host and an answer: the hosts as `HostPath`, the same answer. -/
def PairR' {α : Type} (at_ : Usize) (pm : U64) (p p' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow × α) : Prop :=
  p'.2 = p.2 ∧ HostPath mem at_ pm p.1 p'.1

theorem hostPath_of {at_ : Usize} {pm : U64} {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {t' : Rw}
    (h : RowsPath mem at_ pm s.rows t') : HostPath mem at_ pm s { s with rows := t' } := ⟨rfl, h⟩

/-- A bind of `row_mut` on the two tables, by its three cases (`rowMut_cases`). -/
theorem relOk_rowMut {β β' : Type} {R : β → β' → Prop}
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {at_ : Usize} {pm : U64} {t t' : Rw} (h : RowsPath mem at_ pm t t') (j : Usize)
    {f : Option (conn.Conn Bf Rn) × (Option (conn.Conn Bf Rn) → Rw) → Result β}
    {g : Option (conn.Conn Bf Rn) × (Option (conn.Conn Bf Rn) → Rw) → Result β'}
    (hnone : ∀ back back', RowsPath mem at_ pm (back none) (back' none) →
      RelOk R (f (none, back)) (g (none, back')))
    (hat : ∀ r back back', (∀ x, RowsPath mem at_ pm (back (some x)) (back' (some (setPath pm x)))) →
      RelOk R (f (some r, back)) (g (some (setPath pm r), back')))
    (hother : ∀ r back back', (∀ x, RowsPath mem at_ pm (back (some x)) (back' (some x))) →
      RelOk R (f (some r, back)) (g (some r, back'))) :
    RelOk R (Aeneas.Std.bind (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t j) f)
      (Aeneas.Std.bind (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t' j) g) := by
  refine relOk_bind_rel (rowMut_cases mem lawful h j) ?_
  rintro ⟨o, back⟩ ⟨o', back'⟩ ⟨hn, hs⟩
  dsimp only at hn hs
  cases o with
  | none =>
    obtain ⟨rfl, hr⟩ := hn rfl
    exact hnone back back' hr
  | some r =>
    rcases hs r rfl with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
    · exact hat r back back' hr
    · exact hother r back back' hr

open Lean Elab Tactic Meta in
/-- Closes a `RowsPath` goal by a hypothesis, applied to one argument if it
is a statement about every row. -/
elab "rows_close" : tactic => do
  let g ← getMainGoal
  let found ← g.withContext do
    let tgt ← g.getType
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      for k in [0, 1] do
        let saved ← saveState
        try
          let ty ← instantiateMVars d.type
          let (mvs, _, body) ← forallMetaTelescopeReducing ty (some k)
          if mvs.size == k then
            if ← isDefEq body tgt then
              if ← mvs.allM (fun m => m.mvarId!.isAssigned) then
                g.assign (mkAppN d.toExpr mvs)
                return true
          saved.restore
        catch _ => saved.restore
    return false
  unless found do throwError "rows_close: no hypothesis closes the goal"
  replaceMainGoal []

macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_rowMut (at_ := $ix) (pm := $pm) $mm ‹_› ?_ _ (fun _ _ _ => ?_) (fun _ _ _ _ => ?_) (fun _ _ _ _ => ?_)); rows_close))

/-- A table and an answer: the tables as `RowsPath`, the same answer. -/
def RowsFst {α : Type} (at_ : Usize) (pm : U64) (p p' : Rw × α) : Prop :=
  RowsPath mem at_ pm p.1 p'.1 ∧ p'.2 = p.2

theorem relOk_bind_rowsFst {α β β' : Type} {at_ : Usize} {pm : U64} {R : β → β' → Prop}
    {x y : Result (Rw × α)} {f : Rw × α → Result β} {g : Rw × α → Result β'}
    (hx : RelOk (RowsFst mem at_ pm) x y)
    (hf : ∀ t t' a, RowsPath mem at_ pm t t' → RelOk R (f (t, a)) (g (t', a))) :
    RelOk R (Aeneas.Std.bind x f) (Aeneas.Std.bind y g) := by
  refine relOk_bind_rel hx ?_
  rintro ⟨t, a⟩ ⟨t', a'⟩ ⟨hr, ha⟩
  dsimp only at hr ha
  subst a'
  exact hf t t' a hr

/-- A bind of a table and an answer, the tables related, shown by `rel_run`. -/
macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_rowsFst (at_ := $ix) (pm := $pm) $mm ?_ (fun _ _ _ _ => ?_));
       focus (rel_run $mm $ix $pm; done)))

/-- A bind of the two tables' counts, equal by `RowsPath.count`. -/
macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_eq' (RowsPath.count (mem := $mm) (at_ := $ix) (pm := $pm) ?_) (fun _ _ => ?_));
       rows_close))

/-- A bind of a table, the tables related, shown by `rel_run`. -/
macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_rel (Q := RowsPath $mm $ix $pm) ?_ (fun _ _ _ => ?_));
       focus (rel_run $mm $ix $pm; done)))

macro_rules
  | `(tactic| rel_close) => `(tactic| rows_close)



macro_rules
  | `(tactic| rel_close) => `(tactic| ((refine ⟨?_, rfl⟩); rows_close))

macro_rules
  | `(tactic| rel_close) => `(tactic| ((refine ⟨rfl, ?_⟩); rows_close))

macro_rules
  | `(tactic| rel_close) => `(tactic| ((refine ⟨rfl, rfl, ?_⟩); rows_close))

theorem relOk_bind_pairR {α β β' : Type} {at_ : Usize} {pm : U64} {R : β → β' → Prop}
    {x y : Result (α × fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)}
    {f : α × fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → Result β}
    {g : α × fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → Result β'}
    (hx : RelOk (PairR mem at_ pm) x y)
    (hf : ∀ a s1 t1, RowsPath mem at_ pm s1.rows t1 → RelOk R (f (a, s1)) (g (a, { s1 with rows := t1 }))) :
    RelOk R (Aeneas.Std.bind x f) (Aeneas.Std.bind y g) := by
  refine relOk_bind_rel hx ?_
  rintro ⟨a, s1⟩ ⟨a', s1'⟩ ⟨ha, hs, hr⟩
  dsimp only at ha hs hr
  subst a'
  have e := hf a s1 s1'.rows hr
  rwa [← hs] at e

theorem relOk_bind_pairR' {α β β' : Type} {at_ : Usize} {pm : U64} {R : β → β' → Prop}
    {x y : Result (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow × α)}
    {f : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow × α → Result β}
    {g : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow × α → Result β'}
    (hx : RelOk (PairR' mem at_ pm) x y)
    (hf : ∀ a s1 t1, RowsPath mem at_ pm s1.rows t1 → RelOk R (f (s1, a)) (g ({ s1 with rows := t1 }, a))) :
    RelOk R (Aeneas.Std.bind x f) (Aeneas.Std.bind y g) := by
  refine relOk_bind_rel hx ?_
  rintro ⟨s1, a⟩ ⟨s1', a'⟩ ⟨ha, hs, hr⟩
  dsimp only at ha hs hr
  subst a'
  have e := hf a s1 s1'.rows hr
  rwa [← hs] at e

theorem relOk_bind_host {β β' : Type} {at_ : Usize} {pm : U64} {R : β → β' → Prop}
    {x y : Result (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)}
    {f : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → Result β}
    {g : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → Result β'}
    (hx : RelOk (HostPath mem at_ pm) x y)
    (hf : ∀ s1 t1, RowsPath mem at_ pm s1.rows t1 → RelOk R (f s1) (g { s1 with rows := t1 })) :
    RelOk R (Aeneas.Std.bind x f) (Aeneas.Std.bind y g) := by
  refine relOk_bind_rel hx ?_
  rintro s1 s1' ⟨hs, hr⟩
  have e := hf s1 s1'.rows hr
  rwa [← hs] at e

/-- A bind of a host, the hosts related, shown by `rel_run`. -/
macro_rules
  | `(tactic| rel_bind $mm $ix $pm) => `(tactic|
      ((refine relOk_bind_host (at_ := $ix) (pm := $pm) $mm ?_ (fun _ _ _ => ?_));
       focus (rel_run $mm $ix $pm; done)))

end TcpLayerPrepareFrame
