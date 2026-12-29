import TcpWork.Explore.Shrinks

/-! # `explore_work h`, `explore_keep h`: every path of a twin's run

From `h : (t).run = ok (out, c)` the walk takes the run apart, path by
path: a bind into its two parts (`c = c₁ + c₂`), an `if` or a `match` of
the rest of the run into its branches, `pure` into its value (`c = 0`), a
lifted action into what it answered (`c = 0`), a callback into what it
answered (`c = 1`), a step into `c = 1`. A call of another twin is read by
that twin's lemmas: its `keeps` (what it does to the tables' sizes, a
`Grows`, or a `Shrinks`: no table grown) and its bound (`work`, `bounded`,
or a loop's `_rounds_le`; a `work` bound's sizes are the walk's `Params`
and its premises are proved by `omega` from what the walk knows).

A part of a bind that branches (an `if`, a `match`, or a block of its own)
is walked on its own, once: the walk proves of its run a bound (the sum of
the bounds of the calls in it, one a step and a callback) and the sizes of
the tables of the rows it gives against the `Base` row (the growth of the
calls walked before it and in it), and the rest of the run reads only that.
So the walk takes each branch of the text once.

Each path ends with the goal, proved by `omega`. -/

open Lean Meta Elab Tactic
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted.Explore

/-- What the calls walked so far may have grown each table by. -/
structure KVec where
  e : Nat := 0
  s : Nat := 0
  f : Nat := 0

instance : Add KVec := ⟨fun a b => ⟨a.e + b.e, a.s + b.s, a.f + b.f⟩⟩

/-- `C.run t = ok (v, c)`: `(t, v, c)`. -/
def runEq? (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let ty ← instantiateMVars ty
  let some (_, lhs, rhs) := ty.eq? | return none
  unless lhs.isAppOfArity ``Counted.C.run 2 do return none
  unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do return none
  let p := rhs.getArg! 1
  unless p.isAppOfArity ``Prod.mk 4 do return none
  return some (lhs.getArg! 1, p.getArg! 2, p.getArg! 3)

inductive Kind where
  | bind | branch | pure | lift | storage | tick | copy | letE
  | call (n : Name)
  | other

def liftNames : List Name :=
  [``Counted.lift, ``MonadLift.monadLift, ``MonadLiftT.monadLift, ``liftM]

def kindOf (t : Expr) : MetaM Kind := do
  let t := t.headBeta
  if t.isAppOfArity ``Counted.C.bind 4 || t.isAppOfArity ``Bind.bind 6 then return .bind
  if t.isAppOfArity ``ite 5 || t.isAppOfArity ``dite 5 then return .branch
  if t.isLet then return .letE
  if (isMatcherAppCore? (← getEnv) t).isSome then return .branch
  match t.getAppFn with
  | .const n _ =>
    if n == ``Pure.pure || n == ``Counted.C.pure then return .pure
    if liftNames.contains n then return .lift
    if n == ``Counted.storage then return .storage
    if n == ``Counted.tick then return .tick
    if n == ``Counted.copy_from_slice then return .copy
    return .call n
  | _ => return .other

/-- An `if` of two `pure`s choosing a count (`Usize`): split in place, so
the rest of the run knows the count. -/
def isCountIte (t v : Expr) : MetaM Bool := do
  let t := t.headBeta
  unless t.isAppOfArity ``ite 5 do return false
  let isPure (e : Expr) : Bool :=
    let e := e.headBeta
    e.isAppOfArity ``Counted.C.pure 2 || e.isAppOfArity ``Pure.pure 4
  unless isPure (t.getArg! 3) && isPure (t.getArg! 4) do return false
  let vty ← whnfR (← inferType v)
  return vty.isAppOfArity ``Aeneas.Std.UScalar 1 &&
    (vty.getArg! 0).isConstOf ``Aeneas.Std.UScalarTy.Usize

/-- A fresh name a tactic can refer to. -/
def fresh (p : String) : MetaM Name := do
  let id ← mkFreshId
  return Name.mkSimple (p ++ (id.toString.replace "." "_"))

def runTac (g : MVarId) (tac : TSyntax `tactic) : TacticM (List MVarId) := do
  setGoals [g]
  evalTactic tac
  getGoals

/-- The bound lemmas of a twin, in the order they are tried. -/
def boundLemmas (n : Name) : MetaM (List Name) := do
  let env ← getEnv
  return [n ++ `work, n ++ `bounded, n.appendAfter "_rounds_le"].filter env.contains

def isTwin (n : Name) : MetaM Bool := do
  return !(← boundLemmas n).isEmpty || (← getEnv).contains (n ++ `keeps)

/-- Unfold the sizes' predicates and every `f.cost` (to its numeral). -/
def unfoldFacts (e : Expr) : MetaM Expr :=
  deltaExpand e fun n =>
    n == ``fictionet_layer_tcp.Counted.Grows || n == ``fictionet_layer_tcp.Counted.Shrinks ||
      n == ``fictionet_layer_tcp.Counted.RunsGrows ||
      n == ``fictionet_layer_tcp.Counted.FlightGrows ||
      (match n with | .str _ "cost" => true | _ => false)

/-- Projections as applications of their functions (`x.2.1` is written both
ways by the steps of a walk; `omega` reads the two as different atoms). -/
def projApps (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    match e with
    | .proj s i b =>
      let fields := getStructureFields (← getEnv) s
      match fields[i]? with
      | some f =>
        try return .done (← mkAppM (s ++ f) #[b]) catch _ => return .done e
      | none => return .done e
    | _ => return .done e)

def dsimpType (e : Expr) : MetaM Expr := do
  let ctx ← Simp.mkContext (config := { }) (simpTheorems := #[])
    (congrTheorems := ← getSimpCongrTheorems)
  projApps (← Meta.dsimp e ctx).1

/-- A conjunction's parts, with their proofs. -/
partial def splitAnd (pf ty : Expr) : MetaM (List (Expr × Expr)) := do
  if ty.isAppOfArity ``And 2 then
    let a := ty.getArg! 0
    let b := ty.getArg! 1
    let l ← splitAnd (mkApp3 (mkConst ``And.left) a b pf) a
    let r ← splitAnd (mkApp3 (mkConst ``And.right) a b pf) b
    return l ++ r
  else return [(pf, ty)]

/-- Add the parts of the fact `pf : ty` to the goal, unfolded and simplified. -/
def addFact (g : MVarId) (pf ty : Expr) : MetaM MVarId := g.withContext do
  let ty ← unfoldFacts (← instantiateMVars ty)
  let mut g := g
  for (p, t) in ← splitAnd pf ty do
    let t ← dsimpType t
    let n ← fresh "k"
    let g' ← g.assert n t p
    let (_, g'') ← g'.intro1P
    g := g''
  return g

/-- Is the type a fact `omega` reads (a comparison of naturals, or a
connective of them)? -/
partial def isArith (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 then
    return (← isArith (ty.getArg! 0)) && (← isArith (ty.getArg! 1))
  if ty.isAppOfArity ``Not 1 then return ← isArith (ty.getArg! 0)
  if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 then
    return (ty.getArg! 0).isConstOf ``Nat
  if ty.isAppOfArity ``Eq 3 then return (ty.getArg! 0).isConstOf ``Nat
  return false

/-- A comparison of machine integers (what `scalar_tac` reads beyond `omega`). -/
partial def isScalarCmp (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 then
    return (← isScalarCmp (ty.getArg! 0)) || (← isScalarCmp (ty.getArg! 1))
  if ty.isAppOfArity ``Not 1 then return ← isScalarCmp (ty.getArg! 0)
  if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``Eq 3 then
    let α ← whnfR (ty.getArg! 0)
    return α.isAppOf ``Aeneas.Std.UScalar || α.isAppOf ``Aeneas.Std.IScalar
  if ty.isAppOfArity ``GE.ge 4 || ty.isAppOfArity ``GT.gt 4 then
    let α ← whnfR (ty.getArg! 0)
    return α.isAppOf ``Aeneas.Std.UScalar || α.isAppOf ``Aeneas.Std.IScalar
  return false

/-- Simplify the arithmetic hypotheses and the goal (projections of the
records the run built), then `omega` (or `scalar_tac`, which also reads the
machine integers' literals and bounds). -/
def omegaGoal (g0 : MVarId) : TacticM Bool := do
  -- On failure the goal is left as it was: the steps below assign `g0` (to
  -- its simplified, cleared copy), and a caller keeps `g0` as a goal left.
  let s ← saveState
  let ok ← omegaGoalCore g0
  unless ok do s.restore
  return ok
where omegaGoalCore (g : MVarId) : TacticM Bool := do
  let g ← g.withContext do
    let mut g := g
    let mut keep : Array (FVarId × Expr) := #[]
    let mut drop := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if ← isArith d.type then
        let t ← dsimpType (← unfoldFacts (← instantiateMVars d.type))
        g ← g.replaceLocalDeclDefEq d.fvarId t
        keep := keep.push (d.fvarId, t)
      else if ← isScalarCmp d.type then
        keep := keep.push (d.fvarId, ← instantiateMVars d.type)
      else if ← isProp d.type then
        drop := drop.push d.fvarId
    let tgt ← dsimpType (← unfoldFacts (← instantiateMVars (← g.getType)))
    let g' ← g.replaceTargetDefEq tgt
    -- Only the facts that share a variable with the goal, through each
    -- other: the walk's other facts (the steps of the other calls) are many,
    -- and `omega` would read them all.
    let mut seen : Std.HashSet FVarId := {}
    for f in (collectFVars {} tgt).fvarIds do seen := seen.insert f
    let mut used : Std.HashSet FVarId := {}
    let mut changed := true
    while changed do
      changed := false
      for (f, t) in keep do
        if used.contains f then continue
        let fs := (collectFVars {} t).fvarIds
        if fs.any seen.contains then
          used := used.insert f
          for x in fs do seen := seen.insert x
          changed := true
    for (f, _) in keep do
      unless used.contains f do drop := drop.push f
    -- Only the arithmetic: the runs and the twins' texts are large, and
    -- `scalar_tac` would simplify each of them.
    g'.tryClearMany drop
  try
    let gs ← runTac g (← `(tactic| omega))
    if gs.isEmpty then return true
  catch _ => pure ()
  -- `scalar_tac` only where a machine integer's literal or comparison is
  -- left: it simplifies every fact first.
  let scalar ← g.withContext do
    let lits (e : Expr) : Bool := (e.find? fun x =>
      x.isAppOfArity ``Aeneas.Std.UScalar.val 2 && !(x.getArg! 1).hasFVar).isSome
    let mut any := lits (← instantiateMVars (← g.getType))
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if lits t || (← isScalarCmp t) then any := true
    return any
  unless scalar do return false
  try
    let gs ← runTac g (← `(tactic| scalar_tac))
    return gs.isEmpty
  catch _ => return false

/-- The sizes and the row the walk bounds against. -/
def paramsOf : MetaM (Option (Array Expr)) := do
  for d in (← getLCtx) do
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``fictionet_layer_tcp.Counted.Params 4 then return some ty.getAppArgs
  return none

def baseOf : MetaM (Option (Expr × Bool)) := do
  for d in (← getLCtx) do
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``fictionet_layer_tcp.Counted.Base 3 then return some (ty.getArg! 2, false)
    if ty.isAppOfArity ``fictionet_layer_tcp.Counted.BaseRuns 2 then return some (ty.getArg! 1, true)
  return none

/-- A run table's field of a row, by the projection that reads it. -/
def runsField? (e : Expr) : Option Char :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const n _ =>
    if n == ``fictionet_layer_tcp.conn.Conn.early then some 'e'
    else if n == ``fictionet_layer_tcp.conn.Conn.sacked then some 's'
    else none
  | .proj ``fictionet_layer_tcp.conn.Conn i _ =>
    -- `sacked` is the fifteenth field, `early` the nineteenth (the last)
    if i == 18 then some 'e' else if i == 14 then some 's' else none
  | _ => none

/-- The field of a row that the table `e` is, or that the walk knows `e` to have come from: a fact bounds the length of
`e` by that of such a field. -/
partial def runsFieldFrom? (e : Expr) : MetaM (Option Char) := do
  if let some field := runsField? e then return some field
  unless e.isFVar do return none
  let tableOf? (len : Expr) : Option Expr := do
    guard (len.isAppOfArity ``Aeneas.Std.UScalar.val 2)
    let field := len.getArg! 1
    guard (field.isAppOfArity ``fictionet_layer_tcp.assemble.Runs.len 2)
    return field.getArg! 1
  for d in (← getLCtx) do
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``LE.le 4 && tableOf? (ty.getArg! 2) == some e do continue
    let bound := ty.getArg! 3
    unless bound.isAppOfArity ``HAdd.hAdd 6 do continue
    let some table := tableOf? (bound.getArg! 4) | continue
    if let some field ← runsFieldFrom? table then return some field
  return none

/-- The growth a call's `keeps` lemma states, by the arguments of the call. -/
def deltaOf (n : Name) (args : Array Expr) : MetaM KVec := do
  unless (← getEnv).contains (n ++ `keeps) do return {}
  let c ← mkConstWithFreshMVarLevels (n ++ `keeps)
  let (_, _, ty) ← forallMetaTelescope (← inferType c)
  let ty ← instantiateMVars ty
  let num (e : Expr) : MetaM Nat := do
    let some k ← evalNat (← instantiateMVars e) | throwError "explore: {n}.keeps: not a numeral"
    return k
  if ty.isAppOfArity ``fictionet_layer_tcp.Counted.Grows 5 then
    return { e := ← num (ty.getArg! 2), s := ← num (ty.getArg! 3), f := ← num (ty.getArg! 4) }
  if ty.isAppOfArity ``fictionet_layer_tcp.Counted.Grows 7 then
    return { e := ← num (ty.getArg! 4), s := ← num (ty.getArg! 5), f := ← num (ty.getArg! 6) }
  -- A `Shrinks` grows no table.
  if ty.isAppOfArity ``fictionet_layer_tcp.Counted.Shrinks 4 then return {}
  if ty.isAppOfArity ``fictionet_layer_tcp.Counted.RunsGrows 4 then
    let k ← num (ty.getArg! 3)
    let fields ← args.filterMapM runsFieldFrom?
    if fields.contains 'e' && !fields.contains 's' then return { e := k }
    if fields.contains 's' && !fields.contains 'e' then return { s := k }
    -- A table that is not a row's: the walk's base is a table, its growth `e`.
    return { e := k }
  if ty.isAppOfArity ``fictionet_layer_tcp.Counted.FlightGrows 4 then
    return { f := ← num (ty.getArg! 3) }
  return {}

/-- A bound's sizes as the walk's: a run table's `len` as `NE` (the early
runs), `NS` (the scoreboard) or `NE + NS` (a table the bound does not name),
a flight table's as `NF`, a slice's length as `L`. -/
def projectSizes (K : Expr) (ps : Array Expr) : MetaM Expr := do
  let K ← dsimpType (← unfoldFacts K)
  Meta.transform K (pre := fun e => do
    if e.isAppOfArity ``Aeneas.Std.UScalar.val 2 then
      let x := e.getArg! 1
      if x.isAppOfArity ``fictionet_layer_tcp.assemble.Runs.len 2 then
        let r := x.getArg! 1
        if r.isAppOfArity ``fictionet_layer_tcp.conn.Conn.early 3 then return .done ps[0]!
        if r.isAppOfArity ``fictionet_layer_tcp.conn.Conn.sacked 3 then return .done ps[1]!
        return .done (← mkAppM ``HAdd.hAdd #[ps[0]!, ps[1]!])
      if x.isAppOfArity ``fictionet_layer_tcp.flight.Flight.len 2 then return .done ps[2]!
    if e.isAppOfArity ``Aeneas.Std.Slice.length 2 then return .done ps[3]!
    if e.isAppOfArity ``List.length 2 && (e.getArg! 1).isAppOfArity ``Subtype.val 3 then
      return .done ps[3]!
    return .continue)

/-- The bound of the call `n args`, at the walk's sizes. -/
def callCost (n : Name) (args : Array Expr) : MetaM Expr := do
  let some ps ← paramsOf | throwError "explore: no Params"
  for lem in ← boundLemmas n do
    let s ← saveState
    let c ← mkConstWithFreshMVarLevels lem
    let (ms, _, ty) ← forallMetaTelescope (← inferType c)
    unless ty.isAppOfArity ``Counted.Bounded 3 do s.restore; continue
    unless ← isDefEq (ty.getArg! 1) (mkAppN (← mkConstWithFreshMVarLevels n) args) do
      s.restore; continue
    let mut pi := 0
    for m in ms do
      if ← m.mvarId!.isAssigned then continue
      let mty ← instantiateMVars (← inferType m)
      if mty.isConstOf ``Nat && pi < ps.size then
        m.mvarId!.assign ps[pi]!
        pi := pi + 1
    let K ← instantiateMVars (ty.getArg! 2)
    if K.hasExprMVar then s.restore; continue
    return ← projectSizes K ps
  throwError "explore: no bound of {n} at the walk's sizes"

/-- The steps, callbacks and calls in a part: its bound, and the growth of
its calls. The binders it goes under are opened as locals, so each call's
bound can read its arguments; the sizes it reads are then the walk's. -/
partial def scan (withCost : Bool) (e : Expr) : StateT (Expr × KVec) MetaM Unit := do
  let add (k : Expr) : StateT (Expr × KVec) MetaM Unit := do
    let (s, d) ← get
    set ((← mkAppM ``HAdd.hAdd #[s, k]), d)
  match e with
  | .lam n ty b bi =>
    withLocalDecl n bi ty fun x => scan withCost (b.instantiate1 x)
  | .letE n ty v b _ => do
    scan withCost v
    withLetDecl n ty v fun x => scan withCost (b.instantiate1 x)
  | .mdata _ b => scan withCost b
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const n _ =>
      if n == ``Counted.tick || n == ``Counted.storage then add (mkNatLit 1); return
      if liftNames.contains n then return
      if n == ``Counted.copy_from_slice || n == ``Counted.fill then
        throwError "explore: a copy inside a part"
      if ← isTwin n then
        if withCost then add (← callCost n args)
        let δ ← deltaOf n args
        modify fun (s, d) => (s, d + δ)
        return
      for a in args do scan withCost a
    | _ =>
      scan withCost fn
      for a in args do scan withCost a
  | .const n _ =>
    if n == ``Counted.tick || n == ``Counted.storage then add (mkNatLit 1); return
    -- A twin with no arguments (a constant): the walk reads it as a call.
    if ← isTwin n then
      if withCost then add (← callCost n #[])
      let δ ← deltaOf n #[]
      modify fun (s, d) => (s, d + δ)
  | _ => return

def natLe (a b : Expr) : MetaM Expr := mkAppM ``LE.le #[a, b]
def natAdd (a : Expr) (k : Nat) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, mkNatLit k]

def lenOf (runs : Expr) (isFlight : Bool) : MetaM Expr := do
  let l ← if isFlight then mkAppM ``fictionet_layer_tcp.flight.Flight.len #[runs]
    else mkAppM ``fictionet_layer_tcp.assemble.Runs.len #[runs]
  mkAppM ``Aeneas.Std.UScalar.val #[l]

def rowLen (row : Expr) (field : Name) : MetaM Expr := do
  let t ← mkAppM field #[row]
  lenOf t (field == ``fictionet_layer_tcp.conn.Conn.flight)

/-- The sizes of the tables `v` carries, against the base row's grown by `k`
(or the base table's, grown by `k.e`). -/
partial def sizeFacts (v vty self : Expr) (k : KVec) (runsBase : Bool) : MetaM (List Expr) := do
  let vty ← whnfR (← instantiateMVars vty)
  if runsBase then
    if vty.isAppOfArity ``Prod 2 then
      let a ← sizeFacts (← mkAppM ``Prod.fst #[v]) (vty.getArg! 0) self k runsBase
      let b ← sizeFacts (← mkAppM ``Prod.snd #[v]) (vty.getArg! 1) self k runsBase
      return a ++ b
    if vty.isAppOf ``fictionet_layer_tcp.assemble.Runs then
      return [← natLe (← lenOf v false) (← natAdd (← lenOf self false) k.e)]
    return []
  if vty.isAppOf ``fictionet_layer_tcp.conn.Conn then
    let mut out := []
    for (f, d) in [(``fictionet_layer_tcp.conn.Conn.early, k.e),
        (``fictionet_layer_tcp.conn.Conn.sacked, k.s), (``fictionet_layer_tcp.conn.Conn.flight, k.f)] do
      out := out ++ [← natLe (← rowLen v f) (← natAdd (← rowLen self f) d)]
    return out
  if vty.isAppOfArity ``Prod 2 then
    let a ← sizeFacts (← mkAppM ``Prod.fst #[v]) (vty.getArg! 0) self k false
    let b ← sizeFacts (← mkAppM ``Prod.snd #[v]) (vty.getArg! 1) self k false
    return a ++ b
  if vty.isAppOf ``fictionet_layer_tcp.assemble.Runs then
    let l ← lenOf v false
    let e ← natLe l (← natAdd (← rowLen self ``fictionet_layer_tcp.conn.Conn.early) k.e)
    let s ← natLe l (← natAdd (← rowLen self ``fictionet_layer_tcp.conn.Conn.sacked) k.s)
    return [mkOr e s]
  if vty.isAppOf ``fictionet_layer_tcp.flight.Flight then
    return [← natLe (← lenOf v true) (← natAdd (← rowLen self ``fictionet_layer_tcp.conn.Conn.flight) k.f)]
  return []

def mkConj : List Expr → Expr
  | [] => mkConst ``True
  | [p] => p
  | p :: ps => mkAnd p (mkConj ps)

/-- Prove the premises of a lemma's instance by `omega`. -/
def provePremises (ms : Array Expr) : TacticM Bool := do
  for m in ms do
    if ← m.mvarId!.isAssigned then continue
    let ok ← omegaGoal m.mvarId!
    unless ok do return false
  return true

/-- Instantiate `lem` with its last premise the run `h`. -/
def instRun (lem : Name) (h : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let c ← mkConstWithFreshMVarLevels lem
  let (ms, _, _) ← forallMetaTelescope (← inferType c)
  let some last := ms.back? | return none
  unless ← isDefEq (← inferType last) (← inferType h) do return none
  last.mvarId!.assign h
  return some (mkAppN c ms, ms)

/-- The bound of the called twin `n` on its run `h`, at the walk's sizes, its
premises proved by `omega`. -/
def costFact (g : MVarId) (h : FVarId) (t : Expr) (n : Name) : TacticM MVarId := g.withContext do
  let some ps ← paramsOf | throwError "explore: no Params"
  for lem in ← boundLemmas n do
    let s ← saveState
    let c ← mkConstWithFreshMVarLevels lem
    let (ms, _, ty) ← forallMetaTelescope (← inferType c)
    unless ty.isAppOfArity ``Counted.Bounded 3 do s.restore; continue
    unless ← isDefEq (ty.getArg! 1) t do s.restore; continue
    let mut pi := 0
    let mut props := #[]
    let mut bad := false
    for m in ms do
      if ← m.mvarId!.isAssigned then continue
      let mty ← instantiateMVars (← inferType m)
      if mty.isConstOf ``Nat && pi < ps.size then
        m.mvarId!.assign ps[pi]!
        pi := pi + 1
      else if ← isProp mty then props := props.push m
      else bad := true
    if bad then s.restore; continue
    if ← provePremises props then
      let bnd ← instantiateMVars (mkAppN c ms)
      let pf ← mkAppM ``Counted.Bounded.run_le #[bnd, mkFVar h]
      return ← addFact g pf (← inferType pf)
    s.restore
  throwError "explore: no bound of {n} whose premises follow, in{indentExpr (← g.getType)}"

/-- What the hypotheses `∀ …, P → (t).run = ok (v, c) → Q` of the context
(an induction's) say of the run `h`, their other premises proved by
`omega`. -/
def localRules (g : MVarId) (h : FVarId) : TacticM MVarId := do
  let mut g := g
  let ds ← g.withContext do return (← getLCtx).decls.toList.filterMap id
  for d in ds do
    if d.isImplementationDetail || d.fvarId == h then continue
    let isRule ← g.withContext do
      let ty ← instantiateMVars d.type
      return ty.isForall
    unless isRule do continue
    let s ← saveState
    let r ← g.withContext do
      let (ms, _, _) ← forallMetaTelescope (← instantiateMVars d.type)
      let some last := ms.back? | return none
      let lt ← inferType last
      let ht ← inferType (mkFVar h)
      let some _ ← runEq? lt | return none
      unless ← withReducible (isDefEq lt ht) do return none
      last.mvarId!.assign (mkFVar h)
      for m in ms do
        if ← m.mvarId!.isAssigned then continue
        unless ← isProp (← inferType m) do
          throwError "explore: {d.userName}: a binder left: {← inferType m}"
        unless ← omegaGoal m.mvarId! do
          throwError "explore: {d.userName}: a premise does not follow:{indentExpr (← m.mvarId!.getType)}\nin{indentExpr (← g.getType)}"
      let pf ← instantiateMVars (mkAppN (mkFVar d.fvarId) ms)
      if pf.hasExprMVar then throwError "explore: {d.userName}: arguments left"
      return some (pf, ← inferType pf)
    match r with
    | some (pf, ty) => g ← addFact g pf ty
    | none => s.restore
  return g

/-- What the lemmas of the called twin `n` say of its run `h`. -/
def saturateCall (keep : Bool) (g : MVarId) (h : FVarId) (t : Expr) (n : Name) :
    TacticM (MVarId × KVec) := do
  let δ ← g.withContext (deltaOf n t.getAppArgs)
  let mut g ← localRules g h
  if (← getEnv).contains (n ++ `keeps) then
    g ← g.withContext do
      let c ← mkConstWithFreshMVarLevels (n ++ `keeps)
      let (ms, _, _) ← forallMetaTelescope (← inferType c)
      let some last := ms.back? | throwError "explore: {n}.keeps"
      unless ← isDefEq (← inferType last) (← inferType (mkFVar h)) do
        throwError "explore: {n}.keeps does not read this run"
      last.mvarId!.assign (mkFVar h)
      for m in ms do
        if ← m.mvarId!.isAssigned then continue
        unless ← isProp (← inferType m) do throwError "explore: {n}.keeps: arguments left"
        unless ← omegaGoal m.mvarId! do
          throwError "explore: the premises of {n}.keeps do not follow, in{indentExpr (← g.getType)}"
      let pf ← instantiateMVars (mkAppN c ms)
      addFact g pf (← inferType pf)
  unless keep do
    g ← costFact g h t n
  return (← g.clear h, δ)

/-- Facts of a value a lifted action answered: slice lengths, sums. -/
def kitLemmas : List Name :=
  [``Counted.len_le_index_range_from, ``Counted.len_le_index_mut_range_from,
    ``Counted.len_le_index_range_to, ``Counted.len_le_index_mut_range_to,
    ``Counted.len_le_index_range, ``Counted.len_le_index_mut_range,
    ``Counted.uscalar_add_ok, ``Counted.uscalar_sub_ok]

def saturateKit (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for lem in kitLemmas do
    let s ← saveState
    try
      match ← instRun lem (mkFVar h) with
      | some (pf, _) =>
        let pf ← instantiateMVars pf
        if pf.hasExprMVar then s.restore
        else g ← addFact g pf (← inferType pf)
      | none => s.restore
    catch _ => s.restore
  return g

/-- Close a path's goal: its conjuncts, each by `omega`. The goals left. -/
def closeLeaf (g : MVarId) : TacticM (Array MVarId) := do
  let g ← g.withContext do
    let tgt ← dsimpType (← unfoldFacts (← instantiateMVars (← g.getType)))
    g.replaceTargetDefEq tgt
  let gs ← runTac g (← `(tactic| repeat' (apply And.intro)))
  let mut left := #[]
  for g' in gs do
    unless ← omegaGoal g' do left := left.push g'
  return left

/-- The head of a run's twin text, reduced: a `fun` applied, a `let` or a
`have` of a value, a `match` on a constructor. Only the head: the rest of a
long text is left as it is (simplifying all of it at each step would take a
walk quadratic time). -/
partial def reduceHead (t : Expr) : MetaM Expr := do
  let t := t.consumeMData.headBeta
  if t.isLet then return ← reduceHead (t.letBody!.instantiate1 t.letValue!)
  if t.isAppOfArity ``letFun 4 then return ← reduceHead ((t.getArg! 3).beta #[t.getArg! 2])
  match ← Meta.reduceMatcher? t with
  | .reduced e => reduceHead e
  | _ => return t

/-- `h`'s run with its head reduced. -/
def normRunHyp (g : MVarId) (hn : Name) : MetaM MVarId := g.withContext do
  let some d := (← getLCtx).findFromUserName? hn | return g
  let ty ← instantiateMVars d.type
  let some (_, lhs, _) := ty.eq? | return g
  unless lhs.isAppOfArity ``Counted.C.run 2 do return g
  let t := lhs.getArg! 1
  let t' ← reduceHead t
  if t' == t then return g
  let lhs' := mkAppN lhs.getAppFn #[lhs.getArg! 0, t']
  let ty' := mkAppN ty.getAppFn #[ty.getArg! 0, lhs', ty.getArg! 2]
  g.replaceLocalDeclDefEq d.fvarId ty'

/-- Whether every call in `e` that gives a row or a table has a `keeps`. -/
def keepsKnown (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let carries (ty : Expr) : Bool := (ty.find? fun x =>
    x.isAppOf ``fictionet_layer_tcp.conn.Conn || x.isAppOf ``fictionet_layer_tcp.assemble.Runs ||
      x.isAppOf ``fictionet_layer_tcp.flight.Flight).isSome
  let bad := e.find? fun x =>
    match x.getAppFn with
    | .const n _ =>
      if env.contains (n ++ `keeps) then false
      else if !(env.contains (n ++ `work) || env.contains (n ++ `bounded) ||
          env.contains (n.appendAfter "_rounds_le")) then false
      else match env.find? n with
        | some info => carries info.type.getForallBody
        | none => false
    | _ => false
  return bad.isNone

mutual

/-- Walk the runs `todo` (a part of a bind first) in `g`; the goals left. -/
partial def walk (keep : Bool) (g : MVarId) (todo : List (Name × Bool)) (k : KVec) :
    TacticM (Array MVarId) := do
  match todo with
  | [] => closeLeaf g
  | (hn, part) :: rest =>
    let g ← normRunHyp g hn
    let info ← g.withContext do
      let some d := (← getLCtx).findFromUserName? hn | return none
      let some (t, v, c) ← runEq? d.type | return none
      return some (d.fvarId, t, v, c, ← kindOf t)
    let some (fv, t, v, _, kind) := info | walk keep g rest k
    let h := mkIdent hn
    match kind with
    | .bind =>
      if part then nested keep g fv hn t v rest k else
      let a ← fresh "a"; let c1 ← fresh "c"; let c2 ← fresh "c"
      let h1 ← fresh "h"; let h2 ← fresh "h"; let hc ← fresh "hc"
      let lem := if t.isAppOfArity ``Counted.C.bind 4 then mkIdent ``Counted.run_bind_inv_explicit
        else mkIdent ``Counted.run_bind_inv
      let gs ← runTac g (← `(tactic| obtain ⟨$(mkIdent a), $(mkIdent c1), $(mkIdent c2),
        $(mkIdent h1), $(mkIdent h2), $(mkIdent hc)⟩ := $lem $h))
      let [g] := gs | throwError "explore: bind"
      let [g] ← runTac g (← `(tactic| try clear $h:ident))
        | throwError "explore: bind"
      walk keep g ((h1, true) :: (h2, false) :: rest) k
    | .branch =>
      if part && !(← g.withContext (isCountIte t v)) then nested keep g fv hn t v rest k else
      let tb := t.headBeta
      let hc ← fresh "hc"; let h' ← fresh "h"
      let gs ← if tb.isAppOfArity ``ite 5 then
          runTac g (← `(tactic| (rcases Counted.run_ite_inv $h with ⟨$(mkIdent hc), $(mkIdent h')⟩ | ⟨$(mkIdent hc), $(mkIdent h')⟩
            <;> try clear $h:ident)))
        else if tb.isAppOfArity ``dite 5 then
          runTac g (← `(tactic| (rcases Counted.run_dite_inv $h with ⟨$(mkIdent hc), $(mkIdent h')⟩ | ⟨$(mkIdent hc), $(mkIdent h')⟩
            <;> try clear $h:ident)))
        else do
          let env ← getEnv
          let some info := isMatcherAppCore? env tb | pure []
          let discrs := tb.getAppArgs.extract info.getFirstDiscrPos
            (info.getFirstDiscrPos + info.numDiscrs)
          if hsz : discrs.size = 1 then
            let d := discrs[0]'(by omega)
            -- Case on the discriminant (generalized when it is not a
            -- variable); the match then reduces at the head. `split` would
            -- simplify the whole run.
            let caseOn (g : MVarId) (x : FVarId) : TacticM (List MVarId) := do
              let sgs ← g.withContext (g.cases x)
              pure (sgs.toList.map (·.mvarId))
            let s ← saveState
            let splitAt : TacticM (List MVarId) := do
              s.restore
              try runTac g (← `(tactic| split at $h:ident)) catch _ => s.restore; pure []
            if d.isFVar then
              try caseOn g d.fvarId!
              catch _ => splitAt
            else
              try
                let (xs, g') ← g.withContext do
                  let some hd := (← getLCtx).findFromUserName? hn | throwError "no run"
                  let x ← fresh "d"
                  let (_, xs, g') ← g.generalizeHyp #[{ expr := d, xName? := x }] #[hd.fvarId]
                  pure (xs, g')
                caseOn g' xs[0]!
              catch _ => splitAt
          else (try runTac g (← `(tactic| split at $h:ident)) catch _ => pure [])
      if gs.isEmpty then return #[g]
      let mut left := #[]
      for g' in gs do
        let hn' := if tb.isAppOfArity ``ite 5 || tb.isAppOfArity ``dite 5 then h' else hn
        left := left ++ (← walk keep g' ((hn', false) :: rest) k)
      return left
    | .letE =>
      if part then nested keep g fv hn t v rest k else
      let g ← normRunHyp g hn
      walk keep g ((hn, false) :: rest) k
    | .pure =>
      let hc ← fresh "hc"; let hv ← fresh "hv"
      let lem := if t.getAppFn.isConstOf ``Counted.C.pure then mkIdent ``Counted.run_pure_value_ok
        else mkIdent ``Counted.run_pure_ok
      let [g] ← runTac g (← `(tactic| obtain ⟨$(mkIdent hv), $(mkIdent hc)⟩ := $lem $h))
        | throwError "explore: pure"
      let [g] ← runTac g (← `(tactic| ((try clear $h:ident); (try subst $(mkIdent hv):ident))))
        | throwError "explore: pure"
      walk keep g rest k
    | .lift | .storage =>
      let hm ← fresh "hm"; let hc ← fresh "hc"
      let lem := if kind matches .lift then mkIdent ``Counted.run_lift' else mkIdent ``Counted.run_storage'
      let [g] ← runTac g (← `(tactic| (obtain ⟨$(mkIdent hm), $(mkIdent hc)⟩ := $lem $h; try clear $h:ident)))
        | throwError "explore: lift"
      let g ← g.withContext do
        let some d := (← getLCtx).findFromUserName? hm | return g
        saturateKit g d.fvarId
      walk keep g rest k
    | .tick =>
      let hc ← fresh "hc"
      let [g] ← runTac g (← `(tactic| (have $(mkIdent hc) := Counted.run_tick' $h; try clear $h:ident)))
        | throwError "explore: tick"
      walk keep g rest k
    | .copy =>
      let hc ← fresh "hc"
      let [g] ← runTac g (← `(tactic| (have $(mkIdent hc) := Counted.run_copy' $h; try clear $h:ident)))
        | throwError "explore: copy"
      walk keep g rest k
    | .call n =>
      let (g, δ) ← saturateCall keep g fv t n
      walk keep g rest (k + δ)
    | .other => walk keep g rest k

/-- A part of a bind that branches: walk it once, against a bound and the
sizes of the rows it gives, then go on from what it proved. -/
partial def nested (keep : Bool) (g : MVarId) (fv : FVarId) (hn : Name) (t v : Expr)
    (rest : List (Name × Bool)) (k : KVec) : TacticM (Array MVarId) := do
  let (cost, sizes, δ) ← g.withContext do
    let (T, δ) := (← (scan (!keep) t).run (mkNatLit 0, {})).2
    let cost ← if keep then pure [] else do
      let some (_, _, c) ← runEq? (← fv.getType) | throwError "explore: part"
      pure [← natLe c (← unfoldFacts T)]
    let sizes ← match ← baseOf with
      | some (self, runs) =>
        if ← keepsKnown t then sizeFacts v (← inferType v) self (k + δ) runs else pure []
      | none => pure []
    return (cost, sizes, δ)
  -- The part's walk, against `facts`; the facts proved, or none.
  let attempt (facts : List Expr) : TacticM (Option (Expr × Expr)) := do
    let P := mkConj facts
    if P.isConstOf ``True then return none
    let s ← saveState
    let pf ← g.withContext (mkFreshExprSyntheticOpaqueMVar P)
    let left ← walk keep pf.mvarId! [(hn, false)] k
    if left.isEmpty then return some (pf, P)
    s.restore
    return none
  -- The sizes of the rows a part gives matter only where a later call reads
  -- them: a part whose sizes do not follow (a call with no `keeps`) is read
  -- by its bound alone.
  let r ← match ← attempt (cost ++ sizes) with
    | some r => pure (some r)
    | none => if sizes.isEmpty then pure none else attempt cost
  match r with
  | some (pf, P) =>
    let g ← addFact g pf P
    let g ← g.clear fv
    walk keep g rest (k + δ)
  | none =>
    if cost.isEmpty then
      let g ← g.clear fv
      walk keep g rest (k + δ)
    else
      -- The bound does not follow: leave the part's goals.
      let pf ← g.withContext (mkFreshExprSyntheticOpaqueMVar (mkConj cost))
      let left ← walk keep pf.mvarId! [(hn, false)] k
      let g ← addFact g pf (mkConj cost)
      let g ← g.clear fv
      return left ++ (← walk keep g rest (k + δ))
end

/-- Walk the run `h` to the goal. -/
def explore (keep : Bool) (h : Name) : TacticM Unit := do
  let g ← getMainGoal
  -- The run's twin unfolded once, and the goal's bound (`f.K`): by their
  -- definitions' values (`unfold` would build the twin's equations first,
  -- splitting each of its matches).
  let g ← g.withContext do
    let some d := (← getLCtx).findFromUserName? h | throwError "explore: no {h}"
    let ty ← instantiateMVars d.type
    let some (t, _, _) ← runEq? ty | throwError "explore: {h} is not a run"
    let .const n lvls := t.getAppFn | return g
    let .call _ ← kindOf t | return g
    let info ← getConstInfo n
    let some val := info.value? | return g
    let unfolded := (val.instantiateLevelParams info.levelParams lvls).beta t.getAppArgs
    let some (_, lhs, _) := ty.eq? | return g
    let lhs' := mkAppN lhs.getAppFn #[lhs.getArg! 0, unfolded]
    let g ← g.replaceLocalDeclDefEq d.fvarId (mkAppN ty.getAppFn #[ty.getArg! 0, lhs', ty.getArg! 2])
    let kname := n ++ Name.mkSimple "K"
    let tgt ← instantiateMVars (← g.getType)
    let tgt' ← deltaExpand tgt (· == kname)
    g.replaceTargetDefEq tgt'
  let left ← walk keep g [(h, false)] {}
  setGoals left.toList

elab "explore_work " h:ident : tactic => explore false h.getId

open Lean.Elab.Command in
/-- `explore_def f`: declare `f.K NE NS NF L`, the bound of the twin `f`
at the sizes `NE`, `NS`, `NF` (its early runs, scoreboard and flight table)
and `L` (its segment): its steps and callbacks, and each call's bound at
those sizes, summed over the text. -/
elab "explore_def " id:ident : command => do
  let twin ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let info ← getConstInfo twin
    unless info.hasValue do throwError "explore_def: {twin} has no body"
    -- A step count is the same in every universe; read at `Type`, it can use the bounds stated there.
    let val := info.instantiateValueLevelParams! (info.levelParams.map fun _ => Level.zero)
    let nat := mkConst ``Nat
    let K ← withLocalDeclD `NE nat fun ne => withLocalDeclD `NS nat fun ns =>
      withLocalDeclD `NF nat fun nf => withLocalDeclD `L nat fun l => do
        let ps := #[ne, ns, nf, l]
        withLocalDeclD `hparams (mkAppN (mkConst ``fictionet_layer_tcp.Counted.Params) ps) fun _ =>
          lambdaTelescope val fun xs body => do
            let (T, _) := (← (scan true body).run (mkNatLit 0, {})).2
            let T ← instantiateMVars T
            if T.hasAnyFVar (fun f => !ps.contains (mkFVar f)) then
              throwError "explore_def: {twin}: the bound reads more than the sizes:{indentExpr T}"
            let _ := xs
            mkLambdaFVars ps T
    let kname := twin ++ Name.mkSimple "K"
    addDecl (Declaration.defnDecl (DefinitionVal.mk (ConstantVal.mk kname [] (← inferType K)) K
      ReducibilityHints.abbrev DefinitionSafety.safe [kname]))
elab "explore_keep " h:ident : tactic => explore true h.getId

/-- `explore_unfold`: unfold every bound `f.K` in the goal (and the bounds
of the calls it sums), down to arithmetic over its sizes. -/
elab "explore_unfold" : tactic => do
  let g ← getMainGoal
  let g' ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let tgt' ← deltaExpand tgt fun n => match n with | .str _ "K" => true | _ => false
    g.replaceTargetDefEq tgt'
  replaceMainGoal [g']

end fictionet_layer_tcp.Counted.Explore
