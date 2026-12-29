import FictionetLayerTcp.Groups.conn_COLD_IW
import FictionetLayerTcp.Groups.conn_COLD_LIMITED
import FictionetLayerTcp.Groups.conn_COLD_RX
import FictionetLayerTcp.Groups.conn_COLD_TX
import TcpLayer.Effect.RowKept.Kept

/-! # Closing `RowKept` from the facts in context

`kept_close` closes `RowKept eM after before`, or an equation of two storages or of the places of two tables of runs,
from the `RowKept` facts and the equations in context: the storage and the scoreboard's places by `storage_close`, the mark (`closeMark`) and what makes the row plain (`closePlain`)
by a chain of the facts'. A row written in place, or by an effect file's definition, is read field by field, up to
unfolding. -/

open Lean Elab Tactic Meta
open Aeneas Aeneas.Std Result

/-- A conditional's send buffer is the send buffer of the branch taken. -/
theorem TcpRowKept.send_buffer_ite {B E : Type} {c : Prop} [Decidable c]
    (a b : fictionet_layer_tcp.conn.Conn B E) :
    (if c then a else b).send_buffer = if c then a.send_buffer else b.send_buffer := by
  split <;> rfl

/-- A conditional's storage is the storage of the branch taken. -/
theorem TcpRowKept.storage_ite {B : Type} {c : Prop} [Decidable c]
    (a b : fictionet_layer_tcp.ring.Ring B) :
    (if c then a else b).storage = if c then a.storage else b.storage := by
  split <;> rfl

/-- A conditional's scoreboard is the scoreboard of the branch taken. -/
theorem TcpRowKept.sacked_ite {B E : Type} {c : Prop} [Decidable c]
    (a b : fictionet_layer_tcp.conn.Conn B E) :
    (if c then a else b).sacked = if c then a.sacked else b.sacked := by
  split <;> rfl

/-- A conditional's store of runs is the store of the branch taken. -/
theorem TcpRowKept.rows_ite {E : Type} {c : Prop} [Decidable c]
    (a b : fictionet_layer_tcp.assemble.Runs E) :
    (if c then a else b).rows = if c then a.rows else b.rows := by
  split <;> rfl

/-- A conditional answer is the answer of the branch taken. -/
theorem TcpRowKept.ok_ite {α : Type} {c : Prop} [Decidable c] (a b : α) :
    (ok (if c then a else b) : Result α) = if c then ok a else ok b := by
  split <;> rfl

/-- A conditional pair's second part is the second part of the branch taken. -/
theorem TcpRowKept.snd_ite {α β : Type} {c : Prop} [Decidable c] (a b : α × β) :
    (if c then a else b).2 = if c then a.2 else b.2 := by
  split <;> rfl

/-- A definition of the proof packages (`TcpLayer`), not of the translation. -/
def TcpRowKept.isOurs (env : Environment) (n : Name) : Bool := Id.run do
  let some (.defnInfo _) := env.find? n | return false
  let some idx := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[idx.toNat]!
  return m.getRoot == `TcpLayer

/-- Close `l = r` by a chain of the storage facts `facts` (each `a = b`
with its proof), each link read up to definitional unfolding. -/
partial def TcpRowKept.chain (g : MVarId) (facts : List (Expr × Expr × Expr))
    (fuel : Nat) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let some (_, l, r) := ty.eq? | return false
  if ← isDefEq l r then
    g.assign (← mkEqRefl l)
    return true
  match fuel with
  | 0 => return false
  | fuel + 1 =>
    for (pf, a, b) in facts do
      if ← isDefEq l a then
        let g' ← mkFreshExprMVar (← mkEq b r)
        if ← TcpRowKept.chain g'.mvarId! facts fuel then
          g.assign (← mkEqTrans pf g')
          return true
    return false

/-- The facts in context on `head`, each `a = b` with its proof: for `Ring.storage` the equations `_.storage = _` and
the field `storage` of each `RowKept`, for `runsPlaces` the equations `runsPlaces _ _ = _` and the field `runs`. -/
def TcpRowKept.storageFacts (head : Name) : MetaM (List (Expr × Expr × Expr)) := do
  let field := if head == ``TcpEffect.runsPlaces then ``TcpRowKept.RowKept.runs else ``TcpRowKept.RowKept.storage
  let mut facts := []
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let ty := (← instantiateMVars ld.type).consumeMData
    let pf ← if ty.isAppOf ``TcpRowKept.RowKept then mkAppM field #[ld.toExpr]
      else pure ld.toExpr
    if let some (_, lhs, rhs) := (← instantiateMVars (← inferType pf)).eq? then
      if lhs.isAppOf head then facts := facts ++ [(pf, lhs, rhs)]
  return facts

/-- The facts on `head` in context as simp lemmas. -/
def TcpRowKept.factLemmas (head : Name) : TacticM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := withMainContext do
  (← TcpRowKept.storageFacts head).toArray.mapM fun (pf, _) => do
    `(Lean.Parser.Tactic.simpLemma| $(← Term.exprToSyntax pf):term)

/-- The effect file's definitions at the rows `e` reads: `D` in `r (D …)` for `r` in `reads`. -/
def TcpRowKept.headDefs (reads : List Name) (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out : Array Name := #[]
  let mut todo : Array Expr := #[e]
  while h : todo.size > 0 do
    let x := todo.back
    todo := todo.pop
    let arg? : Option Expr := match x with
      | .proj _ _ a => some a
      | _ => match x.getAppFn with
        | .const n _ => if reads.contains n && x.getAppNumArgs > 0 then some x.appArg! else none
        | _ => none
    if let some a := arg? then
      if let .const d _ := a.getAppFn then
        if TcpRowKept.isOurs env d && !isMatcherCore env d && !out.contains d then
          out := out.push d
    match x with
    | .app f a => todo := todo.push f |>.push a
    | .proj _ _ a => todo := todo.push a
    | .mdata _ a => todo := todo.push a
    | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | _ => pure ()
  return out

/-- Close the storage goal when the rows it reads are an effect file's
definitions: rewrite with the storage facts, push the storage through the
conditionals (`send_buffer_ite`, `ite_self`), and unfold the definitions at
the rows read, one layer at a time (a `match` they answer split), until the
goal closes. -/
def TcpRowKept.closeThroughDefs (head : Name) : TacticM Unit := do
  let mut fuel := 40
  while fuel > 0 do
    fuel := fuel - 1
    if (← getGoals).isEmpty then return
    let facts ← TcpRowKept.factLemmas head
    let all := facts ++ #[← `(Lean.Parser.Tactic.simpLemma| TcpRowKept.send_buffer_ite),
      ← `(Lean.Parser.Tactic.simpLemma| TcpRowKept.storage_ite),
      ← `(Lean.Parser.Tactic.simpLemma| TcpRowKept.sacked_ite),
      ← `(Lean.Parser.Tactic.simpLemma| TcpRowKept.rows_ite),
      ← `(Lean.Parser.Tactic.simpLemma| TcpRowKept.snd_ite),
      ← `(Lean.Parser.Tactic.simpLemma| ite_self)]
    evalTactic (← `(tactic| set_option linter.unusedSimpArgs false in try simp only [$all,*]))
    if (← getGoals).isEmpty then return
    -- The rows left may be the storage facts' up to unfolding: chain them.
    let closed ← withMainContext do
      let fs ← TcpRowKept.storageFacts head
      let g ← getMainGoal
      let saved ← saveState
      if ← TcpRowKept.chain g fs (fs.length + 1) then return true
      saved.restore
      return false
    if closed then
      replaceMainGoal []
      continue
    let reads := [``fictionet_layer_tcp.conn.Conn.send_buffer, ``fictionet_layer_tcp.ring.Ring.storage,
      ``fictionet_layer_tcp.conn.Conn.sacked, ``fictionet_layer_tcp.assemble.Runs.rows, ``Prod.snd, ``Prod.fst]
    let heads ← withMainContext do TcpRowKept.headDefs reads (← instantiateMVars (← getMainTarget))
    if heads.isEmpty then
      evalTactic (← `(tactic| split))
    else
      let ids := heads.map mkIdent
      evalTactic (← `(tactic| unfold $ids*))
  throwError "storage_close: the definitions did not close"

/-- Close `x.send_buffer.storage = y.send_buffer.storage`, or `runsPlaces eM x.sacked.rows = runsPlaces eM y.sacked.rows`,
from the facts in context. -/
elab "storage_close" : tactic => withMainContext do
  let some (_, lhs, _) := (← instantiateMVars (← getMainTarget)).consumeMData.eq? | throwError "storage_close"
  let head := if lhs.isAppOf ``TcpEffect.runsPlaces then ``TcpEffect.runsPlaces else ``fictionet_layer_tcp.ring.Ring.storage
  let facts ← TcpRowKept.storageFacts head
  if ← TcpRowKept.chain (← getMainGoal) facts (facts.length + 1) then
    replaceMainGoal []
    return
  let args ← TcpRowKept.factLemmas head
  let saved ← saveState
  try
    evalTactic (← `(tactic| (simp only [$args,*]; done)))
  catch _ =>
    saved.restore
    TcpRowKept.closeThroughDefs head

/-- The value a `casesOn` reads. -/
def TcpRowKept.casesOnValue? (c : Expr) : MetaM (Option Expr) := do
  let .const (.str t _) _ := c.getAppFn | return none
  let some (.inductInfo iv) := (← getEnv).find? t | return none
  return c.getAppArgs[iv.numParams + 1 + iv.numIndices]?

/-- The value the field `f` of the row `e` was last written to. -/
partial def TcpRowKept.field (e : Expr) (fs : List Name) : MetaM Expr := do
  match fs with
  | [] =>
    -- a value read off another row is read there
    let fn := e.getAppFn
    if let .const n _ := fn then
      if [``fictionet_layer_tcp.conn.Incarnation.cold_mask, ``fictionet_layer_tcp.conn.Incarnation.ends,
          ``fictionet_layer_tcp.conn.Incarnation.state,
          ``fictionet_layer_tcp.conn.Settings.tos, ``fictionet_layer_tcp.conn.Settings.offer_ecn,
          ``fictionet_layer_tcp.conn.Settings.hop_limit, ``fictionet_layer_tcp.conn.EcnState.enabled,
          ``fictionet_layer_tcp.conn.Agreed.ecn].contains n then
        let inner ← whnfD e.appArg!
        if let some info ← getProjectionFnInfo? n then
          if inner.isAppOf info.ctorName then return ← TcpRowKept.field inner [n]
    return e
  | f :: rest =>
    let v ← whnfD e
    let some info ← getProjectionFnInfo? f | throwError "field"
    if let .const c _ := v.getAppFn then
      if c == info.ctorName then
        return ← TcpRowKept.field (v.getArg! (info.numParams + info.i)).headBeta rest
    TcpRowKept.field (← mkAppM f #[e]) rest

/-- That the state `x`, answered by a `match` in context, is `Listen` only where the state `y` it reads is. -/
def TcpRowKept.stateRead (x y : Expr) : MetaM (Option Expr) := do
  let listen := mkConst ``fictionet_layer_tcp.conn.State.Listen
  for ld in ← getLCtx do
    if ld.isImplementationDetail || !x.isFVar then continue
    let read ← instantiateMVars ld.type
    let some (_, lhs, rhs) := read.eq? | continue
    unless rhs.containsFVar x.fvarId! && (← matchMatcherApp? lhs).isSome do continue
    let g ← mkFreshExprMVar (← mkArrow read (← mkArrow (← mkEq x listen) (← mkEq y listen)))
    let some ([], _) ← observing? (runTactic g.mvarId! (← `(tactic| (intro read; listens_by read)))) | continue
    return some (mkApp (← instantiateMVars g) ld.toExpr)
  return none

/-- That `a` listens only if `b` does, where the state of `b` was read back or another one written. -/
def TcpRowKept.listensLeaf (a b : Expr) : MetaM (Option Expr) := do
  let read := [``fictionet_layer_tcp.conn.Conn.incarnation, ``fictionet_layer_tcp.conn.Incarnation.state]
  let listen := mkConst ``fictionet_layer_tcp.conn.State.Listen
  let listens (row : Expr) := do
    mkEq (← mkAppM read[1]! #[← mkAppM read[0]! #[row]]) listen
  let x ← TcpRowKept.field a read
  let y ← TcpRowKept.field b read
  if ← withReducible (isDefEq x y) then
    return some (← withLocalDeclD `h (← listens a) fun h => do
      mkLambdaFVars #[h] (← mkExpectedTypeHint h (← listens b)))
  let .const state _ := x
    | return ← (← TcpRowKept.stateRead x y).mapM fun fact => do
        mkExpectedTypeHint fact (← mkArrow (← listens a) (← listens b))
  let some (.ctorInfo _) := (← getEnv).find? state | return none
  if state == listen.constName! then return none
  return some (← withLocalDeclD `h (← listens a) fun h => do
    mkLambdaFVars #[h] (← mkNoConfusion (← listens b) (← mkExpectedTypeHint h (← mkEq x listen))))

/-- `MarkKept a b` where `a` was written from `b` with the mark, the ends and the type of service octet read back. -/
def TcpRowKept.leaf (g : MVarId) (a b : Expr) : MetaM Bool := g.withContext do
  let row := ``fictionet_layer_tcp.conn.Conn.incarnation
  let reads := [(row, ``fictionet_layer_tcp.conn.Incarnation.cold_mask), (row, ``fictionet_layer_tcp.conn.Incarnation.ends),
    (``fictionet_layer_tcp.conn.Conn.settings, ``fictionet_layer_tcp.conn.Settings.tos)]
  for (row, read) in reads do
    let x ← TcpRowKept.field a [row, read]
    let y ← TcpRowKept.field b [row, read]
    unless ← withReducible (isDefEq x y) do return false
  let same ← reads.mapM fun (row, read) => do
    let x ← mkAppM read #[← mkAppM row #[a]]
    mkExpectedTypeHint (← mkEqRefl x) (← mkEq x (← mkAppM read #[← mkAppM row #[b]]))
  let some listens ← TcpRowKept.listensLeaf a b | return false
  g.assign (← mkAppM ``TcpRowKept.MarkKept.same (same.toArray.push listens))
  return true

/-- Show the mark of the row on the left as it was last written. -/
elab "mark_show" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let .forallE n l r bi := ty | throwError "mark_show"
  let some row := l.find? (·.isAppOf ``fictionet_layer_tcp.conn.Conn.incarnation) | throwError "mark_show"
  let old ← mkAppM ``fictionet_layer_tcp.conn.Incarnation.cold_mask #[row]
  let mut v ← TcpRowKept.field row.appArg! [``fictionet_layer_tcp.conn.Conn.incarnation,
    ``fictionet_layer_tcp.conn.Incarnation.cold_mask]
  if let .const n _ := v.getAppFn then
    if TcpRowKept.isOurs (← getEnv) n then
      if let some v' ← unfoldDefinition? v then v := v'
  let l' := l.replace fun e => if e == old then some v else none
  replaceMainGoal [← g.change (.forallE n l' r bi)]

/-- Close what the mark written says of bit 2. -/
macro "mark_bits" : tactic => `(tactic| (
  try split
  all_goals simp [fictionet_layer_tcp.conn.COLD_DEFERRED, fictionet_layer_tcp.conn.COLD_IW,
    fictionet_layer_tcp.conn.COLD_LIMITED, fictionet_layer_tcp.conn.COLD_RX, fictionet_layer_tcp.conn.COLD_TX]))

/-- Open the definition or the conditional that the row `a` is written with, where one of `reads` reads it. -/
def TcpRowKept.openRow (a : Expr) (reads : List Name) : TacticM Unit := withMainContext do
  let rowReads := reads ++ [``fictionet_layer_tcp.conn.Conn.incarnation, ``Prod.snd, ``Prod.fst]
  let heads ← match a.getAppFn with
    | .const n _ => if TcpRowKept.isOurs (← getEnv) n then pure #[n] else TcpRowKept.headDefs rowReads a
    | _ => do TcpRowKept.headDefs rowReads (← zetaReduce a)
  if heads.isEmpty then
    match a.find? (fun e => match e.getAppFn with | .const (.str _ "casesOn") _ => true | _ => false) with
    | some c =>
      let some info ← TcpRowKept.casesOnValue? c | evalTactic (← `(tactic| split <;> try contradiction))
      evalTactic (← `(tactic| cases $(← Term.exprToSyntax info):term <;> dsimp only))
    | none => evalTactic (← `(tactic| split <;> try contradiction))
  else
    let ids := heads.map mkIdent
    evalTactic (← `(tactic| unfold $ids*))

/-- Close `MarkKept a b` through the field `mark` of each `RowKept` in context. -/
partial def TcpRowKept.closeMark (fuel : Nat) (used : List Expr) : TacticM Unit := withMainContext do
  if fuel == 0 then throwError "mark_close: too deep"
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``TcpRowKept.MarkKept do throwError "mark_close: not a row: {ty}"
  let a := ty.appFn!.appArg!; let b := ty.appArg!
  if ← TcpRowKept.leaf g a b then replaceMainGoal []; return
  let mut facts : List (Expr × Expr) := []
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let t := (← instantiateMVars ld.type).consumeMData
    if t.isAppOf ``TcpRowKept.RowKept then
      let fact ← mkAppM ``TcpRowKept.RowKept.mark #[ld.toExpr]
      unless used.contains fact do facts := facts ++ [(fact, t.appFn!.appArg!)]
  for (f, x) in facts do
    let saved ← saveState
    let first ← mkFreshExprMVar (← mkAppM ``TcpRowKept.MarkKept #[a, x])
    let hit ← TcpRowKept.leaf first.mvarId! a x
    if hit then
      let t ← Term.exprToSyntax (← mkAppM ``TcpRowKept.MarkKept.trans #[← instantiateMVars first, f])
      evalTactic (← `(tactic| refine TcpRowKept.MarkKept.trans $t ?_))
      TcpRowKept.closeMark (fuel - 1) (f :: used)
      return
    else saved.restore
  -- the bit itself was written
  let targets := (← facts.mapM fun p => return some p) ++ [none]
  for t in targets do
    let saved ← saveState
    try
      if let some (f, _) := t then
        let f ← Term.exprToSyntax f
        evalTactic (← `(tactic| refine TcpRowKept.MarkKept.trans ?_ (TcpRowKept.MarkKept.trans $f ?_)))
      let bit :: more ← getGoals | throwError "mark_close: no goal"
      let rest ← Tactic.run bit <| withoutRecover <|
        evalTactic (← `(tactic| first
          | (refine TcpRowKept.MarkKept.cleared ?_; mark_show; mark_bits; done)
          | (refine TcpRowKept.MarkKept.bits ?_ rfl rfl ?_ <;> [(mark_show; mark_bits); first | exact id | (intro h; cases h)])))
      unless rest.isEmpty do throwError "mark_close: the mark was written otherwise"
      setGoals more
      if t.isSome then TcpRowKept.closeMark (fuel - 1) ((t.map (·.1)).toList ++ used)
      return
    catch _ => saved.restore
  TcpRowKept.openRow a [``TcpRowKept.MarkKept]
  for g in ← getGoals do
    let rest ← Tactic.run g (TcpRowKept.closeMark (fuel - 1) used)
    unless rest.isEmpty do throwError "mark_close"
  replaceMainGoal []

/-- `PlainKept a b` where each field `PlainRow` reads was written off, or read back from a field of `b` that is off. -/
def TcpRowKept.plainLeaf (g : MVarId) (a b : Expr) : MetaM Bool := g.withContext do
  let settings := ``fictionet_layer_tcp.conn.Conn.settings
  let row := ``fictionet_layer_tcp.conn.Conn.incarnation
  let offers := [settings, ``fictionet_layer_tcp.conn.Settings.offer_ecn]
  let enabled := [row, ``fictionet_layer_tcp.conn.Incarnation.ecn, ``fictionet_layer_tcp.conn.EcnState.enabled]
  let agreed := [row, ``fictionet_layer_tcp.conn.Incarnation.agreed, ``fictionet_layer_tcp.conn.Agreed.ecn]
  let hop := [settings, ``fictionet_layer_tcp.conn.Settings.hop_limit]
  let reset := [``fictionet_layer_tcp.conn.Conn.reset]
  let olds ← [(offers, ``TcpRowKept.PlainRow.offers), (enabled, ``TcpRowKept.PlainRow.enabled),
    (agreed, ``TcpRowKept.PlainRow.agreed)].mapM fun (read, fact) => return (← TcpRowKept.field b read, fact)
  let plain ← mkAppM ``TcpRowKept.PlainRow #[b]
  withLocalDeclD `plain plain fun was => do
    let off := mkConst ``fictionet_layer_tcp.conn.Ecn.Off
    let mut facts := #[]
    for read in [offers, enabled, agreed] do
      let x ← TcpRowKept.field a read
      if ← withReducible (isDefEq x off) then facts := facts.push (← mkEqRefl off)
      else
        let some (_, fact) ← olds.findM? fun (y, _) => withReducible (isDefEq x y) | return false
        facts := facts.push (← mkAppM fact #[was])
    unless ← withReducible (isDefEq (← TcpRowKept.field a hop) (← TcpRowKept.field b hop)) do return false
    facts := facts.push (← mkAppM ``TcpRowKept.PlainRow.lives #[was])
    let owes ← TcpRowKept.field a reset
    if ← withReducible (isDefEq owes (mkConst ``fictionet_layer_tcp.conn.Reset.None)) then
      facts := facts.push (mkConst ``TcpRowKept.PlainReset.none_)
    else if ← withReducible (isDefEq owes (← TcpRowKept.field b reset)) then
      facts := facts.push (← mkAppM ``TcpRowKept.PlainRow.reset #[was])
    else return false
    let now := mkAppN (← mkAppOptM ``TcpRowKept.PlainRow.mk #[none, none, some a]) facts
    g.assign (← mkLambdaFVars #[was] now)
    return true

/-- Close `PlainKept a b` through the field `plain` of each `RowKept`, and each `PlainKept`, in context. -/
partial def TcpRowKept.closePlain (fuel : Nat) (used : List Expr) : TacticM Unit := withMainContext do
  if fuel == 0 then throwError "plain_close: too deep"
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``TcpRowKept.PlainKept do throwError "plain_close: not a row: {ty}"
  let a := ty.appFn!.appArg!; let b := ty.appArg!
  if ← TcpRowKept.plainLeaf g a b then replaceMainGoal []; return
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let t := (← instantiateMVars ld.type).consumeMData
    let fact ← if t.isAppOf ``TcpRowKept.RowKept then mkAppM ``TcpRowKept.RowKept.plain #[ld.toExpr]
      else if t.isAppOf ``TcpRowKept.PlainKept then pure ld.toExpr
      else continue
    if used.contains fact then continue
    let saved ← saveState
    let first ← mkFreshExprMVar (← mkAppM ``TcpRowKept.PlainKept #[a, t.appFn!.appArg!])
    if ← TcpRowKept.plainLeaf first.mvarId! a t.appFn!.appArg! then
      let step ← Term.exprToSyntax (← mkAppM ``TcpRowKept.PlainKept.trans #[← instantiateMVars first, fact])
      evalTactic (← `(tactic| refine TcpRowKept.PlainKept.trans $step ?_))
      TcpRowKept.closePlain (fuel - 1) (fact :: used)
      return
    else saved.restore
  -- a row that ECN is written in has its own lemma, named after its definition
  if let .const d _ := a.getAppFn then
    let known := Name.str `TcpRowKept d.toString
    if (← getEnv).contains known then
      evalTactic (← `(tactic| refine TcpRowKept.PlainKept.trans $(mkIdent known) ?_))
      TcpRowKept.closePlain (fuel - 1) used
      return
  TcpRowKept.openRow a [``TcpRowKept.PlainKept, ``fictionet_layer_tcp.conn.Conn.settings,
    ``fictionet_layer_tcp.conn.Conn.reset, ``fictionet_layer_tcp.conn.Incarnation.agreed,
    ``fictionet_layer_tcp.conn.Incarnation.ecn]
  for g in ← getGoals do
    let rest ← Tactic.run g (TcpRowKept.closePlain (fuel - 1) used)
    unless rest.isEmpty do throwError "plain_close"
  replaceMainGoal []

/-- Close `RowKept _ _ _`, `PlainKept _ _`, or an equation that `storage_close` closes, from the facts in context. -/
elab "kept_close" : tactic => focus do
  let ty := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  if ty.isAppOf ``TcpRowKept.RowKept then
    evalTactic (← `(tactic| refine ⟨by storage_close, ?_, ?_, by storage_close⟩))
    let [mark, plain] ← getGoals | throwError "kept_close"
    setGoals [mark]
    TcpRowKept.closeMark 24 []
    setGoals [plain]
    TcpRowKept.closePlain 24 []
  else if ty.isAppOf ``TcpRowKept.PlainKept then
    TcpRowKept.closePlain 24 []
  else
    evalTactic (← `(tactic| storage_close))
