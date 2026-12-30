import TcpLayer.Effect.Arrive.ReturnsToListen
import Library
import FictionetLayerTcp.Groups.assemble_Runs
import FictionetLayerTcp.Groups.ring_Ring
import TcpLayer.Lemmas.Walk
import TcpLayer.Effect.RowKept.Assemble
import TcpLayer.Effect.RowKept.Close
import TcpLayer.Effect.Tcp.PlanRowWaiter

/-! # Walking a translated function for what it keeps of its row

A row's send buffer keeps its storage through every call on the row: the code writes the send ring only through
`clear`, `consume`, `commit` and `extend`, which move its start and length, and the octets a user writes go in through
`send_room`, outside the row's calls. Its scoreboard keeps its places the same way: the code writes it only through
`Runs::add`, `Runs::prune_below` and `Runs::clear`. And no call but `put_off` puts a row off, or gives a row that is put off other
ends. `Effect/RowKept/` states these per translated function: `TcpRowKept.<f>` says that a run of `f` on the row `self`
answers a row `r` with `RowKept eM r self` (a ring's own function: a ring with the storage it was given, a table's: a
table with the places it was given).

No lemma here unfolds the function it is about: `kept_read L` rewrites
`h : f … = ok r` with `f`'s effect lemma `L` (its `_eq` or `_effect`, in the
function's effect file) and reads what `L` states. An `_eq` leaves a block
`h : <block> = ok r`, which `kept_walk` walks to its exits: at each step
that answers a row (or a ring) it adds what that step keeps,
the step's own `TcpRowKept` lemma (`kept_fact`), or, for a step written
inline (a conditional or a `match` answering a row), what it keeps of `self`,
by the same walk (`kept_sub`). An `_effect` leaves a run, split
into its outcomes; each stage the run states as a relation of its own is
read on its own (`kept_rels`), so the outcomes do not multiply. An exit
closes when the facts and the effect file's definitions of the rows give it
(`kept_close`). -/

open Lean Elab Tactic Meta
open Aeneas Aeneas.Std Result

namespace TcpRowKept

/-- The `TcpRowKept` lemma of the function an equation `f … = ok v` calls,
or of the relation `R …` a hypothesis states. -/
def lemmaOf? (ty : Expr) : MetaM (Option Name) := do
  let ty ← instantiateMVars ty
  let head := match ty.eq? with
    | some (_, lhs, _) => lhs.getAppFn
    | none => ty.getAppFn
  let .const n _ := head | return none
  let l := Name.str `TcpRowKept n.toString
  if (← getEnv).contains l then return some l else return none

/-- The parts of the value `ok v` answers that are rows, rings or tables of runs. -/
partial def parts (e : Expr) : MetaM (List Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``Prod.mk 4 then
    return (← parts (e.getArg! 2)) ++ (← parts (e.getArg! 3))
  let ty ← whnfR (← inferType e)
  if ty.isAppOf ``fictionet_layer_tcp.conn.Conn || ty.isAppOf ``fictionet_layer_tcp.ring.Ring ||
      ty.isAppOf ``fictionet_layer_tcp.assemble.Runs then
    return [e]
  return []

/-- The rows, rings and tables of runs `h : _ = ok v` answers. -/
def answered (h : FVarId) : MetaM (List Expr) := do
  let ty ← instantiateMVars (← h.getType)
  let some (_, _, rhs) := ty.eq? | return []
  let rhs ← whnfR rhs
  unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do return []
  parts (rhs.getArg! 1)

/-- How the runs of the goal's rows are written: the first argument of its `RowKept` or `runsPlaces`, or else the
instance in context. -/
def runsInst : TacticM Term := withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if let some at_ := goal.find? fun e => e.isAppOfArity ``RowKept 6 || e.isAppOfArity ``TcpEffect.runsPlaces 3 then
    return ← Term.exprToSyntax (at_.getAppArgs[at_.getAppNumArgs - (if at_.isAppOf ``RowKept then 4 else 2)]!)
  for ld in ← getLCtx do
    let ty ← instantiateMVars ld.type
    if ty.isAppOfArity ``core.convert.AsMut 2 && (ty.find? (·.isConstOf ``fictionet_layer_tcp.assemble.Run)).isSome then
      return ← Term.exprToSyntax ld.toExpr
  throwError "runsInst: no instance for the runs"

end TcpRowKept

/-- When a number is chosen, in the goal or in context. -/
def TcpRowKept.seat? : TacticM (Option Term) := withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if let some kept := goal.find? (·.isAppOfArity ``TcpRowKept.RowKept 6) then
    return some (← Term.exprToSyntax (kept.getArg! 3))
  for ld in ← getLCtx do
    if (← instantiateMVars ld.type).isConstOf ``TcpRowKept.Seat then return some (← Term.exprToSyntax ld.toExpr)
  return none

/-- `TcpRowKept.f h` for the lemma `l` of `f`: a row's says when a number is chosen, a ring's does not. One that asks whether the
call may open is told so by the context, or it is read for what else it says. One that asks for a row opened passively finds
that in context, or that the row returns to LISTEN. -/
def TcpRowKept.factOf (l : Name) (h : Term) : TacticM Term := withMainContext do
  let asks ← forallTelescope (← getConstInfo l).type fun xs _ => xs.mapM fun x => x.fvarId!.getUserName
  unless asks.contains `seat do return ← `($(mkIdent l) $h)
  let seat ← match ← TcpRowKept.seat? with
    | some seat => pure seat
    | none => `(default)
  if asks.contains `passive then
    return ← `($(mkIdent l) (seat := $seat) $h (by first
      | assumption
      | exact ((TcpLayerReturnsToListen.returnsToListen_iff _).mp (Library.ok_inj
          ((TcpLayerReturnsToListen.returns_to_listen_eq _ _ _ _ _).symm.trans (by assumption)))).1
      | rfl))
  if asks.contains `listening then
    return ← `($(mkIdent l) (seat := $seat) $h (by assumption) (by first | assumption | exact trivial))
  if asks.contains `unsent && asks.contains `within then return ← `($(mkIdent l) (seat := $seat) $h
    ((Library.ok_inj ((TcpEffect.syn_unsent_eq _ _ _ _ _).symm.trans (by assumption))).trans
      (by first | rfl | assumption | simp_all only [Bool.and_eq_true]))
    (by first | exact .refl | exact .taking))
  if asks.contains `within then return ← `($(mkIdent l) (seat := $seat) $h (by first | exact .refl | exact .taking))
  if asks.contains `new then return ← `($(mkIdent l) (seat := $seat) $h (by first
    | assumption
    | exact of_decide_eq_true (Bool.and_eq_true_iff.mp (by assumption)).1))
  if asks.contains `dialling then return ← `($(mkIdent l) (seat := $seat) $h (by first
    | assumption
    | exact (TcpEffect.state_of_seated (by assumption)).trans (by assumption)))
  if asks.contains `past then return ← `($(mkIdent l) (seat := $seat) $h (by rintro (h | h) <;> cases h))
  if asks.contains `sends then return ← `($(mkIdent l) (seat := $seat) $h (by assumption))
  unless asks.contains `opens do return ← `($(mkIdent l) (seat := $seat) $h)
  if let some opens ← findLocalDeclWithType? (← Term.elabTerm (← `(TcpRowKept.Seat.opens $seat)) none) then
    return ← `($(mkIdent l) (seat := $seat) $h $(← Term.exprToSyntax (.fvar opens)))
  `($(mkIdent l) (seat := TcpRowKept.Seat.opening $seat) $h trivial)

/-- `kept_fact h`: for `h : f … = ok v`, the fact `TcpRowKept.f h`. -/
elab "kept_fact " h:ident : tactic => withMainContext do
  let ld ← getLocalDeclFromUserName h.getId
  let some l ← TcpRowKept.lemmaOf? ld.type | throwError "kept_fact: no lemma for {ld.type}"
  evalTactic (← `(tactic| have := $(← TcpRowKept.factOf l h)))

/-- `kept_facts`: the fact `TcpRowKept.f h` of every hypothesis
`h : f … = ok v` whose `f` has one. -/
elab "kept_facts" : tactic => withMainContext do
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    if let some l ← TcpRowKept.lemmaOf? ld.type then
      let t ← Term.exprToSyntax ld.toExpr
      evalTactic (← `(tactic| have := $(← TcpRowKept.factOf l t)))

syntax "kept_inner" : tactic
syntax "kept_sub " ident : tactic

/-- A type whose values hold a row or a ring: a row, a ring, a pair of
them, or a result of one. -/
def TcpRowKept.answersRow (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ body => do
    let rec holds (e : Expr) (fuel : Nat) : Bool :=
      match fuel with
      | 0 => false
      | fuel + 1 =>
        e.isAppOf ``fictionet_layer_tcp.conn.Conn || e.isAppOf ``fictionet_layer_tcp.ring.Ring ||
          e.isAppOf ``fictionet_layer_tcp.assemble.Runs ||
          ((e.isAppOf ``Prod || e.isAppOf ``Aeneas.Std.Result) && e.getAppArgs.any (holds · fuel))
    return holds body 8

/-- `kept_unfold_h`: for `h : ok (D …) = ok v` with `D` an effect file's
definition of the answer, `D` unfolded in `h`, a conditional answer split
into its branches (`ok_ite`). -/
elab "kept_unfold_h" : tactic => withMainContext do
  let ld ← getLocalDeclFromUserName `h
  let some (_, lhs, _) := (← instantiateMVars ld.type).eq? | throwError "kept_unfold_h: not an equation"
  unless lhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do throwError "kept_unfold_h: not an answer"
  let .const d _ := (lhs.getArg! 1).getAppFn | throwError "kept_unfold_h: no definition"
  unless TcpRowKept.isOurs (← getEnv) d do throwError "kept_unfold_h: not an effect definition"
  evalTactic (← `(tactic| unfold $(mkIdent d):ident at $(mkIdent `h):ident))
  evalTactic (← `(tactic| try simp only [TcpRowKept.ok_ite] at $(mkIdent `h):ident))

set_option hygiene false in
/-- Walk `h : <block> = ok v` to its exits, `v` named in the goal. -/
macro_rules
  | `(tactic| kept_inner) => `(tactic| (
    repeat' (first
      | (have hp := Library.ok_inj h
         (try simp only [Prod.mk.injEq] at hp); (try cases_type* And); subst_vars; kept_close)
      | (kept_fact h; kept_close)
      | (with_reducible (have hb := Library.bind_ok_inv h; obtain ⟨_, hv, h⟩ := hb); split_pairs; kept_sub hv)
      | with_reducible (have hi := TcpLayerWalk.ite_cases h; rcases hi with ⟨_, h⟩ | ⟨_, h⟩)
      | (simp only [Aeneas.Std.uncurry_apply_pair] at h)
      | (have hi := TcpLayerWalk.ite_cases h; rcases hi with ⟨_, h⟩ | ⟨_, h⟩)
      | (have hb := Library.bind_ok_inv h; obtain ⟨_, hv, h⟩ := hb; split_pairs; kept_sub hv)
      | (split at h)
      | kept_unfold_h
      | (dsimp only at h))))

set_option hygiene false in
elab_rules : tactic
  | `(tactic| kept_sub $h:ident) => withMainContext do
    let ld ← getLocalDeclFromUserName h.getId
    if (← TcpRowKept.lemmaOf? ld.type).isSome then
      evalTactic (← `(tactic| kept_fact $h))
      return
    for v in ← TcpRowKept.answered ld.fvarId do
      let vs ← Term.exprToSyntax v
      let ty ← whnfR (← inferType v)
      let claim ← if ty.isAppOf ``fictionet_layer_tcp.ring.Ring then
          `(($vs).storage = self.send_buffer.storage)
        else if ty.isAppOf ``fictionet_layer_tcp.assemble.Runs then
          `(TcpEffect.runsPlaces $(← TcpRowKept.runsInst) ($vs).rows =
            TcpEffect.runsPlaces $(← TcpRowKept.runsInst) self.sacked.rows)
        else do
          let some seat ← TcpRowKept.seat? | throwError "kept_sub: no seat"
          `(TcpRowKept.RowKept $(← TcpRowKept.runsInst) $seat $vs self)
      let claimE ← Term.withoutErrToSorry <| Term.elabTermAndSynthesize claim (some (mkSort 0))
      let pf ← mkFreshExprMVar claimE
      let saved ← saveState
      try
        let rest ← Tactic.run pf.mvarId! (evalTactic (← `(tactic| (have h := $h; kept_inner))))
        unless rest.isEmpty do throwError "kept_sub: the walk left goals"
        liftMetaTactic fun g => do
          let g ← g.assert `this claimE (← instantiateMVars pf)
          let (_, g) ← g.intro1P
          return [g]
      catch _ => saved.restore

/-- `kept_split h`: for `h : <step> = ok v` answering a row or a ring, the
fact of the step: its `TcpRowKept` lemma, or, for a step written
inline, the step split into its cases, each read the same way. -/
syntax "kept_split " ident : tactic

set_option hygiene false in
elab_rules : tactic
  | `(tactic| kept_split $h:ident) => focus <| withMainContext do
    let ld ← getLocalDeclFromUserName h.getId
    if (← TcpRowKept.answered ld.fvarId).isEmpty then return
    if (← TcpRowKept.lemmaOf? ld.type).isSome then
      evalTactic (← `(tactic| kept_fact $h))
      return
    let some (_, lhs, _) := (← instantiateMVars ld.type).eq? | return
    let .const n _ := lhs.getAppFn | return
    let ht : Term := ⟨h.raw⟩
    let saved ← saveState
    try
      if n == ``Aeneas.Std.Result.ok then
        evalTactic (← `(tactic| have hp := Library.ok_inj $ht))
        evalTactic (← `(tactic| try simp only [Prod.mk.injEq] at hp))
        evalTactic (← `(tactic| try cases_type* And))
        evalTactic (← `(tactic| subst_vars))
      else if n == ``ite then
        evalTactic (← `(tactic| have hi := TcpLayerWalk.ite_cases $ht))
        evalTactic (← `(tactic| rcases hi with ⟨-, $h:ident⟩ | ⟨-, $h:ident⟩))
        evalTactic (← `(tactic| all_goals kept_split $h))
      else if n == ``Bind.bind || n == ``Aeneas.Std.bind then
        evalTactic (← `(tactic| have hb := Library.bind_ok_inv $ht))
        evalTactic (← `(tactic| obtain ⟨_, hw, $h:ident⟩ := hb))
        evalTactic (← `(tactic| split_pairs))
        evalTactic (← `(tactic| kept_split hw))
        evalTactic (← `(tactic| kept_split $h))
      else if ← isMatcher n then
        evalTactic (← `(tactic| split at $ht:term))
        evalTactic (← `(tactic| all_goals kept_split $h))
    catch _ => saved.restore

/-- `kept_split_any`: every hypothesis `<step> = ok v` answering a row or a
ring whose step is written inline (a conditional, a `match`, a `do` block),
split into its cases (`kept_split`). -/
elab "kept_split_any" : tactic => do
  let g ← getMainGoal
  let cands ← g.withContext do
    let mut out : Array FVarId := #[]
    for ld in ← getLCtx do
      if ld.isImplementationDetail then continue
      let ty ← instantiateMVars ld.type
      let some (_, lhs, _) := ty.eq? | continue
      let .const n _ := lhs.getAppFn | continue
      if (← TcpRowKept.lemmaOf? ty).isSome then continue
      unless n == ``ite || n == ``Bind.bind || n == ``Aeneas.Std.bind || (← isMatcher n) do
        continue
      if (← TcpRowKept.answered ld.fvarId).isEmpty then continue
      out := out.push ld.fvarId
    return out
  let mut g := g
  let mut names : Array Name := #[]
  for fv in cands do
    let nm := Name.mkSimple s!"hsplit{names.size}"
    g ← g.rename fv nm
    names := names.push nm
  replaceMainGoal [g]
  for nm in names do
    evalTactic (← `(tactic| all_goals kept_split $(mkIdent nm)))

/-- `kept_unfold_hyps`: every hypothesis `D … = ok v` whose `D` is an
effect file's definition of a step answering a row (a block the effect
lemma names), unfolded, so that its steps are read as the body's. -/
elab "kept_unfold_hyps" : tactic => do
  let g ← getMainGoal
  let (g, names) ← g.withContext do
    let env ← getEnv
    let mut g := g
    let mut names : Array Name := #[]
    for ld in ← getLCtx do
      if ld.isImplementationDetail then continue
      let ty ← instantiateMVars ld.type
      let some (_, lhs, rhs) := ty.eq? | continue
      unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
      let .const n _ := lhs.getAppFn | continue
      unless TcpRowKept.isOurs env n do continue
      let some (.defnInfo v) := env.find? n | continue
      unless ← TcpRowKept.answersRow v.type do continue
      let nm := Name.mkSimple s!"hunf{names.size}"
      let g1 ← g.rename ld.fvarId nm
      if let some g2 ← observing? (g1.withContext do
          let some ld' := (← getLCtx).findFromUserName? nm | throwError "lost"
          unfoldLocalDecl g1 ld'.fvarId n) then
        g := g2
        names := names.push nm
      else g := g1
    return (g, names)
  replaceMainGoal [g]
  -- The bodies' `have`s inlined, so that their steps are binds.
  for nm in names do
    evalTactic (← `(tactic| try dsimp only at $(mkIdent nm):ident))

/-- `kept_subs`: the fact of every block `kept_unfold_hyps` opened,
by the walk (`kept_sub`). -/
elab "kept_subs" : tactic => withMainContext do
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    if let .str _ s := ld.userName then
      if s.startsWith "hunf" then evalTactic (← `(tactic| kept_sub $(mkIdent ld.userName):ident))

/-- `kept_auto`: close the goal (as `kept_close` does) from
the facts of the hypotheses, splitting the steps written inline
when the facts alone do not reach it. -/
macro "kept_auto" : tactic => `(tactic| (kept_unfold_hyps; kept_facts; kept_subs; first | kept_close |
  (kept_split_any <;> (kept_facts; kept_close))))

set_option hygiene false in
/-- Walk `h : <block> = ok r` to its exits, each closing on what it keeps of `self`. -/
macro "kept_walk" : tactic => `(tactic| kept_inner)

/-! ## Reading a function through its effect lemma

A lemma here never unfolds the function it is about: it rewrites `h` with
the function's effect lemma (its `_eq` or its `_effect`, in the function's
effect file) and reads what that states. An `_eq` leaves `h : <block> = ok r`,
walked as above; an `_effect` leaves `h` a run, split into its outcomes
(`kept_cases`), each closed from the facts of the calls it states. -/

/-- Split every hypothesis that is a run (a non-recursive inductive
proposition: an effect file's `…Run`, `∧`, `∃`, `∨`) into its cases, the
variables its equations fix substituted, until none is left. -/
partial def TcpRowKept.casesRuns (g : MVarId) (old : FVarIdSet) (fuel : Nat) :
    MetaM (List MVarId) :=
  g.withContext do
  if fuel == 0 then return [g]
  for ld in ← getLCtx do
    if ld.isImplementationDetail || old.contains ld.fvarId then continue
    let ty ← whnfR (← instantiateMVars ld.type)
    let .const n _ := ty.getAppFn | continue
    if n == ``Eq || n == ``HEq || n == ``True then continue
    let some (.inductInfo iv) := (← getEnv).find? n | continue
    if iv.isRec then continue
    unless ← isProp ty do continue
    let some subs ← observing? (g.cases ld.fvarId) | continue
    let mut out : List MVarId := []
    for sg in subs do
      let sg ← try substVars sg.mvarId catch _ => pure sg.mvarId
      out := out ++ (← TcpRowKept.casesRuns sg old (fuel - 1))
    return out
  return [g]

/-- `kept_cases`: every run in context split into its outcomes. -/
elab "kept_cases" : tactic => do
  let gs ← TcpRowKept.casesRuns (← getMainGoal) {} 64
  replaceMainGoal gs

/-- `kept_rels`: for every run `R … row'` in context answering a row (an
effect file's relation for one stage of the function), the fact
`RowKept eM row' row` for the first row `row` it is stated from that the stage keeps: the run split into its
outcomes on its own, each closed as above. The stages are read one at a
time, so their outcomes do not multiply. -/
elab "kept_rels" : tactic => withMainContext do
  let isConn (e : Expr) : MetaM Bool := do
    return (← whnfR (← inferType e)).isAppOf ``fictionet_layer_tcp.conn.Conn
  let isRing (e : Expr) : MetaM Bool := do
    return (← whnfR (← inferType e)).isAppOf ``fictionet_layer_tcp.ring.Ring
  let store (e : Expr) : TacticM Term := do
    let s ← Term.exprToSyntax e
    if ← isRing e then `(($s).storage) else `(($s).send_buffer.storage)
  let kept (o p : Expr) : TacticM Term := do
    if (← isRing o) || (← isRing p) then `($(← store o) = $(← store p))
    else do
      let some seat ← TcpRowKept.seat? | throwError "kept_rels: no seat"
      `(TcpRowKept.RowKept $(← TcpRowKept.runsInst) $seat $(← Term.exprToSyntax o) $(← Term.exprToSyntax p))
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars ld.type)
    let .const n _ := ty.getAppFn | continue
    if n == ``Eq || n == ``HEq || n == ``True then continue
    let some (.inductInfo iv) := (← getEnv).find? n | continue
    if iv.isRec then continue
    unless ← isProp ty do continue
    let args := ty.getAppArgs
    if args.isEmpty then continue
    let mut found := false
    for oi in (List.range args.size).reverse do
      if found then break
      let o := args[oi]!
      unless (← isConn o) || (← isRing o) do continue
      for pi in (List.range oi).reverse do
        let p := args[pi]!
        unless (← isConn p) || (← isRing p) do continue
        let claim ← kept o p
        let claimE ← Term.withoutErrToSorry <| Term.elabTermAndSynthesize claim (some (mkSort 0))
        let pf ← mkFreshExprMVar claimE
        let old : FVarIdSet := (← getLCtx).foldl (init := {}) fun s d =>
          if d.fvarId == ld.fvarId then s else s.insert d.fvarId
        let saved ← saveState
        try
          let gs ← TcpRowKept.casesRuns pf.mvarId! old 16
          for sg in gs do
            let rest ← Tactic.run sg <| withoutRecover <|
              evalTactic (← `(tactic| ((try subst_vars); kept_auto)))
            unless rest.isEmpty do throwError "kept_rels: goals left"
          liftMetaTactic fun g => do
            let g ← g.assert `this claimE (← instantiateMVars pf)
            let (_, g) ← g.intro1P
            return [g]
          found := true
          break
        catch _ => saved.restore

set_option hygiene false in
/-- Close the goal from `h`, rewritten by an effect lemma: a block
`<block> = ok r` is walked (the effect file's definitions of its rows
unfolded first when the walk needs them), a run is split into its outcomes. -/
macro "kept_run" : tactic => `(tactic| first
  | (kept_walk; done)
  | (cases h <;> (try subst_vars) <;> kept_rels <;> kept_auto)
  | (kept_cases <;> (try subst_vars) <;> kept_auto))

set_option hygiene false in
/-- `kept_read L`: read `h : f … = ok r` through `f`'s effect lemma `L`. -/
macro "kept_read " l:term : tactic => `(tactic| (rw [$l:term] at h; kept_run))
