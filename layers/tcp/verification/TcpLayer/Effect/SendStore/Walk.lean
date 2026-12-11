import Library
import FictionetLayerTcp.Groups.assemble_Runs
import FictionetLayerTcp.Groups.ring_Ring
import TcpLayer.Lemmas.Walk

/-! # Walking a translated function for its send buffer's storage

A row's send buffer keeps its storage through every call on the row: the
code writes the send ring only through `clear`, `consume`, `commit` and
`extend`, which move its start and length and keep its storage, and the
octets a user writes go in through `send_room`, outside the row's calls.
`Effect/SendStore/` states it per translated function: `TcpSendStore.<f>`
says that a run of `f` on the row `self` answers a row whose send buffer
has the storage of `self`'s (a ring's own function: a ring with the storage
it was given).

No lemma here unfolds the function it is about: `store_read L` rewrites
`h : f … = ok r` with `f`'s effect lemma `L` (its `_eq` or `_effect`, in the
function's effect file) and reads what `L` states. An `_eq` leaves a block
`h : <block> = ok r`, which `store_walk` walks to its exits: at each step
that answers a row (or a ring) it adds what that step keeps of the storage,
the step's own `TcpSendStore` lemma (`store_fact`), or, for a step written
inline (a conditional or a `match` answering a row), the storage of `self`'s
send buffer, by the same walk (`store_sub`). An `_effect` leaves a run, split
into its outcomes; each stage the run states as a relation of its own is
read on its own (`store_rels`), so the outcomes do not multiply. An exit
closes when its row's storage, read through the facts and the effect file's
definitions of the rows (`store_close`), is `self`'s. -/

open Lean Elab Tactic Meta
open Aeneas Aeneas.Std Result

namespace TcpSendStore

/-- The `TcpSendStore` lemma of the function an equation `f … = ok v` calls,
or of the relation `R …` a hypothesis states. -/
def lemmaOf? (ty : Expr) : MetaM (Option Name) := do
  let ty ← instantiateMVars ty
  let head := match ty.eq? with
    | some (_, lhs, _) => lhs.getAppFn
    | none => ty.getAppFn
  let .const n _ := head | return none
  let l := Name.str `TcpSendStore n.toString
  if (← getEnv).contains l then return some l else return none

/-- The parts of the value `ok v` answers that are rows or rings. -/
partial def parts (e : Expr) : MetaM (List Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``Prod.mk 4 then
    return (← parts (e.getArg! 2)) ++ (← parts (e.getArg! 3))
  let ty ← whnfR (← inferType e)
  if ty.isAppOf ``fictionet_layer_tcp.conn.Conn || ty.isAppOf ``fictionet_layer_tcp.ring.Ring then
    return [e]
  return []

/-- The rows and rings `h : _ = ok v` answers. -/
def answered (h : FVarId) : MetaM (List Expr) := do
  let ty ← instantiateMVars (← h.getType)
  let some (_, _, rhs) := ty.eq? | return []
  let rhs ← whnfR rhs
  unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do return []
  parts (rhs.getArg! 1)

end TcpSendStore

/-- `store_fact h`: for `h : f … = ok v`, the fact `TcpSendStore.f h`. -/
elab "store_fact " h:ident : tactic => withMainContext do
  let ld ← getLocalDeclFromUserName h.getId
  let some l ← TcpSendStore.lemmaOf? ld.type | throwError "store_fact: no lemma for {ld.type}"
  evalTactic (← `(tactic| have := $(mkIdent l) $h))

/-- `store_facts`: the fact `TcpSendStore.f h` of every hypothesis
`h : f … = ok v` whose `f` has one. -/
elab "store_facts" : tactic => withMainContext do
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    if let some l ← TcpSendStore.lemmaOf? ld.type then
      let t ← Term.exprToSyntax ld.toExpr
      evalTactic (← `(tactic| have := $(mkIdent l) $t))
    
syntax "store_inner" : tactic
syntax "store_sub " ident : tactic
syntax "store_close" : tactic

/-- A conditional's send buffer is the send buffer of the branch taken. -/
theorem TcpSendStore.send_buffer_ite {B E : Type} {c : Prop} [Decidable c]
    (a b : fictionet_layer_tcp.conn.Conn B E) :
    (if c then a else b).send_buffer = if c then a.send_buffer else b.send_buffer := by
  split <;> rfl

/-- A conditional's storage is the storage of the branch taken. -/
theorem TcpSendStore.storage_ite {B : Type} {c : Prop} [Decidable c]
    (a b : fictionet_layer_tcp.ring.Ring B) :
    (if c then a else b).storage = if c then a.storage else b.storage := by
  split <;> rfl

/-- A conditional answer is the answer of the branch taken. -/
theorem TcpSendStore.ok_ite {α : Type} {c : Prop} [Decidable c] (a b : α) :
    (ok (if c then a else b) : Result α) = if c then ok a else ok b := by
  split <;> rfl

/-- A conditional pair's second part is the second part of the branch taken. -/
theorem TcpSendStore.snd_ite {α β : Type} {c : Prop} [Decidable c] (a b : α × β) :
    (if c then a else b).2 = if c then a.2 else b.2 := by
  split <;> rfl

/-- A definition of the proof packages (`TcpLayer`), not of the translation. -/
def TcpSendStore.isOurs (env : Environment) (n : Name) : Bool := Id.run do
  let some (.defnInfo _) := env.find? n | return false
  let some idx := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[idx.toNat]!
  return m.getRoot == `TcpLayer

/-- A type whose values hold a row or a ring: a row, a ring, a pair of
them, or a result of one. -/
def TcpSendStore.answersRow (ty : Expr) : MetaM Bool :=
  forallTelescopeReducing ty fun _ body => do
    let rec holds (e : Expr) (fuel : Nat) : Bool :=
      match fuel with
      | 0 => false
      | fuel + 1 =>
        e.isAppOf ``fictionet_layer_tcp.conn.Conn || e.isAppOf ``fictionet_layer_tcp.ring.Ring ||
          ((e.isAppOf ``Prod || e.isAppOf ``Aeneas.Std.Result) && e.getAppArgs.any (holds · fuel))
    return holds body 8

/-- Close `l = r` by a chain of the storage facts `facts` (each `a = b`
with its proof), each link read up to definitional unfolding. -/
partial def TcpSendStore.chain (g : MVarId) (facts : List (Expr × Expr × Expr))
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
        if ← TcpSendStore.chain g'.mvarId! facts fuel then
          g.assign (← mkEqTrans pf g')
          return true
    return false

/-- The storage facts in context (each `_.storage = _`), as simp lemmas. -/
def TcpSendStore.factLemmas : TacticM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
  withMainContext do
  let mut out := #[]
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let ty ← instantiateMVars ld.type
    if let some (_, lhs, _) := ty.eq? then
      if lhs.isAppOf ``fictionet_layer_tcp.ring.Ring.storage then
        let t ← Term.exprToSyntax ld.toExpr
        out := out.push (← `(Lean.Parser.Tactic.simpLemma| $t:term))
  return out

/-- The effect file's definitions at the rows `e` reads the storage of: `D`
in `(D …).send_buffer`, `(D …).storage` or `(D …).2`. -/
def TcpSendStore.headDefs (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let reads : Std.HashSet Name := Std.HashSet.ofList
    [``fictionet_layer_tcp.conn.Conn.send_buffer, ``fictionet_layer_tcp.ring.Ring.storage,
      ``Prod.snd, ``Prod.fst]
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
        if TcpSendStore.isOurs env d && !isMatcherCore env d && !out.contains d then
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
def TcpSendStore.closeThroughDefs : TacticM Unit := do
  let mut fuel := 40
  while fuel > 0 do
    fuel := fuel - 1
    if (← getGoals).isEmpty then return
    let facts ← TcpSendStore.factLemmas
    let all := facts ++ #[← `(Lean.Parser.Tactic.simpLemma| TcpSendStore.send_buffer_ite),
      ← `(Lean.Parser.Tactic.simpLemma| TcpSendStore.storage_ite),
      ← `(Lean.Parser.Tactic.simpLemma| TcpSendStore.snd_ite),
      ← `(Lean.Parser.Tactic.simpLemma| ite_self)]
    evalTactic (← `(tactic| set_option linter.unusedSimpArgs false in try simp only [$all,*]))
    if (← getGoals).isEmpty then return
    -- The rows left may be the storage facts' up to unfolding: chain them.
    let closed ← withMainContext do
      let mut fs : List (Expr × Expr × Expr) := []
      for ld in ← getLCtx do
        if ld.isImplementationDetail then continue
        let ty ← instantiateMVars ld.type
        if let some (_, lhs, rhs) := ty.eq? then
          if lhs.isAppOf ``fictionet_layer_tcp.ring.Ring.storage then fs := fs ++ [(ld.toExpr, lhs, rhs)]
      let g ← getMainGoal
      let saved ← saveState
      if ← TcpSendStore.chain g fs (fs.length + 1) then return true
      saved.restore
      return false
    if closed then
      replaceMainGoal []
      continue
    let heads ← withMainContext do TcpSendStore.headDefs (← instantiateMVars (← getMainTarget))
    if heads.isEmpty then
      evalTactic (← `(tactic| split))
    else
      let ids := heads.map mkIdent
      evalTactic (← `(tactic| unfold $ids*))
  throwError "store_close: the definitions did not close"

/-- Close `x.send_buffer.storage = y.send_buffer.storage` from the storage
facts in context (each `_.storage = _`). -/
elab_rules : tactic
  | `(tactic| store_close) => withMainContext do
    let mut facts : List (Expr × Expr × Expr) := []
    let mut stx : Array Term := #[]
    for ld in ← getLCtx do
      if ld.isImplementationDetail then continue
      let ty ← instantiateMVars ld.type
      if let some (_, lhs, rhs) := ty.eq? then
        if lhs.isAppOf ``fictionet_layer_tcp.ring.Ring.storage then
          facts := facts ++ [(ld.toExpr, lhs, rhs)]
          stx := stx.push (← Term.exprToSyntax ld.toExpr)
    let g ← getMainGoal
    if ← TcpSendStore.chain g facts (facts.length + 1) then
      replaceMainGoal []
      return
    let args ← stx.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    let saved ← saveState
    try
      evalTactic (← `(tactic| (simp only [$args,*]; done)))
    catch _ =>
      saved.restore
      TcpSendStore.closeThroughDefs

/-- `store_unfold_h`: for `h : ok (D …) = ok v` with `D` an effect file's
definition of the answer, `D` unfolded in `h`, a conditional answer split
into its branches (`ok_ite`). -/
elab "store_unfold_h" : tactic => withMainContext do
  let ld ← getLocalDeclFromUserName `h
  let some (_, lhs, _) := (← instantiateMVars ld.type).eq? | throwError "store_unfold_h: not an equation"
  unless lhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do throwError "store_unfold_h: not an answer"
  let .const d _ := (lhs.getArg! 1).getAppFn | throwError "store_unfold_h: no definition"
  unless TcpSendStore.isOurs (← getEnv) d do throwError "store_unfold_h: not an effect definition"
  evalTactic (← `(tactic| unfold $(mkIdent d):ident at $(mkIdent `h):ident))
  evalTactic (← `(tactic| try simp only [TcpSendStore.ok_ite] at $(mkIdent `h):ident))

set_option hygiene false in
/-- Walk `h : <block> = ok v` to its exits, `v` named in the goal. -/
macro_rules
  | `(tactic| store_inner) => `(tactic| (
    repeat' (first
      | (have hp := Library.ok_inj h; (try simp only [Prod.mk.injEq] at hp); (try cases_type* And); subst_vars; store_close)
      | (store_fact h; store_close)
      | (with_reducible (have hb := Library.bind_ok_inv h; obtain ⟨_, hv, h⟩ := hb); split_pairs; store_sub hv)
      | with_reducible (have hi := TcpLayerWalk.ite_cases h; rcases hi with ⟨-, h⟩ | ⟨-, h⟩)
      | (simp only [Aeneas.Std.uncurry_apply_pair] at h)
      | (have hi := TcpLayerWalk.ite_cases h; rcases hi with ⟨-, h⟩ | ⟨-, h⟩)
      | (have hb := Library.bind_ok_inv h; obtain ⟨_, hv, h⟩ := hb; split_pairs; store_sub hv)
      | (split at h)
      | store_unfold_h
      | (dsimp only at h))))

set_option hygiene false in
elab_rules : tactic
  | `(tactic| store_sub $h:ident) => withMainContext do
    let ld ← getLocalDeclFromUserName h.getId
    if (← TcpSendStore.lemmaOf? ld.type).isSome then
      evalTactic (← `(tactic| store_fact $h))
      return
    for v in ← TcpSendStore.answered ld.fvarId do
      let vs ← Term.exprToSyntax v
      let ty ← whnfR (← inferType v)
      let claim ← if ty.isAppOf ``fictionet_layer_tcp.ring.Ring then
          `(($vs).storage = self.send_buffer.storage)
        else `(($vs).send_buffer.storage = self.send_buffer.storage)
      let claimE ← Term.withoutErrToSorry <| Term.elabTermAndSynthesize claim (some (mkSort 0))
      let pf ← mkFreshExprMVar claimE
      let saved ← saveState
      try
        let rest ← Tactic.run pf.mvarId! (evalTactic (← `(tactic| (have h := $h; store_inner))))
        unless rest.isEmpty do throwError "store_sub: the walk left goals"
        liftMetaTactic fun g => do
          let g ← g.assert `this claimE (← instantiateMVars pf)
          let (_, g) ← g.intro1P
          return [g]
      catch _ => saved.restore

/-- `store_split h`: for `h : <step> = ok v` answering a row or a ring, the
storage fact of the step: its `TcpSendStore` lemma, or, for a step written
inline, the step split into its cases, each read the same way. -/
syntax "store_split " ident : tactic

set_option hygiene false in
elab_rules : tactic
  | `(tactic| store_split $h:ident) => focus <| withMainContext do
    let ld ← getLocalDeclFromUserName h.getId
    if (← TcpSendStore.answered ld.fvarId).isEmpty then return
    if (← TcpSendStore.lemmaOf? ld.type).isSome then
      evalTactic (← `(tactic| store_fact $h))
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
        evalTactic (← `(tactic| all_goals store_split $h))
      else if n == ``Bind.bind || n == ``Aeneas.Std.bind then
        evalTactic (← `(tactic| have hb := Library.bind_ok_inv $ht))
        evalTactic (← `(tactic| obtain ⟨_, hw, $h:ident⟩ := hb))
        evalTactic (← `(tactic| split_pairs))
        evalTactic (← `(tactic| store_split hw))
        evalTactic (← `(tactic| store_split $h))
      else if ← isMatcher n then
        evalTactic (← `(tactic| split at $ht:term))
        evalTactic (← `(tactic| all_goals store_split $h))
    catch _ => saved.restore

/-- `store_split_any`: every hypothesis `<step> = ok v` answering a row or a
ring whose step is written inline (a conditional, a `match`, a `do` block),
split into its cases (`store_split`). -/
elab "store_split_any" : tactic => do
  let g ← getMainGoal
  let cands ← g.withContext do
    let mut out : Array FVarId := #[]
    for ld in ← getLCtx do
      if ld.isImplementationDetail then continue
      let ty ← instantiateMVars ld.type
      let some (_, lhs, _) := ty.eq? | continue
      let .const n _ := lhs.getAppFn | continue
      if (← TcpSendStore.lemmaOf? ty).isSome then continue
      unless n == ``ite || n == ``Bind.bind || n == ``Aeneas.Std.bind || (← isMatcher n) do
        continue
      if (← TcpSendStore.answered ld.fvarId).isEmpty then continue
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
    evalTactic (← `(tactic| all_goals store_split $(mkIdent nm)))

/-- `store_unfold_hyps`: every hypothesis `D … = ok v` whose `D` is an
effect file's definition of a step answering a row (a block the effect
lemma names), unfolded, so that its steps are read as the body's. -/
elab "store_unfold_hyps" : tactic => do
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
      unless TcpSendStore.isOurs env n do continue
      let some (.defnInfo v) := env.find? n | continue
      unless ← TcpSendStore.answersRow v.type do continue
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

/-- `store_subs`: the storage fact of every block `store_unfold_hyps` opened,
by the walk (`store_sub`). -/
elab "store_subs" : tactic => withMainContext do
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    if let .str _ s := ld.userName then
      if s.startsWith "hunf" then evalTactic (← `(tactic| store_sub $(mkIdent ld.userName):ident))

/-- `store_auto`: close `x.send_buffer.storage = y.send_buffer.storage` from
the storage facts of the hypotheses, splitting the steps written inline
when the facts alone do not reach it. -/
macro "store_auto" : tactic => `(tactic| (store_unfold_hyps; store_facts; store_subs; first | store_close |
  (store_split_any <;> (store_facts; store_close))))

set_option hygiene false in
/-- Walk `h : <block> = ok r` to its exits, each closing on the storage of
`self`'s send buffer. -/
macro "store_walk" : tactic => `(tactic| store_inner)

/-! ## Reading a function through its effect lemma

A store lemma never unfolds the function it is about: it rewrites `h` with
the function's effect lemma (its `_eq` or its `_effect`, in the function's
effect file) and reads what that states. An `_eq` leaves `h : <block> = ok r`,
walked as above; an `_effect` leaves `h` a run, split into its outcomes
(`store_cases`), each closed from the storage facts of the calls it states. -/

/-- Split every hypothesis that is a run (a non-recursive inductive
proposition: an effect file's `…Run`, `∧`, `∃`, `∨`) into its cases, the
variables its equations fix substituted, until none is left. -/
partial def TcpSendStore.casesRuns (g : MVarId) (old : FVarIdSet) (fuel : Nat) :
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
      out := out ++ (← TcpSendStore.casesRuns sg old (fuel - 1))
    return out
  return [g]

/-- `store_cases`: every run in context split into its outcomes. -/
elab "store_cases" : tactic => do
  let gs ← TcpSendStore.casesRuns (← getMainGoal) {} 64
  replaceMainGoal gs

/-- `store_rels`: for every run `R … row'` in context answering a row (an
effect file's relation for one stage of the function), the storage fact
`row'.send_buffer.storage = row.send_buffer.storage` for the first row `row`
it is stated from that the stage keeps the storage of: the run split into its
outcomes on its own, each closed as above. The stages are read one at a
time, so their outcomes do not multiply. -/
elab "store_rels" : tactic => withMainContext do
  let isConn (e : Expr) : MetaM Bool := do
    return (← whnfR (← inferType e)).isAppOf ``fictionet_layer_tcp.conn.Conn
  let isRing (e : Expr) : MetaM Bool := do
    return (← whnfR (← inferType e)).isAppOf ``fictionet_layer_tcp.ring.Ring
  let store (e : Expr) : TacticM Term := do
    let s ← Term.exprToSyntax e
    if ← isRing e then `(($s).storage) else `(($s).send_buffer.storage)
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
      let os ← store o
      for pi in (List.range oi).reverse do
        let p := args[pi]!
        unless (← isConn p) || (← isRing p) do continue
        let ps ← store p
        let claim ← `($os = $ps)
        let claimE ← Term.withoutErrToSorry <| Term.elabTermAndSynthesize claim (some (mkSort 0))
        let pf ← mkFreshExprMVar claimE
        let old : FVarIdSet := (← getLCtx).foldl (init := {}) fun s d =>
          if d.fvarId == ld.fvarId then s else s.insert d.fvarId
        let saved ← saveState
        try
          let gs ← TcpSendStore.casesRuns pf.mvarId! old 16
          for sg in gs do
            let rest ← Tactic.run sg <| withoutRecover <|
              evalTactic (← `(tactic| ((try subst_vars); store_auto)))
            unless rest.isEmpty do throwError "store_rels: goals left"
          liftMetaTactic fun g => do
            let g ← g.assert `this claimE (← instantiateMVars pf)
            let (_, g) ← g.intro1P
            return [g]
          found := true
          break
        catch _ => saved.restore

set_option hygiene false in
/-- Close the storage goal from `h`, rewritten by an effect lemma: a block
`<block> = ok r` is walked (the effect file's definitions of its rows
unfolded first when the walk needs them), a run is split into its outcomes. -/
macro "store_run" : tactic => `(tactic| first
  | (store_walk; done)
  | (cases h <;> (try subst_vars) <;> store_rels <;> store_auto)
  | (store_cases <;> (try subst_vars) <;> store_auto))

set_option hygiene false in
/-- `store_read L`: read `h : f … = ok r` through `f`'s effect lemma `L`. -/
macro "store_read " l:term : tactic => `(tactic| (rw [$l:term] at h; store_run))
