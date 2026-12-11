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

`store_walk` proves such a lemma from `h : <f's body> = ok r`: it walks the
body to its exits, and at each step that answers a row (or a ring) it adds
what that step keeps of the storage: the step's own `TcpSendStore` lemma
(`store_fact`), or, for a step written inline (a conditional or a `match`
answering a row), the storage of `self`'s send buffer, by the same walk
(`store_sub`). An exit closes when its row's storage, read through the
facts, is `self`'s. -/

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
    evalTactic (← `(tactic| (simp only [$args,*]; done)))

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

/-- `store_auto`: close `x.send_buffer.storage = y.send_buffer.storage` from
the storage facts of the hypotheses, splitting the steps written inline
when the facts alone do not reach it. -/
macro "store_auto" : tactic => `(tactic| (store_facts; first | store_close |
  (store_split_any; all_goals (store_facts; store_close))))

set_option hygiene false in
/-- Walk `h : <block> = ok r` to its exits, each closing on the storage of
`self`'s send buffer. -/
macro "store_walk" : tactic => `(tactic| store_inner)
