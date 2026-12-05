import FragileFix.View
import FragileFix.Names

/-!
The text of a named view: the structure and its `of` and `to` lemmas. Names
are printed in full, so the text means the same wherever it is placed. The
structure's name and its field names are left as `⟦NAME⟧` and `⟦F <view>
<i>⟧`: `cargo xtask lint-fix` chooses the field names from every proof that
reads the view, and the structure's name as the place it goes needs.
-/

open Lean Meta

namespace FragileFix

/-- An expression as source text, as it reads at the root namespace with
nothing open (so it means the same wherever it is placed), with the arguments
Lean could not infer back written out, on one line per 100 columns, later
lines indented by 4. -/
def exprText (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  withOptions (fun o => o |>.setBool `pp.fullNames false |>.setBool `pp.analyze true
      |>.setBool `pp.universes false
      |>.setBool `pp.funBinderTypes true |>.setBool `pp.mvars false
      |>.setBool `pp.proofs true) do
    return (Format.nest 4 (← ppExpr e)).pretty 100

/-- The local context with each of `xs` given a plain name: its own without
macro scopes, unless another of `xs` has it. -/
def plainNames (xs : Array Expr) : MetaM LocalContext := do
  let mut lctx ← getLCtx
  let mut taken : Std.HashSet Name := {}
  for x in xs do
    let base := (← x.fvarId!.getUserName).eraseMacroScopes
    let base := if base.isAnonymous || base.isInternal then `x else base
    let mut n := base
    let mut i := 1
    while taken.contains n do
      n := base.appendIndexAfter i
      i := i + 1
    taken := taken.insert n
    lctx := lctx.setUserName x.fvarId! n
  return lctx

/-- The placeholder for field `i` of view `id`. -/
def fieldHole (id : String) (i : Nat) : String := s!"⟦F {id} {i}⟧"

/-- The text of a view, printed: the template (field types as `⟦T i⟧` and
the proposition as `⟦BODY⟧`, so the source's own text can stand in), a name
for each field from what it states, each field's type, and the proposition. -/
structure ViewText where
  template : String
  words : Array String
  types : Array String
  body : String
  deriving Inhabited

/-- The text of `view`; nothing when its names do not print back as source. -/
def viewText (view : View) : MetaM (Option ViewText) := do
  let k := view.params + view.witnesses
  lambdaBoundedTelescope view.body k fun xs rest => do
  withLCtx (← plainNames xs) (← getLocalInstances) do
    let ps := xs.extract 0 view.params
    let fields := spine rest
    let mut structBinders := #[]
    let mut lemmaBinders := #[]
    let mut args := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let ty ← exprText d.type
      let n := d.userName.toString
      args := args.push n
      if d.binderInfo.isInstImplicit then
        structBinders := structBinders.push s!"[{n} : {ty}]"
        lemmaBinders := lemmaBinders.push s!"[{n} : {ty}]"
      else
        structBinders := structBinders.push s!"({n} : {ty})"
        lemmaBinders := lemmaBinders.push s!"\{{n} : {ty}}"
    -- a definition without witnesses: `D xs`, not its unfolding
    let fullBody ← if view.witnesses == 0 then
        instantiateLambda view.full ps
      else pure rest
    let bodyText ← exprText fullBody
    let mut fieldLines := #[]
    let mut words := #[]
    let mut types := #[]
    for i in [:fields.size] do
      fieldLines := fieldLines.push s!"  {fieldHole view.id i} : ⟦T {i}⟧"
      types := types.push (← exprText fields[i]!)
      words := words.push ((fieldWord (← factWord fields[i]!)).getD "fact")
    let names := args.toList
    let h := if names.contains "h" then "facts" else "h"
    let applied := " ".intercalate ("⟦NAME⟧" :: names)
    let case := if view.id.contains '#' then " in one of its cases" else ""
    let binders (bs : Array String) := String.join (bs.toList.map (" " ++ ·))
    let text := s!"/-- The facts `{view.source}` states{case}, by name. -/\n" ++
      s!"structure ⟦NAME⟧{binders structBinders} : Prop where\n" ++
      "\n".intercalate fieldLines.toList ++ "\n\n" ++
      s!"theorem ⟦NAME⟧.of{binders lemmaBinders}\n    ({h} : ⟦BODY⟧) :\n    {applied} := by\n  named_fields\n\n" ++
      s!"theorem ⟦NAME⟧.to{binders lemmaBinders}\n    ({h} : {applied}) :\n    ⟦BODY⟧ := by\n  named_fields\n"
    if (text ++ bodyText ++ String.join types.toList).contains '✝' then return none
    return some { template := text, words, types, body := bodyText }

end FragileFix
