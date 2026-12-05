import Lean

/-!
Plain names for the fields of a named view: from the names the proofs gave
the facts when they took them apart by position (`hstep` is `step`), or else
from what each fact states (`q'.sending = q.sending` is `sending`,
`Step q.host e r q'.host` is `step`, `n < m` is `n_lt`).
-/

open Lean Meta

namespace FragileFix

/-- `sendAllowed` as `send_allowed`. -/
def snake (s : String) : String :=
  String.ofList <| s.toList.foldl (init := []) fun acc c =>
    if c.isUpper then
      (if acc.isEmpty || acc.getLast? == some '_' then acc else acc ++ ['_']) ++ [c.toLower]
    else acc ++ [c]

/-- The last component of a name, in snake case. -/
def lastWord (n : Name) : String :=
  match n.eraseMacroScopes.componentsRev with
  | .str _ s :: _ => snake s
  | _ :: rest => match rest with
    | .str _ s :: _ => snake s
    | _ => ""
  | [] => ""

/-- A word for a term: the field it reads, the function it applies, the
local it is. -/
partial def termWord (e : Expr) : MetaM String := do
  let e := e.consumeMData
  match e with
  | .proj s i _ =>
    match (getStructureFields (← getEnv) s)[i]? with
    | some f => return lastWord f
    | none => return ""
  | .fvar fv => return lastWord (← fv.getUserName)
  | .lit _ => return "value"
  | _ =>
    match e.getAppFn.consumeMData with
    | .const c _ =>
      if (← getEnv).isProjectionFn c then return lastWord c
      -- `List.length xs` is `length`; a coercion or instance is not a word
      if c.isInternal then return ""
      return lastWord c
    | .fvar fv => return lastWord (← fv.getUserName)
    | _ => return ""

/-- A name for a fact, from what it states. -/
partial def factWord (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  if e.isForall then
    return ← forallTelescope e fun _ b => factWord b
  let e := e.consumeMData
  if let some (_, a, b) := e.eq? then
    let w ← termWord a
    if w.isEmpty then return ← termWord b
    return w
  if let some (a, b) := e.and? then
    return s!"{← factWord a}_and_{← factWord b}"
  if let some (a, b) := e.app2? ``Or then
    return s!"{← factWord a}_or_{← factWord b}"
  if let some (a, b) := e.app2? ``Iff then
    return s!"{← factWord a}_iff_{← factWord b}"
  if let some a := e.not? then return s!"not_{← factWord a}"
  if e.isAppOf ``Exists then
    if let .lam n ty b bi := e.appArg! then
      return ← withLocalDecl n bi ty fun x => factWord (b.instantiate1 x)
  for (c, word) in [(``LT.lt, "lt"), (``LE.le, "le"), (``GT.gt, "gt"), (``GE.ge, "ge"), (``Ne, "ne")] do
    if e.isAppOf c && e.getAppNumArgs ≥ 2 then
      let args := e.getAppArgs
      return s!"{← termWord args[args.size - 2]!}_{word}"
  if e.isAppOf ``Membership.mem && e.getAppNumArgs ≥ 2 then
    -- `a ∈ s` is `Membership.mem s a`
    let args := e.getAppArgs
    return s!"mem_{← termWord args[args.size - 2]!}"
  termWord e

/-- Lean's keywords and the names Lean gives a structure, which a field may
not take. -/
def reserved : List String :=
  ["fun", "at", "by", "do", "from", "have", "if", "then", "else", "in", "let", "match", "with",
   "show", "where", "end", "open", "theorem", "def", "structure", "mk", "rec", "casesOn",
   "recOn", "noConfusion", "of", "to", "sorry", "this", "Type", "Prop", "Sort", "true", "false"]

/-- `w` as a field name, or nothing when it is not a plain word. -/
def fieldWord (w : String) : Option String :=
  let w := (w.splitOn "_").filter (!·.isEmpty) |>.take 4 |> "_".intercalate
  if w.isEmpty || !w.front.isAlpha || !w.all (fun c => c.isAlphanum || c == '_') then none
  else if reserved.contains w then some (w ++ "_fact")
  else some w

/-- The name a proof gave a fact (`hstep`, `h_step`), as a field name:
nothing for `h`, `h1`, `this`, `_` and names of two letters or fewer. -/
def binderWord (n : Name) : Option String :=
  let s := (lastWord n)
  let cs := s.toList
  let s := if s.startsWith "h_" then String.ofList (cs.drop 2)
    else if s.startsWith "h" && (cs.getD 1 ' ').isLower then String.ofList (cs.drop 1) else s
  if s.length ≤ 2 || s == "this" || s.any (·.isDigit) then none else fieldWord s

end FragileFix
