import FragileFix.Text
import FragileLint.Shapes

/-!
The rewrites of one command: each positional read or build of a wide
proposition that has a named view, rewritten to use the view's names.

- `obtain ⟨a, b, c, d, e⟩ := h` (and `rcases h with ⟨…⟩`) becomes
  `have s := View.of h` and `have a := s.field` for each slot (`obtain p :=
  s.field` for a slot that is a pattern; nothing for `_` and `-`);
- `rintro ⟨…⟩` becomes `intro s` and the same;
- `h.2.2.1` becomes `(View.of h).field`;
- `⟨a, b, c, d, e⟩` becomes `View.to { field := a, … }`.

A hand-written structure is its own view: `⟨a, b, c, d, e⟩` becomes
`{ field := a, … }`, `s.3` becomes `s.field`, and a pattern taking a `Prop`
structure apart reads each field by name. A theorem's conclusion is not built
through its view (`View.to` cannot infer the view's parameters from it).

A view's leading witnesses stay positional (`obtain ⟨x, y, s⟩ := h`,
`⟨x, y, View.to { … }⟩`), so only views with at most 3 witnesses are used.

The text of a rewrite is a template that `cargo xtask lint-fix` fills in:
`⟦S a b⟧` is the source from byte `a` to byte `b` (with the rewrites inside it),
`⟦F view i⟧` the name of field `i` of a view, `⟦NL⟧` the break between two
tactics, `⟦,⟧` the break between two fields of a structure instance.
-/

open Lean Elab Meta FragileLint

namespace FragileFix

/-- One rewrite: bytes `start` to `stop` of the file become `text`. -/
structure Edit where
  start : Nat
  stop : Nat
  text : String
  views : Array String
  what : String

/-- A wide read or build the tool leaves, and why. -/
structure Left where
  ref : Syntax
  what : String
  why : String

structure State where
  edits : Array Edit := #[]
  lefts : Array Left := #[]
  /-- The views used, by id, with their text (none when it does not print). -/
  views : Std.HashMap String (View × Option ViewText) := {}
  /-- Field names the proofs gave: view, field, name. -/
  names : Array (String × Nat × String) := #[]
  cache : Std.HashMap Name (Array View) := {}

structure Context where
  ix : Index
  env : Environment
  /-- The declarations of the command (their conclusions may have views). -/
  decls : Array Name
  ns : Name

abbrev FixM := ReaderT Context (StateT State IO)

/-- The bytes `stx` spans. -/
def span? (stx : Syntax) : Option (Nat × Nat) :=
  stx.getRange?.map fun r => (r.start.byteIdx, r.stop.byteIdx)

/-- The template of the source of `stx`, in parentheses unless it is one
token or already closed. -/
def src (stx : Syntax) (paren := false) : String :=
  match span? stx with
  | some (a, b) =>
    let closed := stx.isIdent || stx.getKind == `Lean.Parser.Term.paren ||
      stx.getKind == anonKind
    if paren && !closed then s!"(⟦S {a} {b}⟧)" else s!"⟦S {a} {b}⟧"
  | none => "_"

def leave (ref : Syntax) (what why : String) : FixM Unit :=
  modify fun s => { s with lefts := s.lefts.push { ref, what, why } }

/-- Where a type was elaborated: the context and the locals. -/
structure Here where
  ci : ContextInfo
  lctx : LocalContext

/-- Run `x` there. -/
def Here.run {α : Type} (h : Here) (x : MetaM α) : FixM (Option α) := do
  let ci := { h.ci with env := (← read).env }
  try some <$> ci.runMetaM h.lctx x catch _ => return none

/-- Where the info trees elaborated the term `stx`, and what to. -/
def termAt? (stx : Syntax) : FixM (Option (Here × TermInfo)) := do
  let some r := rangeOf? stx | return none
  let some (ci, ti) := (← read).ix.terms[r]? | return none
  return some ({ ci, lctx := ti.lctx }, ti)

/-- The views of constant `c`, computed once. -/
def views (c : Name) : FixM (Array View) := do
  if let some vs := (← get).cache[c]? then return vs
  let some ci := (← read).ix.ctx? | return #[]
  let ci := { ci with env := (← read).env }
  let vs ← try ci.runMetaM {} (viewsOf c) catch _ => pure #[]
  modify fun s => { s with cache := s.cache.insert c vs }
  return vs

/-- The constants whose views may name `ty`: its head, the head of the term
`e?` it is the type of, and the command's declarations. -/
def candidates (ty : Expr) (e? : Option Expr) : FixM (Array Name) := do
  let mut out := #[]
  if let some c := ty.consumeMData.getAppFn.constName? then out := out.push c
  if let some e := e? then
    if let some c := e.consumeMData.getAppFn.constName? then out := out.push c
  return out ++ (← read).decls

/-- The view naming `ty` (a type the info trees give at `stx`), and how
(`full` or `body`). -/
def viewFor? (here : Here) (ty : Expr) (e? : Option Expr) : FixM (Option (View × String)) := do
  for c in ← candidates ty e? do
    for v in ← views c do
      if v.witnesses + v.fields ≤ maxSlots then continue
      let some how ← here.run (matchView v ty) | continue
      if let some how := how then return some (v, how)
  return none

/-- `n` as namespace `ns` (or one around it) reads it. -/
partial def relativeTo (n : Name) : Name → Name
  | .anonymous => n
  | p => if p.isPrefixOf n then n.replacePrefix p .anonymous else relativeTo n p.getPrefix

/-- A wide read or build with no view: what its proposition is, and the
constants looked at. -/
def noView (stx : Syntax) (what : String) (ty : Expr) (e? : Option Expr) : FixM Unit := do
  let head := ty.consumeMData.getAppFn.constName?.getD .anonymous
  let cs ← candidates ty e?
  let views ← cs.mapM fun c => return (c, (← views c).size)
  leave stx what s!"no named view of {head} (constants and their views: {views.toList})"

/-- The fields of `ty` when it is a hand-written structure (not a native
record of the translation), and whether it is a `Prop`: a structure is its
own named view. -/
def structureOf? (here : Here) (ty : Expr) : FixM (Option (Array Name × Bool)) := do
  let env := (← read).env
  let some s := ty.consumeMData.getAppFn.constName? | return none
  unless isStructure env s && !generatedConst env s do return none
  let fields := getStructureFields env s
  if fields.size ≤ 1 then return none
  let some isProp ← here.run (Meta.isProp ty) | return none
  return some (fields, isProp)

/-- The view's name as the command's namespace reads it. -/
def viewName (v : View) : FixM String := do
  return (relativeTo v.name (← read).ns).toString

/-- Record that a rewrite uses `v`, with the view's text. -/
def use (v : View) : FixM Unit := do
  if (← get).views.contains v.id then return
  let some ci := (← read).ix.ctx? | return
  -- printed at the root namespace with nothing open
  let ci := { ci with currNamespace := .anonymous, openDecls := [] }
  let text ← Here.run { ci, lctx := {} } (viewText v)
  modify fun s => { s with views := s.views.insert v.id (v, text.join) }

def fieldRef (v : View) (i : Nat) : String := fieldHole v.id i

/-- The items of a tuple pattern, a tuple in the last place counted in. -/
partial def tupleItems (t : Syntax) : Array Syntax :=
  let els := t[1].getSepArgs
  match els.back?.bind tupleOf? with
  | some inner => els.pop ++ tupleItems inner
  | none => els

/-- The items of an anonymous constructor, one in the last place counted in. -/
partial def anonItems (t : Syntax) : Array Syntax :=
  let els := t[1].getSepArgs
  match els.back? with
  | some last => if last.getKind == anonKind then els.pop ++ anonItems last else els
  | none => #[]

/-- The one pattern of a slot: a name (`one`), `_`, `-`, or another. -/
def slotPattern (lo : Syntax) : Syntax :=
  let pats := items lo[0]
  if lo[1].getNumArgs == 0 && pats.size == 1 then pats[0]! else lo

/-- The tactics that give each field its slot of a pattern: `have x :=
s.field`, `obtain p := s.field`; nothing for `_` and `-`. Slots past the
fields go to the last field as one tuple. -/
def slotTactics (v : View) (s : String) (slots : Array Syntax) : FixM (Array String) := do
  let mut out := #[]
  for i in [:v.fields] do
    let read := s!"{s}.{fieldRef v i}"
    if i + 1 == v.fields && slots.size > v.fields then
      let rest := slots.extract i slots.size |>.map (src ·)
      out := out.push s!"obtain ⟨{", ".intercalate rest.toList}⟩ := {read}"
      continue
    let p := slotPattern slots[i]!
    let k := p.getKind
    if k == `Lean.Parser.Tactic.rcasesPat.one then
      let n := p[0].getId
      if n == `rfl then out := out.push s!"obtain rfl := {read}"
      else
        out := out.push s!"have {n} := {read}"
        modify fun st => { st with names := st.names.push (v.id, i, n.toString) }
    else if k == `Lean.Parser.Tactic.rcasesPat.ignore || k == `Lean.Parser.Tactic.rcasesPat.clear then
      pure ()
    else out := out.push s!"obtain {src slots[i]!} := {read}"
  return out

/-- The names the slots bind. -/
def slotNames (slots : Array Syntax) : Array Name :=
  slots.filterMap fun lo =>
    let p := slotPattern lo
    if p.getKind == `Lean.Parser.Tactic.rcasesPat.one then some p[0].getId else none

/-- A name for the view's value: the hypothesis read, when it is a local the
slots do not bind again, else the view's source in lower camel case. -/
def valueName (v : View) (e? : Option Syntax) (slots : Array Syntax) : String :=
  let taken := slotNames slots
  match e? with
  | some e => if e.isIdent && e.getId.isAtomic && !taken.contains e.getId then e.getId.toString
    else fresh taken
  | none => fresh taken
where
  fresh (taken : Array Name) : String :=
    let base := match v.source.componentsRev with
      | .str _ s :: _ =>
        let cs := s.toList
        String.ofList ((cs.headD 'x').toLower :: cs.tail) ++ "Facts"
      | _ => "facts"
    if taken.contains (.mkSimple base) then base ++ "'" else base

/-- A tuple pattern taking a `Prop` structure apart: each slot from its
field by name. -/
def readStructure (stx : Syntax) (slots : Array Syntax) (e? : Option Syntax) (fields : Array Name) :
    FixM Unit := do
  let taken := slotNames slots
  let (s, head) : String × Array String := match e? with
    | some e =>
      if e.isIdent && e.getId.isAtomic && !taken.contains e.getId then (e.getId.toString, #[])
      else ("facts", #[s!"have facts := {src e}"])
    | none => ("facts", #[s!"intro facts"])
  let mut lines := head
  for i in [:fields.size] do
    let read := s!"{s}.{fields[i]!}"
    if i + 1 == fields.size && slots.size > fields.size then
      let rest := slots.extract i slots.size |>.map (src ·)
      lines := lines.push s!"obtain ⟨{", ".intercalate rest.toList}⟩ := {read}"
      continue
    let p := slotPattern slots[i]!
    let k := p.getKind
    if k == `Lean.Parser.Tactic.rcasesPat.one then
      let n := p[0].getId
      lines := lines.push (if n == `rfl then s!"obtain rfl := {read}" else s!"have {n} := {read}")
    else if k != `Lean.Parser.Tactic.rcasesPat.ignore && k != `Lean.Parser.Tactic.rcasesPat.clear then
      lines := lines.push s!"obtain {src slots[i]!} := {read}"
  let some (a, b) := span? stx | return
  let text := "⟦NL⟧".intercalate lines.toList
  let edit : Edit := { start := a, stop := b, text, views := #[], what := "read" }
  modify fun st => { st with edits := st.edits.push edit }

/-- `obtain ⟨…⟩ := e` (or `rcases e with ⟨…⟩`, or `rintro ⟨…⟩` with `e?`
none): the tactics that read the slots of `tuple` by name. `ty` is the type
read; `intro` whether the value is introduced first. -/
def readTuple (stx tuple : Syntax) (e? : Option Syntax) (here : Here) (ty : Expr)
    (eExpr? : Option Expr) : FixM Unit := do
  let slots := tupleItems tuple
  if let some (fields, true) ← structureOf? here ty then
    if slots.size > maxSlots && slots.size ≥ fields.size then
      readStructure stx slots e? fields
    return
  let some (v, how) ← viewFor? here ty eExpr? |
    if slots.size > maxSlots then noView stx "read" ty eExpr?
  let k := if how == "full" then v.witnesses else 0
  if k > 3 then leave stx "read" s!"{k} witnesses"; return
  if slots.size < k + v.fields then
    leave stx "read" "the pattern binds several facts as one"; return
  let s := valueName v e? slots
  let name ← viewName v
  let head : Array String := match e? with
    | some e =>
      if k == 0 then #[s!"have {s} := {name}.of {src e (paren := true)}"]
      else
        let ws := slots.extract 0 k |>.map (src ·)
        #[s!"obtain ⟨{", ".intercalate ws.toList}, {s}⟩ := {src e}", s!"have {s} := {name}.of {s}"]
    | none =>
      if k == 0 then #[s!"intro {s}", s!"have {s} := {name}.of {s}"]
      else
        let ws := slots.extract 0 k |>.map (src ·)
        #[s!"rintro ⟨{", ".intercalate ws.toList}, {s}⟩", s!"have {s} := {name}.of {s}"]
  let fields ← slotTactics v s (slots.extract k slots.size)
  use v
  let some (a, b) := span? stx | return
  let text := "⟦NL⟧".intercalate (head ++ fields).toList
  let edit : Edit := { start := a, stop := b, text, views := #[v.id], what := "read" }
  modify fun st => { st with edits := st.edits.push edit }

/-- `obtain pat := e` and `rcases e with pat`, with one tuple pattern. -/
def obtainPiece (stx : Syntax) : FixM Unit := do
  let k := stx.getKind
  let (pats, terms, typed) :=
    if k == obtainKind then
      (if stx[1].getNumArgs > 0 then items stx[1][0] else #[],
       if stx[3].getNumArgs > 0 then stx[3][1].getSepArgs else #[],
       stx[2].getNumArgs != 0)
    else
      (if stx[2].getNumArgs > 0 then #[stx[2][1]] else #[],
       stx[1].getSepArgs.map fun t => t[t.getNumArgs - 1],
       stx[1].getSepArgs.any fun t => t.getNumArgs > 1 && t[0].getNumArgs != 0)
  unless pats.size == 1 && terms.size == 1 && !typed do return
  let some tuple := tupleOf? pats[0]! | return
  let e := terms[0]!
  let some (here, ti) ← termAt? e | return
  let some ty ← here.run (do instantiateMVars (← inferType ti.expr)) | return
  readTuple stx tuple (some e) here ty (some ti.expr)

/-- `rintro ⟨…⟩` with one pattern: the type it introduces from the goal. -/
def rintroPiece (stx : Syntax) : FixM Unit := do
  let pats := stx[1].getArgs
  unless pats.size == 1 && stx[2].getNumArgs == 0 do return
  let p := pats[0]!
  unless p.getKind == `Lean.Parser.Tactic.rintroPat.one do return
  let some tuple := tupleOf? p[0] <|> (if p[0].getKind == tupleKind then some p[0] else none) | return
  let ix := (← read).ix
  let some t := tacticAt? ix stx | return
  let some g := t.before.head? | return
  let some ci := ix.ctx? | return
  let some decl := t.mctxBefore.findDecl? g | return
  let here : Here := { ci := { ci with mctx := t.mctxBefore }, lctx := decl.lctx }
  let some (some ty) ← here.run (do
      let target ← whnf (← instantiateMVars decl.type)
      return if target.isForall then some target.bindingDomain! else none) | return
  readTuple stx tuple none here ty none

/-- The steps of a numeric projection chain, from its base out. -/
partial def projSteps (s : Syntax) : List Nat :=
  if s.getKind == projKind then
    match s[2].isFieldIdx? with
    | some i => projSteps s[0] ++ [i]
    | none => []
  else []

/-- `h.2.2.1`: the field the chain reads, and the steps after it. -/
def projPiece (stx : Syntax) : FixM Unit := do
  let (depth, base) := projChain stx
  let fs := projSteps stx
  let some (here, ti) ← termAt? base | return
  let some ty ← here.run (do instantiateMVars (← inferType ti.expr)) | return
  if let some (fields, _) ← structureOf? here ty then
    -- `s.3.1` is `s.field.1`
    if let i :: rest := fs then
      if depth > maxDepth && i ≥ 1 && i ≤ fields.size then
        let some (a, b) := span? stx | return
        let text := s!"{src base (paren := true)}.{fields[i - 1]!}" ++ String.join (rest.map (s!".{·}"))
        let edit : Edit := { start := a, stop := b, text, views := #[], what := "projection" }
        modify fun st => { st with edits := st.edits.push edit }
    return
  let some (v, how) ← viewFor? here ty (some ti.expr) |
    if depth > maxDepth then noView stx "projection" ty (some ti.expr)
  if how == "full" && v.witnesses > 0 then
    leave stx "projection" "a projection through witnesses"; return
  -- walk the conjuncts: `.2` steps to the next field, `.1` takes this one
  let mut idx := 0
  let mut rest := fs
  let mut found := false
  while idx + 1 < v.fields && !found do
    match rest with
    | 1 :: more => rest := more; found := true
    | 2 :: more => rest := more; idx := idx + 1
    | _ => break
  if !found && idx + 1 < v.fields then
    leave stx "projection" "the chain reads several facts as one"; return
  let tail := String.join (rest.map (s!".{·}"))
  use v
  let some (a, b) := span? stx | return
  let text := s!"({← viewName v}.of {src base (paren := true)}).{fieldRef v idx}{tail}"
  let edit : Edit := { start := a, stop := b, text, views := #[v.id], what := "projection" }
  modify fun st => { st with edits := st.edits.push edit }

/-- `⟨a, b, …⟩` building a structure: `{ field := a, … }`. -/
def buildStructure (stx : Syntax) (slots : Array Syntax) (fields : Array Name) : FixM Unit := do
  let mut items := #[]
  for i in [:fields.size] do
    let value := if i + 1 == fields.size && slots.size > fields.size then
        "⟨" ++ ", ".intercalate ((slots.extract i slots.size).map (src ·)).toList ++ "⟩"
      else src slots[i]!
    items := items.push s!"{fields[i]!} := {value}"
  let some (a, b) := span? stx | return
  let text := "{ " ++ "⟦,⟧".intercalate items.toList ++ " }"
  let edit : Edit := { start := a, stop := b, text, views := #[], what := "build" }
  modify fun st => { st with edits := st.edits.push edit }

/-- `⟨a, b, …⟩` building a proposition with a view. -/
def anonPiece (stx : Syntax) : FixM Unit := do
  let slots := anonItems stx
  let some (here, ti) ← termAt? stx | return
  let some ty ← here.run (do
      instantiateMVars (← match ti.expectedType? with
        | some t => pure t
        | none => inferType ti.expr)) | return
  if let some (fields, _) ← structureOf? here ty then
    if slots.size > maxSlots && slots.size ≥ fields.size then
      buildStructure stx slots fields
    return
  let some (v, how) ← viewFor? here ty none |
    if slots.size > maxSlots then noView stx "build" ty none
  if v.before then
    leave stx "build" "builds a theorem's conclusion: `View.to` cannot infer the view's parameters"
    return
  let k := if how == "full" then v.witnesses else 0
  if k > 3 then leave stx "build" s!"{k} witnesses"; return
  if slots.size < k + v.fields then
    leave stx "build" "the constructor gives several facts as one"; return
  let mut fields := #[]
  for i in [:v.fields] do
    let j := k + i
    let value := if i + 1 == v.fields && slots.size > k + v.fields then
        "⟨" ++ ", ".intercalate ((slots.extract j slots.size).map (src ·)).toList ++ "⟩"
      else src slots[j]!
    fields := fields.push s!"{fieldRef v i} := {value}"
  let inst := s!"{← viewName v}.to \{ {"⟦,⟧".intercalate fields.toList} }"
  let text := if k == 0 then inst
    else "⟨" ++ ", ".intercalate ((slots.extract 0 k).map (src ·)).toList ++ s!", {inst}⟩"
  use v
  let some (a, b) := span? stx | return
  let edit : Edit := { start := a, stop := b, text, views := #[v.id], what := "build" }
  modify fun st => { st with edits := st.edits.push edit }

/-- Walk the command: every piece, outside patterns. -/
partial def walk (stx : Syntax) (pattern := false) : FixM Unit := do
  let k := stx.getKind
  if k == obtainKind || k == rcasesKind then obtainPiece stx
  if k == `Lean.Parser.Tactic.rintro then rintroPiece stx
  if k == projKind && (stx[2].isFieldIdx?).isSome then
    projPiece stx
    walk (projChain stx).2
    return
  if k == anonKind && !pattern then anonPiece stx
  -- the patterns of `fun`, `match`, `intro` and `have ⟨…⟩` are not builds
  if k == `Lean.Parser.Term.basicFun then
    walk stx[0] (pattern := true)
    for i in [1:stx.getNumArgs] do walk stx[i]
    return
  if k == `Lean.Parser.Term.matchAlt then
    walk stx[1] (pattern := true)
    for i in [2:stx.getNumArgs] do walk stx[i]
    return
  if k == `Lean.Parser.Tactic.intro then
    walk stx[1] (pattern := true)
    return
  if k == `Lean.Parser.Term.letPatDecl then
    walk stx[0] (pattern := true)
    for i in [1:stx.getNumArgs] do walk stx[i]
    return
  for a in stx.getArgs do walk a (pattern := pattern)

end FragileFix
