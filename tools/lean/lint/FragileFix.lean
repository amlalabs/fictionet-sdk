import FragileFix.Edits

/-!
The rewrite pass of `cargo xtask lint-fix`, as a Lean plugin.

With `-Dweak.fragile.fix=<folder>`, it writes, for each command of the
module, the positional reads and builds of wide propositions it can rewrite
with named views, as JSON lines in `<folder>/<offset>-<n>.jsonl`:

- `{"kind": "edit", start, stop, text, views, what, line, cmd_start, cmd_end}`:
  bytes `start` to `stop` become `text` (a template, `FragileFix.Edits`);
- `{"kind": "view", id, name, place, before, module, line, col, end_line,
  end_col, text, words}`: a view the edits use, the declaration it goes next
  to (`place`, in `module`, at those lines) and its text, with a name for each
  field from what it states (`words`);
- `{"kind": "name", view, field, name}`: the name a proof gave a field;
- `{"kind": "left", line, col, what, why}`: a wide read or build it leaves.

It is a library of its own (`lean_lib FragileFix`), loaded only by
`cargo xtask lint-fix`, so the libraries that load the lint do not rebuild
when it changes.
-/

open Lean Elab Command FragileLint

namespace FragileFix

register_option fragile.fix : String := {
  defValue := ""
  descr := "write the rewrites of positional reads and builds to files in this folder"
}

/-- The declarations a command declares. -/
def commandDecls (env : Environment) (ns : Name) (stx : Syntax) : Array Name :=
  (declIds stx).filterMap fun id =>
    [ns ++ id.getId, id.getId].find? (env.contains ·)

/-- The proof of a theorem, lemma or example: the part the rewrites may
change (statements and definitions stay as they are). -/
partial def proofOf? (stx : Syntax) : Option Syntax :=
  let k := stx.getKind.toString
  if k.endsWith "theorem" || k.endsWith "lemma" || k.endsWith "example" then
    stx.getArgs.find? fun a =>
      let ak := a.getKind
      ak == `Lean.Parser.Command.declValSimple || ak == `Lean.Parser.Command.declValEqns
  else if stx.getKind == `Lean.Parser.Command.declaration then
    proofOf? stx[1]
  else if stx.getKind == `Lean.Parser.Command.in then
    proofOf? stx[2]
  else none

/-- How many files this process has written. -/
initialize writes : IO.Ref Nat ← IO.mkRef 0

def position (fileMap : FileMap) (pos : Nat) : Position :=
  fileMap.toPosition ⟨pos⟩

/-- The JSON lines of a command's rewrites. -/
def lines (stx : Syntax) (s : State) : CommandElabM (Array Json) := do
  let fileMap ← getFileMap
  let env ← getEnv
  let (cs, ce) := (span? stx).getD (0, 0)
  let mut out := #[]
  for e in s.edits do
    out := out.push <| Json.mkObj [("kind", "edit"), ("start", e.start), ("stop", e.stop),
      ("text", e.text), ("views", toJson e.views), ("what", e.what),
      ("line", (position fileMap e.start).line), ("cmd_start", cs), ("cmd_end", ce)]
  for (id, (v, text?)) in s.views.toList do
    let some t := text? | continue
    let some ci := (index (← getInfoTrees)).ctx? | continue
    let ci : ContextInfo := { ci with env := env }
    let ranges ← try ci.runMetaM {} (findDeclarationRanges? v.place) catch _ => pure none
    let some r := ranges | continue
    let main ← getMainModule
    let module := match env.getModuleIdxFor? v.place with
      | some i => env.header.moduleNames[i.toNat]!
      | none => main
    out := out.push <| Json.mkObj [("kind", "view"), ("id", id), ("name", v.name.toString),
      ("place", v.place.toString), ("before", v.before), ("module", module.toString),
      ("line", r.range.pos.line), ("col", r.range.pos.column),
      ("end_line", r.range.endPos.line), ("end_col", r.range.endPos.column),
      ("text", t.template), ("words", toJson t.words), ("types", toJson t.types),
      ("body", t.body), ("witnesses", v.witnesses)]
  for (view, field, name) in s.names do
    out := out.push <| Json.mkObj [("kind", "name"), ("view", view), ("field", field), ("name", name)]
  for l in s.lefts do
    let p := position fileMap ((span? l.ref).getD (0, 0)).1
    out := out.push <| Json.mkObj [("kind", "left"), ("line", p.line), ("col", p.column),
      ("what", l.what), ("why", l.why)]
  return out

/-- The rewrite pass, on each command. -/
def fixLinter : Linter where
  name := `FragileFix.fixLinter
  run stx := do
    let out := fragile.fix.get (← getOptions)
    if out.isEmpty then return
    let env ← getEnv
    let ns ← getCurrNamespace
    let ctx : Context := { ix := index (← getInfoTrees), env, decls := commandDecls env ns stx, ns }
    let some proof := proofOf? stx | return
    let ((), s) ← (walk proof |>.run ctx).run {}
    let ls ← lines stx s
    if ls.isEmpty then return
    let n ← writes.modifyGet fun n => (n, n + 1)
    let pos := (span? stx).map (·.1) |>.getD 0
    let text := ls.foldl (init := "") fun acc j => acc ++ j.compress ++ "\n"
    IO.FS.writeFile ((out : System.FilePath) / s!"{pos}-{n}.jsonl") text

initialize addLinter fixLinter

end FragileFix
