import FragileLint.Module

/-!
The fragile-proof lint, as a Lean plugin.

The root `lakefile.lean` loads it into every hand-written library
(`plugins := #[`@fictionet/FragileLint:shared]`); the libraries Charon,
Aeneas and `cargo xtask aeneas` write (each crate's translation and its
`<Module>Pz`) do not load it. Lake then runs it on every command of those
libraries' modules:

- the `limit` rule (`FragileLint.Sites`) is always on: a `set_option` that
  raises a resource limit or skips a check, `unlock_limits`, a tactic
  configuration raising `maxSteps`, `run_cmd`, `run_elab`, `run_meta`, or
  meta code naming a function that changes the options or the scope (an
  `elab`, a command elaborator, a macro helper, an `#eval`) is an error, so
  the module fails to build and `lake build` fails;
- the other rules (the fragile proof shapes) are errors only in a library
  whose `leanOptions` set `fragile.enabled`; the `strict` sites (rules added
  after packages switched the lint on: chained reads and builds, `rfl`
  unfolding, restated lemmas) only where `fragile.strict` is set too (the
  lint's own tests); the `restated` rule also where `fragile.restated` is
  set (each package once it has no copy of a shared lemma).

The plugin reads no option a file could use to turn the `limit` rule off,
and a file that sets one of the lint's options (`fragile.*`) breaks that rule:
the switches belong to the library's `leanOptions`. One of them,
`fragile.meta`, is for the libraries that are checkers or tools written as
meta code, not proofs (`toolsAcceptance`, `FragileLint` itself): there, naming a meta
function that changes the options or the scope (the `meta` sites of the
`limit` rule) is allowed, since the tool sets its own
heartbeat budget; `set_option`, `unlock_limits` and `run_cmd` stay refused.
`cargo xtask verify` refuses `fragile.meta` in any other library.

The site inventory (`cargo xtask lint sites`) runs the same walk with
`-Dweak.fragile.sites=<folder>`. Then nothing is reported: every site,
refused or not, is written to that folder as one JSON object per line:
`file`, `module`, `line`, `col`, `end_line`, `end_col` (lines from 1, columns
from 0, in code points), `rule`, `shape`, `name` (what the site touches),
`size` (depth, slots, conjuncts or lines), `decl` (the declaration of the
command), `refused` and `strict`. Each linter run writes a file of its own
(`<offset>-<n>.jsonl`, by the command's first byte and a count of the files
written; `module-<n>.jsonl` for the checks of the whole file), so runs at
the same time never share a file.
-/

open Lean Elab Command

namespace FragileLint

register_option fragile.sites : String := {
  defValue := ""
  descr := "write every fragile site of this module to files in this folder (one JSON object per line) instead of reporting the refused ones"
}

register_option fragile.enabled : Bool := {
  defValue := false
  descr := "report the fragile proof shapes too, not only raised limits (set in a library's leanOptions)"
}

register_option fragile.strict : Bool := {
  defValue := false
  descr := "with fragile.enabled, report the strict sites too (the rules added after packages switched the lint on)"
}

register_option fragile.meta : Bool := {
  defValue := false
  descr := "the library is a checker or tool written as meta code, not proofs: naming a meta function that changes the options or the scope is allowed (set in a library's leanOptions; set_option, unlock_limits, run_cmd, run_elab and run_meta stay refused)"
}

/-- The JSON line of a site. -/
def siteJson (fileMap : FileMap) (file : String) (mod : Name) (decl : Name) (s : Site) : String :=
  let (l, c, el, ec) := match s.ref.getRange? with
    | some r =>
      let a := fileMap.toPosition r.start
      let b := fileMap.toPosition r.stop
      (a.line, a.column, b.line, b.column)
    | none => (1, 0, 1, 0)
  (Json.mkObj [("file", file), ("module", mod.toString), ("line", l), ("col", c),
    ("end_line", el), ("end_col", ec), ("rule", s.rule), ("shape", s.shape),
    ("name", s.name.toString), ("size", s.size), ("decl", decl.toString),
    ("refused", s.refused), ("strict", s.strict)]).compress

/-- How many inventory files this process has written. -/
initialize writes : IO.Ref Nat ← IO.mkRef 0

/-- Report the refused sites, or, for the inventory, write every site to
`<folder>/<part>.jsonl`. -/
def emit (sites : Array Site) (decl : Name) (part : String) : CommandElabM Unit := do
  let out := fragile.sites.get (← getOptions)
  -- A tool library's meta code may set its own options (`fragile.meta`).
  let sites := if fragile.meta.get (← getOptions) then
      sites.map fun s => if s.shape == "meta" then { s with refused := false } else s
    else sites
  if out.isEmpty then
    let all := fragile.enabled.get (← getOptions)
    let strict := fragile.strict.get (← getOptions)
    let restated := fragile.restated.get (← getOptions)
    for s in sites do
      if s.refused && ((all && (strict || !s.strict)) || s.rule == "limit" ||
          (s.rule == "restated" && restated)) then
        logErrorAt s.ref s.message
  else if !sites.isEmpty then
    let fileMap ← getFileMap
    let file ← getFileName
    let mod ← getMainModule
    let text := sites.foldl (init := "") fun acc s => acc ++ siteJson fileMap file mod decl s ++ "\n"
    -- A command can be linted more than once, by tasks that run at the same
    -- time: each run writes a file of its own.
    let n ← writes.modifyGet fun n => (n, n + 1)
    IO.FS.writeFile ((out : System.FilePath) / s!"{part}-{n}.jsonl") text

/-- The command linter: the sites of each command. -/
def fragileLinter : Linter where
  name := `FragileLint.fragileLinter
  run stx := do
    let ix := index (← getInfoTrees)
    let sites ← commandSites stx ix
    let decl := (declsOf (← getEnv) (← getCurrNamespace) stx)[0]?.map (·.1) |>.getD .anonymous
    emit sites decl (toString ((stx.getPos?.map (·.byteIdx)).getD 0))

/-- The module linter: the checks of the whole file. -/
def fragileModuleLinter : ModuleLinter where
  name := `FragileLint.fragileModuleLinter
  run cmds := do
    let some ref := cmds[0]? | return
    emit (← moduleSites ref) .anonymous "module"

initialize addLinter fragileLinter
initialize addModuleLinter fragileModuleLinter

end FragileLint
