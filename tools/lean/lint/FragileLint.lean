import FragileLint.Module

/-!
The fragile-proof lint, as a Lean plugin.

A package turns it on with one line of its lakefile (and the `require` that
names this package):

```
require toolsLint from "<path to>/tools/lean/lint"

package myPackage where
  plugins := #[`@toolsLint/FragileLint:shared]
```

Lake then loads this library into every `lean` run of the package's
modules, and each command of a hand-written module is checked: every site
`FragileLint.Sites` refuses is an error, so the module fails to build. Without
the line the package builds as before. Generated modules are exempt: those
under a `generated/` folder and those whose name starts with `Fictionet` (the
Aeneas translation and the pz modules). The lint reads no option, so a file
cannot turn it off.

The site inventory (`cargo xtask lint sites`) runs the same walk with
`-Dweak.fragile.sites=<folder>`. Then nothing is reported: every site,
refused or not, is written to that folder as one JSON object per line:
`file`, `module`, `line`, `col`, `end_line`, `end_col` (lines from 1, columns
from 0, in code points), `rule`, `shape`, `name` (what the site touches),
`size` (depth, slots, conjuncts or lines), `decl` (the declaration of the
command) and `refused`. Each linter run writes a file of its own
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

/-- Whether the module being built is generated, hence exempt. -/
def exempt : CommandElabM Bool := do
  let file ← getFileName
  return generatedModule (← getMainModule) ||
    (file : System.FilePath).components.contains "generated"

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
    ("refused", s.refused)]).compress

/-- How many inventory files this process has written. -/
initialize writes : IO.Ref Nat ← IO.mkRef 0

/-- Report the refused sites, or, for the inventory, write every site to
`<folder>/<part>.jsonl`. -/
def emit (sites : Array Site) (decl : Name) (part : String) : CommandElabM Unit := do
  let out := fragile.sites.get (← getOptions)
  if out.isEmpty then
    for s in sites do
      if s.refused then logErrorAt s.ref s.message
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
    if ← exempt then return
    let ix := index (← getInfoTrees)
    let sites ← commandSites stx ix
    let decl := (declsOf (← getEnv) (← getCurrNamespace) stx)[0]?.map (·.1) |>.getD .anonymous
    emit sites decl (toString ((stx.getPos?.map (·.byteIdx)).getD 0))

/-- The module linter: the checks of the whole file. -/
def fragileModuleLinter : ModuleLinter where
  name := `FragileLint.fragileModuleLinter
  run cmds := do
    if ← exempt then return
    let some ref := cmds[0]? | return
    emit (← moduleSites ref) .anonymous "module"

initialize addLinter fragileLinter
initialize addModuleLinter fragileModuleLinter

end FragileLint
