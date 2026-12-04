import FragileLint.Sites

/-!
The checks of a whole file: a `Step/` file importing another `Step/` file,
and a hand-written file over `maxLines` lines.
-/

open Lean Elab Command

namespace FragileLint

/-- The lines of a source text. -/
def lineCount (text : String) : Nat :=
  let n := (text.splitOn "\n").length
  if text.endsWith "\n" then n - 1 else n

/-- The sites of the file, reported at `ref` (its first command). -/
def moduleSites (ref : Syntax) : CommandElabM (Array Site) := do
  let mut out := #[]
  if inFolder (← getMainModule) "Step" then
    for imp in (← getEnv).header.imports do
      if inFolder imp.module "Step" then
        out := out.push <| site "step-import" "import" ref imp.module 0 true s!"fragile proof (step import): this Step/ file imports the Step/ module {imp.module}; move the lemma it needs to a lemma file"
  let lines := lineCount (← getFileMap).source
  if lines > maxLines then
    out := out.push <| site "length" "file" ref .anonymous lines true s!"fragile proof (length): {lines} lines (more than {maxLines}); split the file by topic"
  return out

end FragileLint
