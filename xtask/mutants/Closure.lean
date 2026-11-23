/-! The proof closure of a theorem, for `cargo xtask mutants`.

`cargo xtask mutants` writes a copy of this file into each Lean package a
mutant names, as the module `MutantsClosure<package>`, with the package's
libraries imported above it and one `#eval MutantsClosure.report #[...]`
line below it, and builds it in the unmutated tree (see README.md). For
each theorem the report prints:

* `MUTANTS-THEOREM`, the theorem, its module and the axioms it rests on;
* `MUTANTS-CLOSURE`, one line per declaration of this repository that the
  theorem's statement or proof uses, directly or through another one: its
  module and the first and last line of its source;
* `MUTANTS-END`, the theorem and the number of closure lines.

A mutant's Lean error refutes the theorem only when it falls inside one of
these declarations. -/
open Lean

namespace MutantsClosure

/-- The root modules of the libraries outside this repository. A patch to
the repository's Rust cannot change them, so the walk does not enter them. -/
def foreign : Array Name :=
  #[`Init, `Lean, `Std, `Lake, `Mathlib, `Aesop, `Qq, `Batteries, `Aeneas, `Plausible,
    `ProofWidgets, `ImportGraph, `LeanSearchClient, `Cli]

/-- The module a constant was declared in; anonymous for this file's own. -/
def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- Whether a constant was declared in a module of this repository. -/
def ours (env : Environment) (c : Name) : Bool :=
  let m := moduleOf env c
  !m.isAnonymous && !foreign.any (·.isPrefixOf m)

/-- The constants a declaration's type and value use. -/
def uses (info : ConstantInfo) : Array Name :=
  let inType := info.type.getUsedConstants
  match info.value? (allowOpaque := true) with
  | some v => inType ++ v.getUsedConstants
  | none => inType

/-- Every constant of this repository that `root` uses, directly or through
another constant of this repository, `root` included. -/
def closure (env : Environment) (root : Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut stack := #[root]
  let mut found := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    found := found.push c
    if let some info := env.find? c then
      for d in uses info do
        if !seen.contains d && ours env d then
          stack := stack.push d
  return found

/-- The first and last source line of a declaration. A constant Lean made
for another one (`foo._proof_1`, `foo.match_1`) has no range of its own;
it takes the range of the nearest prefix that has one. -/
def lines (c : Name) : CoreM (Option (Nat × Nat)) := do
  let mut n := c
  while !n.isAnonymous do
    if let some r ← findDeclarationRanges? n then
      return some (r.range.pos.line, r.range.endPos.line)
    n := n.getPrefix
  return none

/-- Prints the report for each theorem this package can see, one info
message per theorem, ending with `MUTANTS-END` and the number of closure
lines, so a report cut short is seen. A mutant can name packages that hold
different theorems; each package reports those it has, and
`cargo xtask mutants` stops when a theorem is reported by none. -/
def report (theorems : Array Name) : CoreM Unit := do
  let env ← getEnv
  for t in theorems do
    unless env.contains t do
      continue
    let axioms ← collectAxioms t
    let names := ",".intercalate (axioms.toList.map toString)
    let mut text := s!"MUTANTS-THEOREM\t{t}\t{moduleOf env t}\t{names}\n"
    let mut count := 0
    for c in closure env t do
      if let some (first, last) ← lines c then
        text := text ++ s!"MUTANTS-CLOSURE\t{t}\t{moduleOf env c}\t{first}\t{last}\t{c}\n"
        count := count + 1
    logInfo (text ++ s!"MUTANTS-END\t{t}\t{count}")

end MutantsClosure
