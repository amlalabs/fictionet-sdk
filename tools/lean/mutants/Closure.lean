/-! The proof closure of a theorem, for `cargo xtask mutants`.

`cargo xtask mutants` writes a copy of this file into a Lean package a
mutant names, once, as the module `MutantsClosure<package>`, with the
package's libraries imported above it; for each theorem, a module
`MutantsClosure<package><n>` imports it and holds one
`#eval MutantsClosure.report ...` line. It builds them in the unmutated tree
(see README.md). The report prints:

* `MUTANTS-THEOREM`, the theorem, its module and the axioms it rests on;
* `MUTANTS-RANGES`, one line per module of this repository holding
  declarations that the theorem's statement or proof uses, directly or
  through another one: the module and the source lines of those
  declarations, as `first-last` ranges;
* `MUTANTS-END`, the theorem and the number of `MUTANTS-RANGES` lines.

The report leaves out the generated translation modules (the walk does not
enter them): an error there makes a mutant invalid, whatever the theorem.
It is kept short and printed one theorem per module because a remote build
log has come back cut short when one module printed much more.

A mutant's Lean error refutes the theorem only when it falls inside one of
these ranges. -/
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

/-- Whether the walk enters a constant: one declared in a module of this
repository that is not under a root in `skip`. -/
def ours (env : Environment) (skip : Array Name) (c : Name) : Bool :=
  let m := moduleOf env c
  !m.isAnonymous && !foreign.any (·.isPrefixOf m) && !skip.any (·.isPrefixOf m)

/-- The constants a declaration's type and value use. -/
def uses (info : ConstantInfo) : Array Name :=
  let inType := info.type.getUsedConstants
  match info.value? (allowOpaque := true) with
  | some v => inType ++ v.getUsedConstants
  | none => inType

/-- Every constant the walk enters that `root` uses, directly or through
another such constant, `root` included. -/
def closure (env : Environment) (skip : Array Name) (root : Name) : Array Name := Id.run do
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
        if !seen.contains d && ours env skip d then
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

/-- Prints the report for `t` as one info message; nothing when this
package cannot see `t`. A mutant can name packages that hold different
theorems; `cargo xtask mutants` stops when a theorem is reported by none.
Modules under a root in `skip` (the generated translations) are left out. -/
def report (t : Name) (skip : Array Name) : CoreM Unit := do
  let env ← getEnv
  unless env.contains t do
    return
  let axioms ← collectAxioms t
  let names := ",".intercalate (axioms.toList.map toString)
  let mut byModule : Std.HashMap Name (Array (Nat × Nat)) := {}
  for c in closure env skip t do
    if let some range ← lines c then
      let m := moduleOf env c
      let had := byModule.getD m #[]
      unless had.contains range do
        byModule := byModule.insert m (had.push range)
  let mut text := s!"MUTANTS-THEOREM\t{t}\t{moduleOf env t}\t{names}\n"
  for (m, ranges) in byModule.toList do
    let spans := ",".intercalate (ranges.toList.map fun (a, b) => s!"{a}-{b}")
    text := text ++ s!"MUTANTS-RANGES\t{t}\t{m}\t{spans}\n"
  logInfo (text ++ s!"MUTANTS-END\t{t}\t{byModule.size}")

end MutantsClosure
