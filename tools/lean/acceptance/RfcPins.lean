import Lean.Data.Json

/-! # Pin manifests

A pin (`(pin := n)` in `#rfc_acceptance`) is the hash of its theorem's
section: the theorem's statement and every constant the statement depends
on outside the generated translation, Aeneas's library and Lean's core,
each with the hash of its meaning and where it lives. The sections are kept
in the acceptance file's manifest, `<Module>.pins` beside `<Module>.lean`,
one per accepted theorem, so a pin that no longer matches is refused with
the constants that changed, not one opaque number:

    theorem <theorem>
    statement <hash of the statement>
    <group> <module> <constant> <hash of its meaning>
    ...

The group is `spec` (an RFC spec library), `framework` (core's forms and the
readings, `frameworkFolders`), `own` (the acceptance file's own library) or
`other`; the module is the one that declares the constant. Constants are
sorted by name, and sections by theorem, a blank line between two.

Each acceptance library's lakefile entry `needs` its manifest as an input
file, so a changed manifest checks the acceptance file again. Only
`cargo xtask update-pin` writes a manifest: with `RFC_ACCEPTANCE_RECORD`
set to a folder, `#rfc_acceptance` writes there each theorem whose pin or
section does not match, and refuses it as before. A section whose theorem
the file no longer checks fails the file (`RfcPinsStale`); update-pin drops
it. -/

namespace RfcPins

open Lean

/-- One constant of a section. -/
structure Entry where
  group : String
  module : String
  constant : String
  hash : UInt64
  deriving Inhabited, BEq

/-- What a pin is the hash of. -/
structure Section where
  /-- The theorem's name. -/
  name : String
  statement : UInt64
  /-- Sorted by constant. -/
  entries : Array Entry
  deriving Inhabited, BEq

def Entry.line (e : Entry) : String := s!"{e.group} {e.module} {e.constant} {e.hash}"

def Section.lines (s : Section) : Array String :=
  #[s!"theorem {s.name}", s!"statement {s.statement}"] ++ s.entries.map (·.line)

def Section.text (s : Section) : String := "\n".intercalate s.lines.toList

/-- The pin of a section: the hash of its text. -/
def Section.pin (s : Section) : UInt64 := hash s.text

/-- An entry line: the group and the module are the first two words, the hash
the last, and the constant what is between (a name may hold spaces inside
`«»`). -/
def parseEntry (line : String) : Option Entry := do
  let words := line.splitOn " "
  guard (words.length ≥ 4)
  let group := words[0]!
  let module := words[1]!
  let hash ← words.getLast!.toNat?
  let constant := " ".intercalate ((words.drop 2).dropLast)
  return { group, module, constant, hash := hash.toUInt64 }

/-- The sections of a manifest's text. -/
def parse (text : String) : Array Section := Id.run do
  let mut found := #[]
  let mut current : Option Section := none
  for line in text.splitOn "\n" do
    if line.startsWith "theorem " then
      if let some s := current then found := found.push s
      current := some { name := (line.drop "theorem ".length).toString, statement := 0, entries := #[] }
    else if line.startsWith "statement " then
      let n := (line.drop "statement ".length).toString.toNat?.getD 0
      current := current.map ({ · with statement := n.toUInt64 })
    else if let some e := parseEntry line then
      current := current.map fun s => { s with entries := s.entries.push e }
  if let some s := current then found := found.push s
  return found

/-- The manifest of an acceptance file. -/
def manifestOf (file : System.FilePath) : System.FilePath := file.withExtension "pins"

/-- The section the manifest records for the theorem `name`, if any. -/
def recorded (manifest : System.FilePath) (name : String) : IO (Option Section) := do
  unless ← manifest.pathExists do return none
  return (parse (← IO.FS.readFile manifest)).find? (·.name == name)

/-- What changed from the section `old` to `new`, one line each, and whether
the statement changed and whether an RFC spec constant was added, removed
or changed (a move to another module alone is no change to the spec). -/
structure Diff where
  lines : Array String := #[]
  statement : Bool := false
  spec : Bool := false

def diff (old new : Section) : Diff := Id.run do
  let mut d : Diff := {}
  if old.statement != new.statement then
    d := { d with lines := d.lines.push "statement: changed", statement := true }
  let find (s : Section) (c : String) := s.entries.find? (·.constant == c)
  for e in new.entries do
    match find old e.constant with
    | none =>
      d := { d with lines := d.lines.push s!"added {e.group} {e.constant} ({e.module})",
                    spec := d.spec || e.group == "spec" }
    | some o =>
      if o.hash != e.hash || o.group != e.group then
        d := { d with lines := d.lines.push s!"changed {e.group} {e.constant} ({e.module})",
                      spec := d.spec || e.group == "spec" || o.group == "spec" }
      else if o.module != e.module then
        d := { d with lines := d.lines.push s!"moved {e.group} {e.constant}: {o.module} -> {e.module}" }
  for o in old.entries do
    if (find new o.constant).isNone then
      d := { d with lines := d.lines.push s!"removed {o.group} {o.constant} ({o.module})",
                    spec := d.spec || o.group == "spec" }
  return d

/-- The largest change under a pin that does not match, as
`cargo xtask update-pin` judges a reason by it. -/
inductive Change where
  /-- No pin yet: `(pin := 0)` and no section recorded. -/
  | new
  /-- No recorded section is the one pinned, so what changed is unknown. -/
  | unknown
  /-- An RFC spec constant was added, removed or changed. -/
  | spec
  /-- The statement changed, and no RFC spec constant. -/
  | statement
  /-- Only the framework's constants or where constants live, or only the
  manifest. -/
  | other
  deriving Inhabited, BEq, Repr

def Change.name : Change → String
  | .new => "new" | .unknown => "unknown" | .spec => "spec" | .statement => "statement"
  | .other => "other"

/-- What `#rfc_acceptance` found about a pin that does not match: the lines
that say what changed, and the largest change. -/
structure Finding where
  lines : Array String
  change : Change

/-- The largest change of a difference. -/
def Diff.change (d : Diff) : Change :=
  if d.spec then .spec else if d.statement then .statement else .other

/-- Compares what is pinned and recorded with the current section. -/
def examine (pinned : UInt64) (recorded : Option Section) (current : Section) : Finding :=
  let pin := current.pin
  match recorded with
  | none =>
    if pinned == 0 then { lines := #["new: no pin yet"], change := .new }
    else if pinned == pin then
      { lines := #["the manifest has no section for it; the pin is unchanged"], change := .other }
    else
      { lines := #["the manifest has no section for it, so what changed is unknown"],
        change := .unknown }
  | some old =>
    let d := diff old current
    if old.pin == pinned then
      { lines := if d.lines.isEmpty then #["the pin differs from the section's hash"] else d.lines,
        change := d.change }
    else if pinned == pin then
      { lines := #["the manifest's section is not the one pinned; the pin is unchanged"] ++ d.lines,
        change := .other }
    else
      { lines := #[s!"the manifest's section is not the one pinned (its hash is {old.pin}); against it:"] ++ d.lines,
        change := .unknown }

/-- The folder `RFC_ACCEPTANCE_RECORD` names, where `cargo xtask update-pin`
reads what `#rfc_acceptance` found. -/
def recordFolder : IO (Option System.FilePath) := do
  return (← IO.getEnv "RFC_ACCEPTANCE_RECORD").filter (!·.isEmpty) |>.map System.FilePath.mk

/-- Writes one finding for `cargo xtask update-pin`: the acceptance file, the
byte range of the pinned number in it, the pins, the current section and
what changed. -/
def record (folder file : System.FilePath) (start stop : Nat) (pinned : UInt64)
    (current : Section) (f : Finding) (comparison : Option String) : IO Unit := do
  IO.FS.createDirAll folder
  let json := Json.mkObj [
    ("theorem", toJson current.name), ("file", toJson file.toString),
    ("pin_start", toJson start), ("pin_stop", toJson stop),
    ("pinned", toJson pinned.toNat), ("pin", toJson current.pin.toNat),
    ("section", toJson current.text), ("changes", toJson f.lines),
    ("change", toJson f.change.name), ("comparison", toJson comparison)]
  IO.FS.writeFile (folder / s!"{hash current.name}.json") (json.compress ++ "\n")

/-- The raw section is written only after its acceptance check passes. -/
def recordRefactorBase (folder : System.FilePath) (snapshot : Section) (comparison : String) :
    IO Unit := do
  IO.FS.createDirAll folder
  let json := Json.mkObj [
    ("theorem", toJson snapshot.name), ("pin", toJson snapshot.pin.toNat),
    ("section", toJson snapshot.text), ("comparison", toJson comparison)]
  IO.FS.writeFile (folder / s!"{hash snapshot.name}.json") (json.compress ++ "\n")

end RfcPins
