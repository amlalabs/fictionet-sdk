import Lean
import RfcPins

/-! # Stale pin manifest sections

A section of an acceptance file's manifest (`<Module>.pins`) whose theorem
the file no longer checks with `#rfc_acceptance` is stale. At the end of
each acceptance file, this module linter fails every stale section, so the
manifest holds exactly the file's theorems; `cargo xtask update-pin
<library>` drops them. With `RFC_ACCEPTANCE_RECORD` set it also writes them
down for `update-pin`. -/

open Lean Elab Command

namespace RfcPins

/-- The theorems this file's `#rfc_acceptance` commands named, accepted or
refused. -/
initialize checkedRef : IO.Ref (Std.HashSet String) ← IO.mkRef {}

/-- Records that `#rfc_acceptance` checks the theorem `name` in this file. -/
def noteChecked (name : String) : IO Unit := checkedRef.modify (·.insert name)

/-- The module linter: the manifest's sections the file did not check. -/
def staleLinter : ModuleLinter where
  name := `RfcPins.staleLinter
  run cmds := do
    let some ref := cmds[0]? | return
    let file : System.FilePath := ← getFileName
    let manifest := manifestOf file
    unless ← manifest.pathExists do return
    let checked ← checkedRef.get
    let stale := (parse (← IO.FS.readFile manifest)).filter (!checked.contains ·.name) |>.map (·.name)
    if stale.isEmpty then return
    if let some folder ← recordFolder then
      IO.FS.createDirAll folder
      let json := Json.mkObj [("file", toJson (← IO.FS.realPath file).toString),
        ("stale", toJson stale)]
      IO.FS.writeFile (folder / s!"stale-{hash file.toString}.json") (json.compress ++ "\n")
    for name in stale do
      logErrorAt ref m!"stale pin: {manifest.fileName.getD ""} has a section for {name}, which \
        this file no longer checks with #rfc_acceptance; run `cargo xtask update-pin <library>` \
        to drop it"

initialize addModuleLinter staleLinter

end RfcPins
