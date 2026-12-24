import RfcAcceptanceCore

/-! # `#statement_pin`

`#statement_pin P` prints the pin of the proposition `P`, for a `#guard_msgs` above it: for each file with a part of the text of
`P`, one hash of the definitions there that `P` rests on, outside the translation of the Rust. They are the entries of the pin of
an `#rfc_acceptance` (`RfcPins.lean`), each with the hash of its meaning. -/

open Lean Elab Command

namespace StatementPin

syntax (name := statementPin) "#statement_pin" ppSpace ident : command

@[command_elab statementPin] def elabStatementPin : CommandElab := fun stx => do
  let `(#statement_pin $id) := stx | throwUnsupportedSyntax
  let context ← RfcAcceptance.context
  let entries ← liftCoreM do
    let statement ← realizeGlobalConstNoOverloadWithInfo id
    return (← RfcAcceptance.pinSection context statement (.const statement [])).entries
  logInfo <| "\n".intercalate <| (entries.toList.map (·.module)).eraseDups.mergeSort.map fun file =>
    s!"{file} {hash ((entries.filter (·.module == file)).map (·.line)).toList}"

end StatementPin
