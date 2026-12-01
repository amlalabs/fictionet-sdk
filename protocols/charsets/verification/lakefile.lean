import Lake
open Lake DSL

require codecProofs from "../../../codec/verification"
require protoCharsetsSpec from "../../../rfc/charsets"

package protoCharsets where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoCharsets

@[default_target] lean_lib CharsetsRepertoire
