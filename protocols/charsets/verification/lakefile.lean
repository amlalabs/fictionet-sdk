import Lake
open Lake DSL

require codecProofs from "../../../codec/verification"
require protoCharsetsSpec from "../../../rfc/charsets"

package protoCharsets where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoCharsetsModules where
  roots := #[
    `FictionetProtoCharsets,
    `CharsetsRepertoire]

