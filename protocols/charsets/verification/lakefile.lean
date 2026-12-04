import Lake
open Lake DSL

require codec from "../../../base/codec/verification"
require rfcCharsets from "../../../rfc/charsets"

package protoCharsets where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoCharsetsModules where
  roots := #[
    `CharsetsRepertoire]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoCharsets where
  srcDir := "generated"
