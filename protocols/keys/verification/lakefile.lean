import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require protoAsn1 from "../../asn1/verification"
require protoX509 from "../../x509/verification"
require rfcKeys from "../../../rfc/keys"

package protoKeys where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoKeysModules where
  roots := #[
    `KeysCodec,
    `KeysChecks,
    `KeysParse]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoKeys where
  srcDir := "generated"
