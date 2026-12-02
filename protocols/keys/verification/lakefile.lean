import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoAsn1 from "../../asn1/verification"
require protoX509 from "../../x509/verification"
require protoKeysSpec from "../../../rfc/keys"

package protoKeys where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoKeysModules where
  roots := #[
    `FictionetProtoKeys,
    `KeysCodec,
    `KeysChecks,
    `KeysParse]

