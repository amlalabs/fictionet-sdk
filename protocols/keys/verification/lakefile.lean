import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoAsn1 from "../../asn1/verification"
require protoX509 from "../../x509/verification"
require protoKeysSpec from "../../../rfc/keys"

package protoKeys where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoKeys

@[default_target] lean_lib KeysCodec

@[default_target] lean_lib KeysChecks

@[default_target] lean_lib KeysParse
