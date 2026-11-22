import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoCharsets from "../../charsets/verification"
require asn1Spec from "../../../rfc/asn1"

package protoAsn1 where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoAsn1

@[default_target] lean_lib Asn1Codec
@[default_target] lean_lib Asn1HeaderSteps
@[default_target] lean_lib Asn1Header
@[default_target] lean_lib Asn1Encode
@[default_target] lean_lib Asn1Prim
@[default_target] lean_lib Asn1Time
@[default_target] lean_lib Asn1Utf8
@[default_target] lean_lib Asn1SetOrder
