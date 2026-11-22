import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoAsn1 from "../../asn1/verification"
require protoX509Spec from "../../../rfc/x509"

package protoX509 where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoX509

@[default_target] lean_lib X509Codec

@[default_target] lean_lib X509CodecTags

@[default_target] lean_lib X509CodecPem

@[default_target] lean_lib X509CodecFields

@[default_target] lean_lib X509CodecNames

@[default_target] lean_lib X509CodecPemParse
