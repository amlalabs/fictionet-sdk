import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoCharsetsSpec from "../../../charsets/verification/spec"
require domainNamesSpec from "../../../../specs/domain-names"

package protoX509Spec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib X509ProtoSpec

@[default_target] lean_lib X509PathValidation where
  roots := #[`X509Policy, `X509PathSpec, `X509PathProofs, `X509TlsPeer, `X509TlsCertificate,
    `X509PathExamples]
