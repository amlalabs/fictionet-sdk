import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoCharsetsSpec from "../../../charsets/verification/spec"
require protoX509Spec from "../../../x509/verification/spec"

package protoTlsSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib TlsProtoSpec

-- Real-world departures from RFC 8446 as named relaxations (OBSERVED.md).
-- Nothing in the protocol spec, the engine spec or the engines imports it.
@[default_target] lean_lib TlsObserved
