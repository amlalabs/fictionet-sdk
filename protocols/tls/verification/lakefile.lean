import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require protoTlsSpec from "../../../rfc/tls"

package protoTls where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoTls

@[default_target] lean_lib FictionetProtoTlsPz

@[default_target] lean_lib TlsRecord

@[default_target] lean_lib TlsCiphertext13

@[default_target] lean_lib TlsWireRead

@[default_target] lean_lib TlsBodies

@[default_target] lean_lib TlsExtensions

@[default_target] lean_lib TlsMessages

@[default_target] lean_lib TlsHellos

@[default_target] lean_lib TlsFixed

@[default_target] lean_lib TlsStatusRequest
