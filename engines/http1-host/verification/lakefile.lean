import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require byteStreamSpec from "../../../core/verification/byte-stream-spec"
require httpEngineProofs from "../../http1/verification"
require tcpSpec from "../../tcp/verification"

package http1HostProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

-- The Aeneas translation of engines/http1-host/src.
@[default_target] lean_lib FictionetEngineHttp1Host

-- The host as core's two-way machine, over the HTTP/1 connection's spec.
@[default_target] lean_lib Http1HostSpec where
  roots := #[`Http1HostSpec, `Http1HostSpec.Slots, `Http1HostSpec.Laws]
