import Lake
open Lake DSL

require dnsLayers from "../../engines/dns/verification/layers"
require networkProofs from "../../core/verification/network"

require httpEngineProofs from "../../engines/http1/verification"
require linkEngineSpec from "../../engines/link/verification"

package endToEnd where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib World
@[default_target] lean_lib Connections
@[default_target] lean_lib EndToEndStatement
@[default_target] lean_lib OrderedComposition
@[default_target] lean_lib Ingress
@[default_target] lean_lib Reply
@[default_target] lean_lib Recorder
@[default_target] lean_lib DnsControl
@[default_target] lean_lib UdpControl
@[default_target] lean_lib ControlRun
@[default_target] lean_lib ControlProof
@[default_target] lean_lib ConnectedControl
@[default_target] lean_lib ConnectedUdp
@[default_target] lean_lib EndToEndDriver
@[default_target] lean_lib DnsEndToEnd
@[default_target] lean_lib HttpShape
