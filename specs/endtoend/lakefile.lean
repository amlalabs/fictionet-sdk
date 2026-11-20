import Lake
open Lake DSL

require dnsLayers from "../../engines/dns/verification/layers"
require networkProofs from "../../core/verification/network"

require httpEngineProofs from "../../engines/http1/verification"
require linkEngineSpec from "../../engines/link/verification"
require http2Spec from "../../engines/http2/verification"
require protoHttp2 from "../../protocols/http2/verification"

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
@[default_target] lean_lib HttpHistory
@[default_target] lean_lib HttpShape
@[default_target] lean_lib HttpTranslated
@[default_target] lean_lib HttpIngress
@[default_target] lean_lib HttpTcp
@[default_target] lean_lib HttpControl
@[default_target] lean_lib HttpProtocol
@[default_target] lean_lib HttpPhysical
@[default_target] lean_lib HttpMilestones
@[default_target] lean_lib HttpWiring
@[default_target] lean_lib HttpDriver
@[default_target] lean_lib HttpRelease
@[default_target] lean_lib HttpWitness
@[default_target] lean_lib HttpControlProof
@[default_target] lean_lib HttpHostile
@[default_target] lean_lib HttpEndToEnd
@[default_target] lean_lib HttpControlWiring
@[default_target] lean_lib HttpInterleaving
@[default_target] lean_lib HttpControlCodec
@[default_target] lean_lib HttpJoined
@[default_target] lean_lib H2Hpack
@[default_target] lean_lib H2Model
@[default_target] lean_lib H2History
@[default_target] lean_lib H2Control
@[default_target] lean_lib H2Translated
@[default_target] lean_lib H2Release
@[default_target] lean_lib H2Controls
@[default_target] lean_lib H2Witness
@[default_target] lean_lib H2Coupled
@[default_target] lean_lib H2Codec
@[default_target] lean_lib H2EndToEnd
@[default_target] lean_lib H2Recorder
@[default_target] lean_lib EndToEndAll
@[default_target] lean_lib WorldDriver

require sshProofs from "../../engines/ssh/verification"
require protoSsh from "../../protocols/ssh/verification"

@[default_target] lean_lib SshEndEngine
@[default_target] lean_lib SshEndHistory
@[default_target] lean_lib SshEndRelease
@[default_target] lean_lib SshEndAdapter
@[default_target] lean_lib SshEndControl
@[default_target] lean_lib SshEndWitness
@[default_target] lean_lib SshEndCoupled
@[default_target] lean_lib SshEndControls
@[default_target] lean_lib SshEndChecks
@[default_target] lean_lib SshEndCodec
@[default_target] lean_lib SshEndToEnd
@[default_target] lean_lib SshEndAll
