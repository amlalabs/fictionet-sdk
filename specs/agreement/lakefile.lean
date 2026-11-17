import Lake
open Lake DSL

require serialArithmeticSpec from "../../core/verification/serial-spec"
require dnsSpec from "../../protocols/dns/verification/spec"
require protoQuicSpec from "../../protocols/quic/verification/spec"
require http2Spec from "../../engines/http2/verification"
require protoHttp3Spec from "../../protocols/http3/verification/spec"
require protoTlsSpec from "../../protocols/tls/verification/spec"
require asn1Spec from "../../protocols/asn1/verification/spec"
require protoKeysSpec from "../../protocols/keys/verification/spec"

package layerAgreement where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib SerialAgreement
@[default_target] lean_lib CertificateAgreement
@[default_target] lean_lib CompressionAgreement
@[default_target] lean_lib WireAgreement
