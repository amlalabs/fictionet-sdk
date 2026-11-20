import Lake
open Lake DSL

require serialArithmeticSpec from "../../core/verification/serial-spec"
require dnsSpec from "../../rfc/dns"
require protoQuicSpec from "../../rfc/quic"
require http2Spec from "../../engines/http2/verification"
require protoHttp3Spec from "../../rfc/http3"
require protoTlsSpec from "../../rfc/tls"
require asn1Spec from "../../rfc/asn1"
require protoKeysSpec from "../../rfc/keys"

package layerAgreement where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib SerialAgreement
@[default_target] lean_lib CertificateAgreement
@[default_target] lean_lib CompressionAgreement
@[default_target] lean_lib WireAgreement
