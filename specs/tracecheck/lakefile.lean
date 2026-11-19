import Lake
open Lake DSL

require dnsSpec from "../../protocols/dns/verification/spec"
require http2Spec from "../../engines/http2/verification"
require tcpSpec from "../../engines/tcp/verification"
require tlsSpec from "../../engines/tls/verification"
require quicConnectionProofs from "../../engines/quic-conn/verification"
require protoHttp3Spec from "../../protocols/http3/verification/spec"
require protoDhcpSpec from "../../protocols/dhcp/verification/spec"
require sshProofs from "../../engines/ssh/verification"
require protoUdpSpec from "../../protocols/udp/verification/spec"
require http1Spec from "../../protocols/http1/verification/spec"
require protoIpSpec from "../../protocols/ip/verification/spec"

package tracecheck where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib DnsTrace where
  globs := #[.submodules `DnsTrace]

@[default_target] lean_lib H2Trace where
  globs := #[.submodules `H2Trace]
@[default_target] lean_lib TcpTrace where
  globs := #[.submodules `TcpTrace]

@[default_target] lean_lib TlsTrace where
  globs := #[.submodules `TlsTrace]

@[default_target] lean_lib QuicTrace where
  globs := #[.submodules `QuicTrace]

@[default_target] lean_lib Http3Trace where
  globs := #[.submodules `Http3Trace]

@[default_target] lean_lib DhcpTrace where
  globs := #[.submodules `DhcpTrace]

@[default_target] lean_lib SshTrace where
  globs := #[.submodules `SshTrace]

@[default_target] lean_lib UdpTrace where
  globs := #[.submodules `UdpTrace]
@[default_target] lean_lib Http1Trace where
  globs := #[.submodules `Http1Trace]
@[default_target] lean_lib IpTrace where
  globs := #[.submodules `IpTrace]
