import Lake
open Lake DSL

-- RFC 9001 sections 4.2, 4.4, 4.6.1, 4.8 and 8: the rules RFC 9001 sets on
-- the TLS messages a QUIC endpoint sends and receives, stated over the TLS
-- spec's messages. A package of its own so that ../ needs no TLS dependency.
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoQuicSpec from ".."
require protoTlsSpec from "../../tls"

package protoQuicTls where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib QuicTls
-- The rules above met at once, the MUST-act rules doing nothing breaks, and
-- QUIC's reading of the TLS message framing against rfc/tls's.
@[default_target] lean_lib QuicTlsProperties
