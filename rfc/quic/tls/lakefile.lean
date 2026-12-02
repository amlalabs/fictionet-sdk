import Lake
open Lake DSL

-- RFC 9001 sections 4.2, 4.4, 4.6.1, 4.8 and 8: the rules RFC 9001 sets on
-- the TLS messages a QUIC endpoint sends and receives, stated over the TLS
-- spec's messages. A package of its own so that ../ needs no TLS dependency.
require protoQuicSpec from ".."
require protoTlsSpec from "../../tls"

package protoQuicTls
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoQuicTlsModules where
  roots := #[
    `QuicTls,
    `QuicTlsProperties]
-- The rules above met at once, the MUST-act rules doing nothing breaks, and
-- QUIC's reading of the TLS message framing against rfc/tls's.
