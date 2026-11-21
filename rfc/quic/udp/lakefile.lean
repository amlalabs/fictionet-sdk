import Lake
open Lake DSL

-- QUIC on UDP (RFC 9000 14, 18.2 against RFC 768): what the QUIC rules
-- take from below against the UDP rules of rfc/udp. A package of its own so
-- that ../ needs no UDP dependency.
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoQuicSpec from ".."
require protoUdpSpec from "../../udp"

package protoQuicUdp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib QuicUdp
