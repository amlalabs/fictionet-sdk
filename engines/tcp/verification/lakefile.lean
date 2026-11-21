import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoTcp from "../../../protocols/tcp/verification"
require protoTcpSpec from "../../../rfc/tcp"
require entropySpec from "../../../core/verification/entropy-spec"
require addressesRoutesSpec from "../../../core/verification/address-spec"
require sharedRttSpec from "../../../core/verification/rtt-spec"
require byteStreamSpec from "../../../core/verification/byte-stream-spec"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"
require interfaceStreams from "../../../interfaces/streams/verification"

package tcpSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

-- The Aeneas translation of engines/tcp/src (`cargo xtask aeneas engine-tcp`).
@[default_target] lean_lib FictionetEngineTcp
