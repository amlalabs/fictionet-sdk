import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas stack`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../core/verification"
require codecProofs from "../../codec/verification"
require pzProofs from "../../pz/verification"
require interfaceFrames from "../../interfaces/frames/verification"
require interfaceDatagrams from "../../interfaces/datagrams/verification"
require interfaceDatagramsWithPorts from "../../interfaces/datagrams-with-ports/verification"
require interfacePackets from "../../interfaces/packets/verification"
require interfaceStreams from "../../interfaces/streams/verification"
require interfaceByteStream from "../../interfaces/byte-stream/verification"
require protoLink from "../../protocols/link/verification"
require protoIp from "../../protocols/ip/verification"
require protoTcp from "../../protocols/tcp/verification"
require protoUdp from "../../protocols/udp/verification"
require layerLink from "../../layers/link/verification"
require layerIp from "../../layers/ip/verification"
require layerTcp from "../../layers/tcp/verification"
require layerUdp from "../../layers/udp/verification"
require linkSpec from "../../rfc/link"
require protoIpSpec from "../../rfc/ip"
require protoTcpSpec from "../../rfc/tcp"
require protoUdpSpec from "../../rfc/udp"
require rfcForm from "../../core/verification/rfc-form"

package stackProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetStack

-- Monotonic single-point clock clamp and poll-schedule proofs.
@[default_target] lean_lib StackClock

-- Differential-testing fix proofs (link owed_up drain, poll wake, short-frame pad boundary).
@[default_target] lean_lib StackDifftest

-- Whole stack compatibility over the layer theorems.
@[default_target] lean_lib StackHeadlineJoinCore
@[default_target] lean_lib StackHeadlineJoin
