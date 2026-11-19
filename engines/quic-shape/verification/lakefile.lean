import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require quicStreamProofs from "../../quic-streams/verification"

package quicShapeProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineQuicShape

@[default_target] lean_lib QuicShapeProofs
@[default_target] lean_lib QuicPacketTransitions
@[default_target] lean_lib QuicPacketSealFailure
@[default_target] lean_lib QuicPacketAckRecovery
@[default_target] lean_lib QuicPacketAckRecoveryWitness
@[default_target] lean_lib QuicPacketAckSingleton
@[default_target] lean_lib QuicPacketAckNewly
@[default_target] lean_lib QuicPacketRecovery
@[default_target] lean_lib QuicPacketLoss
@[default_target] lean_lib QuicPacketLossWitness
@[default_target] lean_lib QuicPacketRepair
@[default_target] lean_lib QuicPacketRetention
@[default_target] lean_lib QuicPacketNumber
@[default_target] lean_lib QuicPacketTimers
@[default_target] lean_lib QuicPacketSize
@[default_target] lean_lib QuicPacketSizeWitness
@[default_target] lean_lib QuicAckSyntax
@[default_target] lean_lib QuicAckSyntaxWitness

@[default_target] lean_lib QuicStreamNamesFacts
@[default_target] lean_lib QuicStreamAdmission
@[default_target] lean_lib QuicStreamNamesWitness
@[default_target] lean_lib QuicStreamControl
@[default_target] lean_lib QuicStreamControlWitness
@[default_target] lean_lib QuicFrameArms

@[default_target] lean_lib QuicStreamSend
@[default_target] lean_lib QuicStreamRepair
@[default_target] lean_lib QuicStreamWrite
@[default_target] lean_lib QuicStreamSendWitness
@[default_target] lean_lib QuicStreamWriteWitness
