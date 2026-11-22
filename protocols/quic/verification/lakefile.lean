import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require sharedRttSpec from "../../../core/verification/rtt-spec"
require protoQuicSpec from "../../../rfc/quic"

package protoQuic where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoQuic

@[default_target] lean_lib FictionetProtoQuicPz

-- RFC 9002 RTT estimation and probe timers (`src/rtt.rs`) against `RttSpec`.
@[default_target] lean_lib QuicRttFacts

@[default_target] lean_lib QuicRttProofs

@[default_target] lean_lib QuicRttTimers

@[default_target] lean_lib QuicRttAck

@[default_target] lean_lib QuicRttAdapter

-- RFC 9000 sections 12.4, 16 and 19: the codec (`src/quic.rs`,
-- `src/quic/wire.rs`) against the QUIC RFC spec (`rfc/quic`).
@[default_target] lean_lib QuicReaderFacts

@[default_target] lean_lib QuicCodecRfc

@[default_target] lean_lib QuicFrameFacts

@[default_target] lean_lib QuicFrameRfc

@[default_target] lean_lib QuicWriterFacts

@[default_target] lean_lib QuicWriterRfc

@[default_target] lean_lib QuicParamFacts

@[default_target] lean_lib QuicParamRfc

@[default_target] lean_lib QuicFrameReject

@[default_target] lean_lib QuicIntegerRfc

@[default_target] lean_lib QuicPacketFacts

@[default_target] lean_lib QuicPacketRfc

@[default_target] lean_lib QuicPacketSplit

@[default_target] lean_lib QuicPacketBits

@[default_target] lean_lib QuicFrameFields

@[default_target] lean_lib QuicWriteFacts

@[default_target] lean_lib QuicWriteBodies

@[default_target] lean_lib QuicFrameWriteRfc

@[default_target] lean_lib QuicIntegerMeaning

@[default_target] lean_lib QuicParamWriteRfc

-- RFC 9002 (`src/rtt.rs`) against the QUIC recovery RFC spec (`rfc/quic`, `QuicRecovery`).
@[default_target] lean_lib QuicRttRfc
