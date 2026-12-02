import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require sharedRttSpec from "../../../core/verification/rtt-spec"
require protoQuicSpec from "../../../rfc/quic"

package protoQuic where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoQuicModules where
  roots := #[
    `FictionetProtoQuic,
    `FictionetProtoQuicPz,
    `QuicRttFacts,
    `QuicRttProofs,
    `QuicRttTimers,
    `QuicRttAck,
    `QuicRttAdapter,
    `QuicReaderFacts,
    `QuicCodecRfc,
    `QuicFrameFacts,
    `QuicFrameRfc,
    `QuicWriterFacts,
    `QuicWriterRfc,
    `QuicParamFacts,
    `QuicParamRfc,
    `QuicFrameReject,
    `QuicIntegerRfc,
    `QuicPacketFacts,
    `QuicPacketRfc,
    `QuicPacketSplit,
    `QuicPacketBits,
    `QuicFrameFields,
    `QuicWriteFacts,
    `QuicWriteBodies,
    `QuicFrameWriteRfc,
    `QuicIntegerMeaning,
    `QuicParamWriteRfc,
    `QuicRttRfc]

-- RFC 9002 RTT estimation and probe timers (`src/rtt.rs`) against `RttSpec`.

-- RFC 9000 sections 12.4, 16 and 19: the codec (`src/quic.rs`,
-- `src/quic/wire.rs`) against the QUIC RFC spec (`rfc/quic`).

-- RFC 9002 (`src/rtt.rs`) against the QUIC recovery RFC spec (`rfc/quic`, `QuicRecovery`).
