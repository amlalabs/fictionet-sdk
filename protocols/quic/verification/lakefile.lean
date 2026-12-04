import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require pz from "../../../base/pz/verification"
require coreRttSpec from "../../../base/core/verification/rtt-spec"
require rfcQuic from "../../../rfc/quic"

package protoQuic where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoQuicModules where
  roots := #[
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

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoQuic where
  srcDir := "generated"
