import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoTcpSpec from "../../../rfc/tcp"
require rfcForm from "../../../core/verification/rfc-form"

package protoTcp where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoTcpModules where
  roots := #[
    `FictionetProtoTcp,
    `TcpSegmentRfc,
    `TcpSegment,
    `TcpOptionRfc,
    `TcpSegmentCheck]

-- What the TCP wire codec's translation does, proved over it.

-- The whole-segment codec (`segment.rs`): what its translation does, in the
-- RFC spec's terms (`TcpSegmentRfc`), and its top theorems, stated against
-- the RFC spec alone (`TcpSegment`), which `Acceptance.lean` checks.
-- One option written by `TcpOption::emitter` (`tcp.rs`), against the RFC spec.
-- Concrete segments the acceptance file feeds to broken stand-ins.
