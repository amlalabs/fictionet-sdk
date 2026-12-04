import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require rfcTcp from "../../../rfc/tcp"
-- (no rfc-form reading used here; rfcForm was required)

package protoTcp where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoTcpModules where
  roots := #[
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

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoTcp where
  srcDir := "generated"
