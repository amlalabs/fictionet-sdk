import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require codecMeaning from "../../../codec/verification/meaning"
require protoTcpSpec from "../../../rfc/tcp"
require rfcForm from "../../../core/verification/rfc-form"

package protoTcp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoTcp

-- What the TCP wire codec's translation does, proved over it.
@[default_target] lean_lib TcpHeaderRun


-- The whole-segment codec (`segment.rs`): what its translation does, in the
-- RFC spec's terms (`TcpSegmentRfc`), and its top theorems, stated against
-- the RFC spec alone (`TcpSegment`), which `Acceptance.lean` checks.
@[default_target] lean_lib TcpSegmentRfc
@[default_target] lean_lib TcpSegment
-- One option written by `TcpOption::emitter` (`tcp.rs`), against the RFC spec.
@[default_target] lean_lib TcpOptionRfc
-- Concrete segments the acceptance file feeds to broken stand-ins.
@[default_target] lean_lib TcpSegmentCheck
