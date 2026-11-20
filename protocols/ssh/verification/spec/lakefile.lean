import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../../../codec/verification/prelude"

package protoSshSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib SshProtoSpec

/-- Named departures of deployed servers (`OBSERVED.md`). Nothing in the
protocol spec, the engine spec or the engine imports it. -/
@[default_target] lean_lib SshObserved

/-- Strict key exchange (draft-miller-sshm-strict-kex-01), a companion the
engine spec imports and the RFC relation does not. -/
@[default_target] lean_lib SshStrictKex
