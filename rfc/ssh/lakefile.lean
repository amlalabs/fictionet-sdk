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
connection relation and the engine spec import. -/
@[default_target] lean_lib SshStrictKex

/-- Extension negotiation (RFC 8308), a companion the connection relation
imports. -/
@[default_target] lean_lib SshExtInfo

@[default_target] lean_lib SshConnection
