import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../codec/verification/prelude"

package protoDhcpSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib DhcpProtoSpec

/-- Part 4 of the protocol spec: behavior across messages (RFC 2131 §3,
§4.3, §4.4 and Figure 5). -/
@[default_target] lean_lib DhcpBehavior

@[default_target] lean_lib DhcpWork

/-- Named departures of deployed implementations (`OBSERVED.md`). Nothing
in the protocol spec, the engine spec or the engine imports it. -/
@[default_target] lean_lib DhcpObserved

lean_lib HostDefaults
