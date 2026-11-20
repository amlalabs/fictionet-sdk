import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require tcpSpec from "../verification"

-- The TCP host (engines/tcp/src/host) against TcpSpec.Host, apart from the
-- per-connection proofs so the two never edit one lakefile.
package tcpHostProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

-- The connection index as a finite map.
@[default_target] lean_lib HostIndex
@[default_target] lean_lib HostIndexProofs

-- Routing and listener lemmas: the shared layer's search is Host.listenerFor.
@[default_target] lean_lib TcpHostSpec

@[default_target] lean_lib RowWorld

@[default_target] lean_lib Engine

@[default_target] lean_lib IpSteps

@[default_target] lean_lib Commands

@[default_target] lean_lib Obligations

@[default_target] lean_lib SpecDone

@[default_target] lean_lib Steps

@[default_target] lean_lib FrontDiscard
