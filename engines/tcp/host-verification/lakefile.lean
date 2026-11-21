import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require tcpSpec from "../verification"
require protoTcpSpec from "../../../rfc/tcp"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"

-- The TCP host's index and its lookup (engines/tcp/src/host), proved over the
-- translation in ../verification, apart from the per-connection proofs so the
-- two never edit one lakefile.
package tcpHostProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

-- The index's invariant, its hash, and the pure facts about its chains.
@[default_target] lean_lib HostIndex

-- The index refines a finite map: find, link, unlink, the path walk.
@[default_target] lean_lib HostIndexProofs

-- Tcp::route meets RFC 9293's Lookup.Dispatch.
@[default_target] lean_lib HostRoute

-- Not built yet (proof work stopped 2026-11-21): the new index, the path
-- walk and the memory theorem. Not a default target.
lean_lib HostIndexWalk
