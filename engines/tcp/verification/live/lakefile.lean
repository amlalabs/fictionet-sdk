import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../../core/verification"
require tcpSpec from ".."

-- The TCP liveness statements (liveness design, unit T0): the vocabulary and
-- every statement of its section 4 as definitions over `TcpSpec.shell`, each
-- with the RFC 9293, 6298 or 1122 section it rests on. No proofs: the units
-- after it prove them. A package of its own, so the statements build without
-- the translated engine.
package tcpLive where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

@[default_target] lean_lib TcpLive where
  roots := #[`TcpLive, `TcpLive.Course, `TcpLive.Words, `TcpLive.One, `TcpLive.Pair]
