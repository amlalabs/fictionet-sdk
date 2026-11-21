import Lake
open Lake DSL

-- IP on the link layer: what rfc/ip receives from below is what rfc/link
-- delivers. A package of its own so that rfc/ip itself keeps no dependency
-- on rfc/link.
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../../codec/verification/prelude"
require protoIpSpec from ".."
require linkSpec from "../../link"

package ipOnLink where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib IpOnLink
