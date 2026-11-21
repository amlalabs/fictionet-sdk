import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoDhcp from "../../dhcp/verification"
require pzProofs from "../../../pz/verification"
require dnsSpec from "../../../rfc/dns"

package protoDns where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoDns

@[default_target] lean_lib FictionetProtoDnsPz

@[default_target] lean_lib DnsSrvReceive
