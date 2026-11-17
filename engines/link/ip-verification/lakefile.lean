import Lake
open Lake DSL

require linkEngineSpec from "../verification"
require ipSpec from "../../ip/verification"

package linkIpAgreement where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib LinkIpAgreement
