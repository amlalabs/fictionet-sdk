import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../codec/verification/prelude"
require addressesRoutesSpec from "../../core/verification/address-spec"

package linkSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib LinkInterfaceSpec

@[default_target] lean_lib LinkWireSpec

@[default_target] lean_lib LinkProtoSpec

@[default_target] lean_lib LinkHostRules

@[default_target] lean_lib LinkNdHost

@[default_target] lean_lib LinkWireFormat

@[default_target] lean_lib LinkSatisfiable

@[default_target] lean_lib LinkLiveness

@[default_target] lean_lib LinkAgreement

