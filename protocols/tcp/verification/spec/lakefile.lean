import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require entropySpec from "../../../../core/verification/entropy-spec"
require serialArithmeticSpec from "../../../../core/verification/serial-spec"

package protoTcpSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib TcpProtoSpec

-- The work of option parsing, bounded for every option area.
@[default_target] lean_lib TcpOptionWork where
  roots := #[`TcpProtoSpec.OptionWork]

-- The modular comparisons as they were before they used the shared serial
-- arithmetic, and their equivalence with it. Nothing imports it.
@[default_target] lean_lib TcpSerialEquivalence
