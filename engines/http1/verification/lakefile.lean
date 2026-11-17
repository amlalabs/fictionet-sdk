import Lake
open Lake DSL

require http1Spec from "../../../protocols/http1/verification/spec"

package httpEngineProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Http1EngineSpec

@[default_target] lean_lib Http1CapacityExamples

@[default_target] lean_lib Http1ConnectExamples

@[default_target] lean_lib Http1Satisfiable

@[default_target] lean_lib Http1ByteStream

@[default_target] lean_lib Http1ByteStreamFacts

@[default_target] lean_lib Http1ByteStreamExamples

@[default_target] lean_lib Http1SpecDone
