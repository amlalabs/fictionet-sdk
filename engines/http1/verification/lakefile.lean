import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoHttp1 from "../../../protocols/http1/verification"
require http1Spec from "../../../rfc/http1"
require interfaceByteStream from "../../../interfaces/byte-stream/verification"

package httpEngineProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Http1EngineSpec

@[default_target] lean_lib FictionetEngineHttp1

@[default_target] lean_lib Http1CapacityExamples

@[default_target] lean_lib Http1ConnectExamples

@[default_target] lean_lib Http1Satisfiable

@[default_target] lean_lib Http1ByteStream

@[default_target] lean_lib Http1ByteStreamFacts

@[default_target] lean_lib Http1EngineMeaning

@[default_target] lean_lib Http1EngineRules

@[default_target] lean_lib Http1SpecDone

@[default_target] lean_lib Http1SendFacts

@[default_target] lean_lib Http1Refines

@[default_target] lean_lib Http1FieldFacts
