import Lake
open Lake DSL

require protoHttp3Spec from "../../../protocols/http3/verification/spec"
require protoQpackSpec from "../../../protocols/qpack/verification/spec"
require byteStreamSpec from "../../../core/verification/byte-stream-spec"

package httpThreeSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Http3EngineSpec
@[default_target] lean_lib Http3EngineStreaming where
  roots := #[`Http3EngineSpec.Streaming]
@[default_target] lean_lib Http3EngineSatisfiable where
  roots := #[`Http3EngineSpec.SatisfiableRuns]
@[default_target] lean_lib Http3EngineMessages where
  roots := #[`Http3EngineSpec.MessageSending]
@[default_target] lean_lib Http3EngineSections where
  roots := #[`Http3EngineSpec.SectionSize, `Http3EngineSpec.FieldDecode, `Http3EngineSpec.SectionPrefix, `Http3EngineSpec.Sections]

@[default_target] lean_lib Http3EngineProgress where
  roots := #[`Http3EngineSpec.Draining, `Http3EngineSpec.DecodingTable, `Http3EngineSpec.Progress]

@[default_target] lean_lib Http3EngineUnknownInput where
  roots := #[`Http3EngineSpec.UnknownInput]

@[default_target] lean_lib Http3EngineMemory where
  roots := #[`Http3EngineSpec.Memory, `Http3EngineSpec.BlockedAdmission, `Http3EngineSpec.RowAdmission]

@[default_target] lean_lib Http3EngineRetirement where
  roots := #[`Http3EngineSpec.Retirement]
