import Lake
open Lake DSL

require protoHttp2Spec from "../../../protocols/http2/verification/spec"
require byteStreamSpec from "../../../core/verification/byte-stream-spec"
require httpSemanticsSpec from "../../../specs/http-semantics"
require httpEngineProofs from "../../http1/verification"

package http2Spec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Http2EngineSpec
@[default_target] lean_lib Http2Capacity where
  roots := #[`Http2EngineSpec.Capacity]
@[default_target] lean_lib Http2Reading where
  roots := #[`Http2EngineSpec.Reading]
@[default_target] lean_lib Http2Retirement where
  roots := #[`Http2EngineSpec.Retirement]
@[default_target] lean_lib Http2Progress where
  roots := #[`Http2EngineSpec.Progress]
@[default_target] lean_lib Http2Memory where
  roots := #[`Http2EngineSpec.Memory]
@[default_target] lean_lib Http2Satisfiable where
  roots := #[`Http2EngineSpec.AllSatisfiable]
@[default_target] lean_lib Http2HpackMemory where
  roots := #[`Http2EngineSpec.HpackMemory]
@[default_target] lean_lib Http2Agreement where
  roots := #[`Http2EngineSpec.Agreement]
@[default_target] lean_lib Http2Refines where
  roots := #[`Http2EngineSpec.Refines]
@[default_target] lean_lib Http2Resources where
  roots := #[`Http2EngineSpec.Resources]
@[default_target] lean_lib Http2Backpressure where
  roots := #[`Http2EngineSpec.Backpressure]
@[default_target] lean_lib Http2SettingsMemory where
  roots := #[`Http2EngineSpec.SettingsMemory]
@[default_target] lean_lib Http2ContextMemory where
  roots := #[`Http2EngineSpec.ContextMemory]
@[default_target] lean_lib Http2Histories where
  roots := #[`Http2EngineSpec.Histories]
@[default_target] lean_lib Http2HpackWork where
  roots := #[`Http2EngineSpec.HpackWork]
