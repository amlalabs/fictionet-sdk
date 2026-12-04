import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-http1`).
require codec from "../../../base/codec/verification"
require core from "../../../base/core/verification"
require interfaceByteStream from "../../../interfaces/byte-stream/verification"
require interfaceStreams from "../../../interfaces/streams/verification"
require protoHttp1 from "../../../protocols/http1/verification"
require rfcHttp1 from "../../../rfc/http1"

package engineHttp1 where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib engineHttp1Modules where
  roots := #[
    `Http1EngineLengthBodyTrace,
    `Http1EngineLengthBodyRun,
    `Http1EngineLengthBodyRfc]

@[default_target] lean_lib Http1EngineLengthBody where
  globs := #[.andSubmodules `Http1EngineLengthBody]

-- The RFC rule state (`connection::Rules`) against rfc/http1's trace rules.
@[default_target] lean_lib Http1EngineRules where
  globs := #[.andSubmodules `Http1EngineRules]

-- HTTP/1 over the in-memory pipe: two engines, each driven by `Over::poll`.
@[default_target] lean_lib Http1EngineOverPipe where
  globs := #[.andSubmodules `Http1EngineOverPipe]

-- Every run of the translated engine against rfc/http1's trace rules: the
-- head report, the per-function postconditions, the run induction.
@[default_target] lean_lib Http1EngineRuns where
  globs := #[.andSubmodules `Http1EngineRuns]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetEngineHttp1 where
  srcDir := "generated"
