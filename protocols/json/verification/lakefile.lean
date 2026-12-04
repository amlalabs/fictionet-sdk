import Lake
open Lake DSL

require simd from "../../../base/simd/verification"
require simdSpec from "../../../base/simd/verification/spec"
require rfcJson from "../../../rfc/json"

package protoJson
@[default_target] lean_lib FictionetProtoJson where
  srcDir := "generated"

-- The proofs that the translated codecs meet `rfc/json`.
@[default_target] lean_lib JsonProofs where
  globs := #[.submodules `JsonProofs]
