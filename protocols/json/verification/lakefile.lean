import Lake
open Lake DSL

require fictionetSimd from "../../../simd/verification"
require simdSpec from "../../../simd/verification/spec"
require jsonProtoSpec from "../../../rfc/json"

package jsonProtoTranslation
@[default_target] lean_lib FictionetProtoJson

-- The proofs that the translated codecs meet `rfc/json`.
@[default_target] lean_lib JsonProofs where
  globs := #[.submodules `JsonProofs]
