import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require cryptoSpec from "../../../core/verification/crypto-spec"
require jsonProtoTranslation from "../../json/verification"
require jsonProtoSpec from "../../json/verification/spec"

package joseProto where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoJose
@[default_target] lean_lib JoseProtoSpec
@[default_target] lean_lib JoseProtoFacts
@[default_target] lean_lib JoseCodec
@[default_target] lean_lib JoseHeaderCodec
@[default_target] lean_lib JoseBuffers
@[default_target] lean_lib JoseProtoExamples
@[default_target] lean_lib JoseBase64
@[default_target] lean_lib JoseCompactDecode
@[default_target] lean_lib JoseClaimsCodec
@[default_target] lean_lib JoseVerifyCodec
@[default_target] lean_lib JoseDecodeSound
