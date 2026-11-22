import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require cryptoSpec from "../../../core/verification/crypto-spec"
require jsonProtoTranslation from "../../json/verification"
require jsonProtoSpec from "../../../rfc/json"
require joseRfcSpec from "../../../rfc/jose"

package joseProto where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoJose
@[default_target] lean_lib JoseInterface
@[default_target] lean_lib JoseProtoFacts
@[default_target] lean_lib JoseCodec
@[default_target] lean_lib JoseHeaderCodec
@[default_target] lean_lib JoseBuffers
@[default_target] lean_lib JoseCompactDecode
@[default_target] lean_lib JoseClaimsCodec
@[default_target] lean_lib JoseVerifyCodec
@[default_target] lean_lib JoseDecodeSound
@[default_target] lean_lib JoseThumbprintCodec
@[default_target] lean_lib JoseCodecRfc
@[default_target] lean_lib JoseFieldsRfc
@[default_target] lean_lib JoseJwkRfc
@[default_target] lean_lib JoseVerifyRfc
@[default_target] lean_lib JoseVerifyExample
@[default_target] lean_lib JoseUriRfc
@[default_target] lean_lib JoseClaimsRfc
@[default_target] lean_lib JoseJwtRfc
@[default_target] lean_lib JoseBase64Instance
@[default_target] lean_lib JoseIndexedText
@[default_target] lean_lib JoseIndexedObject
@[default_target] lean_lib JoseIndexedMeaning
@[default_target] lean_lib JoseIndexedParser
@[default_target] lean_lib JosePublicRfc
@[default_target] lean_lib JosePublicExample
