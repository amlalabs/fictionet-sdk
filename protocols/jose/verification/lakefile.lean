import Lake
open Lake DSL

require cryptoSpec from "../../../core/verification/crypto-spec"
require jsonProtoTranslation from "../../json/verification"
require jsonProtoSpec from "../../../rfc/json"
require joseRfcSpec from "../../../rfc/jose"

package joseProto where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib joseProtoModules where
  roots := #[
    `FictionetProtoJose,
    `JoseInterface,
    `JoseProtoFacts,
    `JoseCodec,
    `JoseHeaderCodec,
    `JoseBuffers,
    `JoseCompactDecode,
    `JoseClaimsCodec,
    `JoseVerifyCodec,
    `JoseDecodeSound,
    `JoseThumbprintCodec,
    `JoseCodecRfc,
    `JoseFieldsRfc,
    `JoseJwkRfc,
    `JoseVerifyRfc,
    `JoseVerifyExample,
    `JoseUriRfc,
    `JoseClaimsRfc,
    `JoseJwtRfc,
    `JoseBase64Instance,
    `JoseIndexedText,
    `JoseIndexedObject,
    `JoseIndexedMeaning,
    `JoseIndexedParser,
    `JosePublicRfc,
    `JosePublicExample]
