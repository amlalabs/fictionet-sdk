import Lake
open Lake DSL

require rfcCrypto from "../../../rfc/crypto"
require protoJson from "../../json/verification"
require rfcJson from "../../../rfc/json"
require rfcJose from "../../../rfc/jose"

package protoJose where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoJoseModules where
  roots := #[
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

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoJose where
  srcDir := "generated"
