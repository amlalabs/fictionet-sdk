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
@[default_target] lean_lib JoseProtoExamples
@[default_target] lean_lib JoseBase64
@[default_target] lean_lib JoseCompactDecode
@[default_target] lean_lib JoseClaimsCodec
@[default_target] lean_lib JoseVerifyCodec
@[default_target] lean_lib JoseDecodeSound
@[default_target] lean_lib JoseSharedBase64Encode
@[default_target] lean_lib JoseThumbprintCodec
@[default_target] lean_lib JoseIndexedAgreement
@[default_target] lean_lib JoseJwkDecodeCodec
@[default_target] lean_lib JoseSnapshotCodec
@[default_target] lean_lib JoseSharedBase64Decode
@[default_target] lean_lib JoseConcreteCompact
@[default_target] lean_lib JoseAsciiAgreement
@[default_target] lean_lib JoseClaimProjection
@[default_target] lean_lib JoseIndexedWork
@[default_target] lean_lib JoseSnapshotWork
@[default_target] lean_lib JoseIndexedHeader
@[default_target] lean_lib JoseIndexedClaims
@[default_target] lean_lib JoseJsonNames
@[default_target] lean_lib JoseJsonStringWire
@[default_target] lean_lib JoseJsonLexemes
@[default_target] lean_lib JoseDecodedIndex
@[default_target] lean_lib JoseNumericDate
@[default_target] lean_lib JoseNumericDateExamples
@[default_target] lean_lib JoseDecodedClaims
@[default_target] lean_lib JoseJwkSound
@[default_target] lean_lib JoseJsonChainSplice
@[default_target] lean_lib JoseJsonChains
@[default_target] lean_lib JoseSnapshotChains
@[default_target] lean_lib JoseJsonProgress
@[default_target] lean_lib JoseJsonTotal
@[default_target] lean_lib JoseJwkRoundtrip
@[default_target] lean_lib JoseNumericDateAgreement
@[default_target] lean_lib JoseJsonWire
@[default_target] lean_lib JoseWireRoot
@[default_target] lean_lib JoseTypedCompact
@[default_target] lean_lib JoseWireAgreement
@[default_target] lean_lib JoseJsonWorkLexemes
@[default_target] lean_lib JoseJsonWorkPrefix
@[default_target] lean_lib JoseJsonWorkPredecessor
@[default_target] lean_lib JoseJsonWorkNumber
@[default_target] lean_lib JoseJsonWorkValue
@[default_target] lean_lib JoseJsonWorkStep
@[default_target] lean_lib JoseJsonWorkTotal
@[default_target] lean_lib JoseVerificationProgress
@[default_target] lean_lib JoseJwkProgress
