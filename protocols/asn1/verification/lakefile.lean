import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoCharsets from "../../charsets/verification"
require asn1Spec from "../../../rfc/asn1"

package protoAsn1 where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoAsn1Modules where
  roots := #[
    `FictionetProtoAsn1,
    `Asn1Codec,
    `Asn1HeaderSteps,
    `Asn1Header,
    `Asn1Encode,
    `Asn1Prim,
    `Asn1Time,
    `Asn1Utf8,
    `Asn1SetOrder]

