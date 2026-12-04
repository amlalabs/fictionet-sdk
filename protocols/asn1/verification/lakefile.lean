import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require protoCharsets from "../../charsets/verification"
require rfcAsn1 from "../../../rfc/asn1"

package protoAsn1 where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoAsn1Modules where
  roots := #[
    `Asn1Codec,
    `Asn1HeaderSteps,
    `Asn1Header,
    `Asn1Encode,
    `Asn1Prim,
    `Asn1Time,
    `Asn1Utf8,
    `Asn1SetOrder]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoAsn1 where
  srcDir := "generated"
