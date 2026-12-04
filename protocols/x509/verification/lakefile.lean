import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require protoAsn1 from "../../asn1/verification"
require rfcX509 from "../../../rfc/x509"

package protoX509 where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoX509Modules where
  roots := #[
    `X509Codec,
    `X509CodecTags,
    `X509CodecPem,
    `X509CodecFields,
    `X509CodecNames,
    `X509CodecPemParse]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoX509 where
  srcDir := "generated"
