import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoAsn1 from "../../asn1/verification"
require protoX509Spec from "../../../rfc/x509"

package protoX509 where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoX509Modules where
  roots := #[
    `FictionetProtoX509,
    `X509Codec,
    `X509CodecTags,
    `X509CodecPem,
    `X509CodecFields,
    `X509CodecNames,
    `X509CodecPemParse]

