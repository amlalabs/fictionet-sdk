import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoAsn1 from "../../asn1/verification"
require protoX509Spec from "../../../rfc/x509"

package protoX509 where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoX509

@[default_target] lean_lib X509Codec

@[default_target] lean_lib X509CodecTags

@[default_target] lean_lib X509CodecPem

@[default_target] lean_lib X509CodecFields

@[default_target] lean_lib X509CodecNames

@[default_target] lean_lib X509CodecPemParse
