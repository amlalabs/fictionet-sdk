import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require coreProofs from "../core"
require codecProofs from "../codec"
require protoAsn1 from "../proto-asn1"
require protoX509 from "../proto-x509"

package protoKeys where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoKeys
@[default_target] lean_lib Pki
