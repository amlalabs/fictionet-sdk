import Lake
open Lake DSL

require rfcHttpsig from "../../../rfc/httpsig"

package protoHttpsig where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoHttpsig where
  srcDir := "generated"
@[default_target] lean_lib HttpsigInterface where
  globs := #[.andSubmodules `HttpsigInterface]
