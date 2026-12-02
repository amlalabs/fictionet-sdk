import Lake
open Lake DSL

require protoHttpsigSpec from "../../../rfc/httpsig"

package protoHttpsig where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib FictionetProtoHttpsig
@[default_target] lean_lib HttpsigInterface where
  globs := #[.andSubmodules `HttpsigInterface]
