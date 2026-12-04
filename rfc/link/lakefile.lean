import Lake
open Lake DSL

require rfcPrelude from "../prelude"
require rfcAddresses from "../addresses"

package rfcLink
@[default_target] lean_lib LinkSpec where
  globs := #[.andSubmodules `Link.Spec]

@[default_target] lean_lib LinkFacts where
  globs := #[.andSubmodules `Link.Facts]

@[default_target] lean_lib LinkWitnesses where
  globs := #[.andSubmodules `Link.Witnesses]
