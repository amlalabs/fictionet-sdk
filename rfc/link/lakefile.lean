import Lake
open Lake DSL

require wirePrelude from "../../codec/verification/prelude"
require addressesRoutesSpec from "../../core/verification/address-spec"

package linkSpec
@[default_target] lean_lib LinkSpec where
  globs := #[.andSubmodules `Link.Spec]

@[default_target] lean_lib LinkFacts where
  globs := #[.andSubmodules `Link.Facts]

@[default_target] lean_lib LinkWitnesses where
  globs := #[.andSubmodules `Link.Witnesses]
