import Lake
open Lake DSL

require rfcCharsets from "../charsets"
require rfcAsn1 from "../asn1"

package rfcKeys
@[default_target] lean_lib KeysSpec where
  globs := #[.andSubmodules `Keys.Spec]

@[default_target] lean_lib KeysFacts where
  globs := #[.andSubmodules `Keys.Facts]

@[default_target] lean_lib KeysWitnesses where
  globs := #[.andSubmodules `Keys.Witnesses]
