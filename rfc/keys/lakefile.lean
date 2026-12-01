import Lake
open Lake DSL

require protoCharsetsSpec from "../charsets"
require asn1Spec from "../asn1"

package protoKeysSpec
@[default_target] lean_lib KeysSpec where
  globs := #[.andSubmodules `Keys.Spec]

@[default_target] lean_lib KeysFacts where
  globs := #[.andSubmodules `Keys.Facts]

@[default_target] lean_lib KeysWitnesses where
  globs := #[.andSubmodules `Keys.Witnesses]
