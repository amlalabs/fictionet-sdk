import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoPrefixIntSpec from "../../../rfc/prefix-int"

package protoPrefixInt where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoPrefixInt
@[default_target] lean_lib SpecFacts
@[default_target] lean_lib Refines
@[default_target] lean_lib PrefixIntWork where
  roots := #[`Refines.Work]
