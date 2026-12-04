import Lake
open Lake DSL

require rfcPrelude from "../prelude"

package rfcDomainNames where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib DomainNamesSpec where
  globs := #[.andSubmodules `DomainNames.Spec]

@[default_target] lean_lib DomainNamesFacts where
  globs := #[.andSubmodules `DomainNames.Facts]

@[default_target] lean_lib DomainNamesWitnesses where
  globs := #[.andSubmodules `DomainNames.Witnesses]
