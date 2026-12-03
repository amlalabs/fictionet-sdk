import Lake
open Lake DSL

require wirePrelude from "../../codec/verification/prelude"

package domainNamesSpec where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib DomainNamesSpec where
  globs := #[.andSubmodules `DomainNames.Spec]

@[default_target] lean_lib DomainNamesFacts where
  globs := #[.andSubmodules `DomainNames.Facts]

@[default_target] lean_lib DomainNamesWitnesses where
  globs := #[.andSubmodules `DomainNames.Witnesses]
