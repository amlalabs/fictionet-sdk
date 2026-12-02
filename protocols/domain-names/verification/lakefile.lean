import Lake
open Lake DSL

require domainNamesSpec from "../../../rfc/domain-names"

-- The translated `protocols/domain-names/src` against `rfc/domain-names`.
package protoDomainNames where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The Aeneas translation (`cargo xtask aeneas proto-domain-names`).
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoDomainNamesModules where
  roots := #[
    `FictionetProtoDomainNames,
    `DomainNameProofs,
    `DomainNameSyntax,
    `DomainNameSyntaxFacts,
    `DomainNameEncoding,
    `DomainNameEncodingFacts,
    `DomainNameSniFacts,
    `DomainNameSni,
    `DomainNameUriFacts,
    `DomainNameUri,
    `DomainNameMatchFacts,
    `DomainNameMatch,
    `DomainNameHostFacts,
    `DomainNameHost,
    `DomainNameConforms,
    `DomainNameIdentity,
    `DomainNameRfc]

