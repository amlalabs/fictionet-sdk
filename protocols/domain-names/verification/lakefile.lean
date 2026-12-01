import Lake
open Lake DSL

require domainNamesSpec from "../../../rfc/domain-names"

-- The translated `protocols/domain-names/src` against `rfc/domain-names`.
package protoDomainNames where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The Aeneas translation (`cargo xtask aeneas proto-domain-names`).
@[default_target] lean_lib FictionetProtoDomainNames

@[default_target] lean_lib DomainNameProofs

@[default_target] lean_lib DomainNameSyntax

@[default_target] lean_lib DomainNameSyntaxFacts

@[default_target] lean_lib DomainNameEncoding

@[default_target] lean_lib DomainNameEncodingFacts

@[default_target] lean_lib DomainNameSniFacts

@[default_target] lean_lib DomainNameSni

@[default_target] lean_lib DomainNameUriFacts

@[default_target] lean_lib DomainNameUri

@[default_target] lean_lib DomainNameMatchFacts

@[default_target] lean_lib DomainNameMatch

@[default_target] lean_lib DomainNameHostFacts

@[default_target] lean_lib DomainNameHost

@[default_target] lean_lib DomainNameConforms

@[default_target] lean_lib DomainNameIdentity

@[default_target] lean_lib DomainNameRfc
