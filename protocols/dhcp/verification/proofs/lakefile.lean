import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoDhcp from ".."
require protoDhcpSpec from "../../../../rfc/dhcp"
require codecMeaning from "../../../../codec/verification/meaning"

package dhcpProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

-- What one option area's scan reads, over the translation.
@[default_target] lean_lib DhcpArea

-- Spec-only facts about the wire spec (no translation imported).
@[default_target] lean_lib DhcpSpecFacts

@[default_target] lean_lib DhcpDirection

-- What the scan reads, in the spec's terms.
@[default_target] lean_lib DhcpRead

-- The values the translation reads from the payload: options, chaddr, sname, file.
@[default_target] lean_lib DhcpValues

-- The decoder against the wire spec.
@[default_target] lean_lib DhcpDecode

-- The derived impls and remaining accessors.
@[default_target] lean_lib DhcpDerived

-- The option index: one pass over the areas, and values read through it.
@[default_target] lean_lib DhcpIndex
