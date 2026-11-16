import Lake
open Lake DSL

-- The shared spec prelude: bytes, unsigned numbers in either byte order,
-- and spans. It imports no translation, so specs can import it.
require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"

package wirePrelude where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib WirePrelude
