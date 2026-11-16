import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package timerProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetCore where
  srcDir := "../core"
