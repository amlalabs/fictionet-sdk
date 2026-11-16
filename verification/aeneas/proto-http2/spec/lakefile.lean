import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package http2Spec where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"

@[default_target] lean_lib Spec
