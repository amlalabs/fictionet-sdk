import Lake
open Lake DSL

package coreProofs

require aeneas from "/home/souvik/tools/aeneas/backends/lean"

@[default_target]
lean_lib Shipping where
  roots := #[`FictionetCore]
  srcDir := "over"
