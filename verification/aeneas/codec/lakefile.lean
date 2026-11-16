import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas/backends/lean"

package codecProofs where
  packagesDir := "/home/souvik/tools/aeneas/backends/lean/.lake/packages"

lean_lib FictionetCodec

lean_lib CodecLayouts

@[default_target] lean_lib Proofs

@[default_target] lean_lib LayoutProofs

@[default_target] lean_lib Driver
