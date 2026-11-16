import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"

package protoHttp3Spec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib Http3ProtoSpec
