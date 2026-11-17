import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require protoHpackSpec from "../../../hpack/verification/spec"
require wirePrelude from "../../../../codec/verification/prelude"

package protoHttp2Spec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib Http2ProtoSpec
