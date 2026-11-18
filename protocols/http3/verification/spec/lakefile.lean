import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoQpackSpec from "../../../qpack/verification/spec"
require wirePrelude from "../../../../codec/verification/prelude"
require httpSemanticsSpec from "../../../../specs/http-semantics"

package protoHttp3Spec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib Http3ProtoSpec
@[default_target] lean_lib Http3Streaming
@[default_target] lean_lib Http3Payload
@[default_target] lean_lib Http3Writing
@[default_target] lean_lib Http3Fields
@[default_target] lean_lib Http3Message
@[default_target] lean_lib Http3MessageStream
-- The varint definitions the shared WireVarint replaced, kept as they were,
-- and their equivalence with the shared ones.
@[default_target] lean_lib Http3VarintEquivalence
