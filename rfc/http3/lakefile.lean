import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoQpackSpec from "../qpack"
require wirePrelude from "../../codec/verification/prelude"
require httpSemanticsSpec from "../../specs/http-semantics"

package protoHttp3Spec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib Http3ProtoSpec
@[default_target] lean_lib Http3Streaming
@[default_target] lean_lib Http3Payload
@[default_target] lean_lib Http3Writing
@[default_target] lean_lib Http3Fields
@[default_target] lean_lib Http3Message
@[default_target] lean_lib Http3MessageStream
-- The stateful rules of RFC 9114: the connection and stream relation
-- (`step`, `streamStep`, `controlFrame`, `msgFrame`), the sender rules
-- (`Can*`), and section 9a, the SHOULD rules and the rules whose facts come
-- from TLS, the URI layer, the cache or the content coding.
@[default_target] lean_lib Http3ProtocolState
-- Field normalization and recovery (RFC 9110 section 8.6, RFC 9114
-- sections 4.1.2 and 4.3.1) and push usability (section 4.6).
@[default_target] lean_lib Http3FieldPreparationRules
-- The advisory field section size refusal (sections 4.2.2 and 10.5.1).
@[default_target] lean_lib Http3FieldRefusalRules
-- Buffering push stream data before its PUSH_PROMISE (section 4.6).
@[default_target] lean_lib Http3PushBufferingRules
-- A client declining a promised push (sections 4.6 and 7.2.3).
@[default_target] lean_lib Http3PushCancellationRules
-- The varint definitions the shared WireVarint replaced, kept as they were,
-- and their equivalence with the shared ones.
@[default_target] lean_lib Http3VarintEquivalence
