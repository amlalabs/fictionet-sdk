import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoQpackSpec from "../qpack"
require wirePrelude from "../../codec/verification/prelude"
require httpSemanticsSpec from "../../rfc/http-semantics"
-- Only for the agreement with QUIC (Http3Properties.Agreement).

package protoHttp3Spec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

-- The stateful rules of RFC 9114: the connection and stream relation
-- (`step`, `streamStep`, `controlFrame`, `msgFrame`), the sender rules
-- (`Can*`), and section 9a, the SHOULD rules and the rules whose facts come
-- from TLS, the URI layer, the cache or the content coding.
-- Field normalization and recovery (RFC 9110 section 8.6, RFC 9114
-- sections 4.1.2 and 4.3.1) and push usability (section 4.6).
-- The advisory field section size refusal (sections 4.2.2 and 10.5.1).
-- Buffering push stream data before its PUSH_PROMISE (section 4.6).
-- A client declining a promised push (sections 4.6 and 7.2.3).
-- Where HTTP/3 meets QPACK: the field lines HTTP/3 reads are the ones the
-- QPACK decoder emitted, and QPACK abandons a stream only after its reset or
-- abort (RFC 9114 sections 4.2, 7.2.2, 7.2.5; RFC 9204 sections 2.2, 2.2.2.2).

-- Properties of the spec by itself: satisfiability, the wire format, progress
-- and liveness, and agreement with the specs below it (QPACK, QUIC).

@[default_target] lean_lib Http3Spec where
  globs := #[.andSubmodules `Http3.Spec]

@[default_target] lean_lib Http3Facts where
  globs := #[.andSubmodules `Http3.Facts]

@[default_target] lean_lib Http3Witnesses where
  globs := #[.andSubmodules `Http3.Witnesses]
