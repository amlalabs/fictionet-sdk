import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require httpSemanticsSpec from "../../rfc/http-semantics"
require protoTlsSpec from "../tls"

package http1Spec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib Http1ProtoSpec

@[default_target] lean_lib Http1Shared

-- Decision functions for the grammar and rules, each proved to decide the
-- spec's own predicate.
@[default_target] lean_lib Http1Reference

-- A message read from a whole octet stream: the readers of Http1Reference put
-- together, each answer proved against the spec's message rules.
@[default_target] lean_lib Http1Decode

@[default_target] lean_lib Http1Connection

-- RFC 9112 9.7, 9.8 over rfc/tls's runtime steps.
@[default_target] lean_lib Http1Tls

@[default_target] lean_lib Http1Readers

-- Properties of the spec by itself: satisfiable with real work, the do-nothing
-- behaviour refused, never stuck, liveness, one meaning per message.
@[default_target] lean_lib Http1Properties where
  globs := #[.submodules `Http1Properties]
