import Lake
open Lake DSL

require httpSemanticsSpec from "../../rfc/http-semantics"
require protoTlsSpec from "../tls"

package http1Spec
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib http1SpecModules where
  roots := #[
    `Http1ProtoSpec,
    `Http1Shared,
    `Http1Reference,
    `Http1Decode,
    `Http1Connection,
    `Http1Tls,
    `Http1Readers]

-- Decision functions for the grammar and rules, each proved to decide the
-- spec's own predicate.

-- A message read from a whole octet stream: the readers of Http1Reference put
-- together, each answer proved against the spec's message rules.

-- RFC 9112 9.7, 9.8 over rfc/tls's runtime steps.

-- Properties of the spec by itself: satisfiable with real work, the do-nothing
-- behaviour refused, never stuck, liveness, one meaning per message.
@[default_target] lean_lib Http1Properties where
  globs := #[.submodules `Http1Properties]
