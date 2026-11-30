import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoHpackSpec from "../hpack"

package protoHttp2Spec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

-- RFC 9113 for one endpoint of a connection: stream states, receive and send rules (Http2.Conn).
-- RFC 9113 and RFC 7541 rules for the parts around the framing layer (Http2.Layers).
-- RFC 9113 section 8 (HTTP messages in HTTP/2), 6.8 graceful shutdown, 9.1.1 reuse, 10.4 push (Http2.Messages).
-- The frame layer by itself: wire format, the frame codec satisfiable.
-- A conforming run of an endpoint, and the silent run that fails.
-- Never stuck: every frame has an allowed response, every owed reply can be sent.
-- A conforming run that carries a request and its response, and the HTTP message rules (§8) for them.
-- Liveness over a connection: PINGs are answered and SETTINGS acknowledged.

@[default_target] lean_lib Http2Spec where
  globs := #[.andSubmodules `Http2.Spec]

@[default_target] lean_lib Http2Facts where
  globs := #[.andSubmodules `Http2.Facts]

@[default_target] lean_lib Http2Witnesses where
  globs := #[.andSubmodules `Http2.Witnesses]
