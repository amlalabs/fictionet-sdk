import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require protoHpackSpec from "../hpack"

package protoHttp2Spec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib Http2ProtoSpec
-- RFC 9113 for one endpoint of a connection: stream states, receive and send rules (Http2.Conn).
@[default_target] lean_lib Http2Connection
-- RFC 9113 and RFC 7541 rules for the parts around the framing layer (Http2.Layers).
@[default_target] lean_lib Http2Layers
-- RFC 9113 section 8 (HTTP messages in HTTP/2), 6.8 graceful shutdown, 9.1.1 reuse, 10.4 push (Http2.Messages).
@[default_target] lean_lib Http2Messages
-- The frame layer by itself: wire format, the frame codec satisfiable.
@[default_target] lean_lib Http2Wire
-- A conforming run of an endpoint, and the silent run that fails.
@[default_target] lean_lib Http2Run
-- Never stuck: every frame has an allowed response, every owed reply can be sent.
@[default_target] lean_lib Http2Progress
-- A conforming run that carries a request and its response, and the HTTP message rules (§8) for them.
@[default_target] lean_lib Http2Exchange
-- Liveness over a connection: PINGs are answered and SETTINGS acknowledged.
@[default_target] lean_lib Http2Liveness
