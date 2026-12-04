import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require protoQuic from "../../quic/verification"
require rfcHttp3 from "../../../rfc/http3"

package protoHttp3 where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoHttp3Modules where
  roots := #[
    `Http3ReadReset]

-- The translated code against the HTTP/3 RFC spec (RFC 9114 sections 6.2,
-- 7.1, 7.2 and 8.1): the integer reader and writer, the stream header, the
-- frame reader, a stream of frames and the frame writer.
@[default_target] lean_lib Http3Rfc where
  globs := #[.submodules `Http3Rfc]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoHttp3 where
  srcDir := "generated"
