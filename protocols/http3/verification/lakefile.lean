import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoQuic from "../../quic/verification"
require protoHttp3Spec from "../../../rfc/http3"
require codecMeaning from "../../../codec/verification/meaning"

package protoHttp3 where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoHttp3

@[default_target] lean_lib Http3ReadReset

-- The translated code against the HTTP/3 RFC spec (RFC 9114 sections 6.2,
-- 7.1, 7.2 and 8.1): the integer reader and writer, the stream header, the
-- frame reader and the frame writer.
@[default_target] lean_lib Http3Rfc where
  globs := #[.submodules `Http3Rfc]
