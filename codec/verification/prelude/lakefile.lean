import Lake
open Lake DSL

-- The shared spec prelude: bytes, unsigned numbers in either byte order,
-- and spans. It imports no translation, so specs can import it.
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))

package wirePrelude where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib WirePrelude
@[default_target] lean_lib WireWork
-- The QUIC variable-length integer (RFC 9000 section 16), for QUIC and HTTP/3.
@[default_target] lean_lib WireVarint
