import Lake
open Lake DSL

-- The shared spec prelude: bytes, unsigned numbers in either byte order,
-- and spans. It imports no translation, so specs can import it.
package wirePrelude where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib wirePreludeModules where
  roots := #[
    `WirePrelude,
    `WireWork,
    `WireVarint]
-- The QUIC variable-length integer (RFC 9000 section 16), for QUIC and HTTP/3.
