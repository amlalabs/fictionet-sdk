import Lake
open Lake DSL

-- The shared spec prelude: bytes, unsigned numbers in either byte order,
-- and spans. It imports no translation, so specs can import it.
package wirePrelude where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib WirePrelude
@[default_target] lean_lib WireWork
-- The QUIC variable-length integer (RFC 9000 section 16), for QUIC and HTTP/3.
@[default_target] lean_lib WireVarint
