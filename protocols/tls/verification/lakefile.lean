import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require pz from "../../../base/pz/verification"
require rfcTls from "../../../rfc/tls"

package protoTls where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoTlsModules where
  roots := #[
    `FictionetProtoTlsPz,
    `TlsRecord,
    `TlsCiphertext13,
    `TlsWireRead,
    `TlsBodies,
    `TlsExtensions,
    `TlsMessages,
    `TlsHellos,
    `TlsFixed,
    `TlsStatusRequest]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoTls where
  srcDir := "generated"
