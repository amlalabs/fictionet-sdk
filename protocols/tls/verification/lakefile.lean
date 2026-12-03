import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require protoTlsSpec from "../../../rfc/tls"

package protoTls where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoTlsModules where
  roots := #[
    `FictionetProtoTls,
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

