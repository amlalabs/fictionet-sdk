import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require rfcMptcp from "../../../rfc/mptcp"

package protoMptcp where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoMptcpModules where
  roots := #[
    `MptcpOptionBytes,
    `MptcpOptionDecode,
    `MptcpOptionSubtypes,
    `MptcpOptionDispatch,
    `MptcpOptionRead,
    `MptcpOptionRfc,
    `MptcpOptionEmit,
    `MptcpOptionWrite,
    `MptcpOptionEncode]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoMptcp where
  srcDir := "generated"
