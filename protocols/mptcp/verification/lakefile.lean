import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoMptcpSpec from "../../../rfc/mptcp"

package protoMptcp where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoMptcpModules where
  roots := #[
    `FictionetProtoMptcp,
    `MptcpOptionBytes,
    `MptcpOptionDecode,
    `MptcpOptionSubtypes,
    `MptcpOptionDispatch,
    `MptcpOptionRead,
    `MptcpOptionRfc,
    `MptcpOptionEmit,
    `MptcpOptionWrite,
    `MptcpOptionEncode]

