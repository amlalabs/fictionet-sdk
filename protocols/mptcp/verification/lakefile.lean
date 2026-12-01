import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoMptcpSpec from "../../../rfc/mptcp"

package protoMptcp where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoMptcp

@[default_target] lean_lib MptcpOptionBytes

@[default_target] lean_lib MptcpOptionDecode

@[default_target] lean_lib MptcpOptionSubtypes

@[default_target] lean_lib MptcpOptionDispatch

@[default_target] lean_lib MptcpOptionRead

@[default_target] lean_lib MptcpOptionRfc

@[default_target] lean_lib MptcpOptionEmit

@[default_target] lean_lib MptcpOptionWrite

@[default_target] lean_lib MptcpOptionEncode
