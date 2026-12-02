import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoDhcpSpec from "../../../rfc/dhcp"

package protoDhcp where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoDhcpModules where
  roots := #[
    `FictionetProtoDhcp,
    `DhcpArea,
    `DhcpSpecFacts,
    `DhcpDirection,
    `DhcpRead,
    `DhcpValues,
    `DhcpDecode,
    `DhcpDerived,
    `DhcpIndex,
    `DhcpOptionKind,
    `DhcpEncodeBase,
    `DhcpEncodeValidate,
    `DhcpEncodeAreas,
    `DhcpEncodeAlloc,
    `DhcpEncode,
    `DhcpEncodePackDP,
    `DhcpEncodePackComplete,
    `DhcpEncodeWitness,
    `DhcpEncodeComplete,
    `DhcpOrder,
    `DhcpRfc,
    `DhcpRfcCheck,
    `DhcpEncodeTotal,
    `DhcpWriter,
    `DhcpWriterEmit]

