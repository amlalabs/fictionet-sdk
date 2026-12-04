import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require rfcDhcp from "../../../rfc/dhcp"

package protoDhcp where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoDhcpModules where
  roots := #[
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

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoDhcp where
  srcDir := "generated"
