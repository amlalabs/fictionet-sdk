import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoDhcpSpec from "../../../rfc/dhcp"

package protoDhcp where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoDhcp

@[default_target] lean_lib DhcpArea

@[default_target] lean_lib DhcpSpecFacts

@[default_target] lean_lib DhcpDirection

@[default_target] lean_lib DhcpRead

@[default_target] lean_lib DhcpValues

@[default_target] lean_lib DhcpDecode

@[default_target] lean_lib DhcpDerived

@[default_target] lean_lib DhcpIndex

@[default_target] lean_lib DhcpOptionKind

@[default_target] lean_lib DhcpEncodeBase

@[default_target] lean_lib DhcpEncodeValidate

@[default_target] lean_lib DhcpEncodeAreas

@[default_target] lean_lib DhcpEncodeAlloc

@[default_target] lean_lib DhcpEncode

@[default_target] lean_lib DhcpEncodePackDP

@[default_target] lean_lib DhcpEncodePackComplete

@[default_target] lean_lib DhcpEncodeWitness

@[default_target] lean_lib DhcpEncodeComplete

@[default_target] lean_lib DhcpOrder

@[default_target] lean_lib DhcpRfc

@[default_target] lean_lib DhcpRfcCheck

@[default_target] lean_lib DhcpEncodeTotal

@[default_target] lean_lib DhcpWriter

@[default_target] lean_lib DhcpWriterEmit
