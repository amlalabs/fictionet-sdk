import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoHpack from "../../hpack/verification"
require protoHuffman from "../../huffman/verification"
require protoPrefixInt from "../../prefix-int/verification"
require protoHttp3 from "../../http3/verification"
require protoQpackSpec from "../../../rfc/qpack"
require codecMeaning from "../../../codec/verification/meaning"

package protoQpack where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoQpack

-- The translated prefix arithmetic against the spec (RFC 9204 section 4.5.1).
@[default_target] lean_lib QpackProtoRefines where
  globs := #[.andSubmodules `QpackProtoRefines]

-- The translated decoder refines the QPACK decoding spec.
@[default_target] lean_lib QpackRefines

-- The translated writers against the QPACK RFC spec (RFC 9204 sections 4.1,
-- 4.3, 4.4 and 4.5), with the spec's wire properties.
@[default_target] lean_lib QpackEmitters

-- RFC 9204 Appendix B and rejected inputs on the translated decoder; nothing
-- imports it, so its kernel evaluations run once.
@[default_target] lean_lib QpackWitnesses
