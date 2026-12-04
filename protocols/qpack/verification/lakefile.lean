import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require protoHpack from "../../hpack/verification"
require protoHuffman from "../../huffman/verification"
require protoPrefixInt from "../../prefix-int/verification"
require protoHttp3 from "../../http3/verification"
require rfcQpack from "../../../rfc/qpack"

package protoQpack where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoQpackModules where
  roots := #[
    `QpackRefines,
    `QpackEmitters,
    `QpackWitnesses]

-- The translated prefix arithmetic against the spec (RFC 9204 section 4.5.1).
@[default_target] lean_lib QpackProtoRefines where
  globs := #[.andSubmodules `QpackProtoRefines]

-- The translated decoder refines the QPACK decoding spec.

-- The translated writers against the QPACK RFC spec (RFC 9204 sections 4.1,
-- 4.3, 4.4 and 4.5), with the spec's wire properties.

-- RFC 9204 Appendix B and rejected inputs on the translated decoder; nothing
-- imports it, so its kernel evaluations run once.

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoQpack where
  srcDir := "generated"
