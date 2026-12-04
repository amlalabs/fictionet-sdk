import Lake
open Lake DSL

require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require protoHuffman from "../../huffman/verification"
require protoPrefixInt from "../../prefix-int/verification"
require rfcHpack from "../../../rfc/hpack"

package protoHpack where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoHpackModules where
  roots := #[
    `HpackParserWork,
    `HpackRefines,
    `HpackEncoderRfc]
-- The translated decoder refines `Hpack.Reference.decode`.
-- The translated encoder meets `Hpack.EncoderAllowed`; not a module, since it
-- imports the spec's `HpackProperties`.
-- RFC 7541 Appendix C on the translated decoder; nothing imports it.
@[default_target] lean_lib HpackDecoderWitnesses where
  roots := #[`HpackRefines.Witnesses]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoHpack where
  srcDir := "generated"
