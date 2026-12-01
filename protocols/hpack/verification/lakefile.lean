import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoHuffman from "../../huffman/verification"
require protoPrefixInt from "../../prefix-int/verification"
require protoHpackSpec from "../../../rfc/hpack"

package protoHpack where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoHpack
@[default_target] lean_lib HpackParserWork
-- The translated decoder refines `Hpack.Reference.decode`.
@[default_target] lean_lib HpackRefines
-- The translated encoder meets `Hpack.EncoderAllowed`; not a module, since it
-- imports the spec's `HpackProperties`.
@[default_target] lean_lib HpackEncoderRfc
-- RFC 7541 Appendix C on the translated decoder; nothing imports it.
@[default_target] lean_lib HpackDecoderWitnesses where
  roots := #[`HpackRefines.Witnesses]
