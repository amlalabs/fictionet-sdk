import Lake
open Lake DSL

require protoHuffmanSpec from "../huffman"

package protoHpackSpec
@[default_target] lean_lib HpackProtoSpec
-- The integer definitions the prefix-int spec replaced, kept as they were,
-- and their equivalence with the shared ones.
@[default_target] lean_lib HpackIntEquivalence

-- The decoding context, block processing and the decoder and encoder
-- relations (RFC 7541 sections 2 to 4 and 6).
@[default_target] lean_lib HpackDecodeSpec

-- Decoder functions, proved to decide `Decodes`; a block has one parse.
@[default_target] lean_lib HpackReference

-- Properties of the spec by itself: satisfiable, wire format, never stuck, agreement with huffman.
@[default_target] lean_lib HpackProperties
