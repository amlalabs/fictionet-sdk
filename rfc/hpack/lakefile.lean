import Lake
open Lake DSL

require protoHuffmanSpec from "../huffman"

package protoHpackSpec
-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoHpackSpecModules where
  roots := #[
    `HpackProtoSpec,
    `HpackIntEquivalence,
    `HpackDecodeSpec,
    `HpackReference,
    `HpackProperties]
-- The integer definitions the prefix-int spec replaced, kept as they were,
-- and their equivalence with the shared ones.

-- The decoding context, block processing and the decoder and encoder
-- relations (RFC 7541 sections 2 to 4 and 6).

-- Decoder functions, proved to decide `Decodes`; a block has one parse.

-- Properties of the spec by itself: satisfiable, wire format, never stuck, agreement with huffman.
