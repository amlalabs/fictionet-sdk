import Lake
open Lake DSL

require core from "../../../base/core/verification"
require pz from "../../../base/pz/verification"
require codec from "../../../base/codec/verification"
require protoHpack from "../../hpack/verification"
require protoHttp1 from "../../http1/verification"
require protoHuffman from "../../huffman/verification"
require protoPrefixInt from "../../prefix-int/verification"
require rfcHttp2 from "../../../rfc/http2"

package protoHttp2 where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoHttp2Modules where
  roots := #[
    `FictionetProtoHttp2Pz,
    `ProtoHttp2Small,
    `ProtoHttp2Num,
    `ProtoHttp2Model,
    `ProtoHttp2Step,
    `ProtoHttp2Phases,
    `ProtoHttp2Emit,
    `ProtoHttp2Feed,
    `ProtoHttp2Op,
    `ProtoHttp2Read,
    `ProtoHttp2Top,
    `ProtoHttp2Write,
    `ProtoHttp2Send]

-- The preface and a single setting against RFC 9113 (`Http2ProtoSpec`).

-- Scalars by their numbers, for the frame reader proofs.

-- The frame reader on numbers, read off its translation.

-- One octet of the frame reader, on numbers.

-- The reader octet by octet, phase by phase.

-- The frame header a sender writes, against RFC 9113 4.1.

-- The reader over runs of octets.

-- What the reader decides about one frame.

-- What the reader decides about one frame, against RFC 9113.

-- The translated frame reader, octet by octet, against RFC 9113.

-- The frame writer, step by step.

-- The frame writer against RFC 9113.

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoHttp2 where
  srcDir := "generated"
