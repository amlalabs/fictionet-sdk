import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require pzProofs from "../../../pz/verification"
require codecProofs from "../../../codec/verification"
require protoHpack from "../../hpack/verification"
require protoHttp1 from "../../http1/verification"
require protoHuffman from "../../huffman/verification"
require protoPrefixInt from "../../prefix-int/verification"
require protoHttp2Spec from "../../../rfc/http2"

package protoHttp2 where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoHttp2

@[default_target] lean_lib FictionetProtoHttp2Pz

-- The preface and a single setting against RFC 9113 (`Http2ProtoSpec`).
@[default_target] lean_lib ProtoHttp2Small

-- Scalars by their numbers, for the frame reader proofs.
@[default_target] lean_lib ProtoHttp2Num

-- The frame reader on numbers, read off its translation.
@[default_target] lean_lib ProtoHttp2Model

-- One octet of the frame reader, on numbers.
@[default_target] lean_lib ProtoHttp2Step

-- The reader octet by octet, phase by phase.
@[default_target] lean_lib ProtoHttp2Phases

-- The frame header a sender writes, against RFC 9113 4.1.
@[default_target] lean_lib ProtoHttp2Emit

-- The reader over runs of octets.
@[default_target] lean_lib ProtoHttp2Feed

-- What the reader decides about one frame.
@[default_target] lean_lib ProtoHttp2Op

-- What the reader decides about one frame, against RFC 9113.
@[default_target] lean_lib ProtoHttp2Read

-- The translated frame reader, octet by octet, against RFC 9113.
@[default_target] lean_lib ProtoHttp2Top

-- The frame writer, step by step.
@[default_target] lean_lib ProtoHttp2Write

-- The frame writer against RFC 9113.
@[default_target] lean_lib ProtoHttp2Send
