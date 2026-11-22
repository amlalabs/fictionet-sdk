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
require codecMeaning from "../../../codec/verification/meaning"
require protoHttp2Spec from "../../../rfc/http2"

package protoHttp2 where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoHttp2

@[default_target] lean_lib FictionetProtoHttp2Pz

-- The preface and a single setting against RFC 9113 (`Http2ProtoSpec`).
@[default_target] lean_lib ProtoHttp2Small
