import Lake
open Lake DSL

require protoHttp2Spec from "../../../protocols/http2/verification/spec"
require protoHpackSpec from "../../../protocols/hpack/verification/spec"
require protoHuffmanSpec from "../../../protocols/huffman/verification/spec"
require protoPrefixIntSpec from "../../../protocols/prefix-int/verification/spec"

package http2Spec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib Http2EngineSpec
