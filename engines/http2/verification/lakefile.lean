import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-http2`).
require codec from "../../../base/codec/verification"
require protoHpack from "../../../protocols/hpack/verification"
require protoHuffman from "../../../protocols/huffman/verification"

package engineHttp2 where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineHttp2 where
  srcDir := "generated"
