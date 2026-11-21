import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas engine-http2`).
require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require codecProofs from "../../../codec/verification"
require protoHpack from "../../../protocols/hpack/verification"
require protoHuffman from "../../../protocols/huffman/verification"

package engineHttp2 where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetEngineHttp2
