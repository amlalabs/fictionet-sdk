# HPACK and QPACK decode proofs: handoff

Branch `rebuild/proof-hpack-qpack`, worktree
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/proof-hpack-qpack`, from
main 5d3e2f1069. Owner decision 9 of 2026-11-18
(`crm/ideas/lane-decisions-20261118.md`).

## How to build

- `source /home/souvik/Projects/amlalabs/.fictionet-comp-work/proof-hpack-qpack-env.sh`
  (it sources `cand6j-env.sh` for the private translator checkout, then sets
  `CARGO_TARGET_DIR` and `TMPDIR` for this lane).
- `proof-hpack-qpack-run.sh <dir> <command>` runs a command in a worktree
  folder under `systemd-run --scope --slice=fictionet-lean.slice -p MemoryMax=20G`.
- Lake: `env MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail`. Run one lake
  build at a time in this worktree: two builds that share a package (the
  Huffman spec) race on its oleans.
- Clippy: `cargo clippy --no-deps ...`; core's own clippy errors on main are
  not this lane's.

## Done

- `protocols/hpack/src/table.rs`: the dynamic table as two rings allocated
  once (octets, rows), oldest evicted first. Shared with QPACK.
- `protocols/hpack/src/decoder.rs`: `Decoder` (the spec's `Hpack.Ctx`) and
  `Decoder::decode` (one complete block, strict), `Fields` (the decoded
  fields' arena, a budget), `Limits` (per-use integer limits). One pass over
  the block; integers through `prefix_int::Integer`, Huffman strings through
  `huffman::Decode`. No allocation per block.
- `protocols/hpack/tests/decoder.rs`: RFC 7541 Appendix C.2 to C.6 with the
  table after each block, and rejected blocks.
- The decode spec (`Ctx`, `step`, `run`, `Decodes`, `DecoderAllowed`,
  `Exceeds`, `EncoderAllowed`, Appendix C checks) moved from
  `engines/http2/verification/Http2EngineSpec/Hpack.lean` to
  `protocols/hpack/verification/spec/HpackDecodeSpec.lean`, names and
  statements unchanged; the engine file now only imports it.
  `HpackProtoSpec` is a Lean module now.
- `protocols/hpack/verification/spec/HpackReference.lean`: `Hpack.Reference.decode`,
  a decoder function, with `decode_iff` (it returns `some (hs, c')` exactly
  when `Decodes L true c bs hs c'`), `decode_none_iff` and `decodes_unique`.
- The Huffman spec has the shared reference decoder `huffmanDecode` with
  `huffmanDecode_iff` and `huffmanDecodesTo_unique` (moved from the QPACK
  spec, which keeps its names as aliases).

## Next

- HPACK refinement: the translated `Decoder::decode` equals
  `Reference.decode` (table relation over the rings, the fields arena, the
  integer and Huffman readers through the prefix-int and Huffman proofs).
- Bounds, witnesses on translated code, and the decode law.
- QPACK (see the QPACK section once it starts).
