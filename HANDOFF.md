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

## HPACK decoder

Branch `rebuild/proof-hpack-qpack-decoder`, worktree
`.fictionet-comp-work/proof-hpack-decoder` (scripts `proof-hpack-decoder-env.sh`,
`-run.sh`, `-lean.sh`). The ring table branch is merged. All in
`protocols/hpack/verification/HpackRefines/`, no sorry, axioms only
`propext`, `Classical.choice`, `Quot.sound`.

- `Interleave`: `interleave`, the block read and applied one representation
  at a time as the Rust does; `interleave_eq_decode` (= `Reference.decode`),
  `interleave_iff`, `interleave_none_iff`.
- `Fields`: the arena (`Arena`, `FieldsHolds`, `fieldsOf`), `push`,
  `extend`, `close`, `clear`, `with_budget`. `Static`: `static_entry` is
  Appendix A. `Strings`: `drain`, `put_huffman`, `read_string` against
  `readStr`/`huffmanDecode` (a full arena only when the decoding would not
  fit: `ready_prefix`), `put_static`. `Progress`: a block part way through,
  carrying the result and the `Exceeds` chain.
- `Context`: `tableOf`, `limitsOf`, `ctxOf`, `BlockHolds`, `DecoderHolds`,
  `extend_from`, `put_indexed`, `set_limit_spec`, `new_spec`, `table_bound`.
  `Rep`: `size_update`, `indexed`, `name`, `literal`, `representation`
  against `readRep` and `step`.
- `Decode`: `decode_loop_spec`, `decode_spec`, **`decode_law`** (the
  interface HTTP/2 cites), `decode_complete`, `decode_block`,
  `decode_rejects`.
- `Witnesses` (own library `HpackDecoderWitnesses`, imported by nothing):
  C.3 to C.6 from `Decoder::new` with fields and `ctxOf` after each block;
  four rejected blocks.
- `Work`: runs mirroring `read_integer_loop`, `drain_loop`,
  `put_huffman_loop`, `evict_to_loop` and `decode_loop`, with `realizes`,
  `of_ok` and counts.

Open: the work bound is per loop (and the outer loop's at most one
iteration per octet); the sum over every loop one `decode` runs, against
`a * length + c * (entries + 1)`, is not composed yet. The rejection
witnesses show an error result; which error (`Compression` or `TooLarge`)
is not pinned, since the law allows `TooLarge` for a block that does not
decode. `DecoderHolds` gives `maxSize ≤ limit` only with no reduction
pending (after every decoded block), since `set_limit` below the maximum
makes `limit < maxSize` until the next block's size update (RFC 7541 4.2).

## Next

- Compose the decode-wide work bound from the per-loop runs.
- QPACK (see the QPACK section once it starts).
