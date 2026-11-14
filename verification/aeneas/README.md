# Aeneas source proofs

Charon extracts shipping Rust, Aeneas translates it to Lean, and the Lean
files here prove the translation agrees with the SDK's existing Lean
models. Each target reads the production source itself: the checksum fixture
includes `src/stdlib/network/ip/checksum.rs` by path, and the HPACK and HTTP
targets extract from the `fictionet` crate. The generated Lean is checked in
unedited. The container core (Seq, Fifo, Table, Arena), budgets and the
world are proved with Verus, not here.

## What is proved

### The IP checksum

`checksum/lean/Proofs.lean`, against `Ip.Checksum` and `Ip.Header` from
`verification/packet-udp/lean`, which are imported unchanged.

- `sum_spec`: for every byte slice and every initial `u64` accumulator, the
  translated `sum` terminates without overflow or a failed index, and its
  result is congruent modulo 65535, and zero exactly when, the model
  `Ip.Checksum.sum` is. There is no length bound and no hypothesis that the
  accumulation fits.
- `checksum_spec`: the translated `checksum` equals `Ip.Checksum.checksum`,
  the RFC 1071 checksum, on every input. It composes `sum_spec` and
  `fold_spec` with the existing `rust_checksum` theorem.
- `fold_spec`, `update_spec` and `update_is_recompute`: the fold, and the
  RFC 1624 incremental update composed with the existing IPv4 header
  recomputation theorem `hop_is_recompute`. That composition assumes valid
  octets, an IPv4 TTL above one, a correct original checksum and scalar
  arguments that match the header words. Packet reads and writes are outside
  it.

`sum` adds whole 32-bit words through `as_chunks::<4>`, as the earlier
loop did, and folds the accumulator to 33 bits before each block of 2^30
bytes, so no block can overflow it. The earlier `sum` left that room to its
callers. Aeneas has no model of `as_chunks`, so `Checksum/FunsExternal.lean`
defines it: the slice's leading four-byte arrays in order and the bytes
after them. That definition is written by hand and trusted. The proof
follows the model's own split into words (`quads`), a pair and an odd byte:
`words_loop_spec`, `words_spec`, `sum_loop_spec`, and the lemmas
`quads_chunks`, `quads_append` and `quads_rest` that tie `as_chunks` and
`split_at` to it.

### HPACK integers (RFC 7541 section 5.1)

`hpack/lean/Proofs.lean`, against `Hpack.Int` from
`verification/hpack-grpc/lean`, imported unchanged.

- `read_spec`: for every prefix width from one to eight and every input,
  `prefix_int::read` returns what the model `Hpack.decodeInt` returns: the
  same value and byte count, `Truncated` where the model says truncated, and
  `Overflow` where it says overflow. `read_refuses_prefix` covers the other
  widths.
- `write_spec`: for every width from one to eight, flags clear of the prefix
  and value, `prefix_int::write` appends exactly `Hpack.encodeInt` to its
  sink. `write_refuses_flags` and `write_refuses_prefix` show the refusals
  leave the sink as it was.
- `write_then_read`: the round trip through the shipping coder. What `write`
  appends, `read` reads back as the same value, using exactly the bytes
  written and whatever follows them, in at most `MAX_BYTES` bytes. It
  composes the two specifications with the existing `decode_encode` and
  `encode_length`.

`write` takes any `impl Extend<u8>`. The theorems hold for every sink that
appends the one-byte array it is given (`Appends`); that is the trusted
behavior of `Vec<u8>` and of the encoder's own sink.

`read` reads continuation bytes with a tail-recursive `continuation`, at
most ten calls deep. Aeneas does not translate a loop with early returns,
and the recursion matches the model's `boundedRest` step for step.

### HTTP/1 request framing

`http/lean/Proofs.lean`, against `verification/http/lean`, imported
unchanged.

The decoder decides a request's framing in `request_info` in
`src/stdlib/protocols/http1.rs`, called from `RequestEvents::scan_request`:
`fields(head.pairs(), head.version)` collects the framing fields, then
`request_framing` decides. Charon and Aeneas translate `request_framing` and
the two checks `fields` makes, `check_framing_fields` and
`complete_transfer`.

- `request_framing_spec`: for every `Fields` value the translated decision
  agrees with `Http.Wire.requestFraming`, both refusals included.
- `request_framing_is_request`: when `Http.Wire.fields` produced those
  fields, an accepted decision is the RFC 9112 framing, through the existing
  `Http.RequestTie.wire_framing_is_request`.
- `check_framing_fields_spec` and `complete_transfer_spec`: the two checks.

## Open

- **The no-smuggling theorem about the shipping decoder.** The existing
  `Http.BodyProof.request_agrees` is about the model's `request1`. Carrying
  it to the shipping decoder needs `fields` and everything after the head,
  and `fields` does not translate. Aeneas stops on its early returns inside
  a loop, and on `Iterator::try_fold`, which `any` and `all` use, with an
  internal error. Its helpers (`content_length`, `transfer_encoding`,
  `valid_field`, `token`, `trim`, `number`) split and scan slices the same
  way. Header parsing, the reader, allocation and body decoding are not
  extracted. `request_framing_is_request` keeps `Http.Wire.fields` as a
  hypothesis for this reason; it is not the no-smuggling theorem.
- **HPACK string literals.** The string round trip goes through
  `huffman::walk`, which continues an outer loop, and the codec's `Pieces`,
  whose `bytes` signature Charon cannot translate. Neither is extracted, so
  the existing Huffman theorems are not yet about the shipping coder.

## Trust

These proofs trust rustc's MIR, Charon's extraction, Aeneas's translation,
Aeneas's Lean models of the standard library (slices, slice iterators,
`split_at`, integer operations) and Lean's kernel. Neither translator
proves it preserves meaning. Extraction runs with overflow checks on, so
every arithmetic overflow is a failure the proofs rule out. For the
checksum, `Checksum/FunsExternal.lean` defines `<[T]>::as_chunks`, by hand
and trusted. For HPACK,
`HpackRust/FunsExternal.lean` and `HpackRust/TypesExternal.lean` define the
four standard library items Aeneas leaves to its user: `<[T]>::first`, and
an array's `IntoIterator` and its iterator, which only carry each byte to
the sink. They are written by hand and trusted. Allocation, machine code and
timing are outside the models. The proof files have no axioms or admitted
proofs; each prints its headline theorems' axioms, which are `propext`,
`Classical.choice` and `Quot.sound`.

## Pins

| Component | Pin | Installation |
| --- | --- | --- |
| SDK Rust | `1.99.0` | rustup |
| Aeneas | `0d21a9ec7bbbb110110cacc14464a47fd71c8705` | `/home/souvik/tools/aeneas` |
| Charon | `454586e9b770231e66d2062993e632dfc06463e2` | `/home/souvik/tools/aeneas/charon` |
| Charon Rust | `nightly-2026-09-17` | rustup |
| Lean | `leanprover/lean4:v4.36.0-rc2` | elan |
| Backend mathlib | `v4.36.0-rc2` | Aeneas backend Lake dependency |

Each `lakefile.lean` finds the Aeneas backend through
`verification/aeneas/.aeneas-lean`, a link `xtask aeneas` makes to
`~/tools/aeneas/backends/lean` (or to `AENEAS_LEAN` when set) before it
builds, so the proofs build from any checkout.

## Rerunning

```sh
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/step-aeneas-target
export TMPDIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/t
export CARGO_BUILD_JOBS=8
export CARGO_INCREMENTAL=0
systemd-run --user --scope -p MemoryMax=16G cargo run -p xtask -- aeneas checksum
systemd-run --user --scope -p MemoryMax=16G cargo run -p xtask -- aeneas hpack
systemd-run --user --scope -p MemoryMax=16G cargo run -p xtask -- aeneas http
```

Each target extracts the Rust and translates it afresh into the target
directory, and fails if the checked-in Lean differs from that translation:
the proofs are then about stale code. `translate` alone rewrites the
checked-in Lean, after which the proofs must be fixed. The proof file is
then built and checked afresh, one declaration at a time, with warnings as
errors. The run fails on any `sorry`, prints the axioms of each headline
theorem, and fails on any axiom beyond `propext`, `Classical.choice` and
`Quot.sound`. `lean` runs only the check. Logs are in
`$CARGO_TARGET_DIR/aeneas/<target>/`; `CHARON`, `AENEAS` and `LAKE` override
the tools' paths. `http-decoder translate` extracts `scan_request` itself.

The `seq`, `grown-seq`, `table-fifo`, `containers translate` and
`arena translate` targets are the earlier container work, now Verus's, kept
as they were. `seq` and `table-fifo` prove the fixed array form in
`buf/src/store/fixed.rs`, which builds only under `cfg(kani)` and in tests
(`buf/src/store.rs`). Shipping builds use the grown form, of which
`grown-seq` covers construction, push, lookup, length and emptiness. The
Fifo and Table proofs are therefore not about shipping code.

## Measurements

Wall seconds on 2026-11-13, with other work running on the workstation.
Charon's time for HPACK and HTTP includes compiling the `fictionet` crate.

| Target | Charon | Aeneas | Lake build | Fresh Lean check | Bridge proof lines |
| --- | ---: | ---: | ---: | ---: | ---: |
| Checksum | 0.422 | 2.312 | 9.805 | 17.568 | 562 |
| HPACK integers | 64.075 | 2.449 | 24.170 | 9.104 | 404 |
| HTTP framing decision | 87.824 | 1.150 | 12.143 | 9.360 | 76 |

Checksum speed, timed with copies of the three loops in one harness on one
machine under load: the earlier loop (`as_chunks` with no blocks), a
`chunks_exact` form an earlier draft of this proof used, and the shipping
loop. Each figure is the fastest of fifteen timed runs, and each range spans
three such measurements; the draft's figures are the fastest of five, from
two measurements. `cargo bench --bench network -- checksum` was too noisy
under that load to tell the earlier and shipping loops apart.

| Bytes | Earlier loop | `chunks_exact` draft | Shipping loop |
| ---: | ---: | ---: | ---: |
| 1500 | 61.5 to 63.0 ns | 76.6 to 77.2 ns | 60.8 to 63.0 ns |
| 65535 | 2.62 to 2.69 µs | 3.14 to 3.16 µs | 1.79 to 2.60 µs |
