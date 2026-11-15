The HTTP proofs are merged with the other protocol proof libraries. Regenerate
their translation with `bash verification/aeneas/protocols/translate-http.sh`;
`translate.sh` retains main's QUIC and prefix integer translation.
The HTTP prefix proof set is retained for its fixed step bound, cut invariance
and preservation of unread suffixes. Its round-trip theorem also includes
main's encoder-size guarantee. QUIC remains a separate default library because
the generated translations have colliding discriminator-instance names.
Each Lean library is declared once. No Rust source changed during the merge.

The report below records the original HTTP lane's coverage and validation.
The regeneration command and prefix size coverage reflect the merged layout.

This is partial coverage of the HTTP parser source. The prefix integer and HTTP/2 header have cut, encoder-byte round-trip, source-independence and termination proofs. HTTP/1, HPACK and Huffman have the narrower properties listed below. This does not establish complete RFC conformance of those protocols.

Deleted before replacement, in a deletion-only commit:

| File | Lines deleted |
| --- | ---: |
| `PrefixInt.lean` | 843 |
| `Proofs.lean` | 11 |
| `lakefile.lean` | 16 |
| `translate.sh` | 22 |

Written in this directory: `PrefixInt.lean` (655 lines), `HttpProofs.lean` (563), `HttpProtocols.lean` (1928), `Proofs.lean` (2), `lakefile.lean` (16), `translate.sh` (57), and this report. `HttpProtocols.lean` is unedited Aeneas output from the real Rust files. No Rust implementation or test was rewritten. The temporary isolation changed only `protocols/src/lib.rs` and `protocols/Cargo.toml`; its reversal restores both. Temporary commit-message files were removed.

Validation used `CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-http-target`. Every Cargo invocation ran under `systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G`. The Cargo results below are from the isolated crate, before the isolation reversal. No claim is made that the restored whole crate compiles.

`cargo fmt -p fictionet-protocols` exited successfully with no output.

`cargo test -p fictionet-protocols`:

```text
    Finished `test` profile [optimized + debuginfo] target(s) in 0.06s
     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-http-target/debug/deps/fictionet_protocols-349279bf61709cac)

running 15 tests
test hpack::tests::literals_preserve_wire_spans_at_every_cut ... ok
test hpack::tests::representations_stop_before_the_next_and_enforce_table_update_order ... ok
test http1::emit::tests::http1_what_a_reader_would_refuse_is_not_written ... ok
test http1::emit::tests::http1_each_line_is_written_as_its_parts_in_order ... ok
test http1::tests::responses_without_bodies_leave_following_bytes_unread ... ok
test http2::tests::invalid_lengths_streams_settings_and_padding_are_refused ... ok
test http2::tests::frames_round_trip_without_payload_storage_at_every_cut ... ok
test http1::tests::request_fields_have_message_relative_spans_at_every_cut ... ok
test huffman::tests::eos_and_excessive_padding_are_refused ... ok
test http2::tests::output_backpressure_preserves_the_next_frame ... ok
test prefix_int::tests::every_prefix_round_trips_without_consuming_the_next_integer ... ok
test prefix_int::tests::unterminated_and_overflowing_numbers_are_refused ... ok
test http1::tests::chunk_boundaries_and_trailers_are_preserved ... ok
test huffman::tests::every_symbol_round_trips_in_every_room ... ok
test http1::emit::tests::http1_a_chunk_size_is_the_hex_count_of_the_bytes_after_it ... ok

test result: ok. 15 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

   Doc-tests fictionet_protocols

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

`lake build` completed successfully. It also emits a module-system advisory for the legacy proof file importing `Mathlib.Tactic.IntervalCases`. The QUIC proof remains a separate default target: the two generated translations export colliding discriminator-instance names if imported into one Lean environment. `QuicVarint.lean`, `Feed.lean`, and the old `FictionetProtocols.lean` were left unchanged; none is a premise of the new HTTP proofs.

```text
⚠ [3604/3608] Replayed HttpProofs
warning: HttpProofs.lean: imports `Mathlib.Tactic.IntervalCases` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
⚠ [3605/3608] Ran HttpProofs:irArts
warning: HttpProofs.lean: imports `Mathlib.Tactic.IntervalCases` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
✔ [3606/3608] Built Proofs (738ms)
Build completed successfully (3608 jobs).
```

`cargo clippy -p fictionet-protocols --lib -- -D warnings` failed outside this task's files:

```text
error: manual implementation of `Option::map`
   --> core/src/timers.rs:162:9
error: manual implementation of `Option::map`
   --> core/src/timers.rs:172:9
error: could not compile `fictionet-core` (lib) due to 2 previous errors
```

`cargo doc -p fictionet-protocols --no-deps`:

```text
    Checking fictionet-core v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-http/core)
    Checking fictionet-codec v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-http/codec)
 Documenting fictionet-protocols v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-http/protocols)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.27s
   Generated /home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-http-target/doc/fictionet_protocols/index.html
```

`cargo bench -p fictionet-protocols --lib` completed; its final output was:

```text
    Finished `bench` profile [optimized] target(s) in 38.78s
     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-http-target/release/deps/fictionet_protocols-a6509631200be52c)

running 15 tests
test result: ok. 0 passed; 0 failed; 15 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

There are no benchmarks in this library target. These are ordinary tests ignored by the benchmark harness; no ignore annotation was added. The normal test command above ran all fifteen.

The first test attempt also compiled the stale cross-protocol integration test and failed on removed `modbus` and `qpack` imports and its obsolete `Decode: Parse` bound. Integration-test discovery was disabled only in the isolation commit. No test body, assertion or expectation was changed. Intermediate translation and Lean elaboration failures were resolved by the exclusions below or by correcting the proofs, without changing production Rust.

The public theorem inventory follows. Names in the first table have namespace `PrefixInt`; they concern `prefix_int::Integer` and its encoder. All wire-format statements refer to [RFC 7541 section 5.1](https://www.rfc-editor.org/rfc/rfc7541.html#section-5.1).

| Theorem | Property and explicit hypotheses |
| --- | --- |
| `mask_spec` | Every prefix argument produces a mask of one through eight low bits; no hypothesis. This includes the constructor's normalization of prefix arguments outside the RFC range. |
| `take_total` | Every byte transition returns a Rust result without a Rust panic, for every internal state and byte. |
| `excessive_shift` | A continuation state with shift greater than 63 returns overflow on every byte. |
| `truncated` | Ending an unfinished integer with a continuation shift returns truncation. |
| `output_once` | Reading the output returns the held result and clears its slot, for every state. |
| `step_bounded` | Any state returns within twelve loop bodies, each making one source call and at most one constant-size byte transition, assuming every source call returns successfully. The source need not be finite. |
| `source_independent` | For any source type satisfying the FIFO law below, the actual translated step has the same parser state, output and unread bytes as the list semantics. |
| `split_input` | Any two pieces produce the same parser state, output or error and unread suffix as their concatenation; no state or input restriction. Repeated application covers arbitrary cuts. |
| `new_flags` | The encoder refuses exactly flags overlapping the prefix mask, and otherwise constructs an encoder, for every prefix, flags and value. |
| `round_trip` | Every successful encoder constructor has a byte-generator trace of one through eleven bytes, counted by `size`, that the real state machine parses back to the original `u64`, preserving every following suffix. |

The following names have namespace `HttpProofs` unless prefixed with `Header`. These are local properties of the named functions, rather than claims of whole-protocol conformance.

| Theorem | Parser, property and explicit hypotheses | Reference |
| --- | --- | --- |
| `field_octet` | HTTP/1 field-octet predicate accepts exactly HTAB, space, visible ASCII except DEL, and high octets; every byte. | [RFC 9112 section 5](https://www.rfc-editor.org/rfc/rfc9112.html#section-5) |
| `minor_version` | HTTP/1 version handler at position seven accepts `0` and `1`, recording the corresponding version, and rejects other octets. | [RFC 9112 section 2.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-2.3) |
| `version_too_long` | That handler rejects another octet once its version position is at least eight. | RFC 9112 section 2.3 |
| `literal_truncated` | HPACK literal EOF in its length or body returns truncation. | [RFC 7541 section 5.2](https://www.rfc-editor.org/rfc/rfc7541.html#section-5.2) |
| `representation_truncated` | HPACK representation EOF in its integer, name or value returns truncation. | [RFC 7541 section 6](https://www.rfc-editor.org/rfc/rfc7541.html#section-6) |
| `header_truncated` | HTTP/2 header EOF with nonzero position and no completed header returns truncation. | [RFC 9113 section 4.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-4.1) |
| `setting_boolean` | The validation predicate accepts exactly zero and one for identifiers two and eight. This does not prove frame-level rejection. | [RFC 9113 section 6.5.2](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.5.2), [RFC 8441 section 3](https://www.rfc-editor.org/rfc/rfc8441.html#section-3) |
| `setting_window` | The predicate accepts exactly initial-window values below two to the 31, for identifier four. | RFC 9113 section 6.5.2 |
| `setting_unknown` | The predicate accepts every value for identifiers other than two, four, five and eight. It does not prove the later handling of that setting. | RFC 9113 section 6.5.2 |
| `huffman_failed` | Huffman EOF preserves code failure when `failed` is true. | RFC 7541 section 5.2 |
| `huffman_undrained` | Huffman EOF refuses buffered bits or unread output when `failed` is false. This is the decoder's drain precondition, not a proof of the RFC padding grammar. | RFC 7541 section 5.2 |
| `header_byte_progress` | Every HTTP/2 header byte advances the saturating position once and completes position eight; an existing completed flag stays set. No state restriction. | RFC 9113 section 4.1 |
| `header_byte_total` | Every header byte transition returns without a Rust panic, for every state and byte. | RFC 9113 section 4.1 |
| `header_work` | At positions below nine, the remaining byte budget is one through nine and each byte decreases it by exactly one. | RFC 9113 section 4.1 |
| `header_step_total` | The real header step returns for a returning source, assuming it is already completed or its position is below nine. Its loop uses the decreasing byte budget. | RFC 9113 section 4.1 |
| `header_reserved_bit` | At position eight, the final stream octet completes a header with a 31-bit stream number, preserving length, kind and flags and emitting that header. | RFC 9113 section 4.1 |
| `Header.flags_accepted` | At position four, every flag octet is accepted and retained, including undefined flag bits. | RFC 9113 section 4.1 |
| `Header.source_independent` | Any source type obeying the FIFO law gives the same parser state, output and unread suffix as the list semantics. | RFC 9113 section 4.1 |
| `Header.split_input` | Any cut preserves all header fields, output, final state and unread suffix, for every internal state. | RFC 9113 section 4.1 |
| `Header.round_trip` | Every successful header encoder constructor holds nine octets that the real parser returns as the original header, preserving an arbitrary following suffix. | RFC 9113 section 4.1 |

The FIFO hypotheses quantify over an arbitrary source type, a function describing its currently available bytes, a predicate describing valid source states, and an initially valid state. In a valid empty state, `next` returns none and leaves an empty valid state. In a valid nonempty state, it returns the first byte and leaves a valid state holding exactly the tail. Hidden source state may change. These laws are parameters, not axioms or concrete Rust stubs. The list source is a Lean witness obeying them.

The generic termination theorems require only successful termination of each source call. They do not bound work performed inside the source itself. The integer bound counts actual unrollings of the extracted loop; the header bound uses the position's exact decrementing budget and the extracted loop's termination proof. Neither proves wall-clock performance or a cost model for machine arithmetic.

Both round trips concern the bytes generated or held by the real module encoder. They do not establish the upstream or slice-emission copying machinery. Their only public input condition is that the actual encoder constructor succeeded; all width, flag and integer-fit conditions needed in their proofs follow from that condition. The following suffix can be empty or arbitrary. No source or input condition is an unproved success assumption about the parser itself.

Private lemmas and their purpose, with arithmetic hypotheses discharged inside their public callers:

| Names | Property |
| --- | --- |
| Both `ok_of_spec` lemmas | A proved successful-result specification yields a concrete successful result. |
| `PrefixInt.sat_add_seven`, `remaining_bound`, `take_spec` | Shifts at most 63 advance by seven without saturation; remaining integer work is one through twelve; every continuing byte reduces it. RFC 7541 section 5.1. |
| `PrefixInt.unroll_ok`, `loop_unroll_total` | A successful finite loop unrolling equals the extracted loop; a returning source and sufficient remaining budget make that unrolling succeed. |
| Both `loop_bytes`, `feed_eq`, `loop_refines`, `walk_append`, plus `PrefixInt.walk_total` | The actual extracted loops equal their byte-list walks, refine any lawful source, terminate on finite lists and compose across concatenation. RFC 7541 section 5.1; RFC 9113 section 4.1. |
| `PrefixInt.u8_eq`, `u64_eq`, `sat_sub_val` and `HttpProofs.usize_sat_val`, `sat_one`, `ninth` | Scalar extensionality, saturating arithmetic, and the exact position completing a header. |
| `PrefixInt.low7`, `top_clear`, `big_byte`, `small_byte`, `first_bits` | Low digit bits, continuation marker, emitted digit values and preservation under disjoint flags. RFC 7541 section 5.1. |
| `PrefixInt.take_first`, `take_more` | The actual first-byte and continuation transitions have the RFC's numerical meaning; continuation requires shift at most 63 and a representable sum. RFC 7541 section 5.1. |
| `PrefixInt.next_small`, `next_big`, `tail_round_trip`, `new_spec` | Actual encoder transitions, base-128 tail inversion and length bound, and constructor branch semantics. RFC 7541 section 5.1. |
| `HttpProofs.header_loop_total` | For a returning source and unfinished position below nine, the actual header loop terminates by its decreasing budget. RFC 9113 section 4.1. |
| `Header.be_bytes`, `shift_eight`, `emitter_bytes`, `byte_model` | Big-endian octets, bounded shift, successful encoder bounds and bytes, and the exact pure meaning of the actual header byte transition. RFC 9113 section 4.1. |

The axiom audit used Lean's `#print axioms`. The integer and header results, including both round trips and source-independence theorems, use only `propext`, `Classical.choice`, and `Quot.sound`. No theorem uses `sorryAx`, a native checker axiom, or an axiom introduced in a handwritten file. The header bit proofs use kernel-checked bit extensionality and arithmetic.

The generated translation contains two opaque standard-library function declarations: `http_protocols.core.num.U32.unchecked_shl` and `http_protocols.core.ops.range.RangeInclusive.contains`. The two Huffman EOF theorems mention the former through the definition of `Decode.end`; the three setting theorems mention the latter through `valid_setting`. Each proved case bypasses the opaque call. No behavioral law for either function was assumed. Their unsupported branches remain unproved. Rust compilation, Charon extraction, Aeneas's model of Rust primitives, Lean's kernel, and the selected x86-64 translation are the trusted implementation boundary.

What did not fit, one line per missing parser or property:

| Parser or property | Reason and remaining work |
| --- | --- |
| HTTP/1 `Message`: exact cut invariance of all spans | False for the current interface: body steps emit a span ending at the current piece boundary, so one body span becomes two adjacent spans when its bytes are split. No coalescing interface was invented. |
| HTTP/1 `Message`: full RFC acceptance/rejection and step bound | `Matches::byte` fails Aeneas on nested borrows; `Message::body` produced ill-typed Lean; the framing and grammar invariants are consequently not proved. |
| HTTP/1 round trips | `http1::emit::runs` reaches an unsupported array function callback, so the emitter entries were omitted. |
| HPACK `LiteralParser`: cut, round trip, full RFC rules and step bound | `LiteralParser::byte` fails translation on an early return inside its Huffman-drain loop; its byte handler and SM implementation are excluded. |
| HPACK `Representations`: cut, round trip, full RFC rules and step bound | Its byte handler depends on the unsupported literal handler; both byte handlers and both HPACK SM implementations are excluded, while the real EOF handlers remain proved. |
| Huffman `Decode`: cut invariance and bounded, panic-free step | The translated constant-table constructor's loop invariants and the decoder bit-buffer invariant have not been proved. |
| Huffman round trip | `Encode::emit` fails translation on mutable-slice iteration; no encoder round trip is claimed. |
| Huffman RFC code and padding acceptance/rejection | Canonical-table correctness, EOS rejection and complete padding semantics remain unproved; checked shift reaches the opaque standard-library `unchecked_shl`. |
| Prefix integer buffer emission | `PutInteger::write` fails translation on mutable-slice iteration and is omitted. The byte-generator round trip and its size count are proved. |
| Prefix integer full RFC rejection equivalence | The explicit excessive-shift guard and local accepted digit semantics are proved; no complete iff characterization of all numerical-overflow and overlong wire sequences has been completed. |
| HTTP/2 `FrameParser`: all requested properties | Its payload uses upstream `layout::List`, whose function-pointer marker fails transparent Aeneas translation; no opaque application type or stub was substituted. |
| HTTP/2 `FrameHeader::fields`: receiver shape checks | Extraction produced Lean that could not synthesize `Decidable valid`; this function is omitted, so full frame length/stream-shape rejection is not proved. |
| HTTP/2 maximum-frame-size setting | `RangeInclusive::contains` is opaque; transparent extraction failed in `RangeBounds::contains`. Identifier five has no validation theorem. |
| HTTP/2 `Preface::Parser` | Its generated Layout/Parse/show declarations form unsupported mixed recursive groups; no theorem. |
| HTTP/2 `DependencyWord::Parser` | Generated Layout/Parse/show recursion and conversion callbacks are unsupported; no theorem. |
| HTTP/2 `Dependency::Parser` | Generated Layout/Parse/show recursion and conversion callbacks are unsupported; no theorem. |
| HTTP/2 `Setting::Parser` | Generated Layout/Parse/show recursion is unsupported; the separate `valid_setting` predicate has only the listed theorems. |
| Upstream `PutArray::emit` copying | Not proved here; the HTTP/2 round trip covers the header encoder's actual stored octets. |

For example, a response with a two-byte content-length body delivered together emits one body span; delivering its body as two one-byte pieces emits two body spans. The requested unchanged span sequence therefore needs an owner decision or a changed interface. This report does not replace it with a weaker theorem under the same name.

To regenerate the current HTTP translation, run `bash verification/aeneas/protocols/translate-http.sh` from the repository root. Charon starts only from functions in the five assigned modules. It uses the actual crate root and actual upstream dependencies. Aeneas failures were omitted rather than replaced with parser assumptions. The script's Rust build uses the required target directory and systemd scope. Then run `lake build` in this directory. The restored whole crate may need the other lanes merged before Charon can compile it again.

Left: the unproved properties above, the two unrelated Clippy errors, and the existing module-system advisory. The isolation reversal is the final change; there is no compatibility code and no push.
