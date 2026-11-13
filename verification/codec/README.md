# Codec layer verification

This directory checks `src/stdlib/codec/`, the bounded decoders, byte
buffer and stream driver every protocol module is built from, in two ways:

| Part | What it is | Where |
|---|---|---|
| Kani | Bounded proofs over the production Rust: no panics, round trips, and framing that loses and duplicates nothing, for every input up to a bound | [`kani/`](kani/) |
| Rust exploration | Finite owner sequences on the production `Demux`, including exact accounting and first refusal attribution | [`codec.rs`](../../explore/src/codec.rs) |

[`VERIFICATION.md`](VERIFICATION.md) beside this file reports the results
of the pass that added this directory, the two bugs it found, and their
fixes.

## Rust exploration

`cargo test -p fictionet-explore codec:: --lib -- --nocapture` explores
four owner calls with three keys, two stream slots and a three-byte shared
budget. Each push supplies zero to two bytes and permits zero to three
bytes of growth. Mutable access changes held bytes to zero, one, two or
four, pushes two bytes, or shrinks storage, allowing one outstanding excess.
The factory begins with zero to
two held bytes. Four supplied decoders respectively yield items, need
input, finish, or return a protocol error. Each search must finish below
its state ceiling; an unfinished search fails the test.

The state key includes initialized buffer contents, capacity, read and
write cursors, offered space, limit, offset, decoder state, EOF, terminal
state and error, every live or closed entry, pending errors, ready order,
rotation cursor, cached total, dirty owner, excess owner and limits.
Snapshots do not settle dirty accounting. The factory captures constants
that never change within a search. The key also includes remaining calls
and any transition violation. These are finite safety searches; they make
no liveness claim and do not invent clock advancement.

`Charged`, `BudgetKept`, `ExcessLive`, `PendingVisited` and `ReadyHasEntry`
are checked after each call. `ExcessReleasedFirst` checks the actual next
result, closure of the excess key, and preservation of other entries.
An additional six-call replay grows one decoder, borrows an unchanged
decoder, removes that innocent entry and checks that the grower is refused.

The Rust search replaces the Demux model and its four configurations.
It is bounded by sequence length and the supplied decoder family,
whereas the old finite abstraction closed its reachable graph. The three
old controls altered private owner bookkeeping: admission of factory-held
bytes, settlement of an escaped excess, and assignment of blame to an
unchanged stream. `Demux` exposes no policy trait through which those
implementations can be supplied. A dishonest decoder would test a
different contract and is not used as a replacement control. These three
mutations are unavailable through the public API; no control claims to
exercise them. The original wrong-blame sequence remains an ordinary test.

All twelve searches completed with `Holds`, totaling 38,357 states and
413,088 transitions in 4.77 seconds of exploration in the command run.
Two ordinary tests also passed: the wrong-blame
replay and delivery of a successful item before its pending refusal.
These counts describe the run, not an assertion about future runs.

## Kani

The existing proofs are retained, not claimed as newly verified here. Two
one-shot parser proof attempts in the shared production crate exhausted the
sixty-second compilation budget; see the [dissector report](../dissector/README.md).
Use `cargo xtask kani --memory-gib 4 --timeout-secs 60 fictionet lib <harness>`
for the current four-GiB, sixty-second limit. The measurements below
describe historical runs.

The harnesses are included from `src/stdlib/codec/mod.rs` under
`cfg(kani)`, so they call the real functions, not copies. Every symbolic
input is bounded by a constant named in its file; every loop is unwound
to a bound that Kani checks with an unwinding assertion, so a proof also
says the code terminates within that bound. None of them stubs a function.
Run one harness, or the 36 in this directory (a bare `cargo kani -p
fictionet` also runs every other area's harnesses, whose controls fail by
design):

```sh
cargo kani -p fictionet --lib --harness every_u64_roundtrips_in_its_shortest_form
cargo kani -p fictionet --lib --harness stdlib::codec::proofs
```

A harness holds about 8 GiB at most; the stream and buffer harnesses are
the heaviest. Run them one at a time if memory is short.

| File | Code | Proves |
|---|---|---|
| `reader.rs` | `Reader`, `be16`..`le64` | Every fixed-width read consumes exactly its width and returns those bytes, or fails and leaves the position; length-prefixed reads consume a complete prefix first; `tlv_u16_be` is all or nothing; `nul_bytes` stops at the first NUL; the free offset readers agree with the cursor |
| `leb128.rs` | `encode_with`, `decode_with`, zigzag | Every `u64` encodes to its shortest form and decodes back; decoding keeps both bounds on any input; zigzag is a bijection on each width |
| `base64.rs` | `encode_with`, `decoded`, `is_valid` | Every input round-trips under every padding policy; a canonical text re-encodes to itself; the policies nest |
| `ber.rs` | `write_base128`, `read_base128`, `read_length` | Every `u128` round-trips minimally; a value read is the only encoding of itself; a length prefix agrees with its octets under every policy |
| `crc.rs` | `crc32`, `crc32c` | The tables agree with the bit-at-a-time definition of each polynomial; CRC-32C composes across any split |
| `frames.rs` | `signed_frame_prefix` | Every input is exactly one of a complete frame, a request for more, or a refusal known from the header |
| `bounded.rs` | `reserve_bytes`, `append_bounded` | A refusal leaves the vector unchanged; a success stays within the limit and appends exactly the copies asked for |
| `buffer.rs` | `Buffer`, `write_bounded` | For any sequence of pushes, direct reads, consumes, shrinks and limit changes the unread bytes are the accepted bytes not yet consumed, the offset counts consumed bytes, new input never passes the limit, and storage stays within twice the largest limit; a bounded write is all or nothing |
| `dot_body.rs` | `encoded_len`, `write`, `Accumulator` | The count matches the bytes written; the stuffed lines fed back give the body; the accumulator never holds more than its limit |
| `head_body.rs` | `head_size`, `write_headers`, `Scanner`, `content_length` | The size counts exactly what is written; scanning a head never panics, ends only at a blank line within the limits, and gives the same answer whole or in two parts; no length is found without a length header |
| `stream.rs` | `Stream`, `pump`, `finish`, `Frames` | Values framed through any chunking are exactly the values written, with a trailing partial frame reported as truncation; a decoder that raises its capacity on a zero-byte skip is not reported stuck; the stream's byte accounting and terminal behaviour hold against a decoder whose every step the solver chooses; a decoder that keeps the `Decode` contract is never reported stuck |

The bounds are small: input strings of two to ten bytes (three for the
CRCs, six for most readers, eight for base64 text and the signed frame
header, ten for LEB128 and the eight-byte readers), every `u64` for LEB128
and every `u128` for base 128, two framed values plus an optional partial
frame, three driver steps, three buffer operations. Within them the proofs
are exhaustive. They do not cover `Pipe` and `Spans` (`pipe.rs`),
`Assemble`, `Lines`, `Collect` and `Map` (`combinators.rs`), which have
their own tests in `src/stdlib/codec/tests.rs`, nor `write_checked`
(`checked.rs`), nor `Demux`, which the Rust exploration covers.

The last `stream.rs` harness, `an_honest_decoder_is_never_stuck`, gives
the solver the `Decode` contract as the harness's `Chaos` decoder states
it: counts within the input, a capacity at least the input read, no held
growth across `Need`, `Need` only while the input is shorter than the
capacity *after* the call, and the zero-byte skip allowance `Stream`
itself uses. That last rule is the stream's own judgement restated, so the
harness checks that `Stream` applies its documented rule, not that the
rule is right. The `Need` rule lets a decoder raise its capacity on the
call that returns `Need`. `Stream::with_next` judged that call against the
buffer limit set from the capacity before it (`buf.room() == 0`) and
reported `Stuck` when the buffer was full at the old capacity: a decoder
of capacity 1 given one byte, answering `Need` with capacity 2, got
`Stuck { unread: 1, capacity: 2 }`. The audit of 2026-11-09 found it by
reading the harness against the code; the unit test
`a_decoder_that_raises_its_capacity_on_need_is_not_stuck` in
`src/stdlib/codec/tests.rs` plays that case and failed on the old stream.
The limit now follows the capacity before the room is judged. The Kani
harness was not rerun on either the old or the fixed stream: the runs
were stopped before they finished, so the pass recorded below predates
the fix and the harness's verdict on the fix is not yet recorded. See
`VERIFICATION.md`.
