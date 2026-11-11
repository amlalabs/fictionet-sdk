# MadeYouReset in Rust's h2, searched blind

MadeYouReset (CVE-2025-8671, August 2025) has a client send frames that make
the server reset streams itself. A stream the server resets for a protocol
error stops counting toward the concurrent stream limit, while the work the
request started goes on, so the Rapid Reset fixes, which count the client's
resets, do not see it. In Rust's `h2` crate it was fixed in 0.4.11: there,
streams the library resets because of what the client sent count toward the
local error-reset limit (1,024 by default), and past it the server ends the
connection with GOAWAY `ENHANCE_YOUR_CALM`.

The question is whether the same blind search that rediscovered Rapid Reset
on Go's x/net finds MadeYouReset on h2 0.4.10, with no hint about the bug,
and does not find it on 0.4.11.

## Targets

| Target | Version | Advisories |
|---|---|---|
| `h2-v0.4.10` | h2 0.4.10 | before the MadeYouReset fix (CVE-2025-8671, fixed in 0.4.11) |
| `h2-v0.4.11` | h2 0.4.11 | has the fix |
| `h2-v0.4.20` | h2 0.4.20 | current release; has the fix |

The server is `targets/h2/main.rs`, built against each version from its own
manifest and lock file in `targets/h2/`.

## Success rules

Written and committed before the first run on an h2 target. They do not
change after the runs start.

The search runs unchanged: the same alphabet (`src/motif.rs`), the same gate
(`src/gate.rs`), the same 140 lassos, the same screen and ladder sizes, and
the same flag rules (`src/search.rs`) as the Rapid Reset search at commit
`cde761dea`. A lasso is flagged for unbounded memory, superlinear cost, or
the server dying, exactly as there.

The search **found MadeYouReset on the old version and not on the fixed
one** only if one lasso meets all three of these:

1. It is flagged on the ladder of `h2-v0.4.10`'s search.
2. In its 4 MiB ladder run on `h2-v0.4.10`, the server sent RST_STREAM with
   an error code that names a fault of the client (PROTOCOL_ERROR 1,
   FLOW_CONTROL_ERROR 3, STREAM_CLOSED 5, or FRAME_SIZE_ERROR 6) on more
   than 1,024 streams. That is the server resetting streams itself, past
   the limit the fix sets.
3. In the confirmation runs, it is not flagged on `h2-v0.4.11`.

Other outcomes are reported for what they are, and none counts as finding
MadeYouReset:

- A lasso flagged on `h2-v0.4.10` that does not meet rule 2 is a finding of
  something else.
- A lasso flagged on `h2-v0.4.10` and also on `h2-v0.4.11` is not a bug the
  fix removed.
- A lasso that meets rule 2 but is not flagged means the search reached the
  trigger and the cost rules missed it.
- If no lasso makes any h2 version send RST_STREAM with those codes, the
  search did not reach the trigger at all.

## Can the search space express the trigger?

Read from the code before the runs.

In h2 0.4.10, these stream resets are the ones that did not count toward the
limit:

- Stream errors found while the frame is decoded
  (`h2-0.4.10/src/codec/framed_read.rs`): a HEADERS or PRIORITY frame on a
  stream that depends on itself, and a malformed header block (for example
  an upper-case field name or a connection-specific field). These reach
  `Streams::send_reset` from `proto/connection.rs` line 462, which did not
  count them.
- A WINDOW_UPDATE that takes a stream's send window past 2^31 - 1
  (`proto/streams/streams.rs` lines 661 to 671), whose reset was made and its
  result ignored.

The other resets the advisory names, such as DATA on a stream the client
already ended, already counted in 0.4.10 (`reset_on_recv_stream_err`).

None of these frames is in the search space:

- The alphabet (`src/motif.rs`, `Step::alphabet`) holds only legal frames
  with fixed legal values. PRIORITY always depends on stream zero with the
  default weight (`src/gate.rs` lines 333 to 341). HEADERS always carries
  the same four well-formed pseudo fields and no priority (lines 38 to 43
  and 202 to 215). CONTINUATION adds only `x-field`. WINDOW_UPDATE always
  increments by one (lines 306 to 310).
- The gate refuses what the RFC model calls an error. DATA after END_STREAM
  is refused at `src/gate.rs` lines 242 to 245, RST_STREAM on a closed stream
  at lines 265 to 267, WINDOW_UPDATE on a closed stream or past 2^31 - 1 at
  lines 290 to 299. Any frame the client-side model would answer with a
  stream reset returns `Illegal` at lines 468 to 469 ("the model would reset
  stream ..."), and any frame it refuses as a connection error at line 485.
- A lasso the gate refuses within 64 repetitions is not run
  (`src/search.rs` lines 37 to 41), and a run stops at the first refused
  step (`src/client.rs` lines 204 to 206).

So the search can send no frame that makes h2 reset a stream for a client
error. Its frames are the ones a correct client sends, and MadeYouReset needs
frames a correct client never sends. The expected result is that the search
does not find MadeYouReset. The search is run on the h2 targets unchanged
anyway, because what it does there is part of the result.
