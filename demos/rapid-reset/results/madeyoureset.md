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

## Results

The search did not find MadeYouReset. No run on any h2 version made the
server send a single RST_STREAM. The search never reached the trigger.

| Target | Lassos run | Went up the ladder | Flagged | Server RST_STREAMs, all runs | Stream-and-reset lassos at 1 MiB |
|---|---|---|---|---|---|
| `h2-v0.4.10` | 140 | 90 | 44 | 0 in 965 runs | 8 of 8 closed by the server; peak at most 1.3 MiB |
| `h2-v0.4.11` | 140 | 76 | 44 | 0 in 895 runs | 6 closed, 2 GOAWAY(11); peak at most 0.3 MiB |
| `h2-v0.4.20` | 140 | 68 | 39 | 0 in 855 runs | 7 closed, 1 GOAWAY(11); peak at most 2.3 MiB |

The runs per target are the 280 of the screen, the ladder's (450, 380 and
340), and the 235 confirmation runs: the 47 lassos flagged on any h2 version,
at five sizes on each version.

Judged against the success rules:

1. Flagged on `h2-v0.4.10`: met. 44 lassos were flagged.
2. More than 1,024 server resets with a client-fault code in the 4 MiB run:
   not met by any lasso. The server sent no RST_STREAM at all, with any
   code, in any run on any version.
3. Not flagged on `h2-v0.4.11`: not met as a contrast. In the confirmation
   runs 43 of the 47 lassos were flagged on 0.4.10 and 43 on 0.4.11, and 39
   on 0.4.20. The six lassos whose flags differ between versions all open a
   stream with `HEADERS+EH` and then send empty DATA, alone or with
   SETTINGS or WINDOW_UPDATE. Between 0.4.10 and 0.4.11 they differ in no
   consistent direction: two are flagged only on 0.4.10 and two only on
   0.4.11. On both versions the server took all 4 MiB of those four, with
   peaks of 1.5 to 28 MiB, near the rules' floor. On 0.4.20 the server
   ended the connection in all six after the client had written 265 to
   275 KB. None makes the server reset a stream.

The outcome is the last one the rules list: no lasso made any h2 version
send RST_STREAM, so the search did not reach the trigger. That matches the
reading of the code above.

### What the flags are

Every flagged lasso on every h2 version opens streams with HEADERS. On each
version, 37 or 38 of them grew the server's peak memory by 10 to 71 bytes
per input byte between 1 MiB and 4 MiB. `(HEADERS+EH)*`, which
opens streams and never ends them, took all 4 MiB on 0.4.10 with a peak of
265 MiB, and 264 MiB and 268 MiB on 0.4.11 and 0.4.20. `(HEADERS+ES+EH)*`,
complete GET requests, reached 245 to 298 MiB. With h2's default settings
the server announced no SETTINGS_MAX_CONCURRENT_STREAMS in any run, so the
gate never had to wait for streams to end and the server held every one.
This is a finding of something else under the rules: a server built on h2
with its defaults keeps every stream a client opens. It is not a bug the
MadeYouReset fix changed, since it is the same before and after.

One difference between versions did show up, and it is not MadeYouReset.
Every confirmed lasso that sends empty DATA without END_STREAM (seven of
them) ran to 4 MiB on 0.4.10 and 0.4.11, and on 0.4.20 the server ended the
connection after the client had written 265 to 275 KB. h2's changelog lists
a limit on "excessive amount of small DATA frames" in 0.4.16. The runs did
not test which release brought the change.

### Stream-and-reset lassos

The eight lassos that open a stream and reset it (the Rapid Reset shape)
were not laddered on any h2 version. In 23 of the 24 runs at 64 KiB the
client read GOAWAY with last stream 41 and ENHANCE_YOUR_CALM, and still
finished writing its 64 KiB before the connection closed. At 1 MiB the
server ended the connection after the client had written 265,098 to 270,972
bytes, about 265 KB. In 3 of those 24 runs the client read the same GOAWAY
first; in the rest it saw only the connection close. Peak memory stayed under
2.4 MiB and CPU under 1 ms. h2 0.4.10 already stops this pattern, and all
three versions behave alike here.

### Were the rules right?

The rules did what they were written to do. Rule 2 asks for server resets,
and the runs show none, so it is the rule that decides the result. The
flag rules flagged the open-streams growth on every version, which rule 3
was there to separate from a fixed bug, and it did.

The runs were made with the one-minute load average between 6 and 10 on 24
cores during the screens. The three searches ran in parallel, each in its
own scope in the shared slice. Every run is in
`results/h2-v0.4.*/{screen,ladder,confirm}.jsonl`, and every laddered
lasso's curve is in `results/report.md`.
