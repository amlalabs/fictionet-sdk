# The passive TCP observer

[`explore/src/observer.rs`](../../explore/src/observer.rs) explores the real
[`Observer`](../../src/stdlib/network/observer.rs), including both production
flows, packet parsing, child queues, replacement, connection eviction and
waiting-byte eviction. Inputs use the public `Layer` packet API. Consumer
takes, replacement, eviction, capture end and closing from above are separate
choices. Both SYNs open the capture, which crosses the sequence-number wrap.

Positive searches use the deleted model's configurations: three bytes each
way with one held segment (`Observer_base`), three bytes without holding
(`Observer_unbuffered`), three bytes with two held segments (the bound of
`Observer_without_replacedholes`, with the rule on), and four bytes with two
held segments (`Observer_wide`). Payloads contain at most two bytes. A fifth
search sets the waiting-byte limit to zero for queue eviction. Each permits
any number of captured segments, in either direction, with every legal
slice, FIN and reset combination, until no new state appears: every graph
closes, as TLC's did. Repeats, overlap, loss and reordering arise from
actual packet inputs. Three-segment replay regressions also cover a shorter
segment replacing a held tail and unbuffered bytes dropped ahead of a hole.

There is no segment-count cutoff. Capture end remains enabled at every state;
afterwards only consumer takes remain. The shared check rejects a finished
capture with unclosed children and no ready output. Eventual closure assumes
the capture eventually ends and the consumer drains its output, as the former
model's fairness assumptions did. Reaching an exploration ceiling is never
accepted as success.

The deleted `Observer.tla` and its configurations were read from the parent
of `c842f8baf`. The replaced-tail bug class needs two held segments, the
least a replacement needs, so it is in reach of the three-byte and the
four-byte two-segment searches; `ForgetReplacedHoles` below shows the search
finds it when the rule is off. Rust state counts differ from TLC's: the
Rust key holds real child queues, credit and byte values, and the model
kept every event the child took where the Rust key keeps only how far the
child has read, so either count can be the larger.

| Search | Rust states | Rust transitions | TLC distinct states |
| --- | ---: | ---: | ---: |
| three bytes, one held segment | 472,696 | 2,802,173 | 296,466, depth 19 |
| three bytes, no holding | 314,395 | 3,667,655 | 382,228 |
| three bytes, two held segments | 405,015 | 4,313,830 | (controls only) |
| four bytes, two held segments | 5,601,223 | 99,862,400 | 10,473,745, depth 25, invariants only |
| three bytes, one held segment, waiting limit zero | 114,946 | 1,172,494 | |

Every search above ended with `Holds` and no ceiling reached. TLC checked
`EventuallyClosed` only on the base and unbuffered configurations, since its
liveness run of the wide one did not finish after half an hour; the Rust
search of the wide one took 26 minutes on a loaded workstation, and it runs
the eventual-closure and cycle checks on every search.


## State and properties

Derived equality and hash keys include every reassembly field, held payload
and markers, provenance, dropped tails, FIN positions, direction flags,
queued events, credits, ready order, opened children, generations, limits and
accounting. Child slots include vacant generations and free-list order.
Connection ages are relative to the current packet tick; the observer has no
wall-clock timers. Capture and consumer history are also keyed. A trace or
formatted debug string is not a state key.

| Former property | Rust check |
| --- | --- |
| `NeverSends` | No lower command after a captured packet. |
| `Contiguous` | Data and gaps start at the preceding end, are nonempty and stay before the sender's FIN. Data values match their sender positions. |
| `EndOnce` | No event after a direction end or child closure. |
| `FinIsReached` | A clean end requires an observed FIN and delivery through its position. |
| `CutShortIncomplete` | Capture-carried bytes and FIN evidence are compared with consumed and queued events before capture end. Missing evidence requires incomplete termination even when finish drains a gap. |
| `ClosedAfterEnds` | Both direction ends precede closure unless the consumer closes the child. |
| `EventuallyClosed` | Every finished capture drains to closure; no ready output with an unclosed child is a typed violation. |

## Controls

All nine controls mutate the production observer or flow behind the `explore`
feature. No consumer adapter fabricates or discards events. The same `check`
function validates positive searches, controls and replayed counterexamples.
Each control must fail with its named typed violation. The passive control
returns `PacketCommand::End` from the production lower-command method:
`Send(Infallible)` cannot be constructed, but the no-command contract still
has a standing mutation.

| Deleted configuration | Production control | Search | Verdict | States |
| --- | --- | --- | --- | ---: |
| `Observer_without_trimdelivered` | `RepeatData` delivers bytes already delivered again | three bytes, two held | `Contiguous` | 3,464 |
| `Observer_without_fininorder` | `EarlyFin` ends a direction at a FIN not yet reached | three bytes, two held | `FinIsReached` | 6,440 |
| `Observer_without_holestruncate` | `ForgetHoles` finalizes despite known holes | three bytes, two held | `CutShortIncomplete` | 6,319 |
| `Observer_without_endonlyopen` | `RepeatEnd` ends an ended direction again on detachment | three bytes, two held | `EndOnce` | 5,414 |
| `Observer_without_evictends` | `OmitEvictionEnds` drops what waits with no end in its place | three bytes, two held, waiting limit zero | `ClosedAfterEnds` | 6,046 |
| `Observer_without_finishcloses` | `OmitClosed` skips finish's close | three bytes, two held | `EventuallyClosed` | 3 |
| `Observer_without_droppedholes` | `ForgetDroppedHoles` skips recording overflow's dropped tail | three bytes, no holding | `CutShortIncomplete` | 6,317 |
| `Observer_without_replacedholes` | `ForgetReplacedHoles` skips recording a replaced segment's tail | three bytes, two held | `CutShortIncomplete` | 6,852 |
| `Observer_without_passive` | `SendCommand` returns a lower command | three bytes, two held | `NeverSends` | 0 |

`SendCommand` breaks `NeverSends` on the first packet, before the start
state is kept, so its search keeps no state. `OmitClosed` breaks
`EventuallyClosed` as soon as the capture ends with nothing left to take.

## Existing bounded proofs

These harnesses were retained rather than rerun. Two bounded proof attempts
in the shared production crate timed out during compilation; the
[dissector report](../dissector/README.md) records the attempts and limits.

[`kani/Flow.rs`](kani/Flow.rs) stays included in production `flow.rs` under
`cfg(kani)`. It runs real reassembly with arbitrary initial sequence numbers
and byte values, two symbolic segments and no out-of-order holding. Existing
controls cover trimming, FIN order, wrapping and incomplete termination.
Exploration supplies held-segment and child-lifecycle coverage. Existing
randomized observer tests also remain.

Run exploration and replay regressions with
`cargo test -p fictionet-explore --lib observer::`, and production tests with
`cargo test -p fictionet --lib network::observer::`. Proofs use
`cargo xtask kani fictionet lib <harness path>`, one harness at a time.

## Key audit baseline

This baseline ran on 2026-11-14 under the 6 GiB cap, after the Layer
contract and runner changes. The commit names the merged source with
this audit series applied.

| Baseline | States | Transitions | Merges | Time | Verdict | Commit |
| --- | ---: | ---: | ---: | --- | --- | --- |
| observer, three bytes, one held segment, waiting limit zero | 114,946 | 1,172,494 | 1,057,549 | 627.36s | Holds, key audited | 9fd7baa1f with these changes |
