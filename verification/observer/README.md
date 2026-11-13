# The passive TCP observer

[`explore/src/observer.rs`](../../explore/src/observer.rs) explores the real
[`Observer`](../../src/stdlib/network/observer.rs), including both production
flows, packet parsing, child queues, replacement, connection eviction and
waiting-byte eviction. Inputs use the public `Layer` packet API. Consumer
takes, replacement, eviction, capture end and closing from above are separate
choices. Both SYNs open the capture, which crosses the sequence-number wrap.

Positive searches use three bytes with one held segment, three bytes without
holding, and four bytes with two held segments. Payloads contain at most two
bytes. A fourth search sets the waiting-byte limit to zero for queue eviction.
Each permits two captured segments, in either direction, with every legal
slice, FIN and reset combination. Repeats, overlap, loss and reordering arise
from actual packet inputs. Three-segment replay regressions cover a shorter
segment replacing a held tail and unbuffered bytes dropped ahead of a hole.

These finite capture bounds replace the abstract model's unbounded repetitions
over its finite state space. Capture must end after its input budget;
afterwards only consumer takes remain. Failure to close is a graph deadlock.
Eventual closure therefore assumes a finite capture and a draining consumer.
Reaching an exploration ceiling is never accepted as success.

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
| `EventuallyClosed` | Every finished capture drains to closure; omission produces a deadlock. |

## Controls

Wrong adapters consume the same public observed-event API as an ordinary
consumer. They repeat data, invent a clean end from an incomplete end,
discard incomplete termination information, repeat an end, discard eviction
ends, or discard closure. The same checker must return exactly `Contiguous`,
`FinIsReached`, `CutShortIncomplete`, `EndOnce`, `ClosedAfterEnds`, or a
deadlock, respectively. Safety counterexamples replay through the same model
and must yield the identical typed violation.

These adapters test the properties without changing private Flow fields;
they do not reproduce every old internal mutation literally. Forgetting
`dropped_to` on overflow or replacement cannot be expressed through the
public API, so there is no corresponding private-field control. Positive
replay regressions cover both behaviors. A sending observer cannot construct
`PacketCommand::Send(Infallible)`; its child command and control ports are
uninhabited. `PacketCommand::End` exists, and the production observer's
complete absence of lower commands is checked.

| Former disabled rule | Public control and expected verdict |
| --- | --- |
| `TrimDelivered` | `RepeatData`: `Contiguous`. |
| `FinInOrder` | `EarlyFin`: `FinIsReached`. |
| `HolesTruncate` | `ForgetHoles`: `CutShortIncomplete`. |
| `EndOnlyOpen` | `RepeatEnd`: `EndOnce`. |
| `EvictEnds` | `OmitEvictionEnds`: `ClosedAfterEnds`. |
| `FinishCloses` | `OmitClosed`: deadlock after capture end. |
| `DroppedHoles` | Private dropped-tail mutation is unavailable; the unbuffered-loss replay must remain incomplete. |
| `ReplacedHoles` | Private dropped-tail mutation is unavailable; the shorter-replacement replay must remain incomplete. |
| `Passive` | The outgoing packet payload is uninhabited; production absence of commands is checked. |

## Completed exploration

The command run completed with these results. Times exclude compilation and
were measured on the shared workstation; counts are reports, not assertions.

| Case | States | Transitions | Time | Verdict |
| --- | ---: | ---: | ---: | --- |
| Base | 12,410 | 19,310 | 1.58 s | Holds |
| Unbuffered | 10,620 | 16,672 | 0.74 s | Holds |
| Wide | 13,570 | 21,968 | 0.73 s | Holds |
| Waiting eviction | 10,454 | 17,211 | 0.53 s | Holds |
| Repeat data | 188 | 234 | 5.46 ms | Contiguous |
| Early FIN | 473 | 607 | 17.43 ms | FinIsReached |
| Forget holes | 473 | 607 | 21.94 ms | CutShortIncomplete |
| Repeat end | 2 | 2 | 0.12 ms | EndOnce |
| Omit eviction ends | 28 | 32 | 0.87 ms | ClosedAfterEnds |
| Omit closure | 12,410 | 19,310 | 0.76 s | Deadlock |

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
