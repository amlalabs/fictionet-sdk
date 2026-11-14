# TLS layer: what was modeled and found

This is the historical account of the abstract models and their results.
The current behavioral checks run on Rust and are described in
[README.md](README.md). References below to the retired Layer and Write
models describe that earlier verification, not commands to run now.

The three accounting Kani harnesses were rerun after the child-readiness
changes to shared stream backing and work ownership, with the existing
symbolic schedules and assertions. All passed under the 12 GiB memory cap:
reset checked 18,239 properties (12.42 seconds), write completion 16,855
(98.33 seconds), and completion credit 17,027 (18.34 seconds). This final run
includes releasing the completed TLS selection future. These remain
accounting proofs with the assumptions below, not a proof of rustls internals
or executor scheduling.

This pass covers the server TLS layer of the protocol-layer work:
`TlsLayer` in `src/stdlib/services/tls/layer.rs` (handshake progress,
application data each way, close_notify and the peer's close, reset, write
completion and backpressure from the stream below), the live adapter in
`src/stdlib/services/tls.rs` (`TlsConnection`, backed by `Opened` in
`src/stdlib/services/stack/open.rs`, with write cancellation and retry), and the crypto provider in
`src/stdlib/services/tls/provider.rs`, which holds no randomness of its
own: each connection draws from the random stream of the
`rustls::RunState` it is handed (`rustls/src/run_state.rs`), which
`provider::run_state` seeds from the run's entropy. The write accounting that used to live in
`tls/output.rs` is now `TlsLayer`'s `produced`, `delivered`,
`pending_plaintext`, `fence` and `credit`, and `Opened`'s
`credited` and `pending_write`; both are covered here. The file itself
moved to `tests/support/sandbox/output.rs`, the sandbox's test client on
upstream rustls, and is not part of this pass. The models are under
`verification/tls/`, with the commands to run them in its
[README](README.md).

Two bugs were found, each confirmed by a test that failed on the code
before its fix. Both let the layer write ciphertext after it had ended
its stream.

## On the merged foundation

The pass above was written on branch `comp/v-tls`, against the TLS layer
of `comp/b1-tls`. It was merged into `comp/foundation` after the stack
runner split (commit `2734012ec`), and every model and proof was rerun
there, at code revision `6aa68ae5f` (the TLS Kani constructor at
`da718b893`). What changed under it, and what that did to the models:

- `TlsLayer` picks its config as work of its own (`Pick`, `layer.rs:61-94`):
  always the same config (`TlsLayer::new`) or one the world picks for the
  hello (`TlsLayer::selecting`). The model's world was already abstract;
  only the line numbers moved.
- `on_done` ignores a pick that finishes after the layer failed or was
  reset, at the top of the function (`layer.rs:477-480`). That guard was
  on the foundation before the merge; the branch's copy of fix 2, further
  down, was dead code and was removed (`80f0f98d1`). `Done` in `Layer.tla`
  now checks the guard first, as the code does, so a pick finished after a
  reset is ignored, where before the model (and the code) returned
  `Err("TLS configuration without a client hello")`.
- A handshake deadline (`handshake_by`, `layer.rs:163-166`; `on_timer` and
  `deadline` at 649-663) fails a handshake that has not finished, with no
  alert. `Layer.tla` has a new action, `Timeout`, that may fire at any
  moment while the handshake is unfinished and the layer has not failed;
  the constant `HandshakeDeadline` turns it on in every config. With
  `-coverage` on `Layer_live_base.cfg`, TLC counted 1,639 `Timeout` steps,
  783 of them to states the search had not seen; the rest of a timed-out
  handshake looks like a handshake that failed another way.
- `take_urgent` (`layer.rs:634-636`) hands up the same credit
  `take_event` does, so a `Chain` or the `Driver` can pass it around a
  refused event. Both take the whole counter, so `UpperTakes` is either.
- The former live adapter implementation in `services/tls.rs` is gone.
  `TlsConnection` now wraps `Opened` (`services/stack/open.rs`), the
  stack runner's connection for a stack with a byte stream above it, over
  `Live` (`services/stack/live.rs`). `Write.tla` was rewritten for
  `Opened::poll_write`; see below.
- The Kani harnesses build the layer with a picker that is never called,
  and never drop it (see the Kani section).

Bug 1's regression test still fails without the rustls change: with
`rustls/src/common_state.rs` put back as it was on the foundation, it
panicked at `common_state.rs:606` on the merged code too.

## Bug 1: a bad record after close_notify panicked rustls

After the server queued close_notify, a client that sent one more record
with a bad MAC (or any record rustls rejects) made rustls call
`send_fatal_alert`, which starts with `debug_assert!(!self.sent_fatal_alert)`.
`send_close_notify` sets that flag, so in debug builds, which include the
test profile, any client could panic the world's TLS task this way. In
release builds rustls queued the alert, and the layer wrote it after its
`StreamCommand::End`. The TLS 1.2 `no_renegotiation` warning had the same
path: a renegotiating ClientHello after close_notify queued a warning
alert after End. The release behavior and the renegotiation path are read
from the code and the model; the test below runs the debug path.

Found by `Layer_without_quietafterclose.cfg` (rustls as it was): after the
handshake the application ends its side, the layer drains close_notify
and sends End, the peer sends a record rustls rejects, rustls queues an
alert, and the layer hands it below after End (`NoWriteAfterEnd`).

Reproduction: `a_bad_record_after_close_notify_writes_nothing_after_the_end`
in `tests/it/tls_layer.rs`. After the handshake the server ends its side;
the client writes `still talking` and flips the last byte of the record.
Before the fix the test panicked at `rustls/src/common_state.rs:606`,
`assertion failed: !self.sent_fatal_alert`.

Fix (`37e035ba1`): in the vendored rustls, `send_fatal_alert` and the
`no_renegotiation` warning queue nothing once close_notify or a fatal
alert is sent, as `send_close_notify` already did. The error is still
returned. The fork's README lists the change.

## Bug 2: hello work finished after the client left wrote a handshake

`TlsLayer` blocks the peer's bytes while the world chooses a config, but
not the end of its input. A client that closed its side then failed the
layer with `HandshakeError::Closed`, and the layer ended its stream. When
the world's answer came afterwards, `on_done` still built the
`ServerConnection` and wrote its first flight, or the `unrecognized_name`
alert for `None`, after End. The old live adapter could not reach this
(it read no more input until the hello was answered), but any driver that
delivers input while the work is outstanding can, including `Harness`, a
`Chain` under a world that answers asynchronously, and the stack runner
that replaced the adapter: `Live` reads the peer's end while the pick
runs, since the layer blocks only bytes.

Found by `Layer_without_droplatedone.cfg` (`on_done` as it was): the
hello arrives, the layer asks for work, the peer ends its input, the
layer fails and sends End, the world rejects the name, and the layer
writes the alert below after End.

Reproduction: `hello_work_finished_after_the_client_left_sends_nothing`
in `tests/it/tls_layer.rs`, for both `Some(config)` and `None`. Before the
fix the commands below were `["End", "Write(Chunk { len: 1087, .. })"]`.

Fix (`37e035ba1`): `on_done` takes the hello and sends nothing once the
layer has failed. On the merged foundation the guard that prevents it is
the one at the top of `on_done`, which also covers a reset
(`layer.rs:477-480`); the test passes there.

The existing tests missed both because `Harness` answers a write after End
with `Admit::Closed` and drops it.

## The layer: `Layer.tla`

The retired `Layer.tla` described `TlsLayer` as `Driver` runs it, with the
driver's held command, a carrier that takes ciphertext as slowly as it
likes (in parts) and reports completions with `StreamEvent::Written`, an
application above that offers writes, End and Reset (and drops a refused
write: a cancelled write), the world doing the hello work, and a peer.
The connection is one record; its fields named after `TlsLayer`'s are
those fields, and each operator is the Rust function it names:

| Model | Rust (`src/stdlib/services/tls/layer.rs`) |
| --- | --- |
| `Handshaking`, `OutputPending`, `Fail`, `CreditWritten`, `Abort` | `is_handshaking` (`layer.rs:206`), `output_pending` (`:226`), `fail` (`:234`), `credit_written` (`:286`), `abort` (`:257`) |
| `AdvanceNext`, `Produce`, `Read` | one call of `advance` (`:503-621`) that returns `Ok(true)` or an error, in its order: reset, hello, the output arm (`:542-577`, fence at `:569-575`), the plaintext arm (`:578-608`), End (`:609`), the failure (`:614`) |
| `DeliverInput`, `DeliverData`, `DeliverEnded`, `Accept`, `Process` | `on_event` for the peer's bytes, its end and a reset (`:304-417`), with what the acceptor and `process_new_packets` may make of the bytes |
| `DeliverWritten` | `on_event(Written)` (`:310-320`) |
| `UpperTakes`, `TakeWork`, `Done`, `Timeout` | `take_event` (`:627-632`) or `take_urgent` (`:634-636`), `take_work` (`:638-647`), `on_done` (`:472-501`), `on_timer` (`:649-657`) |
| `UpperCommand`, `UpperCancels` | `on_command` (`:419-470`); dropping a refused write |
| `TakeCommand`, `CarrierTakes` | `Driver::send_below` and `take_command`; a carrier taking part or all of a write, End, or Reset, and refusing (dropping) a write after End or a reset, as `Harness` does |

rustls is abstract: its send queue (other output, the pending write's
record, output after it), a queued KeyUpdate reply that goes out with the
next message, decrypted plaintext, close_notify received, EOF, and
close_notify or a fatal alert sent. In "hs" the peer's bytes may make
progress, finish the handshake (with or without a NewSessionTicket), or
fail it (with or without an alert); in "open" they may carry plaintext,
close_notify, a KeyUpdate, a TLS 1.2 renegotiation, or fail. Bytes are
units: CHUNK is two units and a record adds one, so a record of two units
spans two chunks, as a 16 KiB record does.

Two constants are the fixes (`QuietAfterClose`, `DropLateDone`), one is
an assumption about rustls (`RustlsHoldsEarlyData`), one turns on the
handshake deadline (`HandshakeDeadline`, TRUE in every config), and the
rest drop one rule of the code each.

What is checked:

- `Conservation`, `Bounded`: every unit counted in `produced` is
  completed, still out (in the layer, in the driver, taken but not yet
  reported) or dropped by a closed carrier; completions never pass what
  was produced, even from a carrier that reports a byte it never took.
- `ExactlyOnce`: each accepted plaintext unit is acknowledged upward,
  lost to a reset, or still owed: never acknowledged twice.
- `CreditAfterDelivery`: a write is acknowledged only after the carrier
  completed every unit of the ciphertext that carries it.
- `NoWriteBeforeHandshake`, `NoReadBeforeHandshake`: no plaintext is
  accepted for sending, or handed up, before the handshake ends. The
  second rests on rustls: the layer itself does nothing to stop it.
- `NoPlaintextAfterClose`, `NoWriteAfterEnd`, `EndAfterDrainInv`,
  `OneEnd`: nothing is accepted after close_notify is queued, nothing goes
  below after End, End follows all ciphertext, and goes once.
- `ResetStops`: after a reset nothing more is written or credited.
- `FlushedMeansCredited`: when the driver holds nothing, every completion
  was delivered and the layer has no output pending, no accepted write is
  still waiting for credit. The replaced `TlsConnection::poll_write`
  relied on this when it returned Pending without a waker; `Opened` waits
  for the credit itself (`Write.tla` below), so on the merged foundation
  this is a property of the layer alone.
- `PendingResolves`, `CloseCompletes`, `FailureReported`,
  `PlaintextDelivered`: an accepted write is eventually acknowledged or
  the layer returns an error; close_notify or a failure ends the stream
  below; a failure is returned once its alert is out, unless a reset comes
  first; decrypted plaintext reaches the application, half-closed or not.
  These hold given weak fairness of `advance`, the driver moving output,
  the carrier taking what it is given, completions being delivered, the
  application taking events, and input being offered.

| Config | Generated | Distinct | Depth | Result |
| --- | ---: | ---: | ---: | --- |
| `Layer_base.cfg` (4 inputs, 3 commands) | 87,565,479 | 19,096,165 | 78 | all 13 invariants (with `TypeOK`) hold |
| `Layer_live_base.cfg` (3 inputs, 2 commands) | 4,634,658 | 1,193,240 | 58 | all 13 invariants and 4 properties hold |
| `Layer_repeat_base.cfg` (a carrier that lies once) | 221,117,112 | 48,347,746 | 79 | `Bounded`, `ExactlyOnce` hold |
| `Layer_without_quietafterclose.cfg` | 2,143,295 | 593,022 | 24 | `NoWriteAfterEnd` violated: bug 1 |
| `Layer_without_droplatedone.cfg` | 127,172 | 41,869 | 15 | `NoWriteAfterEnd` violated: bug 2 |
| `Layer_without_checkwritten.cfg` | 309 | 220 | 5 | `Bounded` violated |
| `Layer_without_countproduced.cfg` | 256 | 176 | 5 | `Conservation` violated |
| `Layer_without_fence.cfg` | 124,009 | 39,495 | 14 | `CreditAfterDelivery` violated |
| `Layer_without_takecredit.cfg` | 368,488 | 110,576 | 18 | `ExactlyOnce` violated |
| `Layer_without_checkhandshake.cfg` | 77 | 63 | 4 | `NoWriteBeforeHandshake` violated |
| `Layer_without_rustlsholdsearlydata.cfg` | 26,890 | 9,709 | 10 | `NoReadBeforeHandshake` violated |
| `Layer_without_checkclosing.cfg` | 370,556 | 111,573 | 18 | `NoPlaintextAfterClose` violated |
| `Layer_without_endafterdrain.cfg` | 29,245 | 10,440 | 11 | `EndAfterDrainInv` violated |
| `Layer_without_endonce.cfg` | 9,437 | 3,782 | 9 | `OneEnd` violated |
| `Layer_without_abortclears.cfg` | 535 | 300 | 6 | `ResetStops` violated |
| `Layer_without_creditonwritten_flush.cfg` | 285,705 | 86,440 | 17 | `FlushedMeansCredited` violated |
| `Layer_without_creditonwritten.cfg` | 377,632 | 110,181 | | `PendingResolves` violated |
| `Layer_without_clearalert.cfg` | 385,705 | 112,358 | | `FailureReported` violated |
| `Layer_without_clearalert_close.cfg` | 340,230 | 100,568 | | `CloseCompletes` violated |
| `Layer_without_readafterclose.cfg` | 4,563,848 | 1,182,653 | | `PlaintextDelivered` violated |

These are the runs on the merged foundation, with the handshake deadline
in the model. The passing runs explored their whole space; TLC stops at
the first violation in the others (the liveness ones report no depth).
Each was run as `java -Xmx6g ... tlc2.TLC -workers 4 -config <cfg>
Layer.tla` under an 8 GB memory cap.

### What `Layer.tla` leaves out

rustls is abstract: record framing, where chunk boundaries fall, real
bytes and cryptography are not modeled, and each delivery of the peer's
bytes is one of the outcomes listed above, with a chunk split at most once
(rustls's `read_tls` takes about 4 KiB a call, so one 16 KiB chunk comes
back `Partial` several times, `layer.rs:391` and `:413`; the model counts
each further part as another input, within `MaxInputs`). One record can
carry application data and close_notify together; the model takes them
in two deliveries, which the layer handles the same way, in the same
order. That rustls yields no plaintext before the handshake ends, and
encrypts a whole accepted write at once into its send queue (its buffer
limit of two CHUNKs, `:492`, is never reached by one CHUNK of plaintext
behind at most a KeyUpdate), are assumptions; the first is a constant so
its role shows. The acceptor's `Ok(0)` read
(`layer.rs:381`), a `read_tls` error on EOF, and `process_new_packets`
failing on EOF are not modeled. The budget never refuses: a refusal
changes nothing by the layer rules, so it is a stutter for safety, and
the liveness properties assume the budget eventually has room. Driver
steps interleave freely with inputs, which covers `Harness` and the
stack runner's `Live`, both of which run `advance` in a loop between
inputs. One write is in flight at a time, as the code allows. The
handshake deadline is one event that may come at any moment before the
handshake is done; time itself, and when the deadline was set, are not
modeled, and the liveness properties do not need it to fire. How the
config is picked (`Pick::poll`, a fixed config or the world's future) is
the abstract world. Hello contents (SNI, ALPN) and the `first_byte` rule
are reduced to "a TLS hello or not".

Observations, not changed: after a reset the driver still writes the
chunk it already holds before the Reset, and its completion is refused as
closed. On the branch, a pick finished after a reset returned
`Err("TLS configuration without a client hello")`; the guard at the top of
`on_done` now ignores it, and `Done` models that.

## Write cancellation: `Write.tla`

The retired `Write.tla` described `Opened::poll_write`
(`src/stdlib/services/stack/open.rs:206-252`), the connection a TLS layer
opened over TCP is, one call per step, as the synchronous function it is.
Each `pump` inside it (`open.rs:131-142`) runs the stack and its
connection with `Live::poll` and either fails or returns once nothing more
can move, having registered the caller's waker with what can move next;
it never returns Ready(Ok). While it runs, the layer may credit what it
accepted, or not yet (`Above::take` counts the credit, `open.rs:55-79`). A
caller writes a short string; after a Pending it retries the same bytes,
or drops the future and later writes other bytes. The layer is abstract:
it takes one write at a time and credits it once its ciphertext is
written, which is `Layer.tla`'s `CreditAfterDelivery` and
`PendingResolves`.

On the branch this model was of `TlsConnection::poll_write` over
`Io::poll_flush`, whose flush could return Ready before the layer
credited a write; the rule that a Ready flush had credited every write
(`FlushCredits`) kept it from returning Pending with no waker. `Opened`
has no such flush: every Pending it returns follows a pump that
registered the waker. The rule that replaces it is `PumpFirst`: the pump
runs before `poll_write` looks at the earlier write (`open.rs:215`).

What is checked: `ConfirmedOnce` (no write is confirmed twice),
`ConfirmedIsTheCallers` (`Ok(k)` only when the call's first `k` bytes are
the write it confirms), `NoDuplicate` (a retry never sends its bytes
again: a new write is accepted only after the one before was confirmed or
given up for other bytes), `NoHang` (Pending only when something will
wake the caller).

| Config | Generated | Distinct | Depth | Result |
| --- | ---: | ---: | ---: | --- |
| `Write_base.cfg` (strings of up to 3 bytes over 2 letters, 2 per write, 5 calls) | 5,707,211 | 1,785,101 | 18 | all four hold |
| `Write_without_matchcontent.cfg` | 2,338 | 1,169 | 6 | `ConfirmedIsTheCallers` violated |
| `Write_without_takepending.cfg` | 3,181 | 1,531 | 6 | `ConfirmedOnce` violated |
| `Write_without_rememberwrite.cfg` | 359 | 195 | 5 | `NoDuplicate` violated |
| `Write_without_pumpfirst.cfg` | 199 | 161 | 5 | `NoHang` violated |

### What `Write.tla` leaves out

The layer and the connection below are abstract; credit moves inside
`poll_write`'s pumps and, between calls, as the runner writes the
ciphertext (`Flush`), all of a write's at once. `poll_read` and
`poll_shutdown`, which pump too, only make credit arrive sooner and are
not modeled; nor are the budget charges (`open.rs:232-234`) or a write the
layer takes only in part. That a pump that returns Pending registered a
waker that fires when the credit can move is an assumption about `Live`:
it polls the connection's reads and writes, the stack's work and its
sleep before it returns Pending, or wakes the caller itself after a busy
stretch (`live.rs:393-397`). Matching a retry by content is a design limit
the code states (`open.rs:243-244`): a caller that drops a pending write
and writes other bytes leaves the earlier bytes sent and never confirmed.

## Proofs against the Rust: `kani/LayerProof.rs`

[`LayerProof.rs`](kani/LayerProof.rs) is compiled into `tls::layer` under
`cfg(kani)` and calls the production code. rustls is too large for CBMC,
so no harness builds a connection: each starts from an accounting state
the code reaches after a write was accepted and sealed. Kani does not run
`pump`, which seals the write and sets its ciphertext end (the fence):
sealing is rustls's, and it allocates the record's buffer. Where the fence
goes is checked in `Layer.tla` and by the existing test
`ciphertext_completion_is_not_admission_and_close_follows_data`. The layer
is given an `Entropy` that panics on any draw, and a run state whose random
stream panics on any draw.

On 2026-11-10 the layer moved to rustls's unbuffered API (stage S3 of the
buffers design) and the harnesses were rewritten to its fields: the old
`produced`, `delivered`, `pending_plaintext` with `fence`, and `credit` are
`ciphertext_emitted`, `ciphertext_completed`, `plaintext_completion` (the
write's plaintext bytes and its ciphertext end), and
`completed_plaintext_bytes`. The properties are the same. The rewritten
harnesses have not been run yet; the runs and mutations below are of the
earlier layer.

On the merged foundation the layer needs a way to pick its config. The
harnesses build it with a picker that is never called (`fresh`), and keep
it in a `ManuallyDrop`, so it is never dropped. Two other ways failed: a
picker written as `async { None }` made the Kani compiler panic
(`kani-compiler/src/intrinsics.rs:243`, an internal compiler error, under
Kani 0.68 and CBMC 6.11), and dropping the picker, a call through a
vtable, which CBMC expands to every function of that shape, ran the first
harness for more than ten minutes before it was stopped. Dropping the
layer is not what these proofs are about.

| Harness | Proves |
| --- | --- |
| `a_completion_credits_the_pending_write_once_at_its_fence` | from any reachable accounting state and any `Written(n)`: refused with an error and no change when `n` is more than what is out; otherwise `delivered` grows by `n`, the pending write is credited exactly when `delivered` reaches the fence, `credit + pending_plaintext` is unchanged, and `take_event` hands the whole credit up once; no overflow |
| `a_write_is_acknowledged_once_after_its_ciphertext_completes` | after one accepted write of up to CHUNK bytes whose ciphertext of any length is out, with the fence where `advance` puts it, over every schedule of six steps (complete any part of what is out, take events): acknowledged + owed + pending equals the write, the write is credited exactly when the completions reach the fence, and `produced = delivered + out` |
| `a_reset_drops_what_is_owed_and_sends_only_a_reset` | from any accounting state, a reset from above drops what is owed and pending, refuses later completions as closed without counting them, credits nothing more, and sends one Reset and nothing else |

| Harness | Checks | Result |
| --- | ---: | --- |
| `a_completion_credits_the_pending_write_once_at_its_fence` | 16,830 | all pass, 12.3 s |
| `a_write_is_acknowledged_once_after_its_ciphertext_completes` | 16,658 | all pass, 28.3 s |
| `a_reset_drops_what_is_owed_and_sends_only_a_reset` | 18,551 | all pass, 26.8 s |

These are the runs on the merged foundation. Each run was
`cargo kani -p fictionet --harness tls::layer::proofs` under a 12 GB
memory cap. The counts stay below 2^62 by assumption: a connection does
not move 4 EiB.

Each harness was also run against a deliberately broken `layer.rs`, and
the change reverted. The first and the third were rerun on the merged
foundation; the second is the branch's run:

| Mutation | Harness | Result |
| --- | --- | --- |
| `credit_written` keeps `pending_plaintext` (`layer.rs:289` deleted) | `a_completion_credits_...` | merged: 1 of 16,824 failed: `layer.pending_plaintext == 0` |
| `credit_written` credits one byte before the fence (`delivered + 1 >= fence`) | `a_write_is_acknowledged_...` | branch: 1 of 16,545 failed: `layer.delivered >= end` |
| `abort` keeps the credit (`layer.rs:276` deleted) | `a_reset_drops_...` | merged: 1 of 18,545 failed: `(credit, pending_plaintext) == (0, 0)` |

### On main `3db7a847e` (November 10, 2026)

The write accounting was renamed after the runs above, so the proofs no
longer compiled: `produced` is now `ciphertext_emitted`, `delivered` is
`ciphertext_completed`, `credit` is `completed_plaintext_bytes`, and the
pending plaintext and its fence are one `plaintext_completion`
(`plaintext_bytes`, `ciphertext_end`). The harnesses read the last two
through helpers, `pending` and `fence`, and keep every assertion.

Each was then run alone, as
`cargo kani -p fictionet -Z stubbing --exact --harness stdlib::services::tls::layer::proofs::<name>`,
under an 8 GB memory cap without swap:

| Harness | Result |
| --- | --- |
| `a_completion_credits_the_pending_write_once_at_its_fence` | did not finish; stopped after about 13 minutes with the retry loop of `Budget::release` unrolled 1,753 times |
| `a_write_is_acknowledged_once_after_its_ciphertext_completes` | out of memory, 170 s |
| `a_reset_drops_what_is_owed_and_sends_only_a_reset` | did not finish; stopped at 15 minutes with the same loop unrolled 1,630 times |

No check failed. The layer charges `Budget::unlimited()`, and every release
goes through the budget's compare-exchange loop and its wake path. The
first and third harnesses have no unwind bound, so CBMC unrolls that loop
without end; the second has a bound of 8 and runs out of memory on the
wake path instead. The cause is the one recorded in
`verification/layer/VERIFICATION.md` under "Kani on main `3db7a847e`".

### Open since November 13, 2026

The three harnesses are open. Each reaches CBMC and runs out its 60 s
under `cargo xtask kani` without a verdict, and no check fails. The 18
PLC harnesses in `verification/layer-runtime/kani/plc.rs` are open for the
same reason.

The cause is in Kani 0.68 with CBMC 6.11. When a value of an enum is made
on two paths and dropped after they join, Kani drops variants that
neither path built. The layer's `on_event` returns a
`Result<Admit<StreamEvent>, HandshakeError>`, and on the joined paths
CBMC also drops a `StreamEvent::Data`. That `Chunk` does not exist, and
everything read through it is unknown. Its drop reaches `Chunk::drop`,
which upgrades the backing's `Weak` link to its pool. std's
`Weak::upgrade` retries a compare-and-swap, and on unknown values CBMC
unrolls that retry without bound. A second effect makes it worse: an
empty `Vec` in a struct shaped like `BudgetInner` gets its elements
dropped when an `Arc` of the struct drops. Both reproduce with std types
alone, written up with their commands in the CRM at
`crm/upstream-bugs/kani-empty-vec-drop-in-arc-20261113.md`.

Before November 13 the phantom drops also walked the budget's waiter
list and every wake it reaches. Under Kani the waiter list is now an
array of two places, and a child's wake has one visit place. The runs
after those changes, on a machine shared with other build jobs, were
these:

| Harness | Kani build | Check, all phases | Loop unrolled most |
| --- | --- | --- | --- |
| `a_completion_credits_the_pending_write_once_at_its_fence` | 122.1 s | 229.2 s | `Weak::upgrade`'s retry, 205 times |
| `a_reset_drops_what_is_owed_and_sends_only_a_reset` | 92.2 s | 338.4 s | `Weak::upgrade`'s retry, 149 times |
| `a_write_is_acknowledged_once_after_its_ciphertext_completes` | 112.2 s | 270.6 s | none more than 8 times |
| PLC `each_request_gets_one_answer_in_order_zero_pdu_1` | 85.1 s | 80.9 s | none more than 18 times |

In each, CBMC's 60 s ran out before the solver. In the write and PLC
harnesses no loop dominates, so their time goes to the size of what CBMC
executes symbolically.

These harnesses move to the core's integer budgets in M7, which replace
the budget and pool in `fictionet-buf`. The pool also keeps a task's std
waker (`waiter: Option<Waker>` in `buf/src/pool.rs`). Dropping a pool
drops that waker through its function table, which a proof checker
resolves to the drop of every waker type. The budget's waiters no longer
have that fan-out, and M7 drops the pool's.

## Entropy: `entropy.rs`

A connection's randomness comes from the random stream of its
`rustls::RunState` and reaches rustls in three places: the stream itself
(hello randoms, session IDs, tickets), each key exchange group, and the
signing key (RSA blinding and PSS salts; ECDSA is RFC 6979 and draws
nothing), both of which are handed the stream. The tests build rustls
client and server configs on `crypto_provider`, give each side a run
state with a counting seeded stream, and run whole connections in memory
(handshake, a request and a reply, close_notify both ways) for the CA's
ECDSA key and an RSA-2048 key from the rustls test CA, for each group
(X25519, P-256, P-384), over TLS 1.2 and 1.3:

- `a_connection_draws_only_from_its_run_state`: the same seeds send the
  same bytes each way and draw the same amounts; each side's bytes change
  when, and because, its own seed changes; each side's stream gives bytes.
- `the_provider_draws_nothing_of_its_own`: a server whose groups or key
  provider come from another provider sends the same bytes, and one whose
  run state is seeded otherwise sends different bytes.
- `connections_stepped_in_turn_send_what_each_sends_alone`: two
  connections with different run states, stepped alternately on one
  thread, send exactly what each sends alone: no state is shared between
  connections, and nothing depends on a thread-local.
- `key_shares_follow_the_stream_they_are_handed`: for each of the
  provider's groups, two streams seeded alike give the same key share,
  two seeded otherwise give different ones, and two exchanges in turn
  from one stream, as two connections of one run make, give different
  ones.
- `a_connection_on_the_sdks_run_state_draws_from_its_own_stream`:
  connections whose run states come from the SDK's own `run_state`, so
  rustls draws through `provider.rs`'s `SecureRandom` for
  `fictionet::Stream`, send the same bytes from the same lab seed, and the
  second connection of a run sends other bytes than the first.

All five pass. The first three took this form when the randomness moved
from the provider into the run state (2026-11-13). The mutations were
first made against the earlier provider, which held the entropy itself.
They were made again on 2026-11-13 against the current code, each
applied alone, `cargo test -p fictionet --test it tls::entropy` run, and
the change reverted. The X25519 secret is now drawn in rustls's
key-exchange group (`rustls/src/crypto/ring/kx.rs`), and a connection's
stream is the run state's `fictionet::Stream`. Against the first three
tests alone two mutations survived, the last two rows; the two tests
above were added for them, and the table is the run with all five:

| Mutation | Earlier provider | 2026-11-13, five tests |
| --- | --- | --- |
| X25519 secrets from `ring::rand::SystemRandom` (operating-system randomness) instead of the stream (`kx.rs`) | all three fail; first: `example.test X25519 TLSv1_2: the same seeds sent different bytes` | all five fail |
| The stream filled from one process-wide seeded source instead of its own: the earlier `CxRandom::fill`; now `fictionet::Stream::fill` (`src/entropy.rs`) | all three fail; the interleaving test with `connection a` | all five fail |
| The same mutation in `provider.rs`'s `SecureRandom` impl for `Stream`, which `run_state_from` hands to rustls | no counterpart | caught: `key_shares_...` fails with `X25519: the same seed gave another key share`, and `a_connection_on_the_sdks_run_state_...` with `the same lab seed sent different bytes`; the first three tests pass, since they give rustls their own counting stream |
| X25519 secrets constant, ignoring the stream (`kx.rs`) | `each_part_...` fails with `key exchange`; the other two pass | caught: `key_shares_...` fails with `X25519: another seed gave the same key share`; the other four pass |

All four are caught.

What the tests do not cover: a draw whose bytes never reach the wire, or
ambient randomness that happens to repeat within one process, would not
show. ECH (which also keeps its random source in an `Arc` in the fork) is
not exercised. That `CryptoProvider` holds its parts in `Arc`s rather than
`&'static` is checked by the compiler, not here.

After clearing the completed TLS selection future so its private context is
released, all three Kani harnesses were rerun successfully under the 12 GiB
systemd limit with six Cargo build jobs. The final log is
`/home/souvik/.cache/adorably-fv/foundation-tls-kani-last.log`.
