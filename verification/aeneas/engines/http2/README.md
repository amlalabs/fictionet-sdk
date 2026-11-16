# HTTP streams

`engines/src/http2.rs` implements one connection after frame syntax, field
compression and settings exchange. HEADERS and PUSH_PROMISE retain the original
lifecycle-only representation. DATA now carries owned payload bytes. No parser,
HPACK implementation, preface or transport is added.

The four implementations are `SM<Input>`, `Source<Wire>`, `SM<Command>` and
`Source<Event>`, all for `Http2<N>`. There are no callbacks or output queues.
Each source scans the stream table from its own rotating cursor. The world
connects the two neighbors by direct calls.

The table admits at most N minus one streams. Its spare row holds a refused
stream, including its used identifier and unsent RST_STREAM. Multiple refusals
can occupy available rows. Local events cannot drain a refused row; pulling
its reset releases it. With no free row the peer driver consumes no input.
Local commands remain consumable. A limit reduction preserves existing streams;
reservations use rows but not active-stream concurrency. Open and Promise are
admission attempts: an unavailable attempt changes nothing and produces no
Opened event. The client engine chooses odd local identifiers, the server
chooses even push identifiers, and neither counter wraps or reuses a name.

New peer requests occupy timed pending rows. Request is delivered once. Answer
or Reject consumes the pending question; another Answer cannot answer it again.
An expired question resets its stream even if Request was never pulled. Both
drivers check deadlines before taking input. Dead-name commands have no effect.
Reset is the final local event for that name, whichever neighbor drains first.
Promised peer requests also await Accept or Reject with the same timeout.
Their response bytes can arrive before the decision, but remain withheld until
Accept, including when END_STREAM has already arrived.

Writable grants additive credit reserved against the stream send window, the
connection send window and a per-stream send-buffer limit of 65,535 octets.
Writing above the grant resets that stream. SETTINGS_INITIAL_WINDOW_SIZE can
make a stream window negative; already granted writes remain admissible and
wait for usable wire credit. DATA is emitted in pieces no larger than 16,384
octets. Only DATA spends wire credit, and WINDOW_UPDATE overflow has the RFC's
stream or connection error scope. A window update for stream zero replenishes
the connection, independently of stream window updates.

Read grants additive delivery credit, saturating at usize::MAX. Unread bytes
remain in per-stream receive buffers. Both stream and connection receive
windows begin at 65,535 octets. Delivery releases buffer space; peer-side pulls
materialize WINDOW_UPDATE from the newly available space. Padding spends both
wire windows and is discarded without spending application read credit. Total
unread connection data stays within its initial window. Byte buffers use alloc
Vec; the engine does not claim allocation-free operation. Empty table buffer
descriptors are allocated at construction, and byte storage grows only within
the credit bounds.

The protocol rules come from [RFC 9113](https://www.rfc-editor.org/rfc/rfc9113.html),
sections 5.1, 5.2, 6.4 and 6.9. The specification's closed state includes refused
streams awaiting their reset; that extra storage state cannot admit data.

## Public interface changes

Added root names: `Command`, `Event`, `Wire`.

Added variants and their fields:

- `State::Refused`.
- `Input::InitialWindow(u32)`.
- `Command::LocalLimit(u32)`, `Open { end_stream }`, `Promise { stream }`,
  `Answer { stream, end_stream }`, `Accept { stream }`, `Reject { stream }`, `Write { stream, bytes }`,
  `Read { stream, more }`, `Close { stream }`, `Trailers { stream }`,
  `Reset { stream }`.
- `Event::Request { stream }`, `Opened { stream }`, `Promised { stream, parent }`,
  `Response { stream }`, `Writable { stream, more }`, `Data { stream, bytes }`,
  `End { stream }`, `Reset { stream, error }`, `Closed { stream }`, `Error(ErrorCode)`.
- `Wire::Frame { stream, message }`, `Goaway(ErrorCode)`.

Removed public names: `Direction` and its `Send` and `Receive` variants;
`Decision` and its `Accepted`, `Refused`, `StreamError`, `ConnectionError`
variants; `Output` and its `input` and `decision` fields; `Input::LocalLimit`;
`Input::Frame::direction`. Direction remains private for lifecycle reasoning.

Changed existing names: `Message::Data` gains `bytes` and `padding`;
`Message::Reset` gains `error`; `Message::WindowUpdate` gains `more`.
`Http2::new` takes `timeout` and is no longer const. `Http2`, `Role`, `State`,
`Message`, `Input` and the methods `state` and `active_streams` remain public.
Http2 no longer implements Clone, Debug, PartialEq or Eq. Message and Input no
longer implement Clone, Copy, Debug, PartialEq or Eq. Role and State retain
Clone, Copy, PartialEq and Eq and no longer implement Debug.

## Checked theorems

All code theorems use the whole Aeneas translation of the actual HTTP module,
including its constructor, buffers, table loops and all four trait implementations.

- Active classification and END_STREAM match the RFC specification.
- Every successful lifecycle transition follows an RFC stream-state edge.
- Accepted reset transitions close the stream.
- Refusal for table capacity and for the observed peer concurrency limit leaves
  every machine field unchanged.
- Terminal peer and local error outputs independently consume their own flag.
- Writes within credit succeed and exactly conserve byte credit; writes above
  credit fail the credit check.
- Successful WINDOW_UPDATE arithmetic adds a positive, legal increment and
  never produces a window above the RFC maximum.
- Grants reserve buffer room and stream and connection window room together.
- Successful receive arithmetic debits payload and padding exactly.
- A full table after timer processing leaves a generic peer source untouched.
- Commands for absent names leave the machine unchanged.
- An answered open request cannot be answered again.
- A refused row produces no local event and stays unchanged on a local pull.
- A peer pull materializes its reset and executes the real row-release code.

The four printed axiom audits cover lifecycle refinement, send grants, receive
debits and peer backpressure. The translation's opaque declarations are only
from core and alloc. None stands in for engine code. The theorems do not assume
behavioral laws about those opaque declarations.

## Not proved

- General local admission refusal immutability, reset occupancy monotonicity,
  and stored HEADERS refinement remain propositions awaiting proof.
- Complete table invariants, loop termination and whole-machine panic freedom.
- Preservation of aggregate credit and buffer bounds through every engine step.
- SETTINGS window adjustment arithmetic, including negative stream windows.
- Request expiry, identifier uniqueness and one-answer behavior through every
  possible table history; the one-answer theorem covers an answered open row.
- Full byte preservation, framing, HPACK, settings exchange and interoperability.
- Throughput and allocation performance. Cargo bench builds and runs the
  package's default harness with zero measured benchmarks; no new benchmark or
  script is added.

## Extraction

The two `step` loops and the two `next` scans are now the shared ones in
engines/src/shape.rs (`drive` and `sweep`), so the extraction starts from
`crate::shape` as well. `output_backpressure_preserves_machine_and_source`
is restated over the shared driver. Every other theorem is unchanged.

There was no HTTP engine translation script in this checkout. The existing
protocol translation script targets a different crate and a different target
directory. No script is added. These are the complete extraction commands run
from the worktree root, using the installed tools and the same whole-module
root on this branch. There are no exclusions or isolated source copies.
Only trailing whitespace in the generated Lean file is normalized afterward.

```bash
export CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-http2-2-target
charon=/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon
http2_sysroot=$($charon print-sysroot)
RUSTUP_TOOLCHAIN=nightly-2026-09-17 RUSTFLAGS="--sysroot $http2_sysroot" \
  systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G \
  cargo build -p fictionet-engines --lib --target x86_64-unknown-linux-gnu
http2_deps="$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/debug"
http2_core=("$http2_deps"/build/fictionet-core/*/out/libfictionet_core-*.rmeta)
http2_codec=("$http2_deps"/build/fictionet-codec/*/out/libfictionet_codec-*.rmeta)
http2_protocols=("$http2_deps"/build/fictionet-protocols/*/out/libfictionet_protocols-*.rmeta)
http2_crypto=("$http2_deps"/build/fictionet-crypto/*/out/libfictionet_crypto-*.rmeta)
http2_smoltcp=("$http2_deps"/build/smoltcp/*/out/libsmoltcp-*.rmeta)
http2_libraries=()
for dir in "$http2_deps"/build/*/*/out "$CARGO_TARGET_DIR"/debug/build/*/*/out; do
  http2_libraries+=(-L "dependency=$dir")
done
"$charon" rustc --preset=aeneas --error-on-warnings \
  --start-from crate::http2 --start-from crate::shape --include fictionet_core::Source \
  --include fictionet_core::SM --include fictionet_core::Time \
  --include fictionet_protocols::http2::ErrorCode --include core::option \
  --dest-file verification/aeneas/engines/http2/.lake/http2_engine.llbc -- \
  --crate-name http2_engine --crate-type lib --edition=2024 \
  --target x86_64-unknown-linux-gnu engines/src/lib.rs "${http2_libraries[@]}" \
  --extern "fictionet_core=${http2_core[0]}" \
  --extern "fictionet_codec=${http2_codec[0]}" \
  --extern "fictionet_protocols=${http2_protocols[0]}" \
  --extern "fictionet_crypto=${http2_crypto[0]}" \
  --extern "smoltcp=${http2_smoltcp[0]}"
/home/souvik/tools/aeneas/bin/aeneas -backend lean -no-progress-bar \
  -warnings-as-errors -dest verification/aeneas/engines/http2 \
  verification/aeneas/engines/http2/.lake/http2_engine.llbc
```

Run `lake build` in this folder. Rust checks run from the workspace root with
the target directory above and the required systemd cargo scope. Tests include
the former lifecycle properties, updated for the two neighbors, plus credit,
buffer ownership, timeout, terminal-event and refusal-backpressure properties.
One assertion in the new timeout test was corrected before its first commit:
it accidentally consumed two events while checking a single cancellation.
