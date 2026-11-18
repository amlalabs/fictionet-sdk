# HTTP/2 engine lane: handoff

Branch `rebuild/engine-http2`, worktree
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http2`. Main
`3b1fbe3413` is merged (round 3). Cargo target dir:
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http2-target`.
Scripts there:
- `build.sh [lib]`: `lake build --wfail` under the shared slice, full log in
  `lake.log`, prints errors and the exit status;
- `check.sh <file> [lines]`: elaborates one file (its imports must be built);
- `gate.sh aeneas|check|verify`: the translation, its check, and main's
  gate (`cargo xtask verify engines/http2/verification`) with the cand6j
  tools. Run the gate only on a clean tree: it reads the worktree.

The brief is `crm/ideas/rust-engines-review-fable-20261118.md`, section
"HTTP/2", with the header rules and the cross-engine findings.

## What exists

Rust, `engines/http2/src` (the brief's "Rust first" items 1 to 3 are done):
- `lib.rs`: the engine `Http2<B>` with the whole spec state in machine
  integers, all storage allocated by `new` from the configuration. Inputs:
  `Tick`, `RttEstimate`, `SettingsTimeout`, `DrainWire`, `DrainEvent`,
  `DrainFields`, `DecoderError`, `CompressionFailure`, `Ping` (local),
  `EndStream`, `Closed`, `TunnelConnected`. Every accepted step ends with
  the spec's `sweep`.
- Owned ranges: received content in a chunk arena (`octets.rs`, one chain
  per stream), notice octets/fields/ids in rings (`Notices`), DATA to send
  as the caller's handle `B` plus its length (`Transmission::Data`).
- `streams.rs`: stable slots with an order array (ascending ids), records
  changed in place (`Stream` is 104 bytes), kept counts (active local and
  remote, reserved remote, live, ending), and a one-pass compacting sweep
  skipped while no record is ending.
- `ring.rs`: FIFO rings allocated once; `bytes_after`/`transmission_bytes`
  loop over the wire ring alone (not the whole engine).
- SETTINGS timer (RFC 9113 section 6.5.3): `unacked` holds our unacknowledged
  values, `stamps` the write times of the oldest written ones, pushed by
  `stamp_written` when `DrainWire` takes a SETTINGS frame. `timer()` returns
  the exact wait as `u128`.
- `TunnelConnected` tests `fits` on the state before it and changes nothing
  when refused (the change adds no work and keeps the record stored); the
  record update is `mark_connected`, so the translation has no whole-engine
  tuple bind.
- `hpack.rs`: decoding context and strict block decoder, not yet wired;
  `set_limit` refuses a limit above the storage.

Lean, `engines/http2/verification` (`lake build --wfail` passes, no
sorry/axiom/native_decide; step theorems depend only on propext,
Classical.choice, Quot.sound):
- `Http2EngineView`: `Represents bytes x a`, the relation over the whole
  spec state (content, notices with what they carry, completed blocks and
  fragments, PING lists, slots and counts, stamps). New this round:
  `stamps`/`stampRoom` and `queuedRoom` (the queued octet count has room
  for the one GOAWAY a connection error adds without a budget test).
- `Http2EngineSweep`: the sweep refines `sweep`.
- `Http2EngineSteps`: `rtt_refines`, `tick_refines` (trusted clock: the sum
  stays below 2^64), `drain_fields_refines`.
- `Http2EngineDrains`: `drain_wire_refines` (with `stampWritten`),
  `drain_event_refines`.
- `Http2EngineFail` (new): `decoder_error_refines`,
  `compression_failure_refines`, `settings_timeout_refines`, each in every
  case (already failed, transport closed, timer not due, the error), given
  `Memory.Bounded a`; `fail_spec` (Http2::fail against Fail/attempted/
  enqueue); ring `get`/`front`/`keep` specs; `keys_filter` (the spec's
  ordered `keys` filtered by a record test = the table's ordered slots);
  `resets_eq`; notice-list append lemmas; `finish` (non-local input:
  sweep + Submission) and `quiet_rep`.
- `Http2EngineStarts`: `starts` (constructor = `Config.start`, relation and
  `Memory.Bounded`); the spec's HPACK limits are the codec's
  (`codecLimits`).
- `Http2EngineRun.run0`: a concrete client run through Tick, RttEstimate,
  DrainFields, DrainWire, DrainEvent.

Gate: `cargo xtask verify engines/http2/verification` passed at
`fd6b9bfce3` (record `verify-runs/1795011885264585103.json`, names this
worktree).

Spec change this round (RFC 9113 section 6.5.3, review finding H2-1):
`settingsSentAt` is stamped when the transport takes our SETTINGS frame
(`stampWritten` on `drainWire` in `baseAdvance`), not when it is queued.
Re-proved: `Histories.SettingsBounded` (at most one stamp per frame) and its
lemmas, `SettingsKernel.kernelResult`/`good_kernelResult`, all engine proofs.

Benchmarks (`benches/engine.rs`, divan + bench-support, instructions per
call): ping (queue and write) 296, idle tick 76, HPACK eight mostly indexed
fields 3,078 (385/field), four literals with insertion 4,439 (1,110/field).

## Review findings (GPT-6.2-Astra, `reviews-62b/findings/rebuild-engine-http2.md`)

- H2-1 confirmed, fixed (`139742da62`): timer from the write, spec and Rust.
- H2-2 confirmed, open: `blocks` keeps only each block's payload sum, so
  `Obligations.fields` (exact head frames) cannot be proved. Only received
  HEADERS/PUSH_PROMISE/CONTINUATION fill the queue, and the engine does not
  take them yet. Fix with HEADERS receive: keep each completed block's frames
  (header fields, padding octets, priority, fragment range in an owned
  arena) until `DrainFields`, and relate the exact frames.
- H2-3 confirmed, fixed (`139742da62`): `set_limit` refuses past storage.
- H2-4 confirmed, fixed (`139742da62`): `timer` is an exact `u128`.
- H2-5 confirmed, fixed (`139742da62`): `config` uses `codecLimits`, the
  limits `prefix_int::Integer::new` implements (any u64 in at most 11
  octets).
- "Verification status": stale. `Addressable` uses 2^20/2^28 like the Rust
  (`MAX_RECORDS`, `MAX_OCTETS`), and the build passes at this tip.

## What remains, in the brief's order

1. Proofs for the implemented local inputs, two-sided (taken gives a spec
   step; refused gives `admitted = false` for every option set and the state
   unchanged): `Ping`, `EndStream`, `Closed`, `TunnelConnected`. They need a
   `fits_spec` first: the engine's `fits(work, bytes)` is the spec's
   `fits s t`. Parts: `stored t.engine` = `streams.count()` (from
   `keys_filter` with `· != {}` and `Represents.nondefault`);
   `receiveReservation` = `content_bytes` + the window's positive part (needs
   a `keys` sum lemma for `content`, like `keys_filter`); fragment octets =
   `fragments.len` (`fragmentSize` = `fragmentBytes` length). Then table
   `find`/`record`/`edit`/`finish` specs.
2. Receive, through `receiveChecked`, `attempted`, `proposed`, `Advance`,
   `Assemble`, `HandleFrame`, in the brief's order (SETTINGS and ACK, PING,
   WINDOW_UPDATE, DATA, RST_STREAM, GOAWAY, PRIORITY and unknown, HEADERS and
   CONTINUATION with `classify` and H2-2's block storage, PUSH_PROMISE,
   overload through `attempted`).
3. Local sends through `admitted`; `deliver`, `shutdown`, `finish`,
   `terminate`, `transportLost`, `tunnelFailed`, `frameSizeError`. The
   `queuedRoom` potential must grow a term for `transportLost`/`terminate`
   (their notices and GOAWAY are not budget-tested).
4. Reader over the `protocols/http2` codec, writer with `BlockFrames`, HPACK
   `decode_spec`/`encode_spec` (RFC 7541), strict-implies-lenient lemma.
5. `step_refines` over all 28 inputs, `Obligations rustEngine`, the
   Machines lift. Carry `Memory.Bounded a` with `Represents` as the
   invariant (start gives it, `Memory.step_bounded` keeps it).

Witness runs to add: the brief's four (exchange of prefaces and SETTINGS
with a dynamic-table literal and a WINDOW_UPDATE; CONTINUATION; stream and
connection errors; GOAWAY, finish, close). `run0` does not yet pass through
a connection error.

Benchmarks to add once streams open: 1, 256 and 4,096 stored streams; per
16 KB DATA frame and per byte; HEADERS open and close; WINDOW_UPDATE; HPACK
before and after a run-based parser and static-entry references.

Notes: `cargo clippy` without `--no-deps` may fail in other crates; the
engine crate is clean with `--no-deps --all-targets`.
