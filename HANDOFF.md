# HTTP/2 engine lane: handoff

Branch `rebuild/engine-http2`, worktree
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http2`. Main
`769771ef41` is merged (round 2); the merge needed no changes here, since
`Fresh` (now core's `Admission.Unused`) is used only by HEADERS and
PUSH_PROMISE, which the engine does not take yet. Cargo target dir:
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http2-target`.
Scripts there:
- `build.sh [lib]`: `lake build --wfail` under the slot-c lock, full log in
  `lake.log`, prints errors and the exit status;
- `check.sh <file>`: elaborates one file;
- `gate.sh aeneas|check|verify`: the translation, its check, and main's
  gate (`cargo xtask verify engines/http2/verification`) with the cand6j
  tools. Run the gate only on a clean tree: it reads the worktree.

## What exists

Rust, `engines/http2/src`:
- `lib.rs`: the engine `Http2<B>` with the whole spec state
  (`Interface.State`) in machine integers, storage allocated by `new` and
  sized from the config and the spec's memory bound. Inputs handled: `Tick`,
  `RttEstimate`, `SettingsTimeout`, `DrainWire`, `DrainEvent`, `DrainFields`,
  `DecoderError`, `CompressionFailure`, `Ping` (local), `EndStream`, `Closed`,
  `TunnelConnected`. Every accepted step ends with the spec's `sweep`.
- `streams.rs`: stream records and the sorted table of non-default records.
- `ring.rs`: FIFO rings allocated once.
- `hpack.rs`: the HPACK decoding context and a strict block decoder; not yet
  wired into the engine.
- Codec change: `protocols/hpack` makes `static_entry` public.

Lean, `engines/http2/verification` (all built by `lake build --wfail`, no
sorry/axiom/native_decide; axioms only propext, Classical.choice, Quot.sound):
- `Http2EngineView`: conversions and `Represents bytes x a`.
- `Http2EngineTable`, `Http2EngineSweep`: the translated sweep refines the
  spec's `sweep` from every related state.
- `Http2EngineSteps`: `rtt_refines`, `tick_refines` (the clock sum stays
  below 2^64), `drain_fields_refines`; `pop_spec` for rings.
- `Http2EngineStarts`: `starts`, the constructor. For every translated
  configuration `Http2::new` returns; it gives an engine exactly when
  `Config.start` does and the budgets are within `MAX_RECORDS`/`MAX_OCTETS`
  (`Addressable`), and that engine `Represents` the spec's start state, which
  meets `Memory.Bounded`. Also `push_spec` (append to any ring with room),
  `with_capacity_spec`, `settings_valid_spec`, `entry_count_spec`,
  `settings_payload_length`, `start_eq`.
- `Http2EngineDrains`: `drain_wire_refines`, `drain_event_refines`;
  `bytes_spec` (`Transmission::bytes` is `transmissionBytes`),
  `queued_wire`.
- `Http2EngineRun.run0`: a concrete client configuration; the translated
  `new` gives an engine related to the spec start, then the translated
  `step` takes Tick, RttEstimate, DrainFields, DrainWire and DrainEvent,
  each a spec `Submission` with the relation kept. This shows the
  hypotheses of the step theorems are met by a real run.

Gate: `cargo xtask verify engines/http2/verification` passed at
`4ddc55c4c4` (record `verify-runs/1794999771105507127.json`, names this
worktree). `cargo xtask aeneas --check engine-http2`: unchanged.

Benchmark (`benches/measure.sh`, release, instructions per operation, round
2): ping (queue and drain) 229, tick 50, HPACK block of eight indexed
fields 3078, HPACK block of four literals with insertion 4439.

## What remains, in order

1. The failure path: `SettingsTimeout`, `DecoderError`,
   `CompressionFailure`. Needs a `fail` spec: `Ring.keep`, two `push`es
   (`push_spec` exists), the `drop_wire_after` octet count (`bytes_spec`
   exists), the `reset_tunnels` loop against `Fail`'s tunnel list, and the
   non-drain branch of `attempted` (error-code selection, `enqueue`). The
   pushes need room: carry `Memory.Bounded a` with `Represents` (start gives
   it, `Memory.step_bounded` keeps it) and derive ring room from it.
2. `EndStream`/`Closed`/`TunnelConnected` (table `find`/`put` specs,
   `admitted`/`fits` for local calls) and `Ping` (pings `Recent`,
   `pingClosed` from the closed-id buffer).
3. A combined `step_refines` over every input, and the `Holds/Room/Wake`
   facts (`event`, `timer`, `poll`).
4. Rust inputs not yet implemented: every received frame (`receive`), the
   frame reader (`read`), local sends (`sendHeaders`, `sendData`,
   `pushPromise`, `priority`, `windowUpdate`, `reset`, `settings`,
   `extension`), `deliver`, `shutdown`, `finish`, `terminate`,
   `transportLost`, `frameSizeError`, the tunnel failure. HEADERS needs the
   spec's `classify` (`HttpSemantics.sectionValid`, origin normalization),
   and freshness now goes through core's `Admission.Unused`
   (`Http2IdsEquivalence`).

Notes: `cargo clippy` without `--no-deps` fails in `fictionet-core` under
rustc 1.99 (not this lane); the engine crate is clean with `--no-deps`.
