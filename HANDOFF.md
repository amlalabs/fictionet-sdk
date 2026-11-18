# HTTP/2 engine lane: handoff

Branch `rebuild/engine-http2`, worktree
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http2`, from main
`7888cb8e3e`. Cargo target dir:
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http2-target`
(scripts there: `build.sh <lean lib>` builds one Lean library under the
shared lock; `check.sh <file>` elaborates one file).

## What exists

Rust, `engines/http2/src`:
- `lib.rs`: the engine `Http2<B>` with the whole spec state
  (`Interface.State`) in machine integers, storage allocated by `new` and
  sized from the config and the spec's memory bound. Inputs handled: `Tick`,
  `RttEstimate`, `SettingsTimeout`, `DrainWire`, `DrainEvent`, `DrainFields`,
  `DecoderError`, `CompressionFailure`, `Ping` (local), `EndStream`, `Closed`,
  `TunnelConnected`. Every accepted step ends with the spec's `sweep`.
- `streams.rs`: stream records (`Stream`, field for field) and the sorted
  table that stores only non-default records.
- `ring.rs`: FIFO rings allocated once.
- `hpack.rs`: the HPACK decoding context (`Hpack.Ctx`) with the dynamic table
  as core's weighted FIFO, and a computable strict block decoder
  (`Hpack.Decodes` with `strict`). Not yet wired into the engine (no HEADERS
  input yet).
- Codec change: `protocols/hpack` makes `static_entry` public.

Lean, `engines/http2/verification` (all built by `lake build --wfail`, no
sorry/axiom/native_decide):
- `Http2EngineView`: conversions and `Represents bytes x a`.
- `Http2EngineTable`: `remove_spec`, `sweep_loop_spec`.
- `Http2EngineSweep`: `retirable_row`, `represents_sweep` (the translated
  sweep refines the spec's `sweep` from every related state).
- `Http2EngineSteps`: `rtt_refines`, `tick_refines`, `drain_fields_refines`
  (each: step returns, is a spec `Submission` with the same accepted
  result, relation kept); `pop_spec` for rings.
- `Http2EngineStarts`: the four allocation loops (`with_capacity_loop_spec`,
  `new_loop0_spec`, `new_loop1_spec`, `rows_loop_spec`); the `starts` theorem
  itself is not written yet.

## What remains, in order

1. `Http2EngineStarts.starts`: the constructor. The loops are done; it needs
   ring
   `push` onto an empty ring, `entry_count`, `queue_capacity`,
   `Settings.valid`; the spec side is `Config.start` -> `initial`; the queued
   octets are `6 * (Entries role ours).length` (`Http2.Frame.payload` of
   SETTINGS); `Memory.start_bounded` gives the bound. This is what makes the
   step theorems non-vacuous (a concrete run meets `Represents`).
2. Steps still to prove: `DrainEvent` (pop_spec + notices carry no octets),
   `DrainWire` (pop_spec + `Transmission.bytes` equals `transmissionBytes`),
   `SettingsTimeout`/`DecoderError`/`CompressionFailure` (needs a `fail` spec:
   ring `keep` and `push`, `drop_wire_after` octet count, `reset_tunnels` loop
   against `Fail`'s tunnel list), `EndStream`/`Closed`/`TunnelConnected`
   (table `find`/`put` specs, `admitted`/`fits` for local calls), `Ping`
   (pings list `Recent`, `pingClosed` from the closed-id buffer).
3. A combined `step_refines` over every input, and the `Holds/Room/Wake`
   facts (`event`, `timer`, `poll`).
4. Rust inputs not yet implemented: every received frame (`receive`), the
   frame reader (`read`), local sends (`sendHeaders`, `sendData`,
   `pushPromise`, `priority`, `windowUpdate`, `reset`, `settings`,
   `extension`), `deliver`, `shutdown`, `finish`, `terminate`,
   `transportLost`, `frameSizeError`, the tunnel failure. HEADERS needs the
   spec's `classify`, which runs the shared HTTP field-section grammar
   (`HttpSemantics.sectionValid`) and origin normalization; that is the
   largest piece.
