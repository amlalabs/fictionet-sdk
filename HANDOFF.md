# HTTP/2 engine lane: handoff

Branch `rebuild/engine-http2`, worktree
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http2`. Main
`5d3e2f1069` is merged (round 5). Cargo target dir:
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-http2-target`.

The brief is `crm/ideas/lane-briefs-fable-20261118/http2.md` (Fable,
2026-11-18), with the header rules of
`crm/ideas/rust-engines-review-fable-20261118.md`. The owner's decisions
are in `crm/ideas/lane-decisions-20261118.md`; decision 5 (field blocks as
octet counts) is done, decision 1 (supported domain) is open below.

## Building

Scripts in the target dir. Each `cd`s into the worktree, sources
`cand6j-env.sh` there, and refuses to run unless `AENEAS_LEAN` is the
private copy `aeneas-private/.fictionet-comp-work__engine-http2/...`:
- `build.sh [lib]`: `lake build --wfail`, log in `lake.log`;
- `check.sh <file relative to verification/> [lines]`: elaborates one file
  without writing oleans (safe while another lake run is going);
- `gate.sh aeneas|check|verify`: translation, its check, main's gate;
- `e2e.sh`: the HTTP/2 libraries of `specs/endtoend`, log in `e2e.log`.

The gitignored `lake-manifest.json` files in `engines/http2/verification`
and `specs/endtoend` name the private Aeneas library. Lake takes the
Aeneas path from the manifest, not from `AENEAS_LEAN`: a manifest that
names `deepfix/gate-aeneas` makes the build write the shared library.
Round 5's first build did exactly that (see "Incident" below).

## What exists

Rust, `engines/http2/src`: the engine `Http2<B>`, all storage allocated by
`new`. Inputs: `Tick`, `RttEstimate`, `SettingsTimeout`, `DrainWire`,
`DrainEvent`, `DrainFields`, `DecoderError`, `CompressionFailure`, `Ping`,
`EndStream`, `Closed`, `TunnelConnected`. Round 5: `fits` takes a
`Candidate` (work, stored, frames, fragment octets, queued octets,
reservation); `current()` measures the state; `fits_notice()` is current
plus one notice. `hpack.rs` decoder exists, not wired.

Lean, `engines/http2/verification` (`lake build --wfail` passes; no
sorry/axiom/native_decide):
- `Http2EngineView`: `Represents`, the whole-state relation. Round 5:
  `processFields` and `fragments` are equalities (`fragmentsOf`);
  `limitsRoom` (output and stream limits at most 2^20); `engineOptions`,
  `Taken`, `bounded_taken`.
- `Http2EngineSteps`/`Drains`/`Fail`: the eight `*_refines` (tick, rtt,
  drain fields/wire/event, decoder error, compression failure, settings
  timeout), stated with `Taken`.
- `Http2EngineStep` (new): `Trusted` (only the clock sum),
  `StepRefines bytes i` (the brief's two-sided shape), `of_taken`, and the
  eight inputs as `*_steps : StepRefines`.
- `Http2EngineFits`: `stored_eq`, `fragment_octets_eq`, `content_bytes_eq`,
  `receive_reservation_spec`, `output_work_spec`, `Measures t c`,
  `current_spec` (current measures `a`), `fits_spec`
  (`fits x c = ok (Interface.fits a t)` for every `t` measuring as `c`).
- `Http2EngineFind` (new): `find_spec` (binary search: `At p` with the
  stored id, or `Before p` with smaller ids before and larger from `p`),
  `before_none`, `at_slot`.
- `Http2EngineStarts.starts`, `Http2EngineCodec.codec_limits`,
  `Http2EngineSweep`, `Http2EngineTable`, `Http2EngineArena`.
- `Http2EngineRun.run0`: `new`, tick 250, RTT 40, write SETTINGS (stamp
  250), tick 5100, SETTINGS timeout (failure, GOAWAY and close queued,
  error notice), write the GOAWAY, drain the notice, drain fields; each
  head that moves is stated `some`, `Memory.Bounded` at every state.

Spec changes this round (owner decision 5, RFC 9113 sections 4.3, 10.5),
in `Http2EngineSpec.lean` (engine Interface, not the protocol spec):
- `State.processFields : List Nat` (payload octets per completed block),
  `Engine.fields : σ → Option Nat`.
- `State.fragments : Fragments {frames, payload, bytes}`;
  `Fragments.push`; `fragmentBytes` moved from `Layers` to `Interface`;
  `fragmentSize_eq`.
- Statements changed: `Adapters.fields_consumed` (head is an octet count),
  `Satisfiable.server_delivers_request` (`fields = some payload length`),
  `FragmentMemory` (`ValidFrames`, per frame field type and padding ≤ 255,
  replaced by `ValidBlock`, payload ≤ fragment octets + 261 per frame;
  `reachable_fragments_payload_bound` over `.payload`), `Memory.Bounded`,
  `assembled`, `bounded_drained`, `run_fragment_bound`, `memory_bound`
  (`.frames`, `.bytes.length`), `SettingsPending.timed_final` (argument
  types), the two field-block examples. Removed: `HpackWork.fragment_lengths`
  (a list lemma with no list left). What is no longer stated: the frame
  boundaries, padding and priority fields of the open block and of
  completed blocks, and the per-frame padding bound (only its sum).
- `specs/endtoend` H2 libraries build unchanged (nothing there reads the
  two fields).

The pre-round WIP (all of it, including a hand-built witness state the brief
rejects) is kept whole on branch `wip/http2-processfields-octets`.

## Review findings (GPT-6.2-Astra)

- H2-1 confirmed, fixed (`139742da62`).
- H2-2 confirmed, fixed in round 5 by owner decision 5: the spec's
  observable `Engine.fields` is now the payload octet count, which the
  engine keeps exactly; `Represents.processFields` is an equality. The
  reviewer's "exact head frames" no longer exists in the spec.
- H2-3, H2-4 confirmed, fixed (`139742da62`).
- H2-5 confirmed, fixed (`e1efa8b48e`).
- "Verification status": stale (`Addressable` is 2^20/2^28; builds pass).

## Incident (round 5)

The first build of round 5 ran with the worktree manifest naming
`deepfix/gate-aeneas/backends/lean`, and with `build.sh` sourcing the env
outside the worktree. Lake rebuilt about a dozen `Aeneas.*` modules into the
shared library's `.lake/build`; three (`Aeneas.Do.Elab`,
`Aeneas.Data.Coinductive.ITreeWP.DWP`, `Aeneas.Tactic.Misc`) failed with
missing oleans. Not repaired here (the rule says report it). Every later
build used the private copy.

## Gate

`cargo xtask verify engines/http2/verification` at `32562c42cb` failed
before building anything: "Lake did not complete its protocol"
(`verify-runs/1795030807240492793.json`, workspace log
`lake-workspaces/86ba850932085fac/startup.log`, which ends at "mathlib:
running post-update hooks"). The gate's fresh workspace runs a lake
update whose packages are the shared `.lake/packages`, read-only since
09:23 (`dr-xr-xr-x`); the SSH lane's gate record from the same hour fails
too. Infrastructure, not this lane's proofs: `lake build --wfail` of the
package and of the `specs/endtoend` H2 libraries both pass at this tip.
Rerun the gate once the coordinator says how it should run with the
read-only packages.

## What remains, in the brief's order

Corrections:
- 3: comes with step 3's run (a stored record with content and a notice
  with fields, drained and swept, from `new`).
- 4 and 5 (owner decision 1, now decided): `Interface.Engine` gains
  `supports : Config → Prop` and an input domain, `Obligations` is stated
  under them, with proofs that the default configuration is supported and
  that realistic runs stay inside; the engine refuses inputs that would
  leave the domain, two-sided. For HTTP/2: the clock (`.tick` with
  `now + ms ≥ 2^64`), budgets above `MAX_RECORDS`/`MAX_OCTETS`, and
  `cfg.hpack` other than `codecLimits`. Check that the 2^20/2^28 maxima
  count as "real machine limits"; if not, raise them to what the u64/usize
  arithmetic needs. This changes `Obligations`, so `specs/endtoend`
  (`H2Release.lean`, another lane) must follow: coordinate before landing.
- Done: 1, 2, 6.

Steps:
1. `Represents.unique` and `view` (now feasible: both queues are
   equalities). Add `streamsNormal`/`contentNormal` (Fable's brief).
2. The four local inputs, two-sided through `fits_spec`/`current_spec`:
   - refusal: show `Measures (proposed o a i) c'` for the candidate the Rust
     tests (current + 1 work, + 8 octets for ping; current for a no-op),
     and that `localReady`/`proposed` do not depend on `o` here;
   - `tunnelConnected` first (no work added), then `endStream`/`closed`
     (one notice), then `ping` (`remember_ping`, `closed_ids`, `Recent`);
   - still needed: `edit`/`begin`/`finish` specs in the table (find is done).
3. `sendHeaders` client side, and the run for correction 3.
4. Receive (split `lib.rs` into `receive.rs`, `send.rs`, `control.rs`
   first), `receive_wrapper`, frame types in the brief's order.
5-8. Local sends, controls, reader/writer/HPACK, the top theorem.

Coverage now: Rust and `StepRefines`: tick, rttEstimate, drainFields,
drainWire, drainEvent, decoderError, compressionFailure, settingsTimeout.
Rust only: ping, endStream, closed, tunnelConnected. Neither: receive,
sendHeaders, sendData, pushPromise, priority, windowUpdate, reset,
extension, settings, deliver, shutdown, finish, terminate, transportLost,
tunnelFailed, frameSizeError.

Benchmarks: unchanged (ping 296, idle tick 76, HPACK 385/field indexed,
1,110/field literal with insertion); the brief defers new ones until DATA
and HEADERS exist.
