# engine-ssh handoff (2026-11-18, end of round 7)

Branch rebuild/engine-ssh, merged with main 3b1fbe3413 (main has not moved since). Work follows
crm/ideas/rust-engines-review-fable-20261118.md, "## SSH", in its order. The old branch of the
same name (2026-11-15) is kept as rebuild/engine-ssh-20261115.

## Done in round 7
- cc031368bf, the three Fable findings on 612e593040..8c7a48cb37:
  1. `requestFull` was too wide: it ignored `serviceAllowed`, so a GLOBAL_REQUEST after the
     peer's KEXINIT waited on a full queue instead of disconnecting. Now `requestFull` holds
     only where `process` would queue: head admitted (`serviceAllowed`), `connectionActive`, and
     for a channel request a confirmed channel that has neither received nor sent CLOSE, not a
     notice. Rust `request_full` / `channel_requests_full` match. Rust test
     `a_request_during_an_exchange_disconnects_even_with_a_full_queue`.
  2. `process_never_evicts_global` / `process_never_evicts_channel`
     (SshSatisfiable/RequestCapacity.lean): from `requestFull = false`, a head request `process`
     queues takes the zero-limit or room branch, with `process c s` computed exactly. The
     eviction branches of `queueGlobal` / `queueChannelRequest` are deleted from the spec (the
     last branch is now `s`, only for totality) and the Rust; `global_full_refuses_oldest` and
     `full_refuses_oldest` are deleted. `request_full_releases`
     (SshSatisfiable/RequestRelease.lean): every reachable state where `process` waits on a full
     queue has the answer step enabled when it has reply room (any decision), and after it
     `requestFull = false`, inbox unchanged, `process` enabled under its room guards. Witness
     runs from `initial config` with `globalLimit = requestLimit = 1`
     (SshSatisfiable/RequestLimits.lean): `global_full_waits`, `global_full_released`,
     `request_full_waits`, `request_full_released`.
  3. `Config.Valid` gains `Config.TableBounds` (every table limit at most 2^20, the engine's
     `LIMIT_MAX`). `limits_of_valid` derives `Limits` from `Valid` + `Agrees`; `new_builds` has
     no separate `Limits` hypothesis. Spec and engine accept the same configurations. Chosen over
     restoring unbounded trusted limits because the tables are allocated once at setup (SSH-3);
     unbounded limits would need lazy growth of every Ring and Slab and their proofs.
- The example configuration (SshSatisfiable.Config, SshRefines.Run) uses
  `globalLimit = requestLimit = 1`; every existing run still builds.
- Astra findings SSH-1..3: verdicts were recorded in round 6 (all confirmed and fixed,
  e9e8bbf7a7). SSH-1's fix is the `requestFull` premise that Fable finding 1 narrowed; the
  narrowing keeps SSH-1 fixed (`process_never_evicts_*`: no shown request is ever replaced).
- channelLimit: one definition since round 5 (check5's `Config.channelLimit` plus this branch's
  `0 < channelLimit`); nothing new in main.
- Checks at cc031368bf: cargo test (28 pass), clippy -D warnings, fmt, `cargo xtask aeneas
  --check`, `lake build --wfail` of the whole package (no sorry), gate record naming this
  worktree: engine-ssh-target/verify-runs/1795013787657655895.json.

## In progress (uncommitted at the time of writing; see git status)
- preamble, brief item 1. Two parts:
  - SshRefines/Utf8.lean: `validUtf8_iff_fromUTF8 : Ssh.validUtf8 l = true ↔
    (String.fromUTF8? ⟨l.toArray⟩).isSome = true`. Done and building: `assemble₂/₃/₄_toNat`,
    `verify₂_eq`, `verify₃_eq`, `verify₄_eq` (core's verify = RFC 3629 byte ranges). Written,
    not yet built (the shared Aeneas package was being rebuilt by other lanes): `table`,
    `at_eq`, `go_eq` (core's `validateUTF8.go` loop = `validUtf8` of the rest), the final iff.
  - Rust `preamble_ok` rewritten to mirror RFC 3629's table (`utf8_lead`, `utf8_tail`), so the
    loop proof is one step per sequence against `validUtf8`. Tests pass. Remaining: Lean
    `lead` table + `utf8_lead` spec, loop lemma (`preamble_ok_loop text len pos = ok
    (validUtf8 (drop pos) && no CR/LF)`), `starts_ssh` = `take 4 = "SSH-"`, then
    `preamble_refines` in SshRefines/Sends.lean like `banner_refines`.

## Next, in the brief's order
1. Finish preamble (above).
2. Flushes: one sent_effects lemma per case (RFC 4253 7.3), splitData, outputFailure,
   transportOutputFailure. See the splitData spec gap below first.
3. Receive (sequence wrap mod 2^32, wrong-guess skip, DISCONNECT/IGNORE/DEBUG, receive_kexinit vs
   Ssh.chooseFirst, receive_dh bounds, receive_newkeys).
4. Process: service request, authenticate, connection_message, with Ordered and Slab lemmas
   and the unique-local-id invariant. `process_all` is then an induction over process_refines.
   The global/channel request part can use `process_never_evicts_*`. The open and retire proofs
   use `SpareReady` and need `spare.len + channels.len <= channel_limit` added to Wf.
5. The remaining application commands, each with its refusal run.
6. Closing shape: step_refines over every Input; Spec.ofTransitions; Refines, Starts, Holds,
   Room, Wake.
7. Adapter over protocols/ssh with Laws proved for the real codec, the flush/transmitted loop,
   witness runs in that world.

## Decisions and spec gaps for Fable (not changed here)
- Spec limits for a channel's requestsOut, localForwards, remoteForwards (RFC 4254 4, 5.4, 7.1):
  none; application-driven growth.
- `EngineStep.splitData` has no premise that the whole data message does not fit and allows any
  cut n (RFC 4254 5.2). The Rust splits only an unsendable head, at length/2. flushService's
  refusal side cannot be proved as the spec stands.
- Byte handle (cross-engine finding 6): core has `Piece<B>`; settle with the other engines.
- Boxed control messages kept on measurements (round 6).
- Trusted table limits: bounded by 2^20 in `Config.Valid` (finding 3 above). If the owner wants
  them unbounded, every Ring/Slab must grow lazily instead of allocating at setup.
- DNS decision 6 (draw slot) does not concern this engine.

## Named hypotheses left
TickFits (clock), ReportFits (adapter's byte report), DrawFits (one random draw per exchange).

## Rules followed
Lean under systemd-run --slice=fictionet-lean.slice MemoryMax=20G; cargo MemoryMax=12G;
CARGO_TARGET_DIR=engine-ssh-target. Scripts in ../engine-ssh-scratch: lakeb.sh (one target),
lakeall.sh (whole package), gate.sh (main's gate), rustchecks.sh, measure.sh, translate.sh
(cargo xtask aeneas --force engine-ssh). Do not import Mathlib modules the package does not
already use: building them writes into the shared Aeneas package (see the round 7 report).
