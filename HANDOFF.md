# engine-ssh handoff (2026-11-18, end of round 2)

Branch rebuild/engine-ssh. Round 2 merged main 769771ef41 (merge 0238afa58e; it changed only
SshSpec.allocate, now through core's Admission.firstFree, equal on every state by
SshIdsEquivalence.allocate_eq; nothing in SshRefines used allocate, so no proof changed), then
added a6c8cdfb21 and b827528c2f. The old branch of the same name (2026-11-15,
engines/src/ssh.rs) is kept as rebuild/engine-ssh-20261115.

## State
- engines/ssh: the full SshSpec step in Rust (every Input), translated (no axioms). Rust is
  unchanged in round 2.
- engines/ssh/verification/SshRefines: proofs over the translation.
  Whole steps proved (StepRefines: returns normally; observation => SshSpec.Transition to a
  related state, world kept; no observation => state unchanged):
  drainTransport, drainNotice, identify, invalidIdentification, transportError, transportLost,
  disconnect (refusal exactly when no EngineStep), rekey, transmitted, tick (round 2).
  Function lemmas: Ring new/len/is_empty/push/pop/clear/get (get: round 2); emit, stop,
  disconnect, fresh_offer, begin_exchange, rekey_due, reason_sendable; round 2 adds
  slice_eq_spec, is_userauth/is_connection/is_none, active_is_none, connection_active
  (SshRefines/Names.lean), fits, sendable, ready_room, transport_room (SshRefines/Sending.lean).
  Constructor: new_starts / new_builds. Concrete runs: Run.run_example (identify, drain,
  disconnect, drain, drain) and TickRun.tick_example (a tick from the constructor's state);
  both print only propext, Classical.choice, Quot.sound.
- Laws (SshRefines/Steps.lean) now also holds asRef (a byte value that fits in memory reads as
  a slice of its bytes), sendValid, encodedSize (saturated at the u64 maximum) and payloadLimit
  (below it). Run's world computes the example codec's own functions, so Run.laws proves them.
- Machine-integer hypotheses used so far, all met by the concrete runs: Fits (output, notices
  + 2 < Usize.max), KexFits, ReportFits, TickFits (now + elapsed < 2^64), NamesFit (service
  names fit in memory).
- Checks at b827528c2f: cargo test (18 pass), clippy -D warnings on fictionet-engine-ssh with
  --no-deps clean (without --no-deps, clippy of this toolchain fails in fictionet-core, which
  this lane does not own), fmt clean, cargo xtask aeneas --check up to date, lake build --wfail
  of the whole package, and the gate (record engine-ssh-target/verify-runs/1794998907868239402.json,
  path this worktree).

## Next, in order
1. banner: needs success_waiting_loop (induction on len - k, Ring.get_spec, 33-way match on the
   item; spec side is userauthSuccess ∉ ready, via msg x = .userauthSuccess iff x is
   UserauthSuccess) and the refusal side (cases on EngineStep). All other pieces are proved
   (ready_room_spec, is_userauth_spec, sendable_spec, push_spec).
2. sendGeneric (transport_room_spec, sendable_spec), preamble (preamble_ok against the spec's
   take 4 / String.fromUTF8? / CR LF test; the UTF-8 loop is the work).
3. flushTransport / flushService: emit + sent_effects (one lemma per Sent case), splitData,
   output failure. sendable/fits are done.
4. receive (sequence, skip, disconnect/ignore/debug/kexinit/kexdh/newkeys/inbox), then
   receive_kexinit (negotiate: choose/contains loops vs Ssh.chooseFirst), receive_dh.
   peerIdentification needs is_version_2 (same shape as is_none_spec).
5. process (service request, auth, connection_message) and the application commands.
   Channels need Ordered push/get/get_mut/remove lemmas and an invariant that local ids are
   unique (spec putChannel maps all equal ids; Rust updates the first).
6. Machines.Refines/Starts shape (core Stack.lean): a Machines.Spec from SshSpec.Transition
   (Spec.ofTransitions) and Rust Holds/Room/Wake impls; not started.
7. The payload adapter (protocols/ssh codec -> Input) is not written; the engine takes decoded
   messages, as SshSpec's Input does.
8. Benchmark: engines/ssh/benches/engine.rs and ../engine-ssh-scratch/measure.sh exist from
   round 1; rerun and record instructions per operation after the next Rust change.

## Spec gaps found (not edited; other runs own the spec)
- SshSpec.allocate never refuses below 2^32 numbers, so a peer can grow `openings` without
  bound by sending CHANNEL_OPEN while the application is slow to answer. RFC 4254 section 5.1
  gives the refusal (OPEN_FAILURE, SSH_OPEN_RESOURCE_SHORTAGE); a Config.channelLimit checked
  in allocate would bound it. Spec-done check 1 (memory bound) does not hold for openings.
  Main's allocate_some now states this explicitly (a number exists while fewer than 2^32 are
  held).
- Channel.buffered is bounded in bytes by the window but not in entries: 1-byte CHANNEL_DATA
  messages each pin a whole packet buffer. The Rust ring grows there to follow the spec.

## Rules followed
Lean builds under flock lean-slot-a + MemoryMax=20G; cargo under MemoryMax=12G;
CARGO_TARGET_DIR=engine-ssh-target. Scripts in ../engine-ssh-scratch: lakeb.sh (one target),
lakeall.sh (whole package), gate.sh (main's gate), rustchecks.sh, measure.sh.
