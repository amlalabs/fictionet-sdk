# engine-ssh handoff (2026-11-18, end of round 4)

Branch rebuild/engine-ssh, merged with main 4d4f8eb6c6 (7c5b1e012d). Work follows
crm/ideas/rust-engines-review-fable-20261118.md, "## SSH", in its order. The old branch of the
same name (2026-11-15) is kept as rebuild/engine-ssh-20261115.

## Done in round 4
- b2cccf3276, the four Fable findings on round 3:
  1. Config.Valid adds `0 < channelLimit ∧ 0 < bufferLimit` (RFC 4254 5.1, 5.2, 6.6). Mirrored
     in SettingsValid and Ssh::new. Re-proved: config_valid, process_resume, admitted_prefix,
     the ready-capacity theorem that destructures Valid.
  2. SshChannelCapacity.lean (new lake target): reachable_buffered, reachable_channels,
     full_releases (read enabled when process waits on a full buffer, then bufferFull false and
     process enabled under its other guards). SshSatisfiable/Limits.lean: the example config now
     has channelLimit = bufferLimit = 1; open_at_limit (peer open at the limit gets
     channelOpenFailure 8 4, no opening), full_waits (no process step), read_releases.
  3. Ssh::new refuses output/notice/transport limits >= usize::MAX - 4; SettingsValid includes
     Limits; new_starts has no Limits hypothesis and proves both directions.
  4. refusal_example (SshRefines/Run.lean): second Identify returns none with no spec step;
     second Disconnect returns Refused through Transition.refused. Helpers `waits`, `refuses`.
- 0ad1c8a3aa, layout item "fixed rings": Ring::push / push_front refuse at capacity (return
  false, queue unchanged). Every bounded ring is sized to its spec bound and Wf carries Caps
  (each ring's storage size, plus each channel's buffered and requests_in). push_spec requires
  a free slot; Rel.room (live: output +2, notices +1) and Rel.kexRoom (idle exchange: KEXINIT
  fits) replace the old Usize.max Fits bridge. KexFits is gone (DrawFits stays).
  `Ring::push_growing` remains only for a channel's requests_out, which the spec does not bound.
- Bench: `engine sizes` prints size_of. At 0ad1c8a3aa (boxed control messages, Rc byte handle):
  Ssh 896, Msg 80, Input 112, Notice 104, TransportOutput 112, Inbound 120, Channel 168,
  Opening 32, Segment 40, Buf 32 bytes. measure.sh (perf instructions:u, R = 20000):
  receive-1 and receive-1460 855 instructions per message, send-1 and send-1460 683.
- Checks at the last commit: cargo test (23 pass), clippy -D warnings, fmt, cargo xtask aeneas
  --check, lake build --wfail of the whole package (no sorry), gate record
  engine-ssh-target/verify-runs/1795007317196355985.json naming this worktree.

## Next, in the brief's order
"Rust and relation first" (header rule 5):
1. Spec limits for the lists the spec does not bound, then fixed storage for them: a channel's
   requestsOut (grows on each sent want-reply request), localForwards, remoteForwards. These need
   a spec change that is not among the approved decisions; raise it (RFC 4254 4, 5.4, 7.1).
   Until then requests_out uses Ring::push_growing and the forwards use Ordered.
2. (item 4) Channels and openings in a preallocated slab plus an order array, with a
   unique-local-id invariant in Wf. channelLimit now bounds channels + openings in every
   reachable state (reachable_channels), so the slab size is channel_limit. Today `Ordered`
   removes by shifting and every lookup is a linear scan (engine.rs find_channel,
   connection.rs). The view's list order must stay the spec's (putChannel maps every equal id,
   eraseKey removes all equal ids, channel = first match). `allocate` (connection.rs) is
   quadratic on a peer-driven path; with the slab, a free list or one scan.
3. (item 4) Boxes: measured above. Msg::Kexinit, UserauthRequest, GlobalRequest, ChannelOpen,
   ChannelRequest, some Notice variants and Input::{OpenLocal, GlobalRequest, ChannelRequest,
   ProgramExit} are boxed. Unboxing would grow every Msg slot from 80 bytes to the largest
   variant (KexInit holds ten name lists, about 270 bytes) in the ready (64 slots), transport
   (35) and inbox rings. The boxed variants are control messages, not on the data path.
   Recommendation for Fable: keep these boxed, or store KexInit name lists as one byte range
   plus offsets so the variant is small; decide before the adapter is written.
4. (item 5) Byte handle: `Bytes: Clone + AsRef<[u8]>` (world.rs). Settle one owned-range
   handle with the other engines (cross-engine finding 6).
5. (item 6) Process and the flushes drain until room runs out. New theorem shape: one call is
   several spec steps; decide the statement first (a list of transitions or a Run segment).
Then:
6. Simple sends: banner (needs success_waiting_loop), sendGeneric, preamble (preamble_ok vs
   String.fromUTF8?, no CR LF, not "SSH-"), peerIdentification. Each with its refusal side.
   Pushes now need room: use Caps with the spec guard (readyRoom, transportRoom, outputRoom).
7. Flushes: one sent_effects lemma per case, splitData, outputFailure, transportOutputFailure.
   See the spec gap below first.
8. Receive, 9. Process with authentication and connection messages (SshChannelCapacity gives
   the buffered and channel bounds the pushes need), then the fifteen application commands.
10. Closing shape: step_refines over every Input; Spec.ofTransitions; Refines, Starts, Holds,
    Room, Wake.
11. Adapter over protocols/ssh with Laws proved for the real codec; witness runs in that world.

## Spec gaps found (not changed; not among the approved decisions)
- `EngineStep.splitData` has no premise that the whole data message does not fit and allows
  any cut n (RFC 4254 5.2 says it applies only when the new framing cannot carry the packet).
  The Rust splits only an unsendable head, at length/2. flushService's refusal side cannot be
  proved as the spec stands: add `fits whole = false` and a fixed cut, or make the Rust search.
- requestsOut, localForwards and remoteForwards have no spec limit (item 1 above).
- DNS decision 6 (draw slot) does not concern this engine.

## Named hypotheses left
TickFits (clock), ReportFits (adapter's byte report), DrawFits (one random draw per exchange;
the spec counts draws without bound). Limits is no longer a hypothesis of new_starts; it is
part of SettingsValid and a hypothesis of new_builds only (a valid Config may name limits no
machine can count).

## Rules followed
Lean under systemd-run --slice=fictionet-lean.slice MemoryMax=20G; cargo MemoryMax=12G;
CARGO_TARGET_DIR=engine-ssh-target. Scripts in ../engine-ssh-scratch: lakeb.sh (one target),
lakeall.sh (whole package), gate.sh (main's gate), rustchecks.sh, measure.sh, translate.sh
(cargo xtask aeneas --force engine-ssh; plain `aeneas` can report "unchanged" after
`aeneas --check` recorded the new input, so force it).
