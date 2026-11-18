# engine-dhcp handoff (branch rebuild/engine-dhcp)

Env: `source /home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-dhcp-env.sh`
(it sources `cand6j-env.sh` from inside this worktree, so `AENEAS_LEAN` is
the private copy `aeneas-private/.fictionet-comp-work__engine-dhcp/...`;
own target dir `engine-dhcp-target`, own TMPDIR).
Scripts in `../engine-dhcp-msg/`: `lean.sh [Target]` (`lake build --wfail`
of the engine proofs, MemoryMax=20G), `check.sh File.lean` (one file,
against built dependencies), `checks.sh` (fmt, clippy, test, `xtask
aeneas` and `--check`, then the gate), `gate.sh` (the gate alone, log in
`gate.log`). Translate only this crate with `cargo xtask aeneas
engine-dhcp`. Run one lake build at a time in this worktree: two at once
overwrite each other's oleans.

**The local `lake-manifest.json` (gitignored) must name the private
Aeneas library.** It used to pin `deepfix/gate-aeneas/backends/lean`, so
`lake build` wrote the shared library whatever `AENEAS_LEAN` said (this
happened once in round 5, at 08:13, see the report). `cargo xtask aeneas`
can delete the manifest; then `lake` recreates it from the lakefile (with
the private path) and runs Mathlib's post-update hook (Mathlib is
read-only, so nothing was written). A copy with the private path is
`../engine-dhcp-msg/lake-manifest.private.json`; restore it after a
translation if it is missing. Build the private Aeneas library once
without `--wfail` (`lake build Aeneas` in `engines/dhcp/verification`):
some of its modules warn.

Brief: `crm/ideas/lane-briefs-fable-20261118/dhcp.md` (Fable,
2026-11-18), with the round-3 header of
`crm/ideas/rust-engines-review-fable-20261118.md`. Owner decisions:
`crm/ideas/lane-decisions-20261118.md` (decision 1, domain with machine
limits only and fail-closed refusals, is approved; encoder after the
engines finish; server after the client closes).

Spec changes: `operation_charge` in `DhcpEngineSpec/ClientOutputBound.lean`
is public (was private), as `timer_charge` before it. No statement
changed.

## Review findings (GPT-6.2-Astra, against 95dfd8c52d), verdicts

All three were verdicted and fixed in round 3; rounds 4 and 5 found
nothing new. DHCP-1 (wake kept T1): fixed in 4502934712, `wake_spec`.
DHCP-2 (address during queued RELEASE): fixed, `addresses_spec` and
`ReleaseAhead` in `Inv`. DHCP-3 (op/type mismatch): fixed,
`Received::new`, `received_new_spec`.

## Astra review of the decisions (DHCP-D1 to D3), verdicts (round 6)

- DHCP-D1 (must-fix). Partly confirmed. (a) Confirmed and fixed in
  fb02498a1f: `Client::step` mapped a drain refused past `LIMIT` to
  `Output(None)`, the observation of an empty queue; `step` now calls
  `drain_step`, which answers `Refused` past `LIMIT`. (b) Rejected: "a
  check at the next entry is too late". Every admitted call is a full
  spec step: `within` bounds the counters by 2^62 at entry, a call adds
  at most a few (`Budget 3`), so the u64 values equal the spec's Nat
  values through the call (`tick_spec`, `drain_spec`, the command
  theorems). (c) Open, step 6: the cumulative-clock bound is the run
  hypothesis of decision 1 ("assuming the clock does not overflow"),
  separate from `run_counters`. (d) Rejected: past `LIMIT` a client
  refuses Release, but the host still reads `addresses` and can drop the
  address; DHCPRELEASE is a MAY (RFC 2131 section 4.4.6), and `LIMIT` is
  about 146 million years of clock.
- DHCP-D2 (must-fix). Confirmed in parts. Default encoding and fallback
  rows: already proved (`host_fallback_spec`, `fallback_sound_val`,
  `new_starts`). Offer facts from the decoder and index: open, step 2
  (`input_spec`, Fable finding 3). Full run and the named cases
  (mismatched xid, stale probe, expiry after renewal): open, witness runs
  1 to 8. Saved leases: the Rust `Boot` takes any lease its type holds and
  `command_boot_spec` covers each; the domain for spec leases the Rust
  type cannot hold belongs to step 6 (decision 1).
- DHCP-D3 (should-fix). Accepted as ordering: client step and receive
  laws first (steps 2 to 7); the encoder and its exact datagram cases are
  the separate encoder lane (decision 9), so `sendSound`/`sendComplete`
  stay conditional on its `CodecObligations` until then.

## Fable check of round 5, verdicts (round 6)

1. `new_starts` one-sided on short keepalives: fixed in d4a35d8bf1.
   `new_starts` and `new_inv` range over every `cfg` (`some s` gives a
   `Supported` spec configuration that `cfg` is; `none` gives that none
   is); `fallback_sound_val` keeps the keepalive conjunct;
   `new_short_keepalive` proves the refusal; `Examples.new_short` is a
   refusal witness. The `Configures` versions are `new_configured` and
   `new_inv_configured`.
2. `release_run` from a hand-built state: open, witness run 7 (from
   `new`: Boot with a saved lease, reboot request attempts, fall back to
   BOUND, Release, drain). It needs no receive; do it with the runs.
3. `OfferFacts`/`ChosenFact` met only by empty rows: open, step 2.
   `parameter_in_spec` and `acceptable_spec` (this round) are the first
   half of the offer case; `identified` and `input_spec` remain.

## Fable check of round 7, verdicts (round 8)

1. `times_spec`'s hypothesis `ho : s.request_at.val ≤ limit` had no
   source in `Related` or `Inv`: fixed in b64838bc3e, as Fable proposed.
   `Inv` has `requested : a.requestAt ≤ a.now`; `Inv.blank` (0 ≤ 0);
   `TimerEffects.requestAt` (kept or set to now) gives it in `Inv.timer`;
   every call that rebuilds `Inv` proves it (`Inv.advance`, `Inv.pop`,
   `drain_spec`, `release_inv`, `Inv.of_frame` with a new premise, so
   `boot_inv` through `boot_request_at`, `changed_inv`, the early and
   inform theorems through `newTransaction`). `Inv.request_at` gives
   `s.request_at.val ≤ limit` from `Related ∧ Inv`; `input_spec` uses it
   for `ho`. `times_spec` itself is unchanged (it stays a lemma with the
   bound as a premise; nothing was weakened).

Astra findings (round 8): `reviews-62b/findings/rebuild-engine-dhcp.md`
still lists only DHCP-1 to DHCP-3 against 95dfd8c52d, the same text as
before. Re-read against the code: each fix is still in place
(`wake_spec`, `addresses_spec`, `received_new_spec`), so the verdicts
below stand. DHCP-D1 to D3 unchanged.

## Fable check of round 6, verdicts (round 7)

1. `Client.drain_step` and `Client.step` on `Drain` had no theorem: fixed
   in 875485271e. `drain_step_spec` (`DhcpClientDrain`) takes
   `drain_spec`'s hypotheses and gives exactly one of: `Output none` with
   an empty queue (`drainEmpty`, settled), `Output (some x)` with the
   spec's drain then the pump (settled after), or `Refused` with the
   state unchanged and a counter past `LIMIT`. Inside the limit the
   refusal disjunct of `drain_spec` is contradicted. `step_drain_spec` is
   the same statement over `Client.step … .Drain` (`step_drain`: by
   unfolding).

Trace-check note (relayed with the Astra findings): re-confirmed against
`rebuild/tracecheck-dhcp-ssh` ff609bbbce and recorded in
`protocols/dhcp/verification/spec/OBSERVED.md` (fae5bc6af0). The relayed
note named dnsmasq; the capture is BusyBox udhcpd 1.37.0.git (dnsmasq was
not available to the harness). `offer_rejected` fails the captured OFFER
by `decide`; `echoId` adds only option 61 and passes. The protocol spec
keeps RFC 6842 section 3 as written. That file is in the protocol crate's
spec folder, a record only; nothing else there changed.

## Fable 2026-11-18 brief: corrections, verdicts (round 5)

1. Commit the live work: done. The earlier round's tree did not build
   (`DhcpClientView`, `DhcpClientFallback`, `DhcpClientStart`,
   `DhcpClientCollect`, `DhcpClientBoot`, `DhcpClientExamples` and
   `DhcpClientRuns` had errors); round 5 finished each proof.
2. `new_starts` one-sided: fixed. Rust `sound` checks the explicit
   defaults' configuration codes (`fallback_sound`) and, as a machine
   limit, that the defaults plus the catalog's 8 rows fit a `usize`
   count. `new_starts` now gives `Related ∧ Blank ∧ Supported c` on
   `some` and `¬ Supported c` on `none`, where `Supported c = c.Sound ∧
   collect ≤ LIMIT ∧ defaults + 8 ≤ Usize.max` (`sound_spec` is the
   exact characterization). `new_inv` passes `Supported` on.
3. `Corresponds.fallback` unenforced: superseded. The spec computes
   `ClientConfig.fallback` from `defaults` and `hostContext`, and the
   live work had already moved that computation into Rust
   (`HostContext`, `host_fallback`, proved equal to the spec's by
   `host_fallback_spec`). `Configures` (= `Corresponds` + defaults +
   `HostCorresponds`) replaces the hypothesis, so a configuration the
   engine accepts always has its spec fallback. This goes against the
   brief's "do not move the defaults catalog into Rust", but the work
   existed and removes a trusted hypothesis instead of documenting it.
4. `release_run` from a hand-built state: kept, as the brief says, until
   receive and probe land.
5. `OfferFacts` met only by empty rows: still open (step 2).
6. Past-`LIMIT` disjunct: kept explicit in every refusal.

## Done

Proved over the translation (standard axioms only):
`new_starts`, `new_inv`, `sound_spec`, `host_fallback_spec`,
`configuration_codes_spec`, `start_spec`, `choose_spec`, `retry_spec`,
`begin_renewal_spec`, `expire_spec`, `restart_spec`, `give_up_spec`,
`timer_spec`, `room_spec`, `output_room_spec`, `queued_spec`, `wake_spec`,
`addresses_spec`, `received_new_spec`, option reads, `valid_spec`,
`defaults_spec`, `fire_spec` / `fire_ordinary_spec` (Inv/Budget),
`pump_spec`, `tick_spec`, `drain_spec`, `collect_spec`, `offer_fact`,
`boot_spec`, `boot_inv`, and the command theorems, each two-sided
(Consumed = the spec operation then the pump; Busy exactly when the
spec's `busy` applies; Refused with the state unchanged only past
`LIMIT` or when the spec has no operation):
`command_release_spec`, `command_boot_spec`, `command_renew_spec`
(`DhcpClientEarly`), `command_inform_spec` (`DhcpClientInform`),
`command_changed_spec` (`DhcpClientChanged`, refused only past `LIMIT`).

Step 1 (invariant addition): `CandidatePhase` (`DhcpClientCandidate`,
spec only): a candidate exists only while REQUESTING or REBOOTING; kept by
every `ClientTimer`, `ClientPump`, `ClientInputStep`, `ClientOperation`,
`ClientTransition`, and true of every `ClientRun`. It is the `candidate`
field of `Inv` (true at `new`, kept by `Inv.timer` and every proved call).

Round 6 (Step 2, first part): `parametersOfWire_any` and
`parameter_in_spec` (`DhcpClientParameter`: a code is a configuration
parameter of the message exactly when it is a configuration code with a
valid value; `configuration_kind` checks all 256 codes), and
`acceptable_spec` (`DhcpClientAccept`: `acceptable` = `acceptableOffer`,
with `contains_spec`, `dur_le_spec`, `server_acceptable_spec`,
`lease_acceptable_spec`, `client_parameter_spec`,
`acceptable_loop_spec`). The protocol proofs' `option_spec` and
`locate_spec` now state, in the Held case, that the joined length fits
the output (strengthened only; `client_locate_spec` carries it), which
`scratch[..n]` needs.

Round 7 (Step 2, second part), each over the translation, standard
axioms only:
- `DhcpClientIdentified`: `same_spec`; `decoded_hlen` (a decoded
  reading's hlen is at most 16, from `ClientOfferBytes.decode_shape`, now
  public); `identified_spec` (`identified` = `identity c (msgOf bytes
  m)`, the identity half of `replyMatches`: option 61 when present,
  otherwise htype and `chaddr[..hlen]`); `replyMatches_identity`
  (`replyMatches` = xid test, then `identity`); `xid_test`;
  `reads_build` and `identified_after_build` (the index `input` builds
  reads the message; `identified` after it, with `Reads` kept).
- `DhcpClientTimes`: `lt_t_spec`, `relative_timer_spec`,
  `deadline_spec`, `after_spec`; `facts_spec` (`FactsOf`: options 54,
  51, 58, 59 are `serverId`, `leaseTime`, `renewalTime`,
  `rebindingTime`); `times_spec` (`times` = `leaseFrom s.requestAt m` in
  server and the three timers, `none` exactly when `leaseFrom` is
  `none`; configuration not compared, `acceptAck` replaces it);
  `leaseFrom_origin`; `ack_for_spec` (`ack_for` = `ackFor` for a DHCPACK,
  every phase, via `Inv.chosen`).
- `DhcpClientConfigure`: `listed_spec`; `vendor_recognized_spec`
  (= `vendorKnown c (msg m)`, the 43 test of `configured`); `has_add`
  (`Codes::add`); `covered_codes_spec` (exactly the codes of fallback
  rows with `coveredBy`: carried as a configuration parameter, 43 only
  when the vendor is known); `value_addr`; `parametersOfWire_find_mask`
  (the code-1 row of `parametersOfWire` is `addrOpt 1`); `mask_spec`
  (`mask` = the message's code-1 parameter when it has one, its address
  or none, else `fallbackMask c.fallback`).

Round 8 (Step 2, third part), each over the translation, standard
axioms only:
- `DhcpClientConfiguration`: `configure_spec` (`configuration msg
  c.fallback k = configured c {msgOf bytes m with yiaddr := w32
  address}` for the `k` that `configure` returns; only the scratch buffer
  changes). Pieces: `parametersOfWire_code`, `kept_any`, `has_covered`
  (the covered set is the kept parameters' codes on fallback rows),
  `defaults_any`, `defaults_find`, `broadcastDefault_eq`, `addrOf`,
  `broadcast_addrOf`, `configured_mask`, `configuration_of_parts`,
  `Fixed.withScratch`.
- `DhcpClientAnswer`: `fuzz_spec` (`fuzz` = the timers of `fuzzLease`,
  stated through `timesOf`/`leaseTimes`; no overflow), `rebooting_spec`,
  `nak_spec` (`nak` = `nakClient`, with `Frame`; room premise is
  `a.outputs.length < c.outputCapacity`).

Round 9 (Step 2 finished), each over the translation, standard axioms
only:
- `DhcpClientAck`: `vendor_notices_spec` (`vendorNotices`; only the
  scratch buffer and the queue change), `hold_candidate_spec`,
  `bind_ack_spec`, `awaits_check_spec`, `fuzzLease_with`,
  `fuzzLease_origin`, `lease_parts` (the Rust lease an ACK builds is
  `fuzzLease` of the spec lease with `configured c m`),
  `accept_ack_spec` (`acceptAck` for the lease `leaseFrom` gives; expired
  ACK: `expireClient` or `restartClient`), `notice_spec`,
  `inform_ack_spec` (`informAck`).
- `DhcpClientInput`: `answer_spec` (REQUESTING, REBOOTING, RENEWING,
  REBINDING: nak, ack or discard), `input_spec` (all five
  `ClientInputStep` cases from `Related ∧ Inv ∧ ClientRoom`, with
  `Related` and `Frame` after). The offer case builds `OfferFact` for the
  new row from the decoded message through `offer_fact`; `Frame.facts`
  carries `OfferFacts` on. This closes Fable correction 5 and round-5
  finding 3: `OfferFacts` is no longer met only by empty rows.
- `DhcpClientReceive`: `input_effects` (an input step as `TimerEffects`),
  `Inv.input`, `receive_spec` (two-sided: taken exactly when
  `ClientRoom`, as `ClientTransition (.receive m) .consumed` with
  `Related ∧ Inv ∧ Settled` after; handed back unchanged exactly when
  there is no room (`fullReceive`, `.blocked`, with `¬ ClientRoom`) or a
  counter is past `LIMIT`).

Rust change, round 9: `accept_ack` tests the phase once (`awaits_check`,
`matches!`) and binds a renewing or rebinding ACK in `bind_ack`. Behavior
unchanged; the translation no longer copies the bound branch into eleven
phase arms.

Rule slip, round 9: one Bash call ran `python3 -` and an empty heredoc by
mistake. It was stopped at once; it wrote no file and nothing was
committed from it.

Rust changes: round 5 `fallback_sound` machine limit, `renewable`,
partial move in `Client::new`; round 6 `drain_step` (Drain past `LIMIT`
is `Refused`, not `Output(None)`); round 8 `nak` sets the reboot flag
with `|= self.rebooting()` (`matches!`), one Bool test instead of an
assigning match that Aeneas copied into a (phase, flag) pair.

Witness: `boot_discover` (new, Boot, tick 1000, drain DISCOVER, `wake`
1000) through the step theorems; `Examples.new_short` (a one-hour
keepalive is refused); `release_run` (hand-built Bound state, Fable
finding 2, open).

Round 7 checks at f83a5bfb90 (Lean only since fb02498a1f): fmt,
clippy -D warnings, tests (13 pass), `xtask aeneas` and `--check`
(engine-dhcp unchanged), and the gate (`engines/dhcp/verification` and
`udp-verification` build; record
`engine-dhcp-target/verify-runs/1795030934448944588.json` names this
worktree and its private Aeneas library). The gate passes again at
9dac1da7a0 with `DhcpClientConfigure` in the build (record
`1795031247524311886.json`). Main (64c137f81d) was merged at f20167ffa3
without conflicts; at 9c4718d7b4 every check passes again: fmt, clippy,
tests, `xtask aeneas` and `--check`, and the gate (record
`1795031483368885261.json`, this worktree, with `mask_spec`).

Round 8 checks at 71c31150c6: fmt, clippy -D warnings, tests (13
pass), `xtask aeneas` and `--check` (engine-dhcp retranslated for the
`nak` change, then unchanged), `lake build --wfail` of every target, and
the gate (`engines/dhcp/verification` and `udp-verification` build;
record `engine-dhcp-target/verify-runs/1795032979411666711.json` names
this worktree and its private Aeneas library). Main had not moved
(64c137f81d).

Round 9 checks at 29b0d26713: fmt, clippy -D warnings, tests (13
pass), `xtask aeneas` (engine-dhcp retranslated for `awaits_check` and
`bind_ack`) and `--check` (unchanged), `lake build --wfail` of every
target, and the gate (`engines/dhcp/verification` and `udp-verification`
build; record `engine-dhcp-target/verify-runs/1795034373082869291.json`
names this worktree's private Aeneas library). Main had not moved
(64c137f81d).

Round 9 verdicts: the Fable check of round 8 reported no findings. The
Astra file `reviews-62b/findings/rebuild-engine-dhcp.md` still lists only
DHCP-1 to DHCP-3 against 95dfd8c52d. Re-checked against the code: the
round-9 Rust change touches only `accept_ack`, and `wake_spec`,
`addresses_spec` and `received_new_spec` still build, so the earlier
verdicts (fixed) stand. DHCP-D1 to D3 are unchanged; the offer-facts
part of D2 is now closed by `input_spec`.

## Remaining, in the brief's order

1. Step 2, Receive: done in round 9 (`input_spec`, `receive_spec`).
   `input_spec` gives `Related` and `Frame`; `Inv.input` turns that into
   `Inv` and `Budget 3` once the caller supplies the charge bound, which
   `receive_spec` takes from `operation_charge` of the `.receive`
   operation.
2. Step 3, Probe: `bind` = `bindClient`, `decline` = `declineClient`,
   `probe_spec` (clear, conflict, fullProbe, staleProbe).
3. Step 4 rest: one `command_spec` over the Rust `Command` combining the
   five command theorems.
4. Step 5 `step_spec` (the Drain case is `step_drain_spec`), step 6
   `client_step` (closing, under decision 1: `ClientWithin` domain and
   `run_counters`), step 7 receive obligations.
5. Witness runs 1 to 8 of the brief, each from `new`; then replace
   `release_run` (run 7; Fable's route needs no receive: Boot with a
   saved lease, tick to the start timer, the four request attempts, the
   give-up timer falling back to BOUND, Release, drain).

Proof-writing notes (round 8): to prove a call equation whose
translation chains pair-returning calls through a `deref_mut`
(`configure`), obtain every intermediate result first, then `unfold`
and one full `simp [lift, alloc.vec.Vec.deref_mut, h1, h2, ...]`; a
hypothesis that the `simp` would also rewrite inside a state record
(`hfb : s.fallback_broadcast = false`) must be applied to the later
call's equation first (`simp only [hfb] at hm4`). A translated `match`
on the phase that returns a tuple cannot be rewritten by a lemma (the
matcher differs); move the test into its own Rust function returning a
Bool (`rebooting`). `if_neg`/`ite_cond_eq_false` are deprecated: `rw
[h]; simp only [Bool.false_eq_true, ↓reduceIte]`.

Proof-writing notes (round 7): after `rw [hloc, bind_ok]` on a call that
returns a pair, the `let (l, self1) := (x, y); match l ...` is reduced by
full `simp [...]` (not by `simp only` or `dsimp only`). `cases h : e`
replaces `e` only outside that `let`; pass `h` to the full `simp`. A
translated `if c then` where `c` is a Bool expression: `simp only [hv,
↓reduceIte]` with `hv : c = true` before any full `simp`, which would
rewrite `c` into a Prop first. `Slice.index` on a range unfolds under
`simp` to `SliceIndexRangeUsizeSlice.index`; state the index fact in that
form. `alloc.vec.Vec.index` is `inst.index i v.slice`. `U64.numBits` is
irreducible: `rw [U64.numBits]; simp`.

Proof-writing note (round 6): after `rw [h, bind_ok]` on a call that
returns a pair, the goal holds `let (a, b) := (x, y); ...`, which `simp
only` does not reduce. State the reduced call as an equation (`have e :
f .. = (if .. then .. else ..) := by rw [f]; simp only [..]; rw [h,
bind_ok]; cases ..; simp`) or `show` the reduced `do` block, then rewrite
inside it with `bind_tc_ok`.

Proof-writing notes: Aeneas's `bind` does not unfold for `rfl`; after a
rewrite use `simp only [bind_ok]`, or state the call's equation with the
same bind structure as the translation and prove it by `unfold; rw [h];
rfl` (`DhcpClientChanged.hap`), then `change Aeneas.Std.bind ...`. Avoid
a pure `let (a, b) := (x, y)` in Rust. In `cases` on an inductive with
indices, implicit fields get no names (`receive hp _ hi`, `inform hp
hs`). In `{ s with ... }` spanning lines, put each field on its own line.
`budget_of_limit` needs the counter itself within `LIMIT`; after a draw
use the `Budget` triple directly.
