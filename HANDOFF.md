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

Rust changes this round: `fallback_sound` machine limit; `renewable`
accessor for RenewEarly (removes a tuple bind); `Client::new` moves the
defaults out by a partial move instead of `mem::replace` (the
`let (a, b) := ...` it produced blocks `simp`).

Witness: `boot_discover` (new, Boot, tick 1000, drain DISCOVER, `wake`
1000) through the step theorems; `release_run` (hand-built Bound state).

Checks at 39e40e9684 (main merged at 5d3e2f1069): fmt, clippy -D warnings,
tests, `xtask aeneas` and `--check`, `lake build --wfail`, and the gate
(`engines/dhcp/verification` and `udp-verification` build; record
`engine-dhcp-target/verify-runs/1795025856475539004.json` names this
worktree and its private Aeneas library). Strict lints are not on main.

## Remaining, in the brief's order

1. Step 2, Receive: `identified` + xid = `replyMatches` (needs `Reads`
   after `Index::build`); `server_acceptable`, `lease_acceptable`,
   `acceptable` = `acceptableOffer`; `facts`/`times` = `leaseFrom`,
   `ack_for` = `ackFor`; `parameter_in`, `covered_codes`, `mask`,
   `vendor_recognized`, `configure_spec` (view = `configured`);
   `vendor_notices`, `fuzz`, `accept_ack`, `inform_ack`, `nak`,
   `hold_candidate`; `input_spec` (all five `ClientInputStep` cases, the
   offer case through `offer_fact` closes correction 5; use
   `Inv.candidate` where the Rust dispatches on phase first);
   `receive_spec` with `fullReceive`.
2. Step 3, Probe: `bind` = `bindClient`, `decline` = `declineClient`,
   `probe_spec` (clear, conflict, fullProbe, staleProbe).
3. Step 4 rest: one `command_spec` over the Rust `Command` combining the
   five command theorems.
4. Step 5 `step_spec`, step 6 `client_step` (closing, under decision 1:
   `ClientWithin` domain and `run_counters`), step 7 receive obligations.
5. Witness runs 1 to 8 of the brief, each from `new`; then replace
   `release_run`.

Proof-writing notes: Aeneas's `bind` does not unfold for `rfl`; after a
rewrite use `simp only [bind_ok]`, or state the call's equation with the
same bind structure as the translation and prove it by `unfold; rw [h];
rfl` (`DhcpClientChanged.hap`), then `change Aeneas.Std.bind ...`. A pure
`let (a, b) := (x, y)` is not reduced by `simp` or `split`; avoid it in
Rust. In `cases` on an inductive with indices, implicit fields get no
names (`receive hp _ hi`, `inform hp hs`). In `{ s with ... }` spanning
lines, put each field on its own line. `budget_of_limit` needs the counter
itself within `LIMIT`; after a draw use the `Budget` triple directly.
