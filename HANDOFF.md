# IP engine lane: handoff

## Split status (supervisor, IP workflow iteration 3, 2026-11-19)

The lane is split into forks with a supervisor that merges, reviews and
relays. The board is
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/ip-split/board.md`;
the decisions and each fork's next list are under "Supervisor, iteration 3
(IP workflow)". Fork A has everything through `transmit` (`send`,
`emitIcmp`) and, from this iteration, `send6.rs`. Fork B has everything
through `dispatch` (`packet4`, `packet6`). Fork C has the reassembly tables
and timers (`portUnreachable6`, `probe`, `fragment4`) and `IpGood.lean`.
Fork D (IPv6 Rust) did not run in this iteration; its open items moved to
forks A and B. A difftest lane (`rebuild/difftest-ip`) owns the
differential tests and paired benchmarks.

Merged in this iteration: fork A e1f5d0d946 (020493c96e), fork B
61dfa3d04b (9c03c17313), fork C a986b048b2 (cd32abe3fe). Forks A and B
merged with no conflict. Fork C conflicted only in four generated
translation files; the translation was regenerated from the merged Rust.
No proof was dropped and no statement changed in the merges.

Checks on cd32abe3fe: cargo test (70 unit with 1 ignored, 84 difftest),
clippy `-D warnings`, fmt, `cargo xtask aeneas --check`, and `lake build
--wfail` of `engines/ip/verification` (6011 jobs, on the Mac through
`force-all/lane-lake.sh`). The package has no sorry, admit, axiom,
native_decide or bv_decide.

Main b4062d254e is not merged. The merge is clean apart from this file
(main deletes lane handoffs), and cargo test, clippy, fmt and the
regenerated translation pass on it. The Lean build could not run: main's
codec requires `simdSpec`, and the `lake-manifest.json` that the Mac, AWS
and this worktree keep for the lane does not list it. The remote build
scripts never regenerate a kept manifest. The coordinator has been told.
Do not merge main until the manifests are regenerated.

Coverage (19 spec inputs): 13, the same as iteration 2.

- Rust and a two-sided step theorem (13): `setTtl`, `setHopLimit`,
  `takeReceived`, `takeTransmitted`, `releaseDelivery`, `sourceFor`,
  `probeSucceeded`, `maxSizes`, `advise`, `linkFailure`, `redirect`,
  `portUnreachable4`, `tick`.
- Proved on both sides with one open premise (1): `portUnreachable6`
  (`port_unreachable6_refines`). The premise `whole` says every held IPv6
  delivery is its whole packet. It is counted when `whole` is the field
  `Kept.delivered6` and `Kept.admitted` is proved.
- Rust only (5): `send`, `packet4`, `packet6`, `emitIcmp`, `probe`.
- Parts proved under those:
  - `send`: `send4_df_refines` (IPv4, Don't Fragment), `send4_whole_refines`
    (IPv4, Don't Fragment clear, fits whole; takes the stream room for
    eight draws as a premise), `send_mixed_refines` (two families),
    `transmit4_spec` for any whole IPv4 datagram, and the shared commit
    leaves in `IpRustCommit.lean` (`room_for_spec`, `add_route_spec`,
    `take_id_spec`, `keep_sent_spec`, `account_spec`, `sent_rel`). Open:
    the IPv4 fragment arm and every IPv6 arm.
  - `packet4`: `packet4_refines_of` (every IPv4 packet, given
    `Dispatch4Arms` and the fragment arm), `packet4_whole` with its retry,
    the held-row form of every dispatch action (`IpRustFrees`,
    `IpRustFreesIcmp`, `IpRustHeld4`), seven dispatch arms (`upper`,
    `ipsec`, `unknown`, `echoBroadcast`, `icmpBad`, `user4`, the silent
    ICMP types). Open: `error4`, `redirect4`, `echo4`, `too_big4`, then
    `Dispatch4Arms` from `Rel` and the serial bound, and fork C's
    `fragment4_refines`.
  - `packet6`, `portUnreachable6`, `probe`: `jumbo_field6_spec`,
    `payload_length6_spec`, `addressed6_spec`, `unreachable_ok6_spec`.
  - Spec side: `IpGood.lean` (`Good`, `Good.start`, eight of ten fields
    kept; `routeFamily` and `zeroHeaders` have counterexamples and wait on
    the two decisions below), `IpLeast6.lean`, `IpSend4Whole.lean`.
- The whole-engine refinement theorem is not proved and has no owner.
  `IpRustFrame.lean` (`Rep`, `Rel.close`) and the closing theorem
  (`supports`, `takes`, the engine instance, `obligations_of_steps`,
  `CallRun` with the result and label) do not exist.

Decisions made in this iteration (details on the board):

- The IPv4 fragment transitions keep RFC 791 3.2's one plan. No search
  over partitions; a send whose plan does not fit waits.
- `Config.Valid` gains gateway lengths (4 and 16 octets). Fork C makes it.
- `Kept` gets `zeroStored`, `ecn` and `delivered6` as fork C proposed.
- The quoted version nibble is checked in the Packet Too Big matcher, both
  families, spec and Rust. Fork B makes it.
- RFC 2675 3 (the spec's walk and `walk6.rs`) moves from fork D to fork B.

Open must-fix items (each owner re-confirms first; details on the board):

1. Fork A: a fragmentable send whose plan has more fragments than the
   transmit queue has rows can never go and is never refused.
   `Fragmentable4` gains the row count; `transmit_fragments` returns
   `Unplanned` for it.
2. Fork A: `transmit_fragments` and `commit_fragments6` move onto the
   shared commit helpers before `transmit_fragments_spec` is stated.
3. Fork A: the stream-room premise of `send4_whole_refines` becomes a
   proved invariant (`DrawBudget`) or a named run bound.
4. Fork A: IPv6 source fragmentation with a supplied Hop-by-Hop or Routing
   header, validation of a supplied Jumbo option, and the row count of
   `transmit_fragments6` (Astra 0107 items 1, 2 and 5).
5. Fork B: RFC 2675 3.
6. Fork B: the quoted version nibble.
7. Fork C: `Kept` has no fields yet; with them, the stored header and ECN
   invariant.
8. Fork B, at `echo6`: `OutgoingIn` caps a queued ICMP body below a Jumbo
   Echo reply.
9. No owner: the closing theorem, with a `CallRun` that certifies the
   result and the label.

`packet4_refines` will carry `next_serial + 1 < 2^64` as a run hypothesis
(owner decision 1). Whoever takes the closing theorem collects the run
hypotheses in one named predicate.

Closed in this iteration: the dispatch arms for a held row; `unreachable_ok6`
on a Jumbo delivery; `Transition.refuse` and the named plan in the spec and
the Rust; the intermediate storage sum in `transmit` and the `Fragments4`
checksum conjunct; the `uncountable` guard and the wire length of an IPv6
probe; `Plan::count` computed once; `fresh_id_spec` over `id_taken_spec`
and `taken_ids_spec` only.

Design points to settle when their proofs start:

- Nested IPv6 reassembly (`lend` and `settle` in `receive6.rs`) leaves
  the storage counter below the tables between the two calls. Arms are
  proved first for fewer than two completed rows, where both are the
  identity. If the lowered-counter form of the action lemmas is not a
  plain generalization, the shared actions take `&Released` instead.
- The two `receive6` pairings with smoltcp disagree (fork D 2.44, difftest
  lane 0.40 in instructions). No change to `deliver` until they are
  reconciled.

Backlog (quality and speed, after the step theorems):

- Difftest P1: `fresh_id` walks every `recent` row per draw; echo4 costs
  8.75 times smoltcp's instructions and a fragmented IPv4 send 3.9 times.
  The fix is a count table, a new engine field with a `Rel` clause, so it
  waits for `Rep`. It now changes two proofs (`id_taken_spec`,
  `taken_ids_spec`).
- Difftest P2 (the reassembly chain is walked per fragment) and P3 (the
  Echo reply checksum; Astra 0107 item 7 says carry the data sum, the RFC
  1624 shortcut is wrong for part of the domain).
- Astra 0107 items 8 to 11: the IPv4 reassembly scan, `Links::push_back`
  at the tail, the IPv6 transmit bench rows, core's byte and route
  primitives.
- `Released<S>` is passed by value through the IPv6 receive path; pass a
  reference.
- The literals 548 and 1232 in `send.rs` and `engine.rs` become one pair
  of constants (`pmtu.rs` has `QUOTE_ROOM4`).
- A lemma that a `Transition.send4` successor is `Machine.sent4`.
- `too_big4`'s commit tail is the same as `put_estimate`; call it after
  `too_big4` is proved.
- Budget test before drafting a refusal; stop the sent-history search at
  the first match (Astra 21:07 speedups 2 and 3).
- The crate docs on allocation (Astra 21:07 speedup 4).

Gate: lane gates are off. `mac-gate.sh` was called once for cd32abe3fe and
answered exit 75. The last lane gate that ran was for 28605feb70 and
passed. The coordinator merges the lane tip into the next main candidate
and gates that. The checks above are the lane's record.

Build notes: full builds go through `bash
/home/souvik/Projects/amlalabs/.fictionet-comp-work/force-all/lane-lake.sh
"$PWD" engines/ip/verification` (176 s for the merged tip, 15 s for a
rebuild with no change). Run `cargo xtask aeneas` with a private
`CARGO_TARGET_DIR` (the lane uses `engine-ip-target`): with the shared
target dir the xtask binary can belong to another worktree. After a merge
that adds a `require`, do not run `lake update` without checking the
private `.lake/packages` link afterwards.

Branch `rebuild/engine-ip` in this worktree. The brief is
`fictionet/crm/ideas/lane-briefs-fable-20261118/ip.md` (Fable, 2026-11-18).
It replaces the IP section of `rust-engines-review-fable-20261118.md`; that
review's "Header for every round-3 brief" still applies.

**Owner decisions are made** (`fictionet/crm/ideas/lane-decisions-20261118.md`,
2026-11-18). They override the brief where it says a decision is pending:

- Decision 1 (all engines): `Interface.Engine` gains `supports : Config → Prop`
  and an input domain; `Obligations` is stated under them. The domain holds
  only real machine limits (clocks and counters below 2^64, lengths that fit
  in memory and usize), never protocol caps. The top theorem takes the
  limits as a hypothesis on the run ("assuming the clock does not
  overflow"), proves the default configuration and the witness runs meet it,
  and states the horizon (a 64-bit millisecond clock: about 584 million
  years). Past the limit the engine refuses with its state unchanged, as a
  two-sided step theorem. Note: the brief's `Takes` uses `p.length < 2^32`
  for packets; that is a protocol-size cap and decision 1 forbids it (and an
  IPv6 Jumbogram is up to 2^32 - 1 + 40 octets, Astra IP-D4). Use usize.
- Decision 2: `Message.emitIcmp` loses its two arguments (they become
  existential in the transitions), and the engine spec requires the IPv4
  Identification to be unpredictable (RFC 6864, RFC 7739 5), drawn from
  the entropy source; a counter must not satisfy it. Owner rule: stated as
  the RFC's SHOULD, the engine chooses to meet it; in the engine spec, not the
  protocol spec.

Scratch scripts (not in the repo):
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-ip-scratch/`.

- `env.sh`: sources `cand6j-env.sh` from inside this worktree (private
  Aeneas Lean library). Every script sources it.
- `cargo.sh`: cargo test, clippy `--no-deps -D warnings`, fmt `--check`.
- `aeneas.sh [--check]`: `cargo xtask aeneas engine-ip` with the pinned translators.
- `lake.sh [targets]`: `lake build --wfail` of `engines/ip/verification`
  against the private library. `lake-manifest.json` is generated and
  git-ignored (`cand6j-env.sh` moves stale copies aside); Lake regenerates
  it, including the `codecMeaning` path dependency added in round 10.
- `gate.sh`: `cargo xtask verify engines/ip/verification`. Do not run
  `lake.sh` while it runs (same `.lake`).
- `splice.py TARGET START END FILE`: replace lines [START, END) with a file.
- `cargo bench -p fictionet-engine-ip --bench engine`: divan with `bench-support`.

No Agent tool was available in rounds 7 to 15, so the brief's forks (A: IPv6
Rust, B: receive proofs, C: send proofs) have not started. `Rel` changed in
round 11 (d4e170b67f: `Rel.issued`; step shapes conclude `HandlesStep`), and
the `Ip` fields in a636f96342 (`ids` replaces `next_id4`), and `Rel` and
`HandlesStep` again in round 12 (`Rel.ids`, `ChainStep`), and `Rel` again in
round 14 (`Rel.pathFamily`), and round 15 (`Rel.pathTimes`); fork from
the round-15 tip or later. Round 16 changed `Config.Valid` (`budget`) and
`Checks`, not `Rel`. Round 18 changed `Rel` again (`routeFamily`,
`oneFailed`) and `RedirectValid`: fork from the round-18 tip or later.
Round 19 changed neither `Rel` nor the spec's transitions. Round 20 changed
neither either (new spec definitions `choice`, `Machine.movedTo` only) and
one Rust check (`redirect_freeing`). Round 21 changed neither `Rel` nor the
spec's transitions (new spec definitions `redirectTo`, `clearedPaths`); it
reshaped `redirect_freeing` (one move loop, the mark first). Round 22
changed neither (new Lean files only, no Rust change).

## Round 22: what changed

- **b9e942dce5, Fable round-21 finding, spec side** (new spec-only
  `IpRedirectRuns.lean`). Placed in its own file rather than
  `IpSatisfiable.lean`: the reached state with a route is
  `IpProbeRuns.sent0`, and `redirect_admitted` is in `IpReroute`, so the
  witness imports both; `IpSatisfiable` imports only `IpEngineSpec`. Both
  arms are on states reached from `RfcExamples.start`, stronger than the
  hand-built state Fable allowed. The DF send through the default
  198.51.100.254 (`step_send0`) builds the route for 192.0.2.1; a Host
  Redirect from that gateway naming 198.51.100.253 (on the host's /24) is
  `RedirectValid` (`sent0_valid`) and admitted (`redirected_admitted`,
  through `redirect_admitted`); after it the one route goes through
  198.51.100.253 (`redirected_routes`) and `received` is exactly
  `[.routeChanged false dst 0 gateway2]` (`redirected_received`);
  `redirected_run` is the whole run. Refused: `config1` is the same
  configuration with `receivedRows := 1` (`config1_valid`); the same send
  (`step_send0_1`) and a refused TTL 0 fill the one upper-queue row
  (`full_run`, `full_received`: `received.length = receivedRows`), the
  Redirect is still valid (`full_valid`) and `full_refused : ¬ ∃ m',
  Admitted config1 full redirectMsg m'`.
- **1a75871eeb, the next hop of a send** (new `IpRustNextHop.lean`, first
  leaf of item 2a). `multicast4_spec`, `multicast6_spec`, `direct_spec`
  (same-family pair: `IpSpec.direct`), `working_gateway_loop_spec`,
  `default_gateway_spec` (none iff the family has no default, else a
  `Usable` gateway of the family), `route_gateway_isV6` (from
  `Rel.routeFamily`), `next_hop_spec`: under `Rel`, `some h` gives
  `NextHop cfg m (isV6 dst) (addr src) (addr dst) t (addr h.next)
  (m.routes ++ (h.added.map route).toList)`, the next hop of the
  destination's family, and an added entry for `dst` through `h.next`;
  `none` gives `¬ Routable`.
- **b4a0213055, `put_options4_spec`** (new `IpRustPutOptions.lean`, the
  round-1 draft from `engine-ip-scratch/wip/` brought back and finished;
  the brief: "Finish `put_options4` since it is in flight"). `stamp_fresh_spec`
  (every flag and both overflow arms against `reflectOption4`),
  `reflect_fresh`, `reflect_keeps`, `ow_keep`, `slice4_eq`, `loop0_spec`,
  `loop1_spec` (the stamping walk is `stampArea now (some me) true` over any
  area that frames with no sender-mode rule broken), `put_options4_spec`:
  for options of at most 40 octets that frame and break no sender rule, the
  header ends at `20 + 4 * ((len + 3) / 4)` and octets 20 onward are
  `stampArea .. ++ zeros`, i.e. `wireOptions4` with `me` the source. Its
  framing hypotheses are what `SendOptions4` gives on the accept side; the
  refusal side (options that do not frame) still needs "agree up to the
  first framing fault" (next item 2a).

## Fable check of round 21: verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | `redirect_refines`, `CallStep.of_redirect`: the valid arms are met by no exhibited state | Confirmed (`IpRustRun.lean` has no Redirect; `IpSatisfiable` had no `RedirectValid` state; only a send creates a route). Spec side fixed (b9e942dce5) as Fable asked, on reached states: `IpRedirectRuns.redirected_admitted`/`redirected_routes`/`redirected_received`/`redirected_run` (taken) and `full_run`/`full_refused` (refused, `received.length = receivedRows`). The statement of `redirect_refines` is unchanged. Engine side open, recorded as next item 2c: it needs the IPv4 atomic arm of `send_refines` (item 2a), then the `CallRun` Fable gave. |

## Astra review findings: round 22

Re-read `reviews-62b/findings/rebuild-engine-ip.md` (last changed 17:26):
the newest section is the hourly review 20261118-1709, whose findings have
verdicts below (round 21). No new verdicts.

## Round 21: what changed

- **03913110a6, the Redirect's Rust and spec cost.** Rust: the IPv4
  on-link test moved into `Config::redirect_gateway_on_net` (V4:
  `on_local_net4`, V6: true). The `if let Address::V4` with an early
  return made Aeneas copy the whole tail, move loop included, into both
  arms (`redirect_freeing_loop0`, `loop1`); now one tail and one loop
  (`send_Ip_redirect_freeing_loop`, 114 lines less translation).
  `unfail(&sender)` now runs before the moves: the room check bounds the end
  state (storage - mark + notices), but with the moves first the storage
  passed through storage + notices, which no related state bounds (`Rel`
  requires `Fits` of every engine state, and the u64 sum could pass
  2^64 on a budget near `u64::MAX`). Same end state, same answers (35
  tests). Spec (`IpReroute.lean`, spec-only): `redirectTo`, `clearedPaths`,
  `pathsAfterRoutes_map` (on a cache with one entry per key, a key-keeping
  change voids exactly the paths an entry whose gateway changed is for),
  `redirectTo_changes`, `redirect_eq`, `redirect_storage` (notices less the
  sender's marks, given every named entry's gateway is as long as the new
  one), `redirect_rows`, `redirect_admitted` (valid: `Machine.redirect`'s
  state when it fits; invalid: discarded). Lean: `redirect_loop_spec` over
  any gateway replaces `redirect_loop0_spec`/`redirect_loop1_spec`.
- **def2324ded, `redirect` two-sided** (new `IpRustRedirectStep.lean`).
  `redirect_gateway_on_net_spec`, `changes_route`, `redirTo_route`,
  `sender_family` (a named row's gateway is the sender, so the engine's
  `unfail` pair is the spec's `(v, sender)`), `redirected_routes_spec`
  (named, changed and notice octets; the u64 bounds come from the cache's
  storage, no hypothesis), `fits_after_none`, `redirect_moves_rel` (the
  loop's result from the unmarked state is related to `Machine.redirect`'s
  state), `redirect_refines` (`UpperStep`): a gateway of the other family,
  no named row, or an IPv4 gateway on no connected net is `redirectBad` with
  the engine as it was; a valid Redirect is taken exactly when
  `Machine.redirect`'s state fits, else the engine is as it was and no step
  is admitted. `step_redirect`, `CallStep.of_redirect`. Message:
  `.redirect (isV6 destination) (addr sender) (addr destination) (tos.map
  val) (addr gateway)`.

## Fable check of round 20: verdicts

No findings.

## Astra review findings: round 21

The file has a new section, the hourly review 20261118-1709.

| Finding | Verdict |
|---|---|
| IP-H1 (1709) a Redirect cannot supply the first cached route for the advise witness | Confirmed. `RedirectValid` needs an entry already (`s.routes.any (·.redirected ..)`) and `Machine.redirect` only maps the list; the Rust returns at `named == 0`; `redirect_refines` now states it (that arm is `redirectBad` with the engine unchanged). The round-20 verdict on Fable round-19 finding 2 already said so; next item 2h below still said "a Redirect, or a send". Fixed in the plan: item 2h is now the send, as Astra says, a DF-set (atomic, ID 0, no allocator) off-link IPv4 send through a default, then negative advice through `CallStep.of_advise`, then the refusal on a reached state that needs another notice. Not built this round: the send step is the IPv4 atomic arm of `send_refines` (next item 2 below). |
| CROSS-H1 (1709) export input sequence and call equations in witnesses | Not for this lane's open items now; `IpRustRun.run` already states every call equation of its chain. |

## Round 20: what changed

- **0ff6f0dcf1, the writes of a reroute (new `IpRustReroute.lean`).**
  `clear_probes_loop_spec`, `clear_probes_spec` (`clearedBy`: every path row
  the route is for, by the spec's `Route.on`, loses its pending probe),
  `move_route_spec` (row set, `RouteChanged` queued and charged
  `moveCharge` = 1 + |destination| + |gateway|, the route's paths voided),
  `reroute_loop_spec`, `reroute_spec` (`moveTo`, `notices`, `clearAll`: all
  routes through `g` moved to `n` in row order, one notice each, their
  paths voided, storage plus the charges).
- **487594c5a2, `gateway_failed_taken` (Fable round-19 finding 1, taken
  half).** Statement as Fable gave it, strengthened with the `Fits` of the
  result, `s'.config = s.config` and `HandlesStep s s'`: under `Rel`, for
  any `Moved` choice whose `failedOver` state fits, `gateway_failed inst s g
  = ok (true, s')`, a `Moved` choice `routes'` (every moving entry sent to
  the engine's replacement) with `Rel bytes s' (m.failedOver (isV6 g) (addr
  g) routes')`. With no other default, `routes' = m.routes`
  (`moved_none`, `failedOver_same`). Spec (`IpReroute.lean`): `choice`,
  `choice_moved`, `choice_notices`, `failedOver_same`, `markFailed_storage`,
  `Machine.movedTo`, `failedOver_choice`, `movedTo_storage`. Engine:
  `mark_rel` (unfail, push of the mark, its charge give `markFailed`),
  `filter_through`, `any_filter`, `reroute_rel` (`reroute` gives `movedTo`,
  delivery fields untouched), `markFailed_fits`.
- **89796569bb, `advise` and `linkFailure` two-sided.**
  `route_gateway_family` (the cached gateway is of the destination's
  family, from `Rel.routeFamily`), `gateway_failed_cases` (taken iff some
  choice fits, else `(false, s)` and no choice fits), `advise_refines`
  (`UpperStep`: `adviseDirect`, `advisePositive` through `unfail_rel`,
  `adviseNegative` taken, refusal `¬ ∃ m'` through
  `adviseNegative_admitted` and `failedOver_fits_iff`), `link_failure_refines`
  (`LowerStep`, plus `r = false → s' = s ∧ ∀ m', Admitted m (.linkFailure
  ..) m' ↔ m' = m`: the refusal is the spec's congestion drop and then the
  only admitted step, from `linkFailureCurrent_admitted`; the stale and
  no-route arms are `linkFailureStale_admitted`). `linkFailure` (view of
  `engine.LinkFailure`), `step_advise`, `step_link_failure`,
  `CallStep.of_advise`, `CallStep.of_lower`, `CallStep.of_link_failure`.
- **d168da9ca5, Rust fix found starting `redirect_refines`.** The spec's
  `Machine.redirect` also drops the sender's failed mark; the Rust checked
  the notices' octets against the budget without the storage that frees,
  so with a marked sender and a tight budget it refused a Redirect the spec
  admits (only `Transition.redirect` is admitted when `RedirectValid`
  holds). Now `fits_after(octets - mark, slot_charge)`, the subtraction
  floored at 0 (exact under `Rel`, no u64 sum). Test
  `a_redirect_from_a_failed_gateway_reuses_its_mark` (taken at storage + 9
  - 5, refused one octet below). Translation regenerated
  (`send_Ip_redirect_freeing_loop0`; Aeneas splits the move loop in two,
  `redirect_freeing_loop0` for an IPv4 gateway, `loop1` for IPv6).
- **9f485e09d2, cffaa1849c, the leaves of `redirect_refines` (new
  `IpRustRedirect.lean`).** Rust: `redirect_freeing` tests the gateway's
  family before counting the named routes (same behaviour, both discard;
  the counted octets then stay within the routes' storage, so their u64
  sum cannot overflow under `Rel`). Lean: `on_local_net4_loop_spec`,
  `on_local_net4_spec`, `redir`, `redirected_spec`, `changes`,
  `redirected_routes_loop_spec`, `redirTo`, `redirect_loop0_spec`,
  `redirect_loop1_spec`. The theorem itself is next (item 1 below).
- `IpRustReroute.lean` and `IpRustRedirect.lean` set
  `linter.unusedSimpArgs false` (development setting, as
  `IpRustFail.lean`).

## Fable check of round 19: verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | `gateway_failed` has only its refusal half; `advise`, `link_failure` have no step theorem | Confirmed, fixed (487594c5a2, 89796569bb): `gateway_failed_taken` (Fable's statement, strengthened), `advise_refines` two-sided with the refusal as `¬ ∃ m'` through `adviseNegative_admitted` and `failedOver_fits_iff`, `link_failure_refines` with the engine's `(false, s)` stated as the spec's congested step `Admitted m (.linkFailure f) m` (and the only one), stale and no-route arms through `linkFailureStale_admitted`. |
| 2 | No `Rel` state with a route or a failed mark exhibited | Confirmed, open. Every route cache entry is made by a send (`NextHop.default`); `RedirectValid` needs an entry already, and advice and link failures need one to mark a gateway. So no state with a route, a mark or a moved count is reachable from `new` without the send step. Closes at next item 7 (`send_refines`): then the witness Fable named, a `CallRun` from `new` on a two-default host, a send through default `g`, negative advice through `CallStep.of_advise` (taken: `m'.failed = [(false, g)]`, the route at the other default, one `routeChanged` in `received`), and the same state with `received.length = Q` refused (`gateway_failed` returns `(false, s)`, `adviseNegative_admitted` admits nothing). |

## Astra review findings: round 20

Re-read `reviews-62b/findings/rebuild-engine-ip.md` (last changed 14:56,
as in rounds 17 to 19): no new section. No new verdicts.

## Round 19: what changed

- **a985b992c7, Fable round-18 finding 2 and finding 3's spec side.**
  `IpRustAdvise`: `other_gateway_loop_spec`, `other_gateway_spec`,
  `others_failed_loop_spec`, `others_failed_spec`,
  `markFailed_failedGateway`, `replacement_spec` exactly as Fable stated it:
  `replacement inst s (isV6 g) g = ok o`, `o.isSome ↔ ∃ g' ∈ gateways cfg
  (isV6 g), g' ≠ addr g`, and `o = some n → addr n ≠ addr g ∧ Usable cfg
  (m.markFailed (isV6 g) (addr g)) (isV6 g) (addr n) ∧ isV6 n = isV6 g`. The
  header now names it. `IpReroute`: `moved_exists` (every failure has a
  `Moved` choice), `linkFailureCurrent_admitted` (Fable's iff, verbatim),
  `linkFailureStale_admitted` (`↔ m' = s` given `s.Fits cfg`).
- **668b0368b4, writing leaves (new `IpRustFail.lean`).** `rows_push_spec`,
  `rows_remove_spec` (with the shift loop `remove_loop_spec`),
  `route_at_spec`, `routes_through_spec` (count and notice storage of the
  entries of `g`'s family through `g`, via `routeFamily`),
  `failed_at_is_spec`, `unfail_loop_spec`, `unfail_rows`, `unfail_spec`,
  `storage_failed_split`, `fieldsOf` (the tuple the `self`-taking loops
  return).
- **91b7ccf16b, Rust fix and the refusal half of finding 3.** Rust
  `gateway_failed` tested `fits(mark + octets)`: the u64 sum could overflow
  on a host whose budget is near `u64::MAX` (an Aeneas failure, a debug
  panic). It now tests `fits(octets)`, then `mark` against the room left;
  same answer, no sum. Translation regenerated. `gateways_length` (the cost
  lemmas' `hg`, from `gatewayList_addr` and the families, no hypothesis on
  `g`), `moves_filter`, and `gateway_failed_refused`: under `Rel`, for any
  `Moved` choice whose `failedOver` state does not fit, `gateway_failed
  inst s g = ok (false, s)`. Each Rust check is one part of `Fits` that
  `failedOver_cost` leaves (upper queue rows, failed rows, budget).
- **067e4491d1.** `unfail_rel`: `unfail` keeps `Rel` with the spec's
  `failed.filter (· != (isV6 g, addr g))` (advisePositive's change, and the
  first write of `gateway_failed`).
- `IpRustFail.lean` sets `linter.unusedSimpArgs false` (development
  setting; remove it and prune the simp sets once the file is finished).

## Fable check of round 18: verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | `failed_gateway_spec`/`marks_spec` only met with empty `routes`/`failed` | Confirmed, open (witness). Closes with item 2 below: `advise_refines` taken (needs `reroute_spec`), then the `IpRustRun` witness Fable named: a send through the default, negative advice, a `Rel` state with `m.failed = [(v, g)]` and the route moved, `failed_gateway` true and `marks` 1. The send needs `send_refines` (item 7), so the witness can start from `new` on a two-default host with negative advice for a route a Redirect installs, or wait for the send step; decide when `advise_refines` lands. |
| 2 | Header claims `replacement` facts no theorem states | Confirmed, fixed (a985b992c7): `replacement_spec` with Fable's statement. |
| 3 | `advise`/`link_failure` one-sided; `linkFailureCurrent_admitted` missing | Confirmed. Spec side fixed (a985b992c7): `linkFailureCurrent_admitted`, `linkFailureStale_admitted`, `moved_exists`. Engine side: refusal half done through `failedOver_cost` with `hg` from `gatewayList_addr` and the families and no hypothesis on `g` (`gateway_failed_refused`, 91b7ccf16b); found and fixed a u64 overflow in the Rust check on the way. Open: the taken half (`reroute_spec`), then `advise_refines`, `link_failure_refines`. |

## Astra review findings: round 19

Re-read `reviews-62b/findings/rebuild-engine-ip.md` (last changed 14:56,
as in rounds 17 and 18): no new section. No new verdicts.

## Round 18: what changed

- **bf7bd23146, Fable round-17 findings 1 and 2.** `IpProbeRuns.probed_received`:
  the whole upper queue at `probed` (the fall to 1400 and the UDP
  transport error, quote split after 20 octets), by `rfl`; `probed_raised`
  now states the full concrete queue after the confirmation, ending in
  `pathMtuChanged false src dst 0 1500`. `IpBudgetRuns`: `split8_run`
  (`first8 = header 28 true 0 ++ data.take 8`, `second548 = header 568
  false 1 ++ data.drop 8`; `step_held8`, `held8_slot`, `step_split8`
  through `Receive4.finish` with `two_complete`/`two_reassembles`) and
  `split8_delivered` (28-octet invoking packet, storage exactly 1234);
  `split_delivered` now states storage exactly 2322 and the 572-octet
  invoking packet. 2322 - 1234 = 1088, Astra IP-H1's figure.
- **a3f8475848, `Rel.routeFamily`.** The spec marks a failed gateway as
  `(route family, g)` and the engine as the `Address` `g` with its own
  family, so advice and link failure refine only if every route's gateway
  is of the route's family: `∀ r ∈ m.routes, r.gateway.length = if r.ipv6
  then 16 else 4`. The one writer that could break it was a Redirect whose
  gateway is of the other family. Spec: `RedirectValid` gains
  `gateway.length = if ipv6 then 16 else 4` (RFC 792 Gateway Internet
  Address is 32 bits; RFC 4861 4.5, 8.1 Target Address is IPv6);
  `IpIcmpResponder` re-proved. Rust: `redirect_freeing` discards it. Test
  `a_redirect_to_a_gateway_of_the_other_family_is_discarded`.
- **8a0e0903d7, the cost lemma (finding 3's first half), `Rel.oneFailed`,
  `clear_probes`.** New spec-only `IpReroute.lean`: `Machine.failedOver`
  (target of `adviseNegative`/`linkFailureCurrent`), `Moved`, `moves`,
  `rerouted_moves`, `rerouted_cost`, `pathsAfterRoutes_moves` (voided paths
  are those some moved entry is for: `voided`), `failedOver_cost` (rows,
  lists and storage of any choice), `failedOver_fits_iff` (one choice fits
  iff every choice fits), `moved_none` (no other default: the only choice
  is the cache as it is), `adviseNegative_admitted`,
  `advise_direct_admitted` (the admitted advice steps, exactly). Hypothesis
  of the cost lemmas: every default of the family is as long as `g`
  (`gatewayList_addr` and `routeFamily` give it for the engine).
  `Rel.oneFailed : m.failed.Nodup`: the engine's `mark` charge (0 when
  `g` has a mark) counts one old mark, exact only then. Rust
  `clear_probes(&r)` now tests `route_on(r, e.destination, e.tos)`, the
  spec's `Route.on` (it compared `e.tos == r.tos` raw; nothing pins an IPv6
  path's TOS to 0, and `Route.on` uses `routeTos`).
- **506e3bcd10, the lookups (`IpRustAdvise.lean`).** `gatewayList`,
  `gatewayList_addr`, `gatewayList_family`, `gateway_count_spec`,
  `gateway_spec`, `sameAs_iff`, `failed_gateway_loop_spec`,
  `failed_gateway_spec` (= `m.failedGateway (isV6 g) (addr g)`),
  `marks_loop_spec`, `marks_spec` (count of `g`'s pairs, at most 1).

## Fable check of round 17: verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | `probed_raised` second conjunct holds for any machine | Confirmed, fixed (bf7bd23146) as asked: `probed_received` pins the queue the Too Big left; `probed_raised` states the full concrete list. |
| 2 | 8+548 fragmentation not run through admission; `split_delivered` only a bound | Confirmed, fixed (bf7bd23146): `split8_run`, `split8_delivered` (storage 1234); `split_delivered` storage exactly 2322. |
| 3 | `gateway_failed` refusal unproved; `advise_refines` must be `UpperStep` | Confirmed, in progress. The cost lemma it needs is proved (`failedOver_fits_iff`, 8a0e0903d7), with `adviseNegative_admitted` for the refusal's `¬ ∃ m'`. Working it out found three more things a two-sided proof needs, all done: `Rel.routeFamily` with the Redirect family check, `Rel.oneFailed`, and `clear_probes` testing `Route.on`. The side fact (the `else ok none` arm after `others_failed` is unreachable) is `moved_none` on the spec side; the Rust side is `replacement_spec`, next. `advise_refines` itself is not proved yet: next item 2. |

## Astra review findings: round 18

Re-read `reviews-62b/findings/rebuild-engine-ip.md` (last changed 14:56,
as in round 17): no new section. No new verdicts.

## Round 17: what changed

- **63fac7da3f, Fable round-16 findings 1 and 2.** New spec-only
  `IpProbeRuns.lean` replaces `IpSatisfiable.ProbeRuns` (deleted, with its
  unreachable `probed 299999` state). Every state is reached from
  `RfcExamples.start` by `Admitted` steps under `RfcExamples.config`: a DF
  UDP send to 192.0.2.1 through the default gateway (`step_send0`), the
  gateway's Fragmentation Needed (MTU 1400) quoting it at 0
  (`step_reported`, `Transition.packet4`, `IcmpAction.error4`), `tick` to
  300000, a 1500-octet probe through `Transition.probe4`
  (`waited_sendable`: `ProbeSendable` holds on a reached state), giving
  `probed_run`. Taken: `probed_succeeds`, `probed_admitted`,
  `probed_raised`, `raised_run`. Refused: at the same instant a TOS 1 send
  and its Fragmentation Needed add a second row for the destination
  (`crowded_run`, `crowded_paths`: the probe row unchanged, clock unchanged);
  `crowded_not_succeeds`, `crowded_refused` (the refusal is the only admitted
  step; it comes from the TOS 1 row alone, since at `probed` the same
  confirmation holds).
- **88064ec536, round-16 leftover.** `IpRustRun.run_max_sizes`: from `run`'s
  end state the translated `step` on `MaxSizes4 192.0.2.1 8.8.8.8 0`,
  through `CallStep.of_max_sizes4`, the spec's `maxSizes` (`Sizes 1480
  1480`, `sizes_host`), then `take_received` handing it up as the spec head;
  one `CallRun` from `new`.
- **b54368c0a6, round-16 leftover (Astra IP-H1, "check both fragmentations
  through admission").** Spec-only `IpBudgetRuns.lean` under `budget2330`
  (`RfcExamples.config` at `stateBudget = 2330`, `budget2330_valid`):
  `whole_run` (a whole 576-octet TCP datagram delivered; `whole_storage`: the
  state charges exactly `datagramBudget = 2330`), `split_run` (552 + 4 data
  octets: `held_slot`, then `Receive4.finish` with `two_complete`,
  `two_reassembles`; `split_delivered`). Every step is `Admitted.accept`.
- **e0bd1178e2, Rust fix found while starting `advise`.** `gateway_failed`
  reserved upper-queue rows and storage for a `RouteChanged` notice per
  route through `g` even with no replacement gateway, when no route moves
  and nothing is queued. The spec admits `adviseNegative` there (`Rerouted`
  leaves the entry), so with a full upper queue the engine refused advice the
  spec admits, and `advise_refines` could not have been proved two-sided.
  Now the replacement is chosen first (`others_failed`: every default other
  than `g` failed, i.e. all failed once `g` is marked) and routes are charged
  only when it exists. Test `negative_advice_with_one_gateway_needs_no_queue_room`.
  Translation regenerated (`engine_Ip_all_failed_loop` became
  `engine_Ip_others_failed_loop`); nothing proved read it.

## Fable check of round 16: verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | `early_not_succeeds`/`early_refused` at an unreachable state (probe sent in the future) | Confirmed, fixed (63fac7da3f) as Fable proposed, the stronger form: the refusal state `crowded` is reached from `start` by `Admitted` steps, with a second IPv4 row (same destination, TOS 1, error at 300000) making `ProbeAllowed` fail at 300000; `crowded_refused` is the same iff. The clock stays at 300000 rather than 300002 (the TOS 1 send and its Too Big need no tick); the refusal still comes only from row 2, since at `probed` (same clock, row 1 identical) the confirmation holds. |
| 2 | `probed_succeeds`/`probed_admitted` on a hand-built state; `ProbeSendable` unwitnessed | Confirmed, fixed (63fac7da3f): `probed_run` is the run Fable named (Too Big at 0, tick to 300000, `probe4` for 1500), `waited_sendable` witnesses `ProbeSendable`, frames left in `transmitted` are part of the stated states. Still open (unchanged): the engine-side taken run, which needs Rust `probe4` (next step 3) and `probe_refines` (step 7). |

## Astra review findings: round 17

Re-read `reviews-62b/findings/rebuild-engine-ip.md` (last changed 14:56):
no section newer than the hourly review 20261118-1441, whose findings have
verdicts below. No new verdicts.

## Round 16: what changed

- **9ed96ed554, Fable round-15 findings 1 and 3.** `IpRustRun.run_probe_refused`:
  `run` plus one `.step (.ProbeSucceeded 192.0.2.1 198.51.100.7 0 1400)`
  call, taken through `CallStep.of_probe_succeeded` as the spec's
  `probeSucceededRefused` (no Path MTU entry, so no pending probe), with
  `received` grown by `RefusedSetting 1400` and the whole a `CallRun` from
  `new` (helpers `CallRun.config`, `no_paths_not_succeeded`,
  `admitted_probe_refused`). Spec-only `IpSatisfiable.ProbeRuns`: a path at
  1400 after a Too Big at 0, a probe for 1500 sent at 300000;
  `probed_succeeds`, `probed_admitted` and `probed_raised` (mtu 1500,
  lastIncrease 300000, probeMtu none, one `PathMtuChanged`) at 300000;
  `early_not_succeeds` and `early_refused` (the refusal is the only admitted
  step) at 299999, inside the five-minute window on a non-empty table.
- **f951b49ec5, Fable 5 floor (budget half) and Astra IP-H1 (1441).** Spec:
  `datagramBudget` = 2 * (1 + 4 + 4 + 4 + 576 + 576) = 2330,
  `Config.Valid.budget : datagramBudget ≤ stateBudget` (RFC 791 3.2, RFC
  1122 3.3.2), `storage_deliver` (a delivery costs `2 * (1 + storage)`:
  upper queue and outstanding deliveries), `deliver_576_storage` (a
  delivery of at most 576 octets with an invoking datagram of at most 576
  fits from an empty engine), `slot_576_storage` (a reassembly in progress:
  at most 70 rows, 556 data octets, a 60-octet first header and a 576-octet
  invoking first fragment, costs less). Rust: `config::MIN_STATE_BUDGET`,
  checked in `config::valid`; `Checks`, `valid_checks`, `checks_valid`,
  `host_checks` re-proved; translation regenerated. Test
  `the_least_budget_holds_a_576_octet_datagram` (2329 refused; at 2330 a
  whole 576-octet UDP datagram and its 8+548 and 552+4 fragmentations are
  each delivered within the budget).
- **d38d8bd861, 377cc2858c, `maxSizes` two-sided** (new `IpRustSizes.lean`).
  IPv4: `local4_spec`, `mask4_spec`, `same_net4_spec`, `broadcast_to4_spec`,
  `connected4_spec`, `limit4_spec`, `known_mtu_spec` (`Machine.knownMtu`;
  reusable by every send), `emtu_s4_spec`, `sizes4_spec`. IPv6:
  `beNat_natBytes_prefix`, `be128_a16`, `inPrefix_shift`,
  `on_link6_loop_spec`, `on_link_to6_spec`, `emtu_s6_spec`,
  `max_message6_spec`, `sizes6_spec`. Steps: `maxSizes_none`,
  `sizes_refines`, `max_sizes4_refines`, `max_sizes6_refines`
  (`UpperStep`), `step_max_sizes4/6`, `CallStep.of_max_sizes4/6`.
  `emtu_s4_spec`, `emtu_s6_spec` and `known_mtu_spec` are the EMTU_S leaves
  `send_refines` needs. No witness run takes `MaxSizes` yet (open below).

## Fable check of round 15: verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | `probe_succeeded_refines` taken branch met by no reachable state | Confirmed (no Rust sets `probe_mtu`; `send::probe` is a stub). Part fixed (9ed96ed554): the spec-level witness Fable named, `IpSatisfiable.ProbeRuns` (`ProbeSucceeded` holds for a concrete state, `Admitted` reaches the raised row). Open: the engine-side taken run (a `CallRun` from `new` with `probe` taken, the clock past the interval, then `probeSucceeded` through `CallStep.of_probe_succeeded`, ending with the raised `mtu`, `lastIncrease = some now`, `probeMtu = none`) needs the Rust `probe4`/`probe6` (next step 3, fork A) and `probe_refines` (next step 7). |
| 2 | `Rel.pathTimes`/`pathFamily` witnessed only on the empty table | Confirmed. Spec side of the non-empty table now witnessed (`ProbeRuns.early_refused`: a non-empty table where `ProbeAllowed` fails inside the five-minute window and the refusal is the only step). Open, engine side: the Packet Too Big step (`receivedPmtu`/`putPath` in `packet4_refines`, next step 5) must conclude `Rel` with `pathFamily` and `pathTimes` for the inserted row; then a `CallRun` from `new` with a Too Big and a `probeSucceeded` refused inside the window. |
| 3 | No run contains a `probeSucceeded` call | Confirmed, fixed (9ed96ed554): `run_probe_refused`. |

## Astra hourly review 20261118-1441: verdicts

| Finding | Verdict |
|---|---|
| IP-H1 budget floor from 70 short fragments understates the peak | Confirmed. The invoking packet dominates: a whole 576-octet datagram's delivery keeps the 576-octet invoking datagram twice, 2330 in all; a reassembly in progress keeps at most 1271. Fixed (f951b49ec5) with `datagramBudget = 2330`, the two bound theorems and the Rust test of a whole datagram, an 8+548 and a 552+4 fragmentation at exactly the floor. Spec runs through admission done in round 17 (b54368c0a6, `IpBudgetRuns`: whole and 552+4). |
| CROSS-H1 (HTTP/3 room shape for MPTCP) | Not for this lane. |

## Round 15: what changed

- **6d632149be, `Rel.pathTimes`** (`TimesBelow`: every last-error,
  last-increase and last-probe time of a Path MTU row is below 2^62). The
  engine reads each from its clock; `blocks_probe` adds 300000, 60000 and
  the probe interval to them in 64 bits, which needs the bound. `new_related`
  proves it (no paths), the six existing step constructions carry it,
  `raise_rel` proves it for the rows it writes (the increase time is `now`,
  `Rel.clock`). Every future step that writes a path time (Packet Too Big:
  `lastError := now`; `probe`: `lastProbe := now`) must prove it, as for
  `pathFamily`. Leaves: `Unblocked` (`ProbeAllowed`'s clause for one entry,
  `probeAllowed_iff` is `Iff.rfl`), `clearOn`, `blocked`/`blocked_iff`,
  `blocks_probe_spec`, `probe_allowed_loop_spec`, `probe_allowed_spec`.
- **baed185a22.** `no_mixed_path`, `probe_confirms_spec` (`probe_confirms`
  is `ProbeSucceeded` of the related state), `rows_set_spec`,
  `path_at_spec`, `raised`/`raise`/`path_raised`, `raise_paths_loop_spec`,
  `raise_paths_spec`.
- **315a139e88, `probeSucceeded` two-sided.** `probe_succeeded_refines`
  (`UpperStep`): confirmed and the notice fits gives
  `Transition.probeSucceeded` to `m.probeSucceeded ..` with `Rel` after
  (`probeSucceeded_eq`: the spec step is the notice, then the raised
  table; `raise_rel`, `raise_fits`); a refusal fits gives
  `probeSucceededRefused`; otherwise the engine is unchanged and
  `probeSucceeded_none` shows no step is admitted. `step_probe_succeeded`,
  `CallStep.of_probe_succeeded`. Witness: none yet for the taken
  confirmation (Fable round-14 finding 2 below).

## Fable check of round 14: verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | `release_issued` (and `CallStep.of_release`, `of_take_transmitted`, the `Deliver` case of `of_take_received`) assume `HandleIssued`/taken results no exhibited state meets | Confirmed (no theorem concludes `HandleIssued` for a `Deliver`; the run takes no packet). Open, a witness finding: it needs `packet4_refines` (next step 5) concluding `HandleIssued s' (.Deliver d h)`, then witness run (b): a `CallRun` from `new` with a UDP packet, `take_received` giving `some (.Deliver d h)`, `release h = ok (true, _)`, `release h = ok (false, _)`, `release_issued` instantiated in both branches. |
| 2 | `Rel.pathFamily` witnessed only on the empty table; `probe_pending_spec` only where both sides are false | Confirmed. Part fixed (315a139e88): `raise_rel` proves `pathFamily` (and the new `pathTimes`) for every row it writes, from the rows before, with no hypothesis on the written row. Open: the Packet Too Big step (`receivedPmtu`/`putPath`, inside `packet4_refines`, step 5) must prove both for the row it inserts. The witness state with a pending-probe row cannot be reached today: `send::probe` is a stub that refuses, and no Rust path sets `probe_mtu` (`grep probe_mtu src`: only `None`). It is reached once fork A writes `probe4`/`probe6` (step 3 below) and `probe_refines` (step 7) concludes the pending row; then a `CallRun` from `new` with `probe` then `probeSucceeded` taken, through `CallStep.of_probe_succeeded`. |

## Astra review findings: round 15

Re-read `reviews-62b/findings/rebuild-engine-ip.md` (last changed 13:56):
no section is newer than the hourly review 20261118-1318, whose findings
all have verdicts below. No new verdicts. (Round 16 found the 1441 section;
its verdicts are above.)

## Round 14: what changed

- **9d68899d0a, Fable round-13 finding 2** (new `IpRustIds.lean`).
  `fresh_id_spec`: under `Rel`, with 32 octets left in the 2^64-block
  keystream (decision-1 machine limit), `send.Ip.fresh_id inst s src dst
  proto = ok o` with `o.map (id, n) = idChoice .chacha20 (view s.ids)
  (IdTaken m req)` for any `req` with those source, destination and
  protocol. Leaves: `fifo_get_spec`, `idTaken_eq`/`id_taken_loop_spec`,
  `bit_spec`/`bitAt`/`taken_ids_loop_spec` (the 65536-bit map is exactly the
  live IDs of the tuple), `draw_spec`/`draw16_spec`, `redraw_loop_spec`
  (`drawFrom`), `first_free_after_loop_spec` (`freeAfter`). For the send
  proofs: `fresh_id_drawn` (a non-atomic datagram carrying the chosen ID
  meets `IdDrawn .chacha20 (view s.ids) m req pkt draws`), `fresh_id_none`
  (none only when all 65536 are live), `skip_ids_spec` (stream after is
  `(view s.ids).skip (4 * draws)`, `Inv` kept).
- **9d68899d0a, Fable round-13 finding 1.** `IpRustRun.lean` header no
  longer claims `release_issued` is exercised; it states that
  `HandleIssued`, `CallStep.of_release`, `of_take_transmitted` and the
  `Deliver` case of `of_take_received` have no witness until step 5.
- **Step 1, `probeSucceeded` begun** (`IpRustProbe.lean`). `Rel.pathFamily`
  (every Path MTU entry's two addresses have one length): the Rust
  `path_on` refuses an entry whose source family differs from the
  destination's, the spec's `PathMtu.on` does not, so without it a mixed
  entry would make the Rust refuse a confirmation the spec admits.
  `new_related` proves it (no paths); the six existing step constructions
  carry it (paths unchanged). Every future step that writes a path must
  prove it. `path_on_spec`, `paths_family`, `probe_pending_loop_spec`,
  `probe_pending_spec` (the pending-probe conjunct of `ProbeSucceeded`).

## Fable check of round 13: verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | Witness run never holds a delivery; `HandleIssued` unmet | Confirmed. Header fixed (9d68899d0a) as Fable asked for the interim. Open at step 5: `packet4_refines` concluding `HandleIssued`, then witness (b) on `host`: one UDP packet through `step`, `HandleIssued s0 (.Deliver d h)`, a `CallRun` from `s0` with at least one call, `release = ok (true, _)` through `release_issued`, and a second release refused with its `ForgetsDelivery`. |
| 2 | `seedless_fails`, `modelWeight_le`, `idChoice_model` say nothing about the translated engine | Confirmed, fixed (9d68899d0a): `fresh_id_spec` relates `send.Ip.fresh_id` to `idChoice` under `Rel`; `fresh_id_drawn`, `fresh_id_none`, `skip_ids_spec` give the send step theorem its `IdDrawn` conclusion and the stream after. The send step theorem itself (step 6) must still conclude `IdDrawn` for the datagram sent, through `fresh_id_drawn`. |
| 2, lesser | `seedless_fails` only at `Stream.new seed` | Confirmed, open, with a reason in `IpIdentification.lean`: at a later position the statement needs the ChaCha20 keystream to depend on the key at every block counter, a property of the cipher no finite kernel computation checks. Not weakened; the header now says where it applies. |

## Astra review findings: round 14

Re-read `reviews-62b/findings/rebuild-engine-ip.md`: no section is newer than
the hourly review 20261118-1318, and every finding there has a verdict
below. No new verdicts.

## Round 13: what changed

- **bfb325d898, Fable round-12 finding 1.** Dispatch lemmas
  `step_release`, `step_set_ttl`, `step_set_hop_limit`, `step_source_for4`,
  `step_source_for6` (`engine.Ip.step` runs its message's entry point, by
  `rfl`); `Call.next_step`; constructors `CallStep.of_upper`,
  `CallStep.of_take_received` (with the spec head and `HandleFresh`),
  `CallStep.of_take_transmitted` (with the head), `CallStep.of_release`
  (position `k`, the delivery `e` in the handle's row, the spec's
  `forgetDelivery k`, the handle names nothing after) in `IpRustStep.lean`.
  `IpRustRun.run` now also concludes `CallRun Slice.val sliceBuffer s start0
  s7 m3` from the constructor through its seven calls (`run_settings` and
  `source_then_take` expose the `HandlesStep`s they proved), so
  `release_issued`'s run hypothesis is met by a run that is not `refl`.
  Witness (b) still needs `packet4_refines` (step 5 below).
- **cedf0c8446, Fable round-12 findings 2 and 3** (`IpIdentification.lean`).
  The choice is `choiceOf` over a draw function; `idChoice G ids =
  choiceOf (idDraw G ids)`. Finding 3: `idDraw_seeds` (the RFC 8439 zero
  seed and `oneSeed` draw different first IDs, `decide +kernel`) and
  `seedless_fails` (for a tuple with no live ID, any non-atomic datagram
  fails `IdDrawn` for some seed: a counter, or any seedless rule, fails it).
  Finding 2: `IdealIdStream` deleted. `idChoice_model` (the engine's choice
  is the model's at its first eight draws; `choiceOf_congr`),
  `modelWeight` (draw sequences, over all 65536^8, whose choice is `id`),
  `modelWeight_le`: at most `8 * 65536^7 + t^8` (`t` live IDs of the tuple),
  a guessing chance of at most 8/65536 + (t/65536)^8 in the ideal model.
  `idSpace` is an irreducible 65536: `Finset` over `Fin 8 → Fin 65536`
  with the literal hits the recursion limit (even `Finset.mem_univ`).
- **245972afd7, Astra IP-H2 and IP-H3.** Test
  `a_refused_send_leaves_the_identification_stream` (refused send, drain,
  retry gives the ID a same-seed run without the refusal sends).
  `refuse_first` checks the upper queue before `request_of`.
- **4001df2e9e, step 1 groundwork.** `IpRustRoutes.lean`: `rows_get_spec`,
  `same_spec`, `is_v6_spec`, `route_on_spec`, `route_loop_spec`,
  `route_spec` (under `Rel`, `engine.Ip.route` is `m.route`). `advise`,
  `link_failure` and `next_hop` read it.

## Fable check of round 12: verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | `CallStep` never constructed; `CallRun` only `refl` | Confirmed, fixed (bfb325d898) as asked: dispatch lemmas, `CallStep.of_upper/of_take_received/of_take_transmitted/of_release`, `run` as a `CallRun` from `new`. Still open: `HandleIssued` from `packet4_refines` and witness run (b) (next step 5). |
| 2 | `IdealIdStream` says nothing about the engine | Confirmed, fixed (cedf0c8446): deleted; replaced by `modelWeight` computed from the engine's choice function, `idChoice_model`, and the bound `modelWeight_le`. |
| 3 | "a counter fails it" not proved | Confirmed, fixed (cedf0c8446): `idDraw_seeds`, `seedless_fails`. |
| 4 | `IdDrawn` not tied to the Rust; stream position free | Confirmed, open: next step 6 (`send_refines`, `emit_icmp_refines` conclude `IdDrawn .chacha20 (view s.ids) ..` and `view s'.ids = (view s.ids).skip (4 * draws)`; refusal for want of an ID concludes `idChoice .. = none` for `idChoice_none`). |

## Astra hourly review 20261118-1318: verdicts

| Finding | Verdict |
|---|---|
| IP-H1 allocator in `Machine`/`FreshId`; separate refinement; exhaustion vs full table | Confirmed as a design rule; already the design since dd4cfce0cc: `Machine` and `FreshId` unchanged, the allocator is the engine-spec `IdDrawn`/`idChoice`, `idDrawn_fresh` (choice meets `FreshId`), `idChoice_none` (none only when all 65536 are live for the tuple). The Rust never refuses an ID for a full history table: `fresh_id` reads only live rows; table room is the separate `fits` check. The bias of the upward search after eight collisions is now bounded (`modelWeight_le`, the `(t/65536)^8` term). Open: the Rust link (Fable round-12 finding 4, step 6). |
| IP-H2 a consuming allocator would break the refusal equality | Confirmed as a risk; already avoided (a636f96342: `fresh_id` reads a clone, `skip_ids` only at the commit points). Test added (245972afd7). |
| IP-H3 `refuse_first` builds the request before the queue check | Confirmed, fixed in part (245972afd7): the queue check comes first. The fits-before-materialize half (charge from `8 + payload` before `request_of`) is not done; it is a speed change on a refusal path and waits until `emit_icmp_refines` (step 6) so it is proved once. |
| CROSS-H1 coverage as a premise of the exported reachable-state predicate | Confirmed as a rule for step 8; IP has no coverage premise anywhere yet. `Supports`/input domain under decision 1 only. |
| CROSS-H2 prove one observation through a state-changing step early | Already met: `take_received_refines`/`CallStep.of_take_received` give the head and the new queue for a non-empty queue in `run` (refusal and both source answers). |

## Round 12: what changed

- **edd97fde87, Fable round-11 finding 2.** `HandlesRun` is gone. A run is
  now `CallRun` (View): a chain of engine calls (`Call`: `step message`,
  `takeReceived`, `takeTransmitted`, `emitIcmp`; `Call.next` runs the
  translated entry point), each a `CallStep` with `Rel` before and after, an
  `Admitted` spec step for some message, the configuration kept, and
  `HandlesStep`. A refused call leaves the engine as it was, so it is not
  listed. `HandlesStep` gains `ChainStep`: the delivery chain keeps its rows
  and appends, or loses exactly one row; kept rows keep their items
  (`remove_chain` now states the rows after a removal). `release_issued`
  takes `CallRun s0 m0 s m`; refused, it states `∀ row, ¬ Names s handle
  row` again and gives the call `a → b` that emptied the row, with
  `CallStep.forgets`: its spec step forgot an outstanding delivery equal to
  `delivery bytes d` (`IpSpec.ForgetsDelivery`: position `j`,
  `ma.delivered[j]? = some (delivery bytes d)`, `mb.delivered =
  ma.delivered.eraseIdx j`, and the message is `.releaseDelivery` of it with
  `mb = ma.forgetDelivery j`, or `portUnreachable4/6` with its packet and
  drain). New spec file `IpDelivered.lean`: `admitted_delivered` (every
  admitted step appends to `delivered` or forgets one entry by release or
  Port Unreachable), `admitted_erases`, `eraseIdx_same`.
- **e74565bc95, Fable round-11 finding 5.** `zero_gateway_queued`: a run
  from `start RfcExamples.config 0` (one `Transition.packet4` on
  `zeroGatewayRequest`: whole, `Dispatch4.icmp`, `IcmpAction.echo4`) to a
  state whose ICMP head is IPv4 to 0.0.0.0. `invalid_icmp4_route_encoded`:
  the old all-states form, kept beside the run form.
  `ready_head_encoding`/`ready_no_route_refused` over any `IcmpReady` state
  (the run forms follow). `Rel.icmpReady` (`IpRustEncode.lean`, with
  `BufferLaws`): every related spec state is `IcmpReady`, so
  `emit_icmp_refines` can use `ready_no_route_refused` from `Rel`.
- **dd4cfce0cc, IP-D2 spec half.** New engine-spec file
  `IpIdentification.lean`: `idDraw` (low 16 bits of the `k`-th
  `random_u32`), `IdTaken` (negation of `FreshId`), `idChoice` (first free of
  eight draws, else first free after the eighth; the Rust `fresh_id`),
  `IdDrawn` (atomic: ID 0 and no draws; else `idChoice = some (id, draws)`),
  `idDrawn_fresh` (keeps RFC 6864 4.3), `idChoice_none` (none only when all
  65536 are live: true exhaustion), `idDrawn_unique` (the ID is a function
  of the stream, so a counter fails it), `IdealIdStream` (named observer
  assumption, DNS `IdealEntropy` shape). `Rel.ids`: `EntropyProofs.Inv
  chacha20 () s.ids` and the stream's seed is `seedOf s.config.id_seed`.
  Design change from the round-11 plan: `Machine` gains no stream and the
  transitions are unchanged. The owner rule states a SHOULD apart from the
  RFC MUST; putting the stream in `Machine` would also have changed the
  successor of `send4`, which the end-to-end lane's proofs name. So
  `send_refines` (step 7) concludes `IpSpec.IdDrawn chacha20 (view s.ids)
  m req bytes draws` and `s'.ids` is `s.ids` advanced by `4 * draws` bytes.

## Fable check of round 11: verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | `release_issued` hypotheses met by no proved run | Confirmed, open: step 6 (`packet4_refines` concluding `HandleIssued s' (.Deliver d h)`), then witness run (b): UDP packet in, `take_received` gives `Deliver d h`, `release h` true, `release h` false with the call of the run that released it. |
| 2 | Refused branch dropped `∀ row, ¬ Names`; `∃ a b` engine-only | Confirmed, fixed (edd97fde87) as asked: conjunct restored; `CallRun` of engine calls with `Rel` and `Admitted`; the emptying call's spec step is `ForgetsDelivery` (release or Port Unreachable of an entry equal to `d`'s view). |
| 3 | `run` sends nothing, reads no packet | Confirmed, open: step 6 and step 7 (`emit_icmp_refines`), then witness run (a): Echo Request in, `emit_icmp`, `take_transmitted` with the frame's octets against the spec's. |
| 4 | `waiting_in`/`echo4_refused` hand-built, not reached | Confirmed, open: `echo4_refused` is to be restated over a state reached by a packet step that queued the Echo Reply with no route, through `emit_icmp_refines` (step 7). The spec half it needs (`ready_no_route_refused`, `Rel.icmpReady`) is done. |
| 5 | Narrowed quantifier; no reachable 0.0.0.0 head; `Rel` lacks `IcmpReady` | Confirmed, fixed (e74565bc95): old all-states form kept (`invalid_icmp4_route_encoded`), `zero_gateway_queued`, `Rel.icmpReady`. |

## Round 11: what changed

- **d4e170b67f, Fable round-10 findings 1 to 5** (verdicts below).
  - `HandlesStep s s'` (View): `HandlesKept s s'` and, for every handle
    whatever its serial, a row it names before it names after or the step
    emptied it (`items[row] = some none`). `UpperStep`, `LowerStep`,
    `emit_spec`, `emit_refused` and `release_refines` conclude it.
    `HandlesRun` (refl/step) composes handle steps; `HandlesRun.kept`,
    `.trans`, `.single`, `.emptied`.
  - `Rel.issued`: every row of the delivery chain carries a serial below
    `next_serial` (`new_related`: empty chain; release: `rows_after_remove`).
  - `release_issued` takes `HandlesRun s0 s`; refused, it gives the step
    `a → b` of the run that emptied the handle's row while the handle named
    it and it held `d` (no restated premise).
  - `IpRustRun.run` is one chain: `new`, `set_ttl 7`, `set_ttl 0`,
    `take_received`, `source_for4`, `take_received`, `source_for6`,
    `take_received`, with every `Admitted` step, `m3 = { start0 with ttl := 7 }`
    and `s3.config = host` (`set_option maxHeartbeats 400000` for the
    statement's size). `waiting_in`: closed messages of each queued kind
    (v4 0, 3/4, 3/3, 11, 12; v6 1, 3, 4, 129) meet `OutgoingIn`.
    `echo4_refused`: `request_of` on the Echo Reply hands up
    `(outgoing echo4).request [0, 0, 233, 196, 18, 52, 0, 1, 1, 2, 3, 4]`,
    pinned by `icmpEncoded_unique`.
  - New spec file `IpIcmpEncodable.lean` (imports only `IpEngineSpec`):
    `encoded_of_octets`, `echoReply_encodable`, `errorMessage_encodable`
    (for `Report.Coded`: IPv6, or code below 256); `IcmpReady` (every
    waiting message `Queued` and encodable, every waiting report coded),
    kept by every `Transition` (`transition_ready`, through `Grows` for the
    receive relations and `icmpDrain_ready`); `reachable_encodable`,
    `reachable_queued`; `icmpEncoded_unique` for `Queued` kinds (the type,
    code, second word and data are fixed by the message and the reserved
    octets, the checksum by the rest); `reachable_head_encoding`,
    `no_route_refused`. `IpEchoEncoded.invalid_icmp4_route_refused` takes a
    run from `start` in place of `encoded` and concludes the payload exists,
    is an encoding, and is the only one.
- **a636f96342, IP-D2 Rust half.** `Config::id_seed: [u8; 32]`; `Ip.ids :
  Stream` (core ChaCha20) replaces `next_id4`. `fresh_id(source,
  destination, protocol) -> Option<(u16, u32)>` reads a clone of the
  stream: one draw, checked against `recent` (same tuple, `expires > now`,
  exactly `FreshId`); on a hit it builds the tuple's 65536-bit map
  (`taken_ids`), draws up to 8 in all (`redraw`), then takes the first free
  value after the last draw (`first_free_after`). None only when all 65536
  are live for the tuple. The stream advances (`skip_ids(draws)`) only at
  the commit point where the `Recent` row is pushed (`transmit`,
  `transmit_fragments`), so a refused send leaves the engine unchanged.
  Atomic datagrams carry ID 0 (RFC 6864 4.1): this replaces the two-fork
  design below; zero reveals nothing about the non-atomic stream (Astra
  IP-D2) and costs nothing. `Head.draws` carries the draw count to the
  commit. Cost: one O(H) scan per send; on a collision a second O(H) scan
  and at most 65536 bit probes. Tests `identifications_are_drawn_from_the_seed`,
  `the_last_free_identification_of_a_tuple_is_found` (H = 65536, 65535 IDs
  live for one tuple: the last one is found; another tuple still sends).
  Translation regenerated; `new_related` uses core's `with_generator_spec`
  and `chacha20_computes` (`import Entropy`).

## Fable check of round 10: verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | `HandlesKept` forward clause weakened; `Rel` has no serial invariant | Confirmed, fixed (d4e170b67f) as proposed: `HandlesStep` (per-step clause for all handles) in every step shape and `release_refines`; `Rel.issued`. |
| 2 | `run` quantifies `s3` apart from the calls | Confirmed, fixed (d4e170b67f): one chain with every call and `Admitted` step. Dropped `s.config = host` at the first state (the statement timed out at 200000 heartbeats with it; `s3.config = host` stays). |
| 3 | Witness never shows `OutgoingIn` on a non-empty list | Confirmed. Interim fix (d4e170b67f): `waiting_in` (all eight kinds) and `echo4_refused` (literal payload). Open: the run with an echo request in, a non-empty ICMP queue under `Rel`, then `emit_icmp`; and a delivery, release taken, release refused. Both need step 6 (`packet4_refines`) and step 7 (`emit_icmp_refines`). |
| 4 | `HandleIssued` never concluded; refusal restates a premise | Restated conjunct: confirmed, fixed (d4e170b67f, refusal now names the emptying step). Unmet hypothesis: confirmed, open: `packet4_refines`/`packet6_refines` (steps 6 and 8) must conclude `HandleIssued s' (.Deliver d h)` and `HandlesStep`; witness run 1 then discharges `release_issued` both ways. |
| 5 | `emitIcmpNoRoute` premise `IcmpEncoded` not shown meetable; uniqueness | Confirmed, fixed (d4e170b67f): `reachable_encodable` over every run from `start`, `icmpEncoded_unique` for the kinds the engine queues, `invalid_icmp4_route_refused` restated. Uniqueness does not hold for every kind: IPv4 Source Quench, Timestamp (Reply) and Information Request/Reply carry octets `IcmpEncoded` leaves free (unused word, data after the fields); the engine queues none of them (`reachable_queued`). |

## Round 10: what changed

- **afcf57a15d, Fable round-9 findings 1 and 2.** `HandlesKept`'s forward
  clause is `h.serial < s.next_serial → Names s h row → Names s' h row ∨
  ∀ row', ¬ Names s' h row'`, which composes; `HandlesKept.trans` is back.
  New `HandleIssued s (.Deliver d h)`: `HandleFresh` and `Names s h
  h.row.val` (the state right after the step that queues the delivery).
  `HandlesKept.issued`: from issue, over any kept run, the handle names its
  row holding `d`, or names nothing. `release_refines`'s refusal side drops
  the conjunct that restated "names no row" (`names_none_rows` is gone).
  `release_issued`: for a handle issued with `d`, a taken release removes
  exactly `d`; a refusal means the handle that named `d`'s row at issue
  names nothing now. `HandleIssued` is not in `Rel` (Fable asked for
  `∃ row, Names` inside `HandleFresh`): a caller may release a queued
  delivery by a guessed handle before taking its `Deliver`, and `Rel` must
  survive that. So the step that queues a `Deliver` concludes `HandleIssued`.
- **08604e9b5e and d3dc2052f1, finding 3.** `OutgoingIn` no longer assumes
  `data = body`. It states `QueuedKind` (v4 0, 3, 11, 12; v6 1, 3, 4, 129),
  `RestOk` (reserved octets zero: v4 type 3 code 4 only the low 16 bits,
  other type 3 and type 11 all zero, type 12 the low 24 bits zero; v6 types
  1 and 3 zero), `isV6 source = isV6 destination`, and
  `8 + data ≤ maxDraft`. Spec: `emitIcmpNoRoute` takes `IcmpEncoded o
  payload` and refuses with `o.request payload`, the octets the sending
  transitions would send; `IcmpMessage.body` is gone. Rust: `icmp_header`
  (split out of `encode_icmp`); `request_of` builds header and data in a
  draft. New `IpRustEncode.lean`: `put16/32/128_spec` (`Put`),
  `pseudo_octets`, `icmp_header_ok`, `icmp_header_spec` (header ++ data is
  `IcmpEncoded` for the waiting message), `request_of_spec`. The package
  now requires `codecMeaning` (Internet checksum meaning). Test
  `an_unroutable_icmp_message_is_refused_with_its_encoding`.
- **ca676c12f7, finding 4.** `IpRustRun.run` (the settings run is now
  `run_settings`, which also states its end state) goes on: `source_for4`
  for 8.8.8.8 returns true, the spec admits `sourceFor`, and `take_received`
  hands up `Source (some (V4 192.0.2.1))`; then `source_for6` and
  `take_received` hand up `Source (some (V6 2001:db8::1))`. `Rel` at every
  state.

## Fable check of round 9: verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | `HandlesKept.trans` deleted; forward clause not transitive | Confirmed, fixed (afcf57a15d) as Fable proposed: transitive forward clause, `trans` restored. Release proves it from `names_kept_remove` (the emptied row is the handle's row) and `names_after_remove`. |
| 2 | `release_refines` refusal conjunct restates "names no row"; at-issue fact unstated | Confirmed. Restated conjunct dropped; `HandleIssued`, `HandlesKept.issued`, `release_issued` added (afcf57a15d). Deviation: the at-issue fact is a separate predicate, not part of `HandleFresh` in `Rel`, for the reason above. Open: the step that queues a `Deliver` (`packet4_refines`, `packet6_refines`, step 6) must conclude `HandleIssued s' (.Deliver d h)`. |
| 3 | `request_of_spec` assumes `data = body`; refusal fitted to the engine | Confirmed, fixed (08604e9b5e, d3dc2052f1): the equation is gone from `OutgoingIn`; the refusal carries the encoded message (`IcmpEncoded`), proved for the Rust by `icmp_header_spec`. Open: every step that queues an ICMP message (`report`/`error_action`, echo replies, `port_unreachable4/6`; steps 4, 5, 6) must prove the new `OutgoingIn` conjuncts. |
| 4 | Witness does not run `source_for4/6` | Confirmed, fixed (ca676c12f7). |

## Round 9: what changed (for reference)

- **c4a334bedd, Fable round-8 findings 1 and 3.** `HandlesKept` has the
  forward direction: a row a handle names before a step it still names
  after, unless the step emptied that row (`items[row] = some none`).
  `refl`, `of_same` and release (`names_kept_remove`, through `Removed`)
  prove it. `HandlesKept.trans` is removed: the forward clause holds per step
  and is not transitive across a row a later step reuses; nothing used it.
  `release_refines`'s refusal side also states that no outstanding delivery
  carries the handle (`names_none_rows`).
- **1843f5ef1f, IP-D1 and decision 2 (first half).** `Message.emitIcmp` has
  no arguments; the four sending transitions keep `IcmpEncoded`,
  `Emits4/6`/`Fragments4/6`, next hop, history and queue delta.
  `IcmpMessage.body` (spec): the octets after the 8-octet ICMP header as the
  message carries them. `emitIcmpNoRoute` refuses with
  `o.request o.message.body`. `OutgoingIn` says the Rust `data` is that body
  (true of every kind the engine queues: v4 0, 3, 11, 12; v6 1, 3, 4, 129);
  `request_of_spec` proves `request_of` is the spec's refused request.
  `specs/endtoend/Connections.lean:143`: `.emitIcmp _ _` became `.emitIcmp`
  (one token in the end-to-end lane's file, forced by the Message change).
- **6f3d721c81, Fable 5 floor (rows).** `Config.Valid.fragments` is
  `70 ≤ fragmentRows` (RFC 791 3.2, RFC 1122 3.3.2: a 576-octet datagram,
  556 octets in 8-octet fragments). Rust `config::MIN_FRAGMENT_ROWS = 70`.
  Witness host engine is `Ip 4 2 70 4`; tests and bench use `F = 128`.
- **f0e1020878, `sourceFor`.** `Rel.valid` (the configuration is valid;
  `new_related` takes it, `new_starts` supplies it). `IpRustQueries.lean`:
  `source_for4_refines`, `source_for6_refines` in the `UpperStep` shape.

## Fable check of round 8: verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | Handle statements met by a handle that names nothing | Confirmed. Part 1 fixed (c4a334bedd): forward direction in `HandlesKept`, proved by every step theorem. Part 2 open, a required conjunct of step 6: `packet4_refines` and `packet6_refines` must state that a queued `.Deliver d h` has `Names s' h h.row.val ∧ s'.delivered.items.val[h.row.val]? = some (some d)`. |
| 2 | Witness run takes no packet, sends nothing | Confirmed, open. Extend `run` with `packet4` delivering, `take_received` giving `.Deliver d h` with `Names`, `release h = ok (true, _)` (`m.delivered` from `[d]` to `[]`), then `release h = ok (false, _)`. Needs step 6 (`packet4_refines`). |
| 3 | `release_refines` refusal side says nothing about the spec | Confirmed, fixed (c4a334bedd): the `r = false` side states `∀ k row, (rowsOf ..)[k]? = some row → row ≠ handle.row.val ∨ serialOf s row ≠ handle.serial.val`. With finding 1 part 2, refusal means the handle's delivery was released. |
| risk | `deliver` refuses at `next_serial = u64::MAX`; `Rel` does not bound it | Open, step 6: `packet4_refines` takes `s.next_serial.val < 2^64 - 1` as the decision-1 run hypothesis (a 64-bit delivery count: about 584,000 years at 1M deliveries/s). Check that it hides no drop the spec forbids: past the limit the engine must refuse with state unchanged (decision 1), stated two-sided. |

## Round 8 (6a96621ae6): what changed (for reference)

- **Delivery handles** are `engine::Handle { row, serial }`. Each delivery
  takes `next_serial` (u64) and the engine counts on; `serials[row]` holds the
  serial of the row's delivery. The per-row u32 use count in `Links` (which
  wrapped to 0, so after 2^32 reuses of one row, about an hour at 1M
  deliveries/s on the LIFO free list, a stale handle named a new delivery)
  is gone. At `next_serial = u64::MAX` `deliver` refuses (machine limit,
  decision 1): the step theorems for `packet4/6` will take
  `s.next_serial < 2^64 - 1` as the run hypothesis.
- **`Rel.received`** has a fifth part: every output in the upper queue is
  `HandleFresh` (a `Deliver d h` has `h.serial < next_serial` and names only a
  row holding `d`). `Names s h row` and `serialOf` live in `IpRustView.lean`.
- **`HandlesKept s s'`** (View): the next serial does not decrease, and a
  handle with an earlier serial names after the step only a row it named
  before, holding the same item. `HandlesKept.refl/trans/of_same`, and
  `HandlesKept.names`: a handle handed up with `d` names `d` or nothing
  after any kept run. Every step theorem must conclude it.
- **`UpperStep`/`LowerStep`** moved to `IpRustView.lean` and include
  `HandlesKept`. `set_ttl_refines`, `set_hop_limit_refines`,
  `take_received_refines` and `take_transmitted_refines` conclude
  `UpperStep`; the drains also give the head and (`take_received`)
  `HandleFresh` of what they hand up. `release_refines` keeps its own shape:
  the released delivery is the item in the row the handle names, the spec
  forgets that item's view, handles are kept, and the handle names nothing
  after. `emit_spec` takes `HandleFresh s o` and concludes `HandlesKept`.
- **Witness `run`** (`IpRustRun.lean`): `new`, `set_ttl 7`, `set_ttl 0`
  (refusal queued; `m2.received = [.refusedSetting 0]` with `Rel`),
  `take_received` handing up that refusal as the spec head, `Rel` at each
  state.
- **`quoteMatches`** cuts the quote to `quoteRoom` before comparing (spec
  and `pmtu.rs` `QUOTE_ROOM4`); test with a 1020-octet quote.
- **`BufferLaws.fresh`** only for `n ≤ maxDraft` (40 + 65535).

## Fable check of round 7 (six findings): verdicts

| # | Finding | Verdict |
|---|---|---|
| 1 | Witness run does nothing | Fixed in part (6a96621ae6): run now queues a refusal and takes it, `Rel` on a non-empty upper queue. Open: runs 1 to 4 of the brief (delivery, frame, reassembly, history, congestion), each needing `packet4_refines`, `send_refines` or `tick_refines` (steps 3 to 5). |
| 2 | Header overstates coverage; `UpperStep`/`LowerStep` unused | Fixed (6a96621ae6): header names the five; four theorems are stated as `UpperStep`; both shapes carry `HandlesKept`. Every new step theorem uses them. |
| 3 | Delivery handle erased; stale handles | Confirmed (the u32 count wraps) and fixed (6a96621ae6): serial handles, `HandleFresh` in `Rel`, `HandlesKept`, take and release statements as above. |
| 4 | `stamps4_spec` one-sided | Confirmed, open. `stamps4` only decides whether to copy; the missing theorem is the stamped side: receive-side `stamp4` (writes the received header) equals `stampHeader4`, and send-side `put_options4_spec` equals `wireOptions4` (the WIP `IpRustPutOptions.lean`, moved out of the package in round 8 because the gate refuses a `.lean` file no target builds: it is in git at 532ecbc1a5 and in `engine-ip-scratch/wip/`; `loop1_spec` ends at `done`). Both are leaves of step 4 (`packet4_refines`) and step 5 (`send_refines`); prove them there. |
| 5 | Spec allows more silent drops (`Fits` premise; one row per table) | Confirmed, open. Plan: in `Config.Valid`, the RFC 791 / RFC 1122 3.3.2 floor (every host reassembles a 576-octet datagram: at least 70 fragment rows, ceil(556 / 8), one slot, and budget for it and its delivery), with `Checks`/`config::valid`/`checks_valid` and the witness host (F >= 70) changed together; plus `packet4_least` (step 4), which shows the engine drops only when nothing fits. No RFC floor exists for transmit rows. Round 9: rows half fixed (6f3d721c81, `70 ≤ fragmentRows`); budget half open (next item 2). |
| 6 | Path MTU history keeps 548/1232 octets and H rows | Quote length: confirmed and fixed (6a96621ae6), the quote is compared on the kept octets. IPv6 deep upper header: with the quote cut to 1232 like the history, a conforming quote (RFC 4443 2.4(c)) matches exactly as it did on main. Row count: rejected, a capacity choice of the engine spec (owner capacity rule); RFC 1191 / 8201 require no history. |

## Review findings (GPT-6.2-Astra, `reviews-62b/findings/rebuild-engine-ip.md`)

Re-read in round 13: the new section is the hourly review 20261118-1318 (verdicts above, under round 13); every other finding below already had a verdict.

| Finding | Verdict | Commit |
|---|---|---|
| IP-1 ICMP head blocks an exactly fitting successor | Confirmed, fixed | 14a8026df2 |
| IP-2 zero-row history charges discarded rows | Confirmed, fixed | 6d334c788d |
| IP-3 Identification exhaustion tested globally | Confirmed, fixed | 14a8026df2 |
| IP-4 settings theorems allow refuse-everything | Confirmed, fixed | 6d334c788d |
| IP-5 history keeps the whole backing buffer | Confirmed, fixed | f7a25bc90d |
| IP-D1 `emitIcmp` arguments; no-route payload free | Confirmed. Spec fixed: `emitIcmp` has no arguments (1843f5ef1f); the refusal's payload is the encoded message, `IcmpEncoded o payload`, proved for the Rust by `request_of_spec` (d3dc2052f1, Fable round-9 finding 3) | 1843f5ef1f, d3dc2052f1 |
| IP-D1 (rest) refusal implies no admissible choice; failed attempt keeps the message | Open: `emit_icmp_refines` (step 7). Its encoding leaf, `icmp_header_spec`, is proved (d3dc2052f1). | |
| IP-D2 Identification from a global counter; atomic path exposes `next_id4` | Confirmed. Rust fixed (a636f96342): seeded stream, per-tuple check, refusal only at true per-tuple exhaustion, retry draws again, resumption once a `Recent` row expires (`expires > now` test), atomic ID 0. Spec half fixed (dd4cfce0cc): `IdDrawn`, `IdealIdStream`, `idChoice_none`, `Rel.ids`. Open: `send_refines` concludes `IdDrawn` (step 7). | a636f96342, dd4cfce0cc |
| IP-S1 lift storage operations into `Rel` once (`insert_after`, `move_to_back`, multi-chain frame) | Confirmed as the order of next item 3. The reuse risk it names (a reused row must not answer an old serial) is closed by serial handles, `Rel.issued` and `HandlesStep`/`HandlesRun` (d4e170b67f). | |
| IP-S2 congestion completeness (`tick_least`, then `packet4_least`) before more option lemmas | Confirmed; it is next items 5 and 6. No option leaf was added this round. | |
| IP-S3 split IPv6 work at call boundaries; entropy before proving IPv4 emission | Confirmed. Entropy Rust done first (a636f96342) so no counter-based ID is proved. IPv6 fork A not started (no Agent tool). | |
| Speed review, cross-engine 1 to 5 | Process advice. 1: `UpperStep`/`LowerStep` are the shell; kept. 2: the `bind_ok` pattern is used as described (`release_refines`); no shared kit extracted yet. 3: the `Links` frame lemmas are next item 3. 4 and 5: no change needed now. | |
| IP-D3 IPv6 branches refused | Confirmed, open: step 4 (fork A). | |
| IP-D4 `BufferLaws.fresh` for every usize; spans; Jumbo bound | `fresh`: confirmed, fixed (6a96621ae6). Backing accounting: rejected for received buffers (see round 8). Jumbo bound: under decision 1, step 10. | |

## Spec inputs (19 `Message` constructors)

- Rust and a two-sided step theorem (11): `setTtl`, `setHopLimit`,
  `takeReceived`, `takeTransmitted`, `releaseDelivery`, `sourceFor`,
  `probeSucceeded` (round 15), `maxSizes` (round 16; the Rust messages
  `MaxSizes4` and `MaxSizes6`, so a spec `maxSizes` whose two addresses are
  of different families has no Rust message: a supported-domain item for
  step 8), `advise`, `linkFailure` (round 20), `redirect` (round 21; the
  Rust message carries `Address` values and an `Option<u8>` TOS, so a spec
  `redirect` with an address that is not 4 or 16 octets, or a TOS above
  255, has no Rust message: a supported-domain item for step 8).
- Rust only (8): `packet4`, `packet6` (IPv6 extension headers, fragments,
  Jumbo and Too Big with discovery refused), `tick`, `send`
  (IPv6 Jumbo and `sendFragments6` missing), `emitIcmp`
  (`emitIcmp6Fragments` missing), `probe` (stub: returns false),
  `portUnreachable4`, `portUnreachable6`.
- Neither: none.

Round 22 added none to the first list. In the order the round rules set
it went first to the Fable round-21 finding (a statement-level witness
gap, spec side fixed on reached states), then to item 2a, the IPv4 atomic
arm of `send_refines`: its next-hop leaf (`next_hop_spec`) and the
options writer `write_head` and `header_end4` both call
(`put_options4_spec`). `send_refines` itself needs the leaves still listed
under item 2a below.

Round 21 added `redirect` (next item 1 of round 20), after reshaping its
Rust so the end state is the only one the room check bounds.

Round 20 added `advise` and `linkFailure`: the Fable round-19 finding 1
(the taken half of `gateway_failed`, then both step theorems). Starting
`redirect` it found and fixed a Rust over-refusal (d168da9ca5) and proved
its leaves; `redirect_refines` itself is next.

Round 19 added none to the first list: it went, in the order the round
rules set, to the three Fable round-18 findings. Finding 2 is fixed
(`replacement_spec`). Finding 3's spec side is fixed
(`linkFailureCurrent_admitted`, `linkFailureStale_admitted`), and so is
its engine refusal half (`gateway_failed_refused`, through
`failedOver_cost`), which needed a Rust overflow fix in `gateway_failed`.
The writing leaves are proved up to `unfail_rel`. The taken half
(`reroute_spec`) is next, then `advise_refines` and `link_failure_refines`
(item 2 below). Finding 1 (the witness) waits on the taken half.

Round 18 added none to the first list: it went, in the order the round
rules set, to the three Fable round-17 findings. Findings 1 and 2 are fixed.
Finding 3 (`advise_refines` two-sided) needed the spec cost lemma and three
corrections first (`Rel.routeFamily` with the Redirect family check,
`Rel.oneFailed`, `clear_probes` as `Route.on`), then the read-only leaves.
The writing leaves and the theorem are next.

Round 17 added none to the first list: it went, in the order the round rules
set, to the two Fable round-16 witness findings (both fixed with runs from
`start`), then the two round-16 leftovers (a `MaxSizes4` run and the
576-octet budget runs), then `advise`, where it found and fixed a Rust
over-refusal in `gateway_failed` that would have made the two-sided
`advise_refines` false; the proof itself is next.

Rounds 10 to 14 added none to the first list. Round 15 added
`probeSucceeded`, round 16 `maxSizes`. Round 14 went, in the order
the round rules set, to the two Fable round-13 statement findings (the
`fresh_id` refinement for finding 2 and the header for finding 1), then to
the start of `probeSucceeded` (`Rel.pathFamily`, `path_on_spec`,
`probe_pending_spec`). Round 13 went, in the order
the round rules set, to the four Fable round-12 statement findings (1 to 3
fixed, 4 open at step 6), the Astra hourly findings IP-H1 to IP-H3, and
then the route lookup (`route_spec`) that `advise`, `linkFailure` and every
next hop wait for. Round 12 went to the Fable
round-11 statement findings 2 and 5 (a run of engine calls with spec steps,
a spec theorem on how deliveries leave, a reachable 0.0.0.0 head,
`Rel.icmpReady`) and to the spec half of the Astra must-fix IP-D2, which
the round rules put before new step theorems.

## IP-D2 (decision 2, second half): done but for `send_refines`

What RFC 6864 and RFC 7739 ask: a non-atomic IPv4 datagram's ID is not
reused for its (source, destination, protocol) within one MDL (RFC 6864 4.3,
a MUST: the spec's `FreshId` and `remember`); IDs SHOULD be unpredictable
(RFC 7739 5; decision 2: the engine's choice, in the engine spec, a counter
must not satisfy it). Atomic datagrams may carry any ID (RFC 6864 4.1).
Rust: a636f96342. Spec: `IpIdentification.lean` (dd4cfce0cc), above. Rust
link: `IpRustIds.lean` (round 14, `fresh_id_spec`, `fresh_id_drawn`,
`fresh_id_none`, `skip_ids_spec`). What remains is in step 6: `send_refines`
(and `emit_icmp_refines` for `emitIcmp4Fragments`) conclude `IdDrawn
chacha20 (EntropyProofs.view s.ids) m req bytes draws` through
`fresh_id_drawn`, the stream after through `skip_ids_spec`, and the refusal
for want of an ID through `fresh_id_none`. Their hypothesis
`(view s.ids).pos + 32 ≤ keystreamLength` goes into the decision-1 input
domain (step 8).

## Next, in order

1. Done in round 21: `redirect_refines` (round-20 item 2i), with the Rust
   reshaped (one move loop, the mark first). Round 20 did 2d to 2g
   (`gateway_failed_taken`, `advise_refines`, `link_failure_refines`).
2. **Next: the advise/link-failure witness (Fable round-19 finding 2,
   Astra 1709 IP-H1).** A route cache entry comes only from a send
   (`NextHop.default`); a Redirect cannot add the first one
   (`redirect_refines`' `named = 0` arm is `redirectBad`). So:
   a. The IPv4 atomic arm of `send_refines`, proved generally (not only the
      one concrete call): a DF-set datagram carries ID 0 (RFC 6864 4.1), so
      no allocator (`src/send.rs:429-438`); `sendable4` against
      `Sendable4`; `next_hop` with no entry and a default gives
      `NextHop.default` and pushes the route row (`src/send.rs:596`);
      `write_head` against `Emits4` (leaves in `IpRustStamp`,
      `IpRustOptions`, `IpRustSizes.emtu_s4_spec`, `known_mtu_spec`);
      `transmit` (frame queued, `sent` row). `Rel` after must prove
      `routeFamily` and `oneRoute` for the pushed row, and `HandlesStep`
      (deliveries untouched). The refusal side (`Sendable4` fails, or the
      result does not fit) as `send_refines` states it, so this is the
      first part of item 7, not a separate statement.
      Done in round 22: `next_hop_spec` (`IpRustNextHop.lean`; every
      `NextHop.default` choice is a gateway of the family, so the added
      row's storage `1 + 4 + 4` is the same whichever usable default is
      chosen, which the refusal side needs) and `put_options4_spec`
      (`IpRustPutOptions.lean`, accept side). Left, in order:
      (1) `put_options4` on options that do not frame or break a sender
      rule: the Rust and `wireOptions4` agree up to the first framing
      fault, so `sendable_options4` refuses exactly when `SendOptions4`
      fails (the Rust stops the walk at a bad length, `stampArea` goes on;
      only octets after the fault can differ);
      (2) `header_end4_spec` (`sendable_options4`, `strict_route4` against
      `SendOptions4` and the 137 rule; `IpRustOptions` has the fault
      walk) and `sendable4_spec` (`= decide (Sendable4 ..)` under `Rel`,
      with `emtu_s4_spec` and `next_hop_spec`'s `Routable`);
      (3) `write_head_spec` (IPv4: `Emits4` of the head and body for the
      request, through `put_options4_spec`, `put16`/`put32`, the checksum);
      (4) `transmit_spec` for `icmp = none`, `freed = 0`, DF: the frame
      pushed, the route row pushed (`Rel.routeFamily`, `oneRoute` from
      `NextHop.default`'s `absent`), `record` (`sent_prefix`, `push_over`
      and the evicted charge against `keepNewest`), storage, the room check
      against `Fits` of the spec successor;
      (5) `send_refines` for V4 pairs with DF set, both sides.
   b. The witness, a `CallRun` from `new` on a host with two IPv4
      defaults: that send through default `g`; negative advice through
      `CallStep.of_advise` (taken: `m'.failed = [(false, g)]`, the route at
      the other default, one `routeChanged` in `received`,
      `failed_gateway` true, `marks` 1); then a refusal on a reached state
      that needs another notice: a second route through the other default
      (a second send), the upper queue filled with `RefusedSetting`
      outputs (`set_ttl 0` refused, as `IpRustRun.run` does) to `Q`, and
      negative advice for the other default refused with `gateway_failed`
      returning `(false, s)` and `adviseNegative_admitted` admitting
      nothing.
   c. Fable round-21 finding, engine side: extend the `CallRun` of 2b.
      After the send through default `g`, a `.step (.Redirect g d none
      g2)` through `CallStep.of_redirect` with `send.Ip.redirect = ok
      (true, s')`, the stated `m'` whose route has gateway `g2` and one
      `routeChanged` in `received`; then on a reached state with
      `received` full, `send.Ip.redirect = ok (false, s)` with
      `redirect_refines` giving `¬ ∃ m', Admitted ..`. The spec side is
      `IpRedirectRuns` (round 22).
3. Background: `redirect` and `advise` are done; the `Links` lemmas
   `insert_after` and `move_to_back` still owe `LinksOk`/`ChainHolds` and
   the rows after (as `remove_chain` does), so steps that touch the
   delivery chain can prove `ChainStep` (Astra IP-S1). Put them in
   `IpRustQueries.lean` next to `sourceFor` when `packet4_refines` needs
   them.
4. Step 2 (fork A, no Lean): IPv6 Rust in new files (`walk6.rs`,
   `reassembly6.rs`, Packet Too Big in `pmtu.rs`, Jumbo send,
   `sendFragments6`, `emitIcmp6Fragments`, `probe4/6`, `probeRefused`),
   property tests against the spec functions.
5. Step 3: `tick_refines` with `tick_least`.
6. Step 4: `packet4_refines` as `LowerStep` (hypothesis
   `s.next_serial.val < 2^64 - 1`; prove `HandlesStep` with `ChainStep`
   (the delivery is appended: `push_back` must state the rows after), the
   new delivery's `HandleFresh`, `Rel.issued` for the new row, and
   `HandleIssued s' (.Deliver d h)` for every `Deliver` it queues: Fable
   round-10 finding 4, round-11 finding 1), with `stamp4_spec` (Fable 4) and
   `packet4_least`. Every ICMP message it queues (echo replies,
   `report`/`error_action`) proves the `OutgoingIn` conjuncts. A Packet
   Too Big that writes a path row (`receivedPmtu`/`putPath`) proves
   `Rel.pathFamily` and `Rel.pathTimes` for it, with no hypothesis on the
   row (Fable round-14 finding 2). Then the
   witness runs, each a `CallRun` from `new`: (a) an echo request in, `Rel`
   with a non-empty ICMP queue, `emit_icmp`, `take_transmitted` with the
   frame's octets against the spec's (Fable round-11 finding 3); (b) a UDP
   delivery, `take_received` giving `Deliver d h`, `release_issued` taken
   (`m.delivered` from `[d]` to `[]`), then `release_issued` refused, its
   emptying call being the first release (Fable round-11 finding 1).
7. Step 5: `send_refines` with `put_options4_spec` (Fable 4; WIP in
   `engine-ip-scratch/wip/IpRustPutOptions.lean`) and `IdDrawn` (IP-D2,
   Fable round-12 finding 4, through `fresh_id_drawn`/`skip_ids_spec`),
   `emit_icmp_refines` (IP-D1 rest; encoding `icmp_header_spec`, refusal
   `request_of_spec` and `ready_no_route_refused` with `Rel.icmpReady`).
   Then restate `echo4_refused` over a reached state (Fable round-11
   finding 4): from a state reached by a packet step that queued the Echo
   Reply with no route, `emit_icmp` returns true and the spec admits
   `.emitIcmp` to `{ m with icmpTransmitted := rest }.emit (.refused
   (o.request echo4Payload))` with `Rel` after. `port_unreachable4/6` prove
   the `OutgoingIn` conjuncts of the message they queue and `ChainStep`
   (one row taken out, as release).
8. Step 6: IPv6 proofs.
9. Step 7 under decision 1: `supports`, input domain (usize lengths, clock
   and serial below 2^64, the ID stream below 2^64 blocks), `Obligations`,
   `Machines.Refines`, `Starts`, the horizon.

## Lean notes

- `simp only` does not reduce `let (a, b) := (x, y)` matches left by
  `bind_ok`; state the run as an equation and prove it with full `simp`.
- Projections of structure literals built by the views are not reduced by
  `simp only`; state `rfl` lemmas and rewrite with them.
- A hypothesis named `ok` shadows `Result.ok`.
- `if_neg`/`if_pos` are deprecated (an error under `--wfail`): use
  `ite_no`/`ite_yes` (`IpRustLinks.lean`).
- omega can produce an ill-typed term in a large context; `clear * - h1 h2; omega`.
- `cases t` on a `Transition` with a fixed source state drops that argument
  from the constructor's names (`| setTtl _ ok`, `| receive o rest head`).
- `trans`-style lemmas whose middle state is implicit: `grows_same rfl rfl`
  as the first argument fixes the middle to the start state; pass it
  (`grows_trans (s1 := s.put _ none) ..`).
- Rust for Aeneas (round 11): two `while` loops with early returns in one
  function fail ("Breaks to outer loops"); one loop per function with its
  early return is fine. `let (a, b) = if/match ..` was avoided (guide:
  fatal); bind one name and project `.0`/`.1`.
- `decide +kernel` closes facts about a closed `engine.IcmpOutgoing` view
  (`echo4_encoded`) once `Decodes`/`Reserved` are unfolded and the message
  is rewritten to its constructor (`hm`).
- `UpperStep` is the last conjunct of the drain theorems' conclusion only in
  the settings; in the drains it is followed by the head fact, so destructure
  it as a nested pattern.

## Open

- Gate, round 22 (`engine-ip-scratch/gate-r22.log`, record
  `engine-ip-target/verify-runs/1795054604243659935.json`, this worktree at
  b4a0213055): translations pass; `engines/ip/verification`,
  `engines/link/ip-verification`, `engines/udp/verification`,
  `engines/dhcp/udp-verification`, `engines/dns/verification/layers` build;
  `specs/endtoend` fails in `ControlRun.lean:36`, `:55`, `:69` and
  `HttpPhysical.lean:68`, the same four as rounds 8 to 21 (end-to-end
  lane's files, not edited). cargo test (35 passed), clippy `-D warnings`,
  fmt, `cargo xtask aeneas --check` (unchanged) and `lake build --wfail`
  (5696 jobs) clean. Main unchanged (64c137f81d), no merge needed.
- Rule slip, round 22: one command ran `python3 -I /dev/stdin < /dev/null`
  (a no-op reading empty input) in the verification folder. It wrote
  nothing.
- No Agent tool this round either, so forks A to C have not started.

- Gate, round 21 (`engine-ip-scratch/gate-r21.log`, record
  `engine-ip-target/verify-runs/1795053351087903920.json`, this worktree at
  def2324ded): translations pass; `engines/ip/verification`,
  `engines/link/ip-verification`, `engines/udp/verification`,
  `engines/dhcp/udp-verification`, `engines/dns/verification/layers` build;
  `specs/endtoend` fails in `ControlRun.lean:36`, `:55`, `:69` and
  `HttpPhysical.lean:68`, the same four as rounds 8 to 20 (end-to-end
  lane's files, not edited). cargo test (35 passed), clippy `-D warnings`,
  fmt, `cargo xtask aeneas --check` and `lake build --wfail` clean. Main
  unchanged (64c137f81d), no merge needed.
- Rule slips, round 21: one command ran `cat >> /dev/null < /dev/null` (a
  no-op), and one wrote an empty scratch file with an empty heredoc (`cat >
  r21_changes.lean <<'EOF'`, outside the repository, removed). Neither
  wrote anything to the repository.
- `IpRustRedirectStep.lean` also sets `linter.unusedSimpArgs false`
  (with `IpRustFail`, `IpRustReroute`, `IpRustRedirect`): remove and prune
  once the files are finished.

- Gate, round 20 (`engine-ip-scratch/gate-r20b.log`, record
  `engine-ip-target/verify-runs/1795051995248865933.json`, this worktree at
  cffaa1849c; an earlier run at d168da9ca5, `gate-r20.log`, gave the same
  result): translations pass; `engines/ip/verification`,
  `engines/link/ip-verification`, `engines/udp/verification`,
  `engines/dhcp/udp-verification`, `engines/dns/verification/layers` build;
  `specs/endtoend` fails in `ControlRun.lean:36`, `:55`, `:69` and
  `HttpPhysical.lean:68`, the same four as rounds 8 to 19 (end-to-end
  lane's files, not edited). cargo test (35 passed), clippy `-D warnings`,
  fmt, `cargo xtask aeneas --check` and `lake build --wfail` clean. Main
  unchanged (64c137f81d), no merge needed.
- Rule slips, round 20: one command ran `python3 - 2>/dev/null; true` with
  empty stdin, and one used an inline `python3 -I -c` to read the gate
  record (read-only, outside the repository). Neither wrote anything.
- Remove `set_option linter.unusedSimpArgs false` from `IpRustFail.lean`,
  `IpRustReroute.lean` and `IpRustRedirect.lean` and prune the simp sets
  once the files are finished.

- Gate, round 19 (`engine-ip-scratch/gate-r19.log`, record
  `engine-ip-target/verify-runs/1795049904142013151.json`, this worktree at
  067e4491d1): `engines/ip/verification`, `engines/link/ip-verification`,
  `engines/udp/verification`, `engines/dhcp/udp-verification`,
  `engines/dns/verification/layers` build; `specs/endtoend` fails in
  `ControlRun.lean:36`, `:55`, `:69` and `HttpPhysical.lean:68`, the same
  four as rounds 8 to 18 (end-to-end lane's files, not edited). cargo test
  (34 passed), clippy `-D warnings`, fmt, `cargo xtask aeneas --check` and
  `lake build --wfail` clean. Main unchanged (64c137f81d), no merge needed.
- Rule slips, round 19: one command held an empty heredoc (`cat > file
  <<'X'` with no body, removed in the same command), and one ran `python3
  - 2>/dev/null; true` with empty stdin. Neither wrote anything to the
  repository.

- Gate, round 18 (`engine-ip-scratch/gate-r18.log`, record
  `engine-ip-target/verify-runs/1795047858146291203.json`, this worktree at
  506e3bcd10): `engines/ip/verification`, `engines/link/ip-verification`,
  `engines/udp/verification`, `engines/dhcp/udp-verification`,
  `engines/dns/verification/layers` build (the new `RedirectValid` clause
  broke none of them); `specs/endtoend` fails in `ControlRun.lean:36`,
  `:55`, `:69` and `HttpPhysical.lean:68`, the same four as rounds 8 to 17
  (end-to-end lane's files, not edited). cargo test (34 passed), clippy
  `-D warnings`, fmt, `cargo xtask aeneas --check` and `lake build
  --wfail` clean. Main unchanged (64c137f81d), no merge needed.
- Rule slip, round 18: one command ran `python3 - 2>/dev/null; true` with
  no input in the verification folder (it read empty stdin and exited at
  once), and one ran an empty `cat > /dev/null < /dev/null`. Neither wrote
  anything.
- Open witness items (unchanged, with the step that closes each):
  engine-side taken probe run (next items 4 and 8); `HandleIssued` and
  witness runs (a), (b) (item 6); engine-side Too Big row with
  `pathFamily`/`pathTimes` (item 6). New for `advise`: once
  `advise_refines` lands, a `CallRun` from `new` on a host with two
  IPv4 defaults: a send through the first, negative advice moving the
  route (a `RouteChanged` queued, `Rel`), then negative advice with the
  upper queue full refused with the state unchanged.

- Gate, round 17 (`engine-ip-scratch/gate-r17.log`, record
  `engine-ip-target/verify-runs/1795046531203092341.json`, this worktree at
  e0bd1178e2): translation unchanged after regeneration;
  `engines/ip/verification`, `engines/link/ip-verification`,
  `engines/udp/verification`, `engines/dhcp/udp-verification`,
  `engines/dns/verification/layers` build; `specs/endtoend` fails in
  `ControlRun.lean:36`, `:55`, `:69` and `HttpPhysical.lean:68`, the same
  four as rounds 8 to 16 (end-to-end lane's files, not edited). cargo test
  (33 passed), clippy `-D warnings`, fmt, `cargo xtask aeneas --check` and
  `lake build --wfail` clean. Main unchanged (64c137f81d), no merge needed.
- Rule slip, round 17: one stray command ran `python3 -` and an empty
  `cat > /dev/null < /dev/null` in the verification folder; it waited on
  stdin and was stopped at once (TaskStop). It wrote nothing.
- Open witness items (unchanged, with the step that closes each): engine-side
  taken probe run (steps 3 and 7); `HandleIssued` and witness runs (a), (b)
  (step 5); engine-side Too Big row with `pathFamily`/`pathTimes` (step 5).

- Gate, round 16 (`engine-ip-scratch/gate-r16b.log`, record
  `engine-ip-target/verify-runs/1795045282302705672.json`, this worktree at
  d7474031f8): translation unchanged; `engines/ip/verification`,
  `engines/link/ip-verification`, `engines/udp/verification`,
  `engines/dhcp/udp-verification`, `engines/dns/verification/layers` build;
  `specs/endtoend` fails in `ControlRun.lean:36`, `:55`, `:69` and
  `HttpPhysical.lean:68`, the same four as rounds 8 to 15 (end-to-end lane's
  files, not edited; the new `Config.Valid.budget` broke none of their
  `{ config_valid with .. }` uses). The first gate run (`gate-r16.log`)
  failed on a name clash, `IpRustSizes.shr128` against `IpRustEncode.shr128`
  (the gate imports every module together), fixed in d7474031f8 by renaming
  to `shr128_u32`. cargo test (32 passed), clippy `-D warnings`, fmt and
  `cargo xtask aeneas --check` clean.
- Rule slips, round 16: two commands used heredocs, both no-ops: one
  `python3 - <<'X'` with an empty body and output to `/dev/null` (it read
  the empty heredoc and exited), and one `cat > file <<'EOF'` with an empty
  body in the scratch folder, removed in the same command. No repository
  change from either.
- Gate, round 15 (`engine-ip-scratch/gate-r15.log`, record
  `engine-ip-target/verify-runs/1795043690183644420.json`, this worktree at
  315a139e88): translation unchanged; `engines/ip/verification`,
  `engines/link/ip-verification`, `engines/udp/verification`,
  `engines/dhcp/udp-verification`, `engines/dns/verification/layers` build;
  `specs/endtoend` fails in `ControlRun.lean:36`, `:55`, `:69` and
  `HttpPhysical.lean:68`, the same four as rounds 8 to 14, in the end-to-end
  lane's files, not edited here. cargo test (31 passed), clippy `-D
  warnings` and fmt clean.
- Rule slip, round 15: one stray command ran `python3 -` and an empty
  heredoc to `/dev/null` in the scratch folder; it waited on stdin and was
  stopped at once. It wrote nothing.
- Gate, round 14 (`engine-ip-scratch/gate-r14.log`, record
  `engine-ip-target/verify-runs/1795042253620158526.json`, this worktree at
  0a543eb95b): translation unchanged; `engines/ip/verification`,
  `engines/link/ip-verification`, `engines/udp/verification`,
  `engines/dhcp/udp-verification`, `engines/dns/verification/layers` build;
  `specs/endtoend` fails in `ControlRun.lean:36`, `:55`, `:69` and
  `HttpPhysical.lean:68`, the same four as rounds 8 to 13, all in the
  end-to-end lane's files, not edited here. cargo test (31 passed), clippy
  `-D warnings`, fmt and `cargo xtask aeneas --check` clean.
- Gate, round 13 (`engine-ip-scratch/gate-r13.log`, record
  `engine-ip-target/verify-runs/1795040959637476483.json`, this worktree at
  4001df2e9e): translations pass; `engines/ip/verification`,
  `engines/link/ip-verification`, `engines/udp/verification`,
  `engines/dhcp/udp-verification`, `engines/dns/verification/layers` build;
  `specs/endtoend` fails in the same four places as round 12 (below), all
  in the end-to-end lane's files, not edited here.
- Gate, round 12 (`engine-ip-scratch/gate-r12.log`, record
  `engine-ip-target/verify-runs/1795039621439573877.json`, this worktree at
  0fcfe49955): translations pass; `engines/ip/verification`,
  `engines/link/ip-verification`, `engines/udp/verification`,
  `engines/dhcp/udp-verification` and `engines/dns/verification/layers`
  build. `specs/endtoend` fails in `ControlRun.lean:36`, `:55`, `:69` and
  `HttpPhysical.lean:68`, the same four as in rounds 8 to 11 (`forgetDelivery`
  by value, `send4` shape, maximum recursion at `ip_send`). All four belong
  to the end-to-end lane and were not edited here.
- No Agent tool in rounds 14 and 15 either, so forks A to C have not started.
- Rule slip, round 14: one empty `cat > file <<EOF` heredoc in the scratch
  folder (it wrote an empty file, removed at once; no repository change).
- Keyed table for routes, paths and `recent` (the ID check is an O(H) scan
  per send), item sizes, engine in place, benchmarks: after step 9.
- Strict lints: `rebuild/lints` not in main as of 64c137f81d.
