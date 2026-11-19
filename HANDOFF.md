# DNS engine lane: handoff

Branch `rebuild/engine-dns`, worktree `.fictionet-comp-work/engine-dns`.
Target dir `.fictionet-comp-work/engine-dns-target`. Helper scripts there
(each `cd`s into the worktree before sourcing `cand6j-env.sh`, so
`AENEAS_LEAN` is this worktree's private Aeneas Lean copy, and refuses to
run otherwise): `cargo.sh` (cargo, 12G cap), `aeneas.sh` (`cargo xtask
aeneas`; pass `engine-dns`, or `--check engine-dns`), `lake.sh` (full
`lake build --wfail`), `goals.sh <module>` (one module; errors go to
`goals.log`), `layers.sh` (the layers package), `trace.sh <module>` (one
module of `specs/tracecheck`), `gate.sh` (`cargo xtask verify
engines/dns/verification`). Clippy: run with `--no-deps`. Do not use
`lake-iso.sh` or `goals-iso.sh`: they recreate stale manifests.

The task list is `crm/ideas/lane-briefs-fable-20261118/dns.md` (Fable,
2026-11-18), in its order, with the round-3 header rules of
`crm/ideas/rust-engines-review-fable-20261118.md`.

Lean gotcha: a `{ x with a := v,` structure update whose fields continue
on the next line after a comma does not parse here. Put the fields on one
line, or one per line with no commas.

Input count against the spec's 15 (end of round 29, unchanged since
round 23): 13 with Rust and a
two-sided step theorem (`lookup`, `partialRead`, `established`,
`closed`, `connectFailed`, `abortConnection`, `serverIdlePolicy`,
`entropy`, `drain`, `tick`, `reduceUdp`, `malformed`, `answer`). Missing
(no Rust, no theorem): `message`, `replaceZones`. The closing theorems
(`rust_start`, `rust_refines`) cover exactly the 13, named by `Covered`:
the query-sending side, malformed messages (FORMERR run from `Dns.new`
since round 20) and the application's answer (stale-answer run through
the closing engine since round 23; since round 24 `HeldRun.lean` holds a
question from `Dns.new` through `serve_query` and runs `Answer`, the
expiry and the tick's `AnswerAll` on it through `step_refines`), no run
with a reply to a query.
Since round 15 every lookup name is in the closing domain (`normName`,
Astra DNS-H1).

Since round 19 the engine type is `Dns B L S A C Q P X`: `B` is the owned
octets handle (`message::Octets`), and `message.Octets` is a Lean class
(`Rel.lean`), so views read octets through the instance the translated
code calls (`bytesOf`). Generic files open with `variable {B : Type} [ob
: message.Octets B]` and `set_option linter.unusedSectionVars false`;
`Dns.step ob st i`. Concrete runs use `Slice U8` and `sliceOctets`
(`Dns.new (Slice U8) …`, `Dns.step sliceOctets …`, `RustDns`). The
output views take the spec configuration (`outView cfg`, `emitView cfg`,
`viewOf cfg`); the closing engine's state is `Option (DnsEngine.Config ×
RustDns …)`, the configuration it was started with beside the engine.
Aeneas splits `Config` into fields in loop signatures: a call that lists
`c.excluded c.excluded_count` now also lists `c.listeners
c.listener_count c.unicast c.unicast_count`.

## Done

Rounds 1-10: see git log (ten inputs, stable slots, Rel, finish/expire/
advance, `Ports.lean`, UDP and TCP routes, `record`, `touch`, `send`,
service, idle closing, `Input::Tick` with `tick_step`/`tick_refused`, the
AD rule; Astra DNS-1..3 fixed in round 5).

Round 29 (main had not moved, `f1fecf0200`; Fable round-28 check: no
findings; Astra file: two coordinator notes since round 28, verdicts
below; `rebuild/codec-perf` has no commit past main yet, so nothing to
merge. Step 4's `qr = true` side still waits on open item 1, so the round
went on with step 5, which waits on nothing; no input reaches the first
list this round for that reason):

- `bceb29886f`: Rust `zones::valid_name` (`Dns.Name.Valid` of a name in
  wire form: labels of 1 to 63 octets, at most 255 octets in all; a label
  of 64 to 255 octets can be written and is refused), `zones::name_end`,
  `zones::record_fields_ok` (the clauses of `Zone.Valid`'s per-record
  conjunct that read only the owner and the fixed fields: valid owner
  below the origin, the zone's CLASS, TTL high bit clear, TYPE not 41 and
  not 251 to 255). `DnsEngineRust/ZoneRecords.lean`: the record layout
  (`recordWire`, `RecordAt`: owner, TYPE, CLASS, TTL, 4-octet RDATA
  length, literal RDATA), `valid_name_spec`, `name_end_spec`,
  `record_fields_ok_spec` (`= decide RecordFieldsOk`).
- Next commit: Rust `message::be32`, `zones::record_end`,
  `records_fields_ok`, `zone_fields_ok` (origin and primary valid, CLASS
  not 255, primary not the origin, every record's fields), `has_apex_ns`.
  `DnsEngineRust/ZoneFields.lean`: `RecordsAt`, `ZoneAt` (origin, CLASS,
  primary, a 4-octet record count, the records), `zone_valid_iff`
  (`Zone.Valid z ↔ ZoneFieldsOk z ∧ ZoneRest z`, the rest being the
  clauses that compare records or read RDATA), `be32_at`,
  `record_end_spec`, `records_fields_ok_loop_spec`, `zone_fields_ok_spec`
  (`= decide (ZoneFieldsOk z)`), and `zoneAt_wire` (the layout of every
  `Writable` zone meets `ZoneAt` at any position of any octets, so the
  premise is never empty). `DnsEngineRust/ZoneApex.lean`:
  `has_apex_ns_spec` (`Zone.Valid`'s apex NS clause). Rust tests for each.

Round 28 (main moved to `f1fecf0200`, candidate 8s, merged in
`ae88f1ae51` with no conflict; Fable round-27 check: no findings; Astra
21:07 review: five findings, verdicts below; an earlier round 28 had been
stopped with the flat-name reads uncommitted, finished and committed
first):

- `d83463b9a9`, step 5's first Rust piece: `src/zones.rs` reads names in
  uncompressed wire form in place, in any octets (`same_name`, `below`,
  with core's `fold_case`); `DnsEngineRust/FlatNames.lean`: `FlatAt`,
  `same_name_spec` (the spec's `sameName`), `below_spec` (the spec's
  `below`), for labels of 1 to 255 octets. No caller until
  `Input::ReplaceZones`.
- `d68c5cee9b`, Astra 21:07 DNS-H3: `Message.fold_spec` takes core's
  `DomainNameProofs.fold_case_spec` and keeps only the bridge to
  `foldNat` (same statement).
- `723325e65e`, Astra 21:07 DNS-H2 (open item 4, option (a), no spec
  change): `Queued::Query` holds its `Question` (copied at send);
  `Queued::emit` hands it over; finish and restart drop the queued
  queries of the row's transmissions (`Test<Queued>` for `Pending`, by
  route and ID: the spec's `clearQueries`), so a query a reply has
  orphaned stays queued with its question after its lookup finishes or
  its slot is reused, as in the spec. `outView` no longer reads the rows,
  `QueryLive` is gone from `Rel.output`, and `keep_iff` holds for every
  row and output with no hypothesis. Cost: `size_of::<Queued<&[u8]>>()`
  64 -> 312 octets (the same as `Output`); the clear compares each queued
  query with the row's attempts (Q x attempt_count, was Q).
- `consumeAttempt` (the second half of `serverFault`, open item 4), next
  commit: Rust `retry::Dns::consume_attempt` (the row keeps its other
  transmissions in order, `table::remove` with `Transmission`), and
  `Remove.consume_attempt_spec`: on the live lookup at `at`, for a reply
  on `r` whose header ID is `id`, the result is related to the spec's
  `consumeAttempt s (pendView p) (routeView r) m`; the output queue does
  not change. `rel_set_row` now takes a row whose transmissions are a
  sublist of the old ones (`attemptKeys_set_sublist`). Test
  `an_answered_transmission_leaves_the_lookup_and_its_queued_query_stays`
  (consume, then the lookup fails: the orphaned query drains with the
  lookup's question, then `NoServers`; the slot version would have
  dropped it).

Round 27 (main had not moved, `5a98eb194c`; Fable round-26 check: one
finding, fixed first; Astra file: nothing new since round 26. The
brief's step 4 still waits on open items 1 and 4, so the round started
step 5, which waits on nothing):

- `deec984d90`, Fable round-26 finding 1: `wake_opening` states
  `tcpOpenPending.next < 10000` (verdict below).
- `a98abf9019`, `8dc262d38e`: `DnsZoneLoad.lean` (spec only, no
  translation), the step 5 obligation that is not Rust. `decodeRData_reloads`:
  RDATA the standard decoder returns from `[s, e)` inside the message
  decodes back to itself from its literal form, for every format (names
  through the existing forward lemmas; character strings, WKS and the
  extension formats through new window lemmas: `typeBitmaps_unappend`,
  `svcParams_unappend`, `extensionLayout_reload`, `decodeCharString_move`).
  `decode_records_from`: every record of a message `Dns.decode` returns
  is such RDATA. `reloads_of_canon`: changing the letter case of the
  names keeps it. `wireValid_reloads`, `wireValid_onLoad_iff`,
  `provisioned_onLoad_iff`: for every record of a provisioned zone set,
  `RDataOnLoad r ↔ (flatRData r.rdata).length < 2^16`.
  `caa_window_past_end` shows why `RDataValid` alone would not do.
- The step 5 design, below ("Step 5 design").

Round 26 (main had not moved, `5a98eb194c`; Fable round-25 check: one
finding, fixed first; Astra file: the 19:40 and 19:50 owner notes had no
verdict, recorded below; the brief's next items still wait on the
decisions in open items 1 and 4, so the round went to the must-fix
performance item 8 and the 19:40 rule):

- `a1b2fcbf98`, Fable round-25 finding 1 (the `wake` witnesses never
  reached `lookupTime`'s open branch or `closeTime`): `tcp_run` now also
  states `Rel creditConfig st3 { tcpOpened with output := [] }` (after
  the `Connect` drain). `WakeRun.wake_opening`: through `wake_spec` on
  that state, `w.map val = some 10000`, the open's timeout, with `0 <
  10000 < tcpReq.deadline` (30000) and the lookup's `next` 0 not counted.
  `WakeRun.wake_idle`: `idle_run` at 4999 ms (one server connection,
  nothing outstanding), `w.map val = some 5000` = activity 0 + server
  idle 5000, after the clock. A client connection cannot give the second
  witness: the spec never sets `negotiatedIdle`, so a client idle timeout
  is 0 and the tick that leaves the connection idle closes it.
- `958ca07725`, Astra 19:07 DNS-H3 and the owner's 18:55 performance
  rule, the DNS part of the codec cost (`protocols/dns`, this lane's
  codec crate): `Chains::build` rebuilds a kept table writing only the
  positions before the new end (`stop`: later positions read 0, as in a
  new table); `Scratch` (chain table and the checking parser) is passed
  to `Message::emitter` and `Name::emitter` as `&'a mut Scratch`, and
  `WriteMessage`/`WriteName` borrow the table instead of owning a copy;
  `ReadMessage`'s `Parse::reset` clears only history positions below the
  last offset. Test `a_kept_scratch_and_reader_answer_as_new_ones` (fails
  if reset skips the clearing). Translation regenerated (same 12
  axioms), codec proofs unchanged and building. Instructions: encode
  17198 -> 10842 (kept scratch), decode 5938 -> 5456 (kept reader);
  hickory-proto 5578 and 1771. Ten-run table:
  `engine-dns-target/msgs/dns-codec-perf-r26.md`; the bench project
  (`difftest-refs/dns-bench`) now has kept and new variants and
  `fictionet_header_only`.
- The 19:40 rule (use main's shared code): the engine's private ASCII
  case fold (`message::fold`) is replaced by core's
  `domain_names::fold_case`; `Message.fold_spec` is restated for it
  (same conclusion, `foldNat`). Commit below, with its checks.

Round 25 (main moved to `5a98eb194c`, candidate 8r, merged at the end of
the round in `57fb35da20`: only conflict `HANDOFF.md`, which main deletes
and the lane keeps; cargo test, `aeneas --check`, the package's `lake
build --wfail` (4966 jobs) and the layers package pass on the merge.
`rebuild/lints` is in main now, but `CONTRIBUTING.md` "Lints" exempts an
engine crate whose refinement proof is in progress: it keeps its own
`[lints.rust]` until its top theorem is proved, so the switch to
`[lints] workspace = true` waits for step 6. Fable round-24 check: three
findings, 1 and 2 fixed first, 3 recorded open, verdicts below; the Astra
file's new sections, the owner's differential-test and performance
requests, and the 19:07 hourly review (two must-fix, both fixed) have
verdicts below):

- `d05a73a8c0`, Fable findings 1 and 2: `serve_query_spec` takes the
  handle bound only where the decision is `keep` (`specAct … = .keep →
  next_handle + 1 < 2^64`); with `serve_query_refused` it covers every
  query that fits, and `serve_query_cases` states the partition (a
  `Receive` step, or `u64::MAX` with a kept decision and no change).
  `rel_next_handle` (nothing held: any counter keeps `Rel`).
  `HeldRun.refused_witness` (option B of finding 2, owner decision 1):
  the started engine with `next_handle = u64::MAX`, related to
  `limitState`, the runs' query, `limit_keep`; all three premises of
  `serve_query_refused` hold together and its conclusion is stated there.
- `1bd60bfbfe`, step 6's `wake` (the spec's `wake`, `DnsEngineSpec.lean`
  "Earliest mandatory driver wake"; needs neither the cleanup nor
  `Input::Message`): Rust `src/wake.rs`, `Dns::wake` (`&mut self`: the
  two queues are read by going round once), `opens_wake` and `next_to`
  (free functions over one `Pending`, so Aeneas does not split `self`),
  `lookups_wake`, `connections_wake`; a close time past `u64::MAX` reads
  `u64::MAX` (`sat`; the clock never reaches it). `idle_ms` and
  `outstanding` are shared with `close_if_idle` (one implementation).
  Lean `CloseIdle.lean`: `idle_ms_spec`, `outstanding_spec`;
  `close_if_idle_unfold` and `close_if_idle_spec` re-proved, statements
  unchanged. `Wake.lean`: `lower`, `sat`, `next_to_view` (`decide
  (NextServer …)`), `opens_wake_view`, `lookup_wake_spec`
  (`lookupTime`), `lookups_wake_loop_spec`, `connections_wake_loop_spec`
  (`closeTime`), `wake_eq`, `wake_spec`: `wake st = ok (w, st')`, `Rel
  cfg st' s`, `w.map val = (DnsEngine.wake cfg s).map sat`.
  `WakeRun.lean`: `wake_start` (none from `Dns.new`), `wake_held` (0 with
  the held question). Rust test `the_wake_is_the_earliest_time_work_is_due`.
- `c4334fa266`, the owner's differential-test and performance requests
  (bulk by GPT-6.1 Sol, reviewed and rerun here): `tests/difftest.rs`, 31
  scenarios on the public step API with hickory-proto 0.26.3 as the name
  oracle (dev-dependency, already in the workspace lockfile); one ignored
  with verdict (c) (RFC 5452 9.2 permits port 53). No (a) or (b) row.
  `benches/engine.rs` on bench-support/divan, with the full query cycle
  (1580 instructions, no allocation). Report with tables, the reference
  scenarios waiting for `Input::Message`, and commands:
  `.fictionet-comp-work/engine-dns-target/msgs/sol-difftest-r25-report.md`;
  the reference bench project is
  `.fictionet-comp-work/difftest-refs/dns-bench/`.
- `dc03807c95`, Astra 19:07 DNS-H1: a truncated UDP reply always goes to
  TCP (engine spec `classify`, Rust `reply::truncation`, proofs
  re-proved with statements unchanged; verdict below).
- `2d937e8545`, Astra 19:07 DNS-H2: `Message::referral` in one pass, AA
  first, end capped at the table (`referral_loop_spec`; `referral_spec`
  unchanged).

Round 24 (main had not moved, `64c137f81d`; Fable round-23 check: two
findings, both fixed first, verdicts below; Astra file unchanged since
round 23, no finding without a verdict):

- `82fc03e221`, Fable finding 2: `Serve.serve_query_refused`. On a
  related state with `next_handle = u64::MAX` and a query the spec holds
  (`specAct … (decide (maxPending ≤ asked.length)) = .keep`),
  `serve_query` returns the state unchanged, and the spec's
  `Receive.question` applies on the reply route (`ServerRoute`). It goes
  through `serve_query`'s own decision and `reply_route`, at the level
  `message_step` uses.
- `59201da920`, Fable finding 1: `DnsEngineRust/HeldRun.lean`. From
  `Dns.new` with `Witness.config` (one listener, `held_max` 1), the query
  `wwwQueryBytes` (`www.ex` A IN, QR clear) on the listener's UDP route
  as a `message::RECORDS` message (`messageFits_of_below_records`).
  `keep_inv`: the spec's one `Receive` there is `question`;
  `held_reach`: the spec reaches `heldState` (handle 0, deadline 5000)
  by `receive`; `held_start`: `serve_query` gives `Rel creditConfig st1
  heldState`. Through `step_refines` from `st1`: `held_answer_run`
  (`Answer 0` is the spec's `answer`, `answer_inv` rules out
  `staleAnswer`; the drain returns `Output::Respond` on the listener's
  route with `Origin::Query` of the query's octets, RCODE field 5, view
  `serverOutput … ⟨false, 5, [], []⟩ []`; `Rel` to `{ nextHandle := 1 }`
  after), `held_expire_run` (`Tick 5000`: `expireAsked`, RCODE 2,
  `expire_inv`), `held_tick_run` (`Tick 0`: `AnswerAll.answer`, RCODE 5,
  `tick_answer_inv`). Each run states `Dns.new`, `MessageFits` and the
  `serve_query` equation.
- `73a921d3a7`, open item 4 (the `remoteFor` server membership):
  `DnsEngineRust/ServedRemotes.lean`, spec only. `Served`: every UDP
  transmission is addressed to one of its lookup's servers, every TCP one
  is on a key whose connection's remote is one (`ConnServes`, `RowsFrom`,
  `ConnsKept`; `loseConnection` drops both together). `reachable_served`
  over every transition; `reachable_remoteServed`: for `ReplyMatches s
  route m p size` and `remoteFor s route = some e`, `e ∈
  p.request.servers` (TCP through `reachable_keysNodup`, `key_unique`).
  With `Remove.server_index` this gives the server index `retry_tcp` and
  `remove_server` take.
- `36cfa7e8dc`, step 4, `classify`'s `referral`: Rust
  `Message::authority_has(kind)` (scan of the authority rows) and
  `Message::referral` (NS, no SOA, AA clear); `Referral.lean`:
  `authority_has_loop_spec`, `authority_has_spec`, `referral_spec`
  (`= DnsEngine.referral dm` on any `MessageFits` message). Rust test
  `a_referral_is_ns_in_authority_without_soa_or_aa`. The translation
  moved `has_opt` into its own group file (no change to its definition).

Round 23 (main had not moved, `64c137f81d`; no Fable finding; Astra 17:09
DNS-H1, DNS-H2 and CROSS-H1 had no verdict, recorded below), correction 6
for the server side, the held-question part of step 4's design commit:

- `f402578421`: Rust: `Asked<B>` rows (handle, reply route, the query's
  octets, deadline) in `asked: Queue<Asked<B>, Q>` and `next_handle`;
  `Origin::Query { octets, rcode }` (`serverOutput` with that RCODE, no
  data, no addresses); `retained` counts the rows; `lose_connection`
  drops the rows on the key; `close_if_idle` keeps a connection with a
  held question; the tick runs `expire_asked` at the end of `advance`
  (SERVFAIL on a connected route, dropped otherwise) and `answer_all`
  after `service` (REFUSED: no zone); `Input::Answer { handle }` takes
  out the live row with `handle` (`table::take_where` with
  `LiveHandle`) and answers it, or changes nothing. `drop_outputs` and
  `queued_any` became the generic `drop_where` and `queue_any`. The
  answer path does not check `connected`: every held question's route is
  connected in a reachable state (`reachable_askedConnected`; losing a
  connection drops its rows). Rust tests
  `the_application_answers_a_live_held_question_once`,
  `a_tick_expires_or_answers_every_held_question`.
  Lean: `Rel.asked : ∃ ys, Holds st.asked ys ∧ s.asked = ys.map
  askedView`, `askedOne` (each held query has one question),
  `askedHandles` (distinct), `askedBelow` (below `nextHandle`),
  `Rel.nextHandle : s.nextHandle = st.next_handle.val`; `msgOf`,
  `askedView`, `respondView` for `Query`; `viewOf` reads the table.
  `Held.lean`: `connected_spec` (moved from `Server.lean`),
  `expire_asked_loop_spec`, `expire_asked_spec` (the spec's
  `expireAsked` on any related state, retained credit kept within the
  budget); `advance_spec` ends with it (`expireAsked_nil` deleted).
  `Answer.lean`: `plan_no_zone`, `answerQuestion_no_zone`, `rel_asked`,
  `answer_row_spec`, `answer_all_loop_spec`, `answer_all_spec` (a real
  `AnswerAll` run), `eraseP_eq_filter`, `answer_step` (`answer` and
  `staleAnswer`). `Loops.lean`: `take_where_loop_spec`,
  `take_where_spec`. `tick_step` now runs `AnswerAll` over the rows that
  `advance_held`, `sameHeld_service` and `reachable_askedConnected` give
  it, and `close_idle_spec` on the state after it (`keysSub_answer`).
  `idleDue_view` and `close_if_idle_spec` have the held-question
  disjunct; `closed_step` filters the rows. `step_refines` has the
  `Answer` case; `Covered`, `InputFits` (`handle < 2^64`), `encode` and
  `encode_view` have `answer`; `ClosingRun.engine_stale_answer_run`
  takes `.answer 7` through `rustEngine` from its start.
- `d201a39f88`, the `qr = false` write: Rust `Config.server_hold_ms`
  (`serverHold`) and `Config.held_max` (`maxPending`), checked by
  `Dns::new`; `Dns::keep_question` (refused, no change, at the `u64`
  handle limit); `Dns::serve_query` (`server_action` with `full = held >=
  held_max`, then `write_action`), no caller until `Input::Message`.
  Rust test `a_query_to_a_listener_is_held_answered_at_once_or_refused_when_full`.
  Lean: `Agrees.serverHold`, `Agrees.maxPending`, the three `Accepts`
  bounds (before `TablesValid`), `Rel.hold`; config fields in every
  witness configuration (`Witness.config` has `held_max` 1, as
  `modelConfig`). `Serve.lean`: `msgOf_of_fits`,
  `immediateError_none_one`, `specAct_listening`, `specAct_keep_none`,
  `keep_question_spec`, `keep_question_refused`, `serve_query_spec`.

Round 22 (main had not moved, `64c137f81d`; no Fable finding, no Astra
finding without a verdict), step 4's `qr = false` side, every piece that
needs no held-question (`Asked`) table:

- `f2eb3c23f0`: Rust `Message::immediate_error` (the spec's order: two
  OPT rows, several questions in a standard query, an EDNS version other
  than 0, another opcode, no question, QTYPE 251/252), through
  `opts_up_to_two`, `other_version`, `last_question_type`;
  `Dns::server_size_ok`. Lean: `RecordAt` for OPT also pins the version
  octet (`decodeRecord_reads`), `additional_row` and `OptTtl` carry it.
  `ServerRead.lean`: `opts_up_to_two_spec` (`min 2 (Dns.optCount
  dm.additional)`), `other_version_spec`, `last_question_type_spec`,
  `immediate_error_spec` (`= DnsEngine.immediateError dm`),
  `server_size_ok_spec` (`= DnsEngine.serverSizeOk cfg (routeView r) dm
  size`). Rust tests `a_query_gets_an_immediate_error_in_the_spec_order`,
  `a_udp_query_fits_512_octets_or_the_receive_size_with_opt`.
- `97adc1e31c`: Rust `server::ServerAction` (`Drop`, `Respond { rcode }`,
  `Keep`) and `Dns::server_action(route, msg, size, full)`.
  `ServerAction.lean`: `specAct` (the decision as a function of the spec's
  `listening`, `serverSizeOk`, `immediateError`), `server_action_spec`
  (the Rust decision is `specAct` of the related state), and the spec side
  of each value: `specAct_drop` (`notForServer`, `serverOversize`,
  `busyUdpDrop`), `specAct_respond` (`error`, `busy`, queuing
  `serverOutput cfg reply dm ⟨false, c, [], []⟩ []` for any `ServerRoute`
  reply), `specAct_keep` (`question`, `keepQuestion`). Full means
  `maxPending ≤ asked.length`; the engine drops a UDP query and refuses a
  TCP one (`busy`) then. The test of the UDP size one is extended with the
  decisions (no listener, kept, full over UDP and TCP, AXFR refused, too
  large).

Round 21 (main had not moved, `64c137f81d`; no Fable finding, no Astra
finding without a verdict), open item 4 below, the reply-side row
mutators:

- `517206256c`: Rust `src/retry.rs`: `Dns::spend` (one unit of work and
  its two credits; `reduce_row` now ends with it, so there is one copy),
  `Dns::restart` (the slot's queued queries dropped by `QueryFor`, no
  transmission, due now), `retry_classic`, `retry_tcp(slot, server)`,
  `remove_server(at, slot, server)` with `lookup::others_live`,
  `others_tried`, `leave_round`; `tick::Dns::finish` is `pub(crate)`.
  Rust tests `a_classic_retry_drops_the_queued_query_and_starts_a_round_without_opt`,
  `a_tcp_retry_goes_to_the_server_that_truncated`,
  `a_failed_server_leaves_the_lookup_until_none_is_left`,
  `leaving_the_round_keeps_the_other_entries_in_order`.
  Lean `Spend.lean`: `spend_spec`, `rel_set_row` (a row rewrite keeping
  request, current name and transmissions keeps `Rel`, spec lookups `set`
  at the position), `rel_clear_row` (a row with no transmission and the
  slot's queries dropped: the spec's `clearQueries` of the old row),
  `attemptKeys_set_nil`, `set_set_same`. `Reduce.lean`: `reduce_row_spec`
  re-proved through them, statement unchanged. `Retry.lean`:
  `restart_spec`, `retry_with`, `retry_classic_spec` (`Rel cfg st'
  (retryClassic s (pendView p))`), `retry_tcp_spec` (`Rel cfg st'
  (retryTcp s (pendView p) (epView (serverRow p server)))`, any server
  index below `serverCount p`).
- `c55c2b6434`: `Remove.lean`: `remove_server_spec` (`Rel cfg st'
  (removeServer s (pendView p) (epView (serverRow p server)) true)`: the
  Rust takes the spec's `immediate` choice; the no-other-server branch is
  `finish_spec`), through `others_live_rows`, `others_tried_rows`,
  `othersLive_view`, `othersTried_view`, `leave_round_spec`,
  `leaveRound_view`, `removedView_mark`, `sublist_eq_filter`.

Each theorem is stated for any spec state the engine relates to, so the
reply step applies it to `recordRtt s p route` (which changes only
`rtts`) after `record_rtt_spec`. `message_step` will still owe, for
`retryTcp` and `removeServer`, that `remoteFor s route` is a server of
the lookup (an index below `serverCount p`): for UDP the matched attempt's
remote, for TCP the connection's remote. That needs an invariant that
every transmission's remote is one of its lookup's servers.

Round 20 (main had not moved, `64c137f81d`):

- `57dfb16806`, Fable round-19 check finding 2 (verdict below): `Dns::new`
  checks every part of `Config.Valid` and `ReplySources` on its tables
  (`Config::tables_valid`: no source on port 0, every source address a
  unicast address, no listener on port 0, a listener on port 53 and a
  unicast address when anything listens), through one generic
  `table::any` with the new `OnPort` and `Foreign` tests;
  `portless_source` and `reply_sources` are gone. Lean: `TablesValid`,
  `tables_valid_spec`, `any_onPort`, `any_foreign`; `Accepts` ends with
  `TablesValid`, `new_starts` stays an iff; `accepts_admitted`,
  `new_initial_of_accepts` and `accepts_admitted_exists` take only
  `Accepts` and `Agrees` (`addressOf_test` moved from `Server.lean` to
  `Refines.lean`). Rust test `new_refuses_tables_outside_config_valid`.
- `09794396c1`, Fable round-19 check finding 1 (verdict below):
  `DnsEngineRust/MalformedRun.lean` (own module: it imports `DnsJoint`):
  `badOctets` (`duplicateOptBytes` as a slice), `badOctets_view`
  (`failView badOctets true = duplicateOptFailure`, from the `Recovers`
  fact of the model host's delivery), `serverRoute_forced`,
  `malformed_inv` (the spec's one transition there), `malformed_run`
  (`Dns.new`, `Malformed` on the listener's UDP route, `Drain` returns
  `Output::Respond` on that route with the FORMERR view, `Rel` to `{}`
  after). `ClosingRun.engine_malformed_run`: the same input through `E`
  (`Covered`, `InputFits`), then `drain`, both states in `Runs`.

Round 19 (main had not moved, `64c137f81d`):

- `77059d749f`, step 4, `malformed` both sides (the 12th input), with the
  part of the design commit it needs:
  - Rust: `Dns<B, …>`, `Input::Malformed { route, octets: B, opt_present
    }`, `Output::Respond { route, origin }` and `Queued::Respond`,
    `Origin::Malformed { octets, opt_present }`; `Dns::step` asks `B:
    Octets`. `Config` gains `listeners`/`listener_count` and
    `unicast`/`unicast_count` (`Address`), at most `P` each; `Dns::new`
    refuses counts over `P` and a listener with no unicast reply address
    (`reply_sources`, the spec's `ReplySources`). `src/server.rs`:
    `listening`, `connected`, `reply_route` (`ServerRoute`; a unicast
    source of the remote's family first), `malformed` (FORMERR on a
    listening, live route with a 12-octet header and QR clear, after
    `touch`; nothing otherwise). `message::query_header`. Rust test
    `a_malformed_query_to_a_listener_gets_formerr_and_nothing_else_does`
    (UDP listener, a group listener answered from the host's v4 address
    with the group's port, a response, a short header, another port, a
    TCP server connection with activity touched, a client connection, a
    closed key).
  - Lean: `failView b opt` (the header, questions and OPT record read from
    the octets, only `optPresent` carried), `respondView` (=
    `malformedOutput`), `Rel.replies`, `Agrees.listeners`/`unicast`.
    `Server.lean`: `listening_spec`, `connected_spec`,
    `query_header_spec`, `reply_route_spec`, `malformed_step` (FORMERR
    exactly where `Transition.malformed` applies; otherwise
    `malformedIgnored` by the premise that holds). The engine answers a
    malformed message without OPT too; the spec's
    `malformedClassicIgnored` would let it drop it. `step_refines` has the
    case under `OctetsOk` (the handle hands its octets over; a default
    argument, trivially true for other inputs). `Closing.lean`: `Covered`
    has 12 inputs; `InputFits` for `malformed` is `RouteFits` and
    `MalformedBelow`; `failureOctets`, `failView_encode` (every recovered
    failure is the view of its octets), `encode_octetsOk`.
    `accepts_replySources`; `accepts_admitted_exists` now takes the
    listener and source conditions on the engine's own tables.

Round 18 (main had not moved, `64c137f81d`):

- `28a7bbc98c`, Fable round-17 findings 1 and 2 (verdicts below):
  `messageFits_of_count` (the general lemma: the message's own record
  count at most `R`), `messageFits_of_below` derived from it;
  `Witness.send_run_reply` (on `send_run`'s end state and the spec
  trace's reply, `reply_lookup` returns 0).
- `f51b7c92ee`, step 4, `recordRtt` both sides. Rust `src/rtt.rs`:
  `Dns::record_rtt` (TCP: nothing; UDP: `sole_send` counts the lookup's
  transmissions on the route across IDs, exactly one gives `now - sent`;
  `remembered` is the newest row for the local address and server, key
  without the local port; mean `(old + sample) / 2`; `remember` =
  `Slots::remove_all` by key, drop row 1023 when still full,
  `Slots::push_front`). `predicted` reads through `remembered`; `RttFor`
  moved to `rtt.rs`. `src/slots.rs`: `find_from` (and `find` through it),
  `remove_all`, `push_front`/`shift_down`. Lean: `Slots.lean`
  `find_from_spec`, `remove_all_spec`, `push_front_spec`; `Delay.lean`
  `rttOld`, `remembered_spec`, `predicted_spec` through it; `Rtt.lean`
  `recordRtt_udp`, `sole_send_spec` (`soleSent` of the row's view),
  `rtt_mean_spec`, `Rel.with_rtts`, `remember_spec`, `record_rtt_spec`
  (any live lookup, any route: `Rel cfg st' (recordRtt s (pendView p)
  (routeView route))`). Rust tests: a sample and its mean, two
  transmissions on one route give none, the key is the address without
  the port, a full cache drops its oldest row.
- `79ff781b33`, step 4, `classify` up to the answer section, both sides:
  `reply::classify_header` (`HeaderAction`: `Truncated`, `Tcp`,
  `EdnsFailure`, `ServerFault`, `Answer`); `Classify.lean`
  `classify_header_spec`: each result but `Answer` is the spec's
  `classify` of the row's view, and `Answer` iff `AnswerGuards` (not TC,
  RCODE not 16, `ednsRefused` false, RCODE 0 or 3). Rust test
  `the_reply_header_decides_truncation_extension_failures_and_server_faults`.
  `record_rtt` and `classify_header` have no caller until the reply step
  (`#[allow(dead_code)]` with that reason).

Round 17 (main had not moved, `64c137f81d`):

- `a51e687e35`, Fable round-16 finding 1 (verdict below): a record takes
  at least 11 octets (`recordAt_bounds`, `rowsAt_bounds`), so a message
  under `MessageBelow` carries at most `maxRecords` = 5,956 records
  (`records_le_of_below`). Rust `message::RECORDS = 5956`
  (`records_room`). `messageFits_of_below` takes `maxRecords ≤ R` in
  place of the per-message count; `messageFits_of_below_records` is the
  engine's size; `replyMsg_fits` uses it.
- `da57e5fd91`, step 4, `ReplyMatches` both sides: `src/reply.rs`
  (`Dns::reply_lookup`: the position of the first lookup a message
  answers, or the count), `src/message.rs` (`question_end`, `opcode`,
  `question_count`, `size`, `question_is`, `be16`).
  `DnsEngineRust/Reply.lean`: `reply_lookup_spec` (for `Rel`, spec
  `Reachable` and `MessageFits`: a result below the count names a lookup
  with `ReplyMatches`; the count means no lookup has it), through
  `opcode_spec`, `be16_spec`, `question_count_spec`, `size_spec`,
  `question_is_spec`, `answers_test`, `question_fits_spec`,
  `answered_spec`, `first_answered_loop_spec`, `replyMatches_iff`,
  `reachable_pendingNames` and `suffixAt_of_valid` (a reachable lookup's
  current name is valid, so its wire form is the name). `MessageFits`
  pins `question_end` to the end of the decoded question section. Rust
  test `a_reply_matches_its_route_id_question_and_offered_size`.

Round 16 (main had not moved, `64c137f81d`):

- `6feedc1107`, Fable round-15 findings 1 and 2 (verdicts below):
  `DnsNameReads.lean` pins every position. `Ends msg p f` (the name field
  at `p` ends before `f`, inside the message; `Ends.unique`,
  `Ends.bounds`, `readLabels_ends`), `NameAt`, `QuestionsAt` (questions
  chained from 12, QTYPE/QCLASS the octets'), `RecordAt msg p s e r`
  (`s` = owner field end + 10, `e = s + RDLENGTH`, `e` within the
  message; an RR's TYPE is not 41 and its TYPE/CLASS/TTL are the octets';
  OPT's owner octet is 0, TYPE 41, payload size and extended RCODE the
  octets'), `RowsAt msg p rows rs e` (each record starts where the one
  before ends), `RDataReads msg s e` for every format with a name field
  (one-name, MX, SOA, MINFO, extension `NamesAt`), `True` only for the
  seven formats with no name, listed by name. `decodeWith_reads`:
  questions 12 to `p1`, answers `p1` to `p2`, authority `p2` to `p3`,
  additional `p3` to the message end. `NameMatch.name_is_at` (any
  `NameAt` position), `decodeWith_question`.
- `235dc57939`, step 4: `DnsEngineRust/MessageFits.lean`. `RecordFits`,
  `RowsFit`, `MessageFits inst m dm size` (octets of `size` ≤ 65,535
  that decode with the receiver profile to `dm`, question at 12, the
  three counts, the decoded row chain, the first Rust rows equal to the
  decoded rows). `messageFits_below` (fits → spec `MessageBelow`),
  `messageFits_of_below` (every `MessageBelow` message fits a Rust
  message holding its octets, any `R` with room: the clause excludes
  nothing the spec admits), `replyMsg_fits` (the spec trace's reply).
  Reads: `answer_row`, `authority_row`, `additional_row` (`RowReads`:
  `name_is` at the owner position is the record name's comparison,
  TYPE/CLASS/TTL the record's, `RDataReads` at the row's RDATA bounds;
  an additional row has TYPE 41 iff it is OPT, extended RCODE = TTL's
  high octet), `name_is_cname` (CNAME target through `name_is` at
  `data_start`).
- `ac75cae560`, step 4: `src/message.rs` `opt_ttl` (scan of the
  additional rows for TYPE 41), `has_opt`, `full_rcode`;
  `DnsEngineRust/OptRead.lean`: `opt_ttl_loop_spec`, `opt_ttl_spec`,
  `has_opt_spec` (`= dm.opt?.isSome`), `full_rcode_spec` (`= dm.rcode`),
  `decodeWith_header`. Rust test
  `the_extended_rcode_comes_from_the_opt_row_only`.

Round 15 (main had not moved, `64c137f81d`):

- `eb292ba49b`, Fable round-14 finding 1: `port_run` states lookup 7's
  drained query in full (`questionView q1 = wwwQuestion`, `opt1 = none`,
  `emitView … = queryOut`).
- `899947f488`, step 4: `DnsEngineRust/NameWalk.lean`. `walk` (a Lean
  walk with fuel, the label test is `LabelMatch`, the condition of
  `label_is_spec`), `pointer_val` (the Rust pointer target is the
  decoder's `(b - 192) * 256 + next`), `name_is_loop_spec`, `name_is_spec`
  (fuel = message length; message under 2^16 octets, start at most 2^14
  past its end).
- `4b6ec0cb12`, step 4, the table invariant: `DnsNameReads.lean` (spec
  only, new lake lib). `Reads msg p n k` (following the octets from `p`
  reads `n` in `k` steps, pointers through the octets), `TableReads msg
  tbl b` (every entry reads within `b` steps, `b` at most the field being
  decoded), carried through the whole decoder: `readLabels_reads`,
  `decodeName_reads`, `decodeQuestion(s)_reads`, `decodeRDataNames_reads`,
  `decodeExtension_reads`, `decodeRData_reads` (`RDataReads`: single-name
  RDATA and MX), `decodeRecord(s)_reads` (`RecordAt`, `RowsAt`),
  `plainRRs_map`, `decodeWith_reads`. Every bound is `k ≤ msg.length`, so
  the fuel bound is proved from decoding and is not a layers item.
- `1ef69ab381` + `327715a0aa`, step 4: `DnsEngineRust/NameMatch.lean`.
  `walk_reads` (where the octets read `n`, the walk is `decide (canon n =
  canon m)`, the engine's name `m` held as `SuffixAt`), `name_is_reads`
  (any such position), `name_is_question` (offset 12 of a decoded
  message), `suffixAt_encodeName` (every valid lookup name meets
  `SuffixAt`).
- `f4663b30b7`, Astra DNS-H1 (verdict below): `normName`, `normLookup`,
  `transition_normLookup`, `normInput`, `transition_normInput`,
  `inputBelow_normInput` (`Closing.lean`); `LookupFits` has no name
  clause; `encode_view` gives `normInput i`; `rust_step` transports.

Round 14 (main had not moved, `64c137f81d`):

- `e1ed238aca`, Fable round-13 findings 1 and 3 (verdicts below):
  `witness_steps` keeps `Reach { sent d with output := [] }`; `lost_run`
  states engine-side row facts (`row_of_view`, `TickRuns.lean`).
- `41b6676787`, brief Checks 2, the UDP port refusal (open item 1 of
  round 13), from `Dns.new`:
  - `DnsPortTrace.lean` (spec only, new lake lib): `portConfig`
    (`modelConfig` with 1024 credits, two lookups), `first_delay` (no RTT
    row: 7500 to 10000 ms), `extra_valid`/`extra_room`/`extra_begin`,
    `free_shape`, `taken_no_allowed`, `taken_inv`, `early_inv`,
    `taken_tick`, `second_forced`, `second_sent`, `second_tick`.
  - `DnsEngineRust/PortRun.lean`: `portEngineConfig` (`Agrees`,
    `Accepts`), `requestB`, `port_run`: Lookup 7, draw (4660, 50001),
    Tick 0, Drain (port 50001), Lookup 8, draw (4661, 50001), Tick 0
    returns nothing and leaves `Rel portConfig st7 (bothBegun d)` with
    `st7.draw = none` (the spec's `discardDraw`, forced), draw (4662,
    50002), Tick 0, Drain returns lookup 8's query from port 50002 with ID
    4662. Every step through `step_refines`.
- `01a989fc10`, step 4 reply side, header reads (`Message.lean`):
  `authoritative_spec`, `response_spec`, `rcode_spec`, `id_spec` (at
  least two octets), beside `truncated_spec`.
- `826f6cf5d4`: `fold_spec`, `foldNat_eq`, `label_is_loop_spec`,
  `label_is_spec` (`Message.lean`; axioms checked, standard three only).
  The whole `DnsEngineRust` lib rebuilt after it.

Round 13 (main had not moved, `64c137f81d`):

- `cf6a253f38`, Fable round-12 findings 1-3 (verdicts below): `lost_run`
  (`TickRuns.lean`), the spec trace with a 3000 ms RTT row
  (`DnsSpecTrace.lean`: `reach_waited`, `reach_answer`, `reach_again`,
  `again_delay`, `again_forced`, `reach_sent d`), `witness` one step
  earlier and `witness_steps` running `Tick 0` and `Drain`.
- Step 4 design and translation spike (next commit): `src/message.rs`
  and `DnsEngineRust/Message.lean`, design below. Rust test
  `a_received_name_matches_through_pointers_and_without_case`.

Round 12 (main had not moved, `64c137f81d`):

- `48f6bd5fd2`, Fable round-11 findings 1-3 (verdicts below).
- `1c0ebfd03f`, brief step 3 items 2 and 3 (`DnsEngineRust/Closing.lean`):
  - `Covered` (the 11 inputs) and `InputFits S s i` (owner decision 1:
    numbers below 2^64, at most `S` servers, 4- or 16-octet addresses, a
    lookup name that is `Dns.Name.Valid` or `badName`, so the spec's
    `badLookup` refusal stays covered; tick keeps the clock below 2^62 ms,
    about 146 million years). `clockFits_of_inputFits`: it subsumes
    `ClockFits`.
  - `encode S i (hc : Covered i)` and `encode_view` (`inputView (encode
    S i hc) = i` under `InputFits`), through `nameWire`/`encodeName`
    (`labels_nameWire`, `nameView_encode`), `encodeEp`, `encodeLookup`,
    `encodeConn`. Encoders are total (numbers taken mod 2^n).
  - `rustEngine L S A C Q c : Interface.Engine (Option (Dns …))`, `view :=
    viewOf`, start/step through `startOf`/`stepOf` (Aeneas `Result` is
    coinductive here, so its value is read by choice; `startOf_eq`,
    `stepOf_eq`). Inputs outside `Covered`/`InputFits` change nothing.
  - `Fits` (`Agrees` and `Accepts`), `Runs` (reachability through inputs
    with `InputBelow`, `Covered`, `InputFits`), `runs_rel`, `rust_step`.
  - `rust_start`: `Obligations.start` under `Fits`. `rust_refines`:
    `Obligations.refines` over `Runs`, `Covered`, `InputFits`. Partial.
  - `default_fits`: the spec's default configuration fits `L = 256`,
    `A = 128`, `C = Q = 65536`.
  - `ClosingRun.lean`, `engine_send_run`: `rustEngine` itself from its
    start under `creditConfig`: lookup, entropy, tick 0, drain; every state
    in `Runs`, the drain returns `queryOut`, the views are `afterSend d`,
    `afterDrain d`. So `Runs` and `rust_refines` are met by a run that
    sends.
- `242382efbe`, correction 7: `DnsAttemptsCurrent.lean` (spec only, no
  translation import), `reachable_attemptsCurrent`; `Rel.attemptsCurrent`
  (`View.lean`). `Rel` already implies the fact (`pendView` gives every
  attempt the row's current question), so it is a theorem, not a field.

Round 11 (main had not moved, `64c137f81d`):

- `9f6330b132`, step 1 item 9, first run (Fable round-10 findings 1, 2).
  `Witness.lean` no longer holds a hand-built engine state. Runs from the
  translated `Dns.new` with `config` (agrees with `creditConfig`: one
  source, one listener), every step through `step_refines`, each spec
  state forced by inverting the spec:
  - `send_run`: `Lookup`, `Entropy 4660/50001`, `Tick 0`, `Drain` returns
    `Output::Query` with the lookup's question, the draw's ID and port. The
    spec states are `afterSend d`, `afterDrain d` of `DnsSatisfiable`
    (`reach_send`, `reach_drain` are `d = 7500`); `d ≤ 10000`.
  - `idle_run`: `Established` (server connection on the listener at 0),
    `Tick 4999` keeps it, `Tick 1` closes it (`closeIdle` due branch),
    `Drain` returns `Close` for its key; connection count 0 after.
- `c78bb34b19` + `7dfd5f317a`, brief Checks 2 (`TickRuns.lean`):
  - `exhausted_run`: IPv6 server, IPv4 source only: `resourceFailure`,
    the drain returns `Failed { 7, Exhausted }`.
  - `tcp_run`: TCP-first lookup with EDNS: `Tick 0` opens
    (`serviceOne_open_inv`), `Connect` drained, `Established`, a draw,
    `Tick 0` sends on connection 1 with the draw's ID and OPT 4096.
  - `discard_run` (continues `tcp_run`): a draw whose ID is in flight on
    the connection is used up unsent at the retry time (`discardDraw`,
    `pS_no_allowed`, `discard_inv`); `ReduceUdp 1280` admitted by
    `ReduceAllowed`; the next draw is sent with its ID and OPT 1280.
- `7361c89da1`, step 2: `Input::ReduceUdp { handle, size_bytes }`,
  `Dns::reduce_udp`, `lookup::reduce_allowed`, `Dns::reduce_row`
  (one unit of work and two credits, guarded at 0 work). `Reduce.lean`:
  `reduce_allowed_spec`, `reduce_row_spec`, `reduce_udp_spec` (both
  directions), `reduceUdp_step`, `reduceUdp_refused` (no change where
  `ReduceAllowed` fails), `reduceUdp_inv`; `step_refines` has the case.
  Rust test `a_size_fallback_applies_only_where_the_spec_allows_it`.
- `272aad5a21`, step 3 item 1: `View.lean`: `queueContents` with
  `queueContents_of_holds`, `viewOf` (a function), `Rel.view_eq`, `Inv`,
  `rel_iff : Rel cfg st s ↔ Inv cfg st ∧ s = viewOf st`.

## Verdicts

Fable round-28 check: no findings.

Astra file, rechecked in round 29 (two sections added after the 21:07
review, neither a finding against the code):
- 22:55 coordinator, use Sol more for bulk work: noted. This round's work
  was new Rust and new loop proofs with no settled pattern to repeat, so
  nothing was handed to Sol. Once the zone checks' loop pattern is set
  (`records_fields_ok_loop_spec`, `has_apex_ns_loop_spec`), the remaining
  per-record scans of step 5 (the SOA count, the TTL-per-set and
  duplicate pairs, the CNAME rule) are the next candidates for a Sol job
  per `SOL-BULK.md`.
- 23:45 coordinator, the shared codec speedup has an owner
  (`rebuild/codec-perf`): accepted; it replaces this lane's plan to ask
  for that branch (open item 8 (a)). Checked in round 29: the branch has
  no commit past main (`f1fecf0200`), so nothing to merge yet. DNS-H1 and
  CROSS-H1 stay open until its commits are posted; then merge them and
  add the bulk header case here.

Fable round-27 check: no findings.

Astra 21:07 hourly review, handled in round 28 (each re-checked against
the code, spec and RFC):
1. DNS-H1 (must-fix, encode/decode cost; forward the header stage of
   `ReadMessage::run` to the header reader in bulk): confirmed that the
   DNS reader feeds the header one octet at a time. Open: the forwarding
   gains nothing until the shared `Uint::run` consumes octets (CROSS-H1,
   main's `codec/src/parse.rs`); round 26 tried the forwarding and
   measured no change for that reason. The shared fix is outside this
   lane's files (`rebuild/codec-perf` from main, coordinator); once it is
   in main, add `header_output` and the bulk header case here, with the
   split-header checks the finding lists.
2. DNS-H2 (must-fix, queued query and slot reuse): confirmed (the
   conflict this file recorded as open item 4). Fixed in `723325e65e` as
   the finding proposes (option (a)), then `consumeAttempt` on top of it
   (next commit). The queue relation is now exact for every queued item
   with no invariant: `outView` reads only the item. The public-path run
   the finding asks for (send, reply before the drain, the lookup
   removed, its slot reused, the original query drained) needs
   `Input::Message`; it is open with the other message witness runs
   (open item 5). Measured: `Queued` 64 -> 312 octets; the clear is Q x
   attempt_count compares. Timing of enqueue, drain and clear against the
   slot version: open with the benchmark work (open item 8).
3. DNS-H3 (must-fix, reuse core's `fold_case_spec`): confirmed, fixed in
   `d68c5cee9b`.
4. CROSS-H1 (shared `Uint::run` and the DNS header bench loop):
   confirmed as the shared cause (the DNS lane posted it on every board
   at 19:50). Open: main's codec, not this lane's files; the bench
   fixture's sibling loop goes in with DNS-H1 once `Uint::run` exists.
5. CROSS-H2 (HTTP/2 and SSH ring arithmetic against core's deque):
   rejected for this lane: the DNS engine has no ring buffer (no ring
   type or wrap arithmetic in `engines/dns/src`; its queues are core's
   `Queue`).

Fable round-26 check (`WakeRun.lean`), handled in round 27:
1. `wake_opening`'s conjunct `0 < 10000` compares two literals and never
   names the lookup's `next`: confirmed. Fixed in round 27: the conjunct
   is now `tcpOpened.lookups = [tcpOpenPending] ∧ tcpOpenPending.next <
   10000 ∧ 10000 < tcpOpenPending.request.deadline`, so both comparisons
   are about the one lookup of the witness state (stronger, not weaker:
   the old literal facts follow). `#print axioms`: `propext`,
   `Classical.choice`, `Quot.sound`.

Astra file, rechecked in round 27: no section added since round 26 (last
is the 19:50 codec note); every finding has a verdict below.

Fable round-25 check (`WakeRun.lean`), handled in round 26:
1. `wake_start` and `wake_held` never reach `lookupTime`'s open branch or
   `closeTime`, and `wake_held` (0 at time 0) would pass a `wake` that
   returned 0 whenever anything is pending: confirmed. Fixed in
   `a1b2fcbf98` with two witnesses through `wake_spec`, each nonzero. The
   finding's first state needed one correction: on `tcpOpened` itself the
   output queue holds the `Connect`, so the spec's `wake` is `now` (0);
   the witness uses the state after the drain, where it is the open's
   timeout 10000. The second uses a server connection (`idle_run` at
   4999 ms, wake 5000), because a client connection's idle timeout is
   always 0 in the spec (`negotiatedIdle` is never set), so `tcpConnected`
   has no state with nothing outstanding and a nonzero close time.

Astra file, rechecked in round 26 (sections after 19:07 without a
verdict: "Main moved" 19:30, "use what main already has" 19:40, "codec
gap" 19:50):
- 19:30 main moved: merged in round 25 (`57fb35da20`); main has not moved
  since (`5a98eb194c`).
- 19:40 use main's shared code: checked every engine module against
  core. Confirmed one private copy: `message::fold` duplicated core's
  `domain_names::fold_case` (and its proof); replaced (round 26). Not
  copies: `table.rs` keeps the spec's ordered lists (order-preserving
  removal, `List.filter`), where core's `Table` has vacant-or-full rows at
  stable positions and no order; `slots.rs` is a list in stable slots
  with an order array, which core does not have; `rtt.rs` is the RFC 1035
  7.2 per-server RTT cache, not core's RFC 6298/9002 estimators;
  `names.rs` is the engine's owned wire name, and core's domain-name
  functions compare label lists, not names read through message pointers.
  The engine already uses core's `Queue`.
- 19:50 codec gap: confirmed in both places. DNS-specific part (the
  per-message 32 KiB and 16 KiB tables and their moves) fixed in
  `958ca07725`. Shared part: the `layout!` reader in `codec/src/layout.rs`
  costs 1740 instructions for the 12-octet DNS header (145 per octet; one
  `settle` per octet and no bulk `run` for fixed-width integer fields),
  about hickory-proto's whole decode. Posted on every other board
  (BOARDS.md) on 2026-11-18 with the profile, call site and planned fix.
  The shared fix itself (branch `rebuild/codec-perf` from main,
  re-proving `CodecMeaning` `Record.lean`, `RecordWork.lean`, `Uint.lean`)
  is open: it is outside this lane's files, so it needs the coordinator
  to start that branch (open item 8).

Fable round-24 check (`Serve.lean`, `HeldRun.lean`), handled in round 25:
1. One-sided at the handle limit: confirmed (`serve_query_spec` asked
   `next_handle + 1 < 2^64` for every decision, `serve_query_refused`
   covered `u64::MAX` only for `keep`, so a drop or an immediate reply at
   `u64::MAX` had no theorem). Fixed in `d05a73a8c0` as proposed: the
   premise is `specAct … = .keep → …`; `serve_query_cases` is the
   partition. The `InputFits` clause for `message` takes the same
   conditional form, for `qr = false` only (open item 2).
2. The refusal is not a spec step: confirmed. Option B taken (owner
   decision 1 makes the counter a machine limit on the run, a hypothesis,
   not a spec transition; option A would add a machine limit to the
   engine spec, which no approved decision covers). `refused_witness`
   builds a related state at `u64::MAX` with a kept query, so the
   theorem's premises are not empty (`d05a73a8c0`).
3. The held-question runs start with a direct `serve_query` call, not a
   `Dns.step`: confirmed, open. Closes with `Input::Message` (open item
   5): restate each run with `Dns.step sliceOctets st0 (.Message (.Udp
   serverEp peerEp) m 24#usize) = ok (none, st1)` through
   `step_refines`.

Astra file (`reviews-62b/findings/rebuild-engine-dns.md`), rechecked in
round 25. New since round 24: the owner's requests for differential
tests (18:50) and performance (18:55), the Sol note (19:00) and the
coordinator's note (19:05); every earlier finding already had a verdict.
- Differential tests: done (`c4334fa266`, round 25 under Done). Re-checked
  here: all 31 scenarios pass on the current engine; the one ignored
  expectation is wrong, not the engine (RFC 5452 section 9.2: "the
  well-known port 53 … or 1024 and above" is allowed; the spec's
  `UsablePort` and `Config::usable_port` admit 53). No (a) or (b) row, so
  nothing changes what is proved. Reply-side scenarios wait for
  `Input::Message`.
- Performance: measured. The engine's query cycle is 1580 instructions
  with no allocation. Must-fix, open: the DNS codec
  (`protocols/dns`, this lane's codec crate) encodes in 3.35 times and
  decodes in 4.14 times hickory-proto's instructions on a 44-octet
  message; the profile points at the 32 KiB compression-chain table and
  the 16 KiB suffix history set up per message, and at the validating
  re-parse before emission (report above). A fix keeps the validation
  and re-proves the codec theorems it touches; not started (open item 8).
- Sol for bulk: followed for the differential tests.

Astra hourly review 20261118-1907 (added during round 25; rechecked
against the code, spec and RFC in round 25):
- DNS-H1 (must-fix, truncated UDP reply at a 65535 offer): confirmed.
  RFC 2181 section 9 says to query again with a mechanism "that will
  permit larger replies"; the offer is the requestor's reassembly limit
  (RFC 6891 6.2.3) and the responder may use a smaller UDP limit of its
  own (6.2.4, 6.2.5), so TCP can still carry the answer. Fixed in
  `dc03807c95`: the engine spec's `classify` TC arm is `if p.tcp then
  finish truncated else tcp`; Rust `reply::truncation`, the Rust test,
  `classify_header_spec` and `DnsRefinesProtocol.classify_tc` follow,
  statements unchanged. The protocol spec's `Dns.TcReplyHandling`
  already allows a requery at the TCP limit, so it is unchanged; it still
  allows finishing at a 65535 UDP limit, which the engine no longer
  takes. The step-4 dispatch must keep `retryTcp`'s transmission and
  budget, and a later TCP truncation finishes once (with `message_step`).
- DNS-H2 (authority scan twice, AA last, end past the table): confirmed.
  Fixed in `2d937e8545` (single pass, AA first, end capped at `R`;
  `referral_loop_spec`, `referral_spec` unchanged). The measurement it
  asks for (AA set, SOA near the front, NS near the end) needs a reply
  workload: open with item 8.
- DNS-H3 (codec encode, decode and combined path): confirmed (the same
  numbers as this round's report); open, item 8. The `History` storage
  it sketches is a candidate, not built.
- CROSS-H1 (benchmark boundaries; DNS row: parsed query retention,
  Answer and expiry with outstanding handles, matched-reply
  classification at realistic RR counts, against hickory): confirmed as
  direction, open with `Input::Message` (item 8): the public step cannot
  deliver a query or a reply yet; Answer and expiry can be measured only
  on rows `serve_query` holds, which no public input reaches.
- CROSS-H2 (`Pulls.append_runs` for DHCP, TLS and HTTP/2 adapters): not
  DNS; nothing to do here.

Fable round-23 check (`f402578421..647a6b14e8`), both fixed in round 24:
1. No run or state with a held question exercised `answer_step`'s
   `answer` branch, the tick's `AnswerAll.answer` or the SERVFAIL expiry:
   confirmed (`serve_query` has no caller from `Dns.step`, so every state
   the engine reaches from `Dns::new` holds no question;
   `engine_stale_answer_run` changes nothing). Fixed in `59201da920` as
   proposed, at the `Rel` level: `held_start` (from `Dns.new` through
   `serve_query_spec`, `Rel creditConfig st1 heldState`, `heldState`
   reachable by `receive`), then `held_answer_run` (a),
   `held_expire_run` (b), `held_tick_run` (c), each through
   `step_refines` and a drain whose output is `Output::Respond` on the
   listener's route with the RCODE the finding names. Open, with
   `Input::Message` (open item 5): replace `held_start`'s direct
   `serve_query` call by `Input::Message` through `rustEngine` from
   `E.start`.
2. The handle-limit refusal was stated only below `serve_query`
   (`keep_question_refused`): confirmed (at `next_handle = u64::MAX` the
   spec's `Receive.question` is still enabled, so the engine's drop is a
   machine limit on the run, owner decision 1). Fixed in `82fc03e221`:
   `serve_query_refused` through `serve_query`, `server_action` and
   `reply_route`, also concluding the spec's `question` step there. Open,
   with `message_step`: `s.nextHandle + 1 < 2^64` in `InputFits` for
   `message`, and `message_refused` at `Dns.step` level in the shape of
   `tick_refused` (no output, state unchanged).

Astra (`reviews-62b/findings/rebuild-engine-dns.md`): rechecked in round
24, unchanged since round 23 (last section the 17:09 hourly review, its
verdicts below); no finding without a verdict. `rebuild/lints` is still
not in main.

Astra hourly review 20261118-1709 (`reviews-62b/findings/rebuild-engine-dns.md`,
added after round 22; rechecked against the code and spec in round 23):
- DNS-H1 (held-question storage): confirmed. Every held question is
  counted in `retainedCredits` (`DnsEngineSpec.lean:928`), `ServerRoom`
  bounds it below `maxRetained` before a message is taken, and `Rel.capQ`
  gives `maxRetained ≤ Q`, so the rows always fit a `Q`-row table and no
  new const generic `K` is needed. Fixed in `f402578421`: the table is a
  `Queue<Asked<B>, Q>` (`room_of_held`, `retained_eq` with the asked
  length). A separate table sized `min(maxPending, maxQueued,
  maxRetained)` would only save memory; it belongs with the build-in-place
  choice (open item 1). The boundary test with unequal budgets and the
  busy-versus-keep difference need the `question` write and
  `Input::Message`: open, with the `qr = false` write.
- DNS-H2 (`Origin::Query` and zone replacement): confirmed.
  `answerQuestion` passes the row's zone snapshot to `serverOutput`, and
  `availableAddresses` does not depend on the RCODE, so step 5 does not
  "replace only the plan". `Origin::Query { octets, rcode }` with an
  empty address list is exact now only because no zone exists (`askedView`
  zones `[]`). The design under open item 2 is corrected: step 5 gives the
  row an owned snapshot handle and moves what the reply needs into the
  output. The two-zone witness is step 5's.
- CROSS-H1 (export the input sequence and call equations, reuse the last
  reached state): confirmed as direction. `send_run`, `port_run` and
  `malformed_run` state every run equation and intermediate state; the
  reply run that continues `send_run`'s last state needs `Input::Message`
  (open, Checks 3).

Fable round-22 check: no findings were passed to this round.

Fable round-21 check: no findings.

Astra (`reviews-62b/findings/rebuild-engine-dns.md`): rechecked in round
22, no finding without a verdict (unchanged since round 19). `rebuild/lints`
is still not in main.

Fable round-20 check: no findings.

Astra (`reviews-62b/findings/rebuild-engine-dns.md`): rechecked in round
21, no finding without a verdict (unchanged since round 19). The strict
lints section applies once main contains `rebuild/lints`; it does not yet
(`git merge-base --is-ancestor rebuild/lints main` fails). The new code
adds no two-state field or argument.

Fable round-19 check (`64c137f81d..63526c9507`), both fixed in round 20:
1. `malformed_step`'s FORMERR branch had no Lean run: confirmed (every run
   used `Malformed` only as a ruled-out `Respond` case). Fixed in
   `09794396c1`: `malformed_run` from `Dns.new` through `step_refines`
   (`InputBelow` with `UdpBelow`, `ServerRoom`, `MalformedBelow`;
   `OctetsOk`), ending in `Output::Respond` whose `emitView` is the
   FORMERR and whose route is the listener's; `engine_malformed_run`
   through `E` exercises `Covered (.malformed ..)`, the `InputFits`
   clause and `failView_encode` (inside `rust_step`). Kernel evaluation
   was not needed: the failure view comes from the `Recovers` fact.
2. `accepts_admitted_exists` gained three premises (`hsrc`, `h53`,
   `hlv`), so engines `Dns.new` starts with a foreign source or no port-53
   listener had no admitted spec configuration: confirmed. Fixed in
   `57dfb16806` as proposed: `Dns::new` refuses those cases, `Accepts`
   carries them (`TablesValid`), `new_starts` is still an iff, and the
   statement is again `Accepts L S A C Q c → ∃ cfg, Agrees c cfg ∧
   Admitted cfg`, with the real listener and unicast tables.

Astra (`reviews-62b/findings/rebuild-engine-dns.md`): rechecked in round
20, no finding without a verdict (unchanged since round 19).

Fable round-18 check: no findings.

Astra (`reviews-62b/findings/rebuild-engine-dns.md`): rechecked in round
19, every finding in the file (DNS-1..3, the 13:18 and 14:41 hourly
reviews and their cross-engine hints) has a verdict below; nothing new.

Fable round-17 check, both fixed in `28a7bbc98c`:
1. `messageFits_of_below` lost the case of a table smaller than 5,956
   rows: confirmed. The general lemma is back as `messageFits_of_count`
   (`hR : answer + authority + additional ≤ R`), and
   `messageFits_of_below` (`maxRecords ≤ R`) is derived from it through
   `records_le_of_below`. Nothing was weakened.
2. No run shows `reply_lookup_spec`'s matching branch: confirmed.
   `Witness.send_run_reply`: `Dns.new` and `send_run`'s four steps, the
   spec trace's reply in a Rust message with `message::RECORDS` rows
   (`replyMsg_fits`), and `reply_lookup sliceOctets st4 r m = ok 0`
   (`queryMatches` rules out the count, the state has one lookup).

Astra hourly review 20261118-1441 (rechecked against the code this round):
- DNS-H1 (quality): confirmed as a direction, and the implementation
  follows it. `ReplyMatches` (any attempt with the route, ID and size)
  and `recordRtt` (exactly one attempt on the route, across IDs) are
  different questions, and the cache key leaves out the local port while
  the route does not. `sole_send` counts by route only and `RttFor`
  compares the local address only (`record_rtt_spec` proves both against
  the spec). The two cases are Rust tests now
  (`two_transmissions_on_one_route_give_no_rtt_sample`,
  `the_rtt_key_is_the_local_address_without_its_port`). As Lean runs from
  `Dns.new` they need `Input::Message`: open, brief Checks 3, with the
  run that replaces the hand-built `witness`.
- CROSS-H1 (HTTP/3 and MPTCP admission): not DNS; nothing to do here.

Fable round-16 check (`MessageFits.lean`):
1. `messageFits_of_below` held only under `hR` (record count ≤ `R`), so a
   message with more than `R` records fit no `Message B R`, and
   `opt_ttl`'s `at < R` skip had no theorem: confirmed. Fixed in
   `a51e687e35` by the first proposed fix: the octet bound is proved
   (`records_le_of_below`, 5,956), `messageFits_of_below` takes
   `maxRecords ≤ R.val`, and the Rust table size `message::RECORDS` is
   5,956 (`records_room`, `messageFits_of_below_records`). Every message
   the spec admits fits the engine's size, so the `at < R` skip never
   fails on an admitted message. The engine type gains `R` in the design
   commit, which must use `RECORDS`. Size note for that commit: a
   `Record` is 16 octets, so the table is 95,296 octets per held message;
   if results keep their message until drained (design point below),
   consider rows in caller storage behind the handle.

Astra (`reviews-62b/findings/rebuild-engine-dns.md`): rechecked this
round, no finding without a verdict (the file's last section is the
13:18 hourly review, verdicts below).

Fable round-15 check (`DnsNameReads.lean`), both fixed in `6feedc1107`:
1. Record positions unconstrained (`RowsAt`, `decodeRecords_reads`
   dropped the position chain; a root owner read at `msg.length`):
   confirmed. Strengthened as proposed: `decodeRecord_reads` returns
   `s` = owner field end + 10 and `e = s + RDLENGTH` (`RecordAt`), and
   `RowsAt msg pos rows rs e` is the chain; `decodeWith_reads` threads it
   from 12 through the questions (`QuestionsAt`, also pinned) to the end
   of the message. `Ends` requires every field octet inside the message,
   so a read past the end is no longer a field.
2. `RDataReads` catch-all `True` (SOA, MINFO, extension formats):
   confirmed. Every format with a name field now states where its names
   read (SOA's and MINFO's second name at the first one's end, extension
   names through `NamesAt` from `decodeRDataNames_reads`, which keeps
   them); `True` stays only for A, NULL, WKS, HINFO, TXT, AAAA and
   unknown, which have no name field.

Astra (`reviews-62b/findings/rebuild-engine-dns.md`): no finding without
a verdict this round; every one is recorded below.

Fable round-14 check (cc84ad68b3..92c6011399):
1. `port_run` left `q1`, `opt1` of lookup 7's drained query free:
   confirmed, fixed in `eb292ba49b` (the conjuncts `send_run` states).

Astra hourly review 20261118-1318:
- DNS-H1 (must-fix): confirmed. `InputFits` admitted only valid names and
  `badName`, so other invalid names fell out of `Runs`, and the spec gives
  them `badLookup`, `duplicateHandle` and `busyLookup`. Those read only the
  handle, so the normalization holds. Fixed in `f4663b30b7` as the finding
  proposes: the Rust gets `normLookup l`, `transition_normLookup` carries
  the spec step back to `l`. The valid-name round trip is unchanged
  (`normLookup_of_valid`).
- DNS-H2 (speedup): confirmed (`table.rs` `Transmission` and `PortTaken`
  answer different questions; a port-owner index can narrow only the UDP
  check). Open, part of the Rust cleanup item (the `fresh` and `PortTaken`
  scans), which waits on the build-in-place choice: a 65,536-entry owner
  table adds to the 2.07 MiB engine. Its proof needs exclusivity across
  handles and the reservation kept until a lookup's last attempt is gone.
- CROSS-H1: confirmed for `Covered`, which step 6 deletes (it is named and
  kept separate, as asked). Rejected for `InputFits`: owner decision 1
  makes machine limits an explicit hypothesis on the run, which is what
  `Runs` carries, with `default_fits` and the runs as non-vacuity. DNS-H1
  removed its one non-machine clause.
- CROSS-H2: confirmed as direction, open: Holds, Room and wake are step 6;
  prove one observation through a state-changing step when they land.

Fable round-13 check (5d36ab19c9..cc84ad68b3):
1. `witness_steps` dropped the drain's `Reach`: confirmed, fixed in
   `e1ed238aca` (`Reach { sent d with output := [] }` from the drain's
   `step_refines`).
2. `witness` is a hand-built state no run from `Dns.new` reaches:
   confirmed, carried over, open. Closed by brief Checks 3 after step 4:
   once `Input::Message` exists, replace `witness` by a run from `Dns.new`
   (lookup, entropy, tick, drain, `Tick 3000`, message, drain, lookup,
   entropy) ending in `Rel creditConfig st again`, and delete the
   hand-built state.
3. `lost_run`'s three `rfl` conjuncts about spec definitions: confirmed,
   fixed in `e1ed238aca`: `∃ p ∈ live st6.lookups, p.attempt_count.val = 1
   ∧ p.next.val = 10000` and `∃ p ∈ live st7.lookups,
   p.attempt_count.val = 0 ∧ p.next.val = 0`, from `Rel` (`row_of_view`).

Fable round-12 check (5117f2a7ff..5d36ab19c9):
1. `witness_steps`' connection-loss conjunct did nothing (no connection in
   the state): confirmed. Conjunct deleted, and replaced by a real run,
   `lost_run` (`TickRuns.lean`): from `Dns.new` through `tcp_run`'s TCP
   send with the query still queued, `Closed 1` gives `tcpLost`
   (`lose_eq`): the transmission is gone (`pLost.attempts = []`), the
   lookup is due at once (`pLost.next = now`), the queued query is dropped
   (the next `Drain` returns `none`), and the connection row is removed
   (`connection_count` 1 before, 0 after).
2. Hand-built RTT state with value 0 (floor delay, `udp_delay` never run on
   a non-empty cache): confirmed. The spec trace (`DnsSpecTrace.lean`) now
   ticks 3000 ms before the reply, so the row holds 3000. `witness` is the
   state one step earlier (`again`: fresh lookup in slot 1, the draw, the
   row), and `witness_steps` runs `Tick 0` and `Drain` through
   `step_refines`: the spec state is `sent d` with `4500 ≤ d ≤ 6000`
   (`again_forced`), and the engine row's `next` is `3000 + d`. The range
   excludes the 2000 ms floor and the 7500 ms no-history delay, so an
   engine that ignored the row either way would not relate. The exact
   value (4500, the least `TimeoutOk` allows, `udp_delay_spec`) is not
   exposed by the refinement, which leaves the choice inside `RetryDelay`
   to the engine. The state itself stays hand-built until a run from
   `Dns.new` writes the row through `Message` (brief Checks 3, after
   step 4). Open there.
3. `rust_refines` covers no run with a reply: confirmed, and already
   stated as partial. It covers the query-sending side only. Closed by
   steps 4 and 5 (the four inputs, `Covered` deleted). Open.

Fable round-11 check (a4da25b968..5117f2a7ff), all fixed in `48f6bd5fd2`:
1. `witness`/`witness_steps` deleted (the only `Rel` state with an RTT
   row): restored in `Witness.lean`, retargeted at the current `Rel`,
   beside the runs. Delete them only when a run from `Dns::new` writes an
   RTT row through `Message` and sends a second lookup with the RTT-based
   delay (brief Checks 3, after step 4).
2. `discard_run` did not start from `Dns::new`: now `discard_steps` is
   universal (every `st7` with `Rel` and spec reachability of the
   `tcp_run` end state), and `discard_run` states `Dns.new` and
   `tcp_run`'s seven steps before the six of `discard_steps`.
3. Refusal side of `reduceUdp` half stated: `reduceUdp_enabled_iff`
   (a spec transition on `.reduceUdp` exists iff `ReduceAllowed`), and
   `reduceUdp_refused` now also concludes `¬ ∃ o t, Transition …`.

Fable round-10 check:
1. Tick case with a send never met by a run: fixed, `send_run`
   (`9f6330b132`); hand-built witness deleted, stale header gone.
2. Closing branch of `close_if_idle`/`close_idle` unwitnessed: fixed,
   `idle_run` (keep at 4999, close at 5000, `Close` drained, table empty).
3. `tick_step`'s `AnswerAll` and `idleDue_view`'s asked disjunct proved
   only for `asked = []`: open, correction 6, closed by steps 4-5 (when
   `Input::Message` adds the Rust `Asked` row, `Rel.asked`, `zones`,
   `nextHandle` become views; re-prove `idleDue_view` with the held-question
   table and `tick_step` with a real `AnswerAll`).

Earlier Fable checks: round-9 1, 2 fixed, 3 fixed this round
(`send_run`). Round-8 3 closed (`send_run`). Round-7 1, 3, 4 closed
(`send_run`, `tcp_run`); 6, 7 layers owner.

Astra (`reviews-62b/findings/rebuild-engine-dns.md`):
- DNS-1, DNS-2, DNS-3: confirmed and fixed in round 5.
- DNS-D1: confirmed in part, open, protocol spec (RFC 5452 9.2 MUSTs).
- DNS-D2: confirmed, open, layers owner (per-query binding).
- DNS-D3: fixed in `5cb615f186` (checked Tick, two-sided refusal); its
  constructor-to-query witness is `send_run` this round.
- DNS-S1 (new): confirmed and done: `ReduceUdp` on a pending query with
  real credits, from `Dns.new`, with the size change on the next query
  (`discard_run`); `tick_refused` already pairs `tick_step`. `Rel.ports`
  is not a caller assumption: `new_initial` derives it from `Accepts`.
- DNS-S2 (new): confirmed as direction; it is correction 6 and step 5.
  `reduce_row_spec` is the stable-slot row-update lemma to generalize
  for reply updates. Open.
- DNS-S3 (new): agrees with brief step 4 (one parsed-message view, split
  by QR, count `message` only when both sides land). Open.
- Speed review, cross-engine item 1 ("write the last call site first"):
  confirmed and done for DNS: `rust_refines` is the composition over the
  production `Dns::step`, with each case's step theorem as the argument.
  Items 2-5 are cross-engine; nothing DNS-specific to fix now.

## Open, in the brief's order

Checks 2 is complete since round 14 (`port_run`, `tcp_run`,
`exhausted_run`), and step 1 item 9 with it.

1. Step 3 is done but for the Rust cleanup commit the brief lists before
   step 4 (engine built in place, names out of `Input::Lookup`, the
   320-byte `Output`, the `fresh` and `PortTaken` scans). Still waiting,
   rounds 14 to 16: the build-in-place choice below has no answer from
   Fable, and the brief makes the four one commit. Astra DNS-H2 (the port
   owner index) joins the scans part. Not started:
   it is one redesign that changes `Lookup`, `Attempt` and `Output`, so
   `lookupView`, `encodeLookup`, the Tick proofs (`Udp.lean`,
   `Ports.lean`, `Send.lean`) and the runs all move with it. Design
   points to settle first:
   - Names out of `Output::Query` conflicts with Astra DNS-3, fixed by
     materializing the question in the output. Options: keep the
     materialized question (DNS-3) and accept the size, or return the
     output borrowing the engine (`Output<'_>`) so the slot cannot be
     reused while it is held; check the borrow shape translates first.
   - Building in place: safe Rust has no placement; `Dns::new` builds the
     arrays inline (`L` slots of `Pending`, `C` connections, a 1024-row
     RTT table). An `init(&mut self, config)` on an engine the caller
     allocates once (for example in a `Box`) keeps `new_initial`'s shape.
   - `fresh` and `PortTaken`: a per-port owner table (65,536 entries)
     makes the UDP check constant time; `Rel` then needs that table as a
     view of the attempts' local ports.
   Measure `size_of` for `Pending`, `Output`, `Input` and `Dns`, and the
   send, tick and expiry costs at `L = 255`, `A = 128`, `S = 4`, before
   and after.
   Measured in round 13 (before): `Pending<4, 128>` 8,136 octets,
   `Attempt` 56, `Queued` 48, `Output` 312, `Input<4>` 368,
   `Dns<255, 4, 128, 256, 256, 4, 4>` 2,167,592 (2.07 MiB). `Dns::new`
   returns that by value: it does not fit the 2 MiB stack of a Rust
   spawned thread, so building in place is a correctness fix at these
   sizes, not only speed. Safe Rust (`unsafe_code = "forbid"`) has no way
   to allocate the first engine without building it once; the options are
   an `init(&mut self, config)` that resets an engine the caller already
   holds (which still has to be built once somewhere), or tables the
   caller owns, passed in by generic storage parameters (FV
   over generic parts). That choice needs Fable.
   On `Output`: the 255-octet name in `Output::Query` is one copy per sent
   query, and the caller encodes the name into the datagram anyway. My
   recommendation is to keep it (Astra DNS-3), and take names out of
   `Input::Lookup` only if the caller-owned-storage design is chosen.
2. Step 4: messages and Malformed (design in this file and a translation
   spike first; DNS-S3). Done on the spike's type, independent of the
   cleanup: every header read the reply side needs (ID, QR, AA, TC,
   RCODE) is the decoder's (`Message.lean`), and since round 15 `name_is`
   is the comparison of a decoded name without case, at offset 12 or at
   any position `RowsAt`/`RDataReads` gives (`NameWalk.lean`,
   `DnsNameReads.lean`, `NameMatch.lean`). The fuel bound is proved from
   decoding (`k ≤ msg.length`); it is no longer a layers item.
   Since round 16 (`MessageFits.lean`, `OptRead.lean`): `MessageFits`,
   the `InputFits` clause for `message`, is exactly the spec's
   `MessageBelow` for a slice handle and any `R` with room
   (`messageFits_below`, `messageFits_of_below`), and every read
   `classify` makes is proved on it: TC, RCODE (`full_rcode_spec`, with
   OPT's extended RCODE), OPT present (`has_opt_spec`), the answer rows'
   name/type/class/TTL and the authority rows' types (`answer_row`,
   `authority_row`), AA, and a CNAME target (`name_is_cname`).
   Since round 17 `ReplyMatches` is done, both sides (`reply_lookup_spec`,
   `Reply.lean`); `message_step` uses its position for the spec's `p`.
   Since round 18 `recordRtt` is done (`record_rtt_spec`, `Rtt.lean`) and
   `classify` up to the answer section (`classify_header_spec`,
   `Classify.lean`): every piece of step 4 that does not need the alias
   area or the design commit is in place. What is left of `classify` is
   its `Answer` branch: `normalize` (TTL cap) of the answer records,
   `chase` over them with the lookup's `seen` and aged `aliases`, then
   `referral` (the authority rows' types and AA, `authority_row`) and the
   NXDOMAIN/NODATA/canonical choice. `chase` needs the per-lookup alias
   area (owned CNAME rows: owner name, TTL, target; sized from
   `workLimit`, `DnsAliasCapacity.lean`), which is part of the design
   commit. The reads it makes are proved: an answer row's name, type,
   class and TTL (`answer_row`) and a CNAME target through `name_is` at
   `data_start` (`name_is_cname`).
   Since round 19 the engine type has `B`, `Output::Respond` exists with
   its malformed origin, and `malformed` is done both sides (it needed
   only `B`, `Respond`, the listener and unicast tables, and
   `ServerRoute`; the build-in-place choice does not touch it, so it went
   ahead under "do everything else"). What is left of the design commit:
   `Origin::Query` (a held `message::Message<B, R>` and the answer plan),
   the Rust `Asked` row (handle, route, the held query, deadline; zones
   with step 5), real `Rel.asked`/`Rel.nextHandle`, the per-lookup alias
   area, and `R = RECORDS` on the engine type. The server side's
   `listening_spec`, `reply_route_spec` and `connected_spec` are what the
   `qr = false` `Receive` constructors need besides `immediateError`,
   `serverSizeOk` and `keepQuestion`. Since round 22 `immediateError`,
   `serverSizeOk` and the whole `qr = false` decision are done both sides
   (`ServerRead.lean`, `ServerAction.lean`: `server_action_spec` with
   `specAct_drop`/`_respond`/`_keep`). What is left of the server side is
   the state it writes, the held-question part of the design commit. It
   does not widen the lookup row, so it does not wait on the cleanup.
   Since round 23 the held-question table is real state (`f402578421`,
   under Done): `Origin::Query`, the `Asked` rows in a `Q`-row queue,
   `next_handle`, `Rel.asked`/`Rel.nextHandle` as views, expiry,
   `AnswerAll` and `Input::Answer` proved over arbitrary rows.
   Since round 23 the `qr = false` write is done too (`d201a39f88`, under
   Done): `serve_query_spec` is a `Receive` step for every decision, on
   any related state, with `ServerRoom` and `next_handle + 1 < 2^64`.
   What the server side still needs is only its caller: `message_step` is
   `connected` (else `staleMessage`), `touch` (`touch_spec`; `ServerRoom`
   is unchanged by it, `retained_touch`), then cases on QR, with
   `serve_query_spec` on the touched state for `qr = false`. When
   `Input::Message` lands, `InputFits` for `message` takes `MessageFits`
   (with `R = message::RECORDS`), the route endpoints and, for `qr =
   false` only, `specAct … = .keep → s.nextHandle + 1 < 2^64` (Fable
   round-24 finding 1: replies never take a handle, and a drop or an
   immediate reply at the limit is a step; use `serve_query_cases`);
   remove the `dead_code` allowance on `serve_query`. The
   `qr = true` side (classify with `chase` and the alias area;
   `consumeAttempt` is done since round 28) is what holds `message` back.
   - Step 5 (Astra 17:09 DNS-H2, verdict below): the zone snapshot is
     not only the plan. `answerQuestion` passes `a.zones` to
     `serverOutput`, whose `availableAddresses` does not depend on the
     RCODE. With zones the `Asked` row gains an owned snapshot handle and
     `Origin::Query` carries what the reply needs (the snapshot handle and
     the plan, or the owned response fields); expiry and immediate errors
     keep their empty address list. Today both are exact only because no
     zone exists (`askedView` zones `[]`, `availableAddresses [] = []`).
   Then the rest of the design commit after the cleanup. The closing shape
   is in place: when `message`
   lands, add its Rust input, its `encode` case and `InputFits` clause
   (message size, route endpoints), drop it from `Covered`, and extend
   `rust_step`'s case analysis (none: it goes through `step_refines`).
   `reachable_attemptsCurrent` is ready for the reply side. Step 5: zones
   and Answer (DNS-S2, correction 6). Step 6: full `Obligations` over 15
   inputs (`Covered` removed), `wake`, Holds/Room.
3. Round-19 follow-ups: both done in round 20 (`malformed_run`,
   `engine_malformed_run`; `tables_valid` in `Dns::new`).
4. The reply-side row mutators for the header-decided outcomes. Done in
   round 21: `retryClassic` (`ednsFallback`, `retry_classic_spec`),
   `retryTcp` (`truncated`, `retry_tcp_spec`), `removeServer`
   (`serverFault`, `remove_server_spec`). `finish` with a failure
   (`ednsFail`, `.finish (.failed .truncated)`, and the header-decided
   failures) is `finish_spec`. `consumeAttempt`, the second half of
   `serverFault`, done in round 28 (`consume_attempt_spec`); it had waited
   on the design point below, settled by option (a):
   - The spec's `consumeAttempt` removes the answered transmission from
     the lookup and leaves the output queue alone. A reply can arrive
     while that transmission's query is still queued (the spec takes a
     `message` input at any time; an off-path peer can send one). The
     queued query then names no transmission. `Rel.output`'s `QueryLive`
     needs every queued query to name a transmission of the lookup in its
     slot, because the engine reads a queued query's question from that
     slot when it drains it, and `finish` and the retries drop a lookup's
     queued queries by slot (`QueryFor`), where the spec keeps a query
     that names no transmission (`clearQueries` matches by route and ID).
     So after `consumeAttempt` the engine cannot keep the spec's queue:
     after a later `finish` the spec still sends the orphaned query, and
     its slot may by then hold another lookup with another question.
   - Done in round 28 with option (a) (Astra 21:07 DNS-H2): see Done.
     The rest of this item is the history of the choice.
   - Options: (a) `Queued::Query` keeps its own question (as
     `Output::Query` has since Astra DNS-3), and `finish` drops by route
     and ID: about 260 more octets per queue entry, `Q` entries.
     (b) Change the engine spec: `consumeAttempt` also drops the queued
     query of the transmission it removes (it is a retransmission of a
     query that is now answered; RFC 1035 section 7.1 and RFC 7766
     section 7 give no reason to send it, and dropping it changes no
     reply). This is a choice in `DnsEngineSpec.lean`, not the protocol
     spec. Its proofs that mention `consumeAttempt` (`DnsEngineSpec`
     around `serverFault`, `sameHeld`) need re-checking.
     (c) Keep the answered transmission's row in the engine, unmatched,
     until its query drains; it does not survive `finish` for the same
     reason as above.
     My recommendation is (b). Not implemented: it changes a spec file no
     approved decision covers.
   With `classify_header_spec` and `reply_lookup_spec` the done mutators
   give the `qr = true` constructors other than `finish` with data,
   `canonical` (both need `chase` and the alias area, design commit) and
   `serverFault` (both halves done since round 28: `remove_server_spec`
   and `consume_attempt_spec`). The server index `retryTcp` and
   `removeServer` need is done since round 24:
   `reachable_remoteServed` (`ServedRemotes.lean`) puts `remoteFor s
   route` among `p.request.servers`, and `Remove.server_index` turns that
   into an index below `serverCount p`. Since round 24 `referral` is done
   both sides too (`referral_spec`), so what is left of `classify`'s
   `Answer` branch is `normalize`, `ageRecords` and `chase` over the alias
   area (design commit), and the final NXDOMAIN/NODATA/canonical choice,
   which reads only RCODE (`full_rcode_spec`), `referral` and `sameName`.
5. Witness runs that need `Input::Message` (brief Checks 3): Fable
   round-13 finding 2 (replace the hand-built `witness`), Astra 14:41
   DNS-H1's two runs (two sends on one route give no RTT sample; two
   lookups on different local ports with one key give the mean), and
   Fable round-23 finding 1: `HeldRun.held_start` calls `serve_query`
   directly; replace it by `Input::Message` through `rustEngine` from
   `E.start`, then the three held-question runs from there (Fable
   round-24 finding 3 says the same: state each with `Dns.step
   sliceOctets st0 (.Message (.Udp serverEp peerEp) m 24#usize) = ok
   (none, st1)` through `step_refines`). Also with `message_step`:
   `message_refused` (Fable round-23 finding 2), and the reference
   scenarios the differential report lists as waiting for
   `Input::Message` (hickory resolver `name_server_pool.rs`,
   `caching_client.rs`, dnspython `test_query.py`, `test_message.py`).
   Astra 21:07 DNS-H2's run: send,
   a reply before the drain, the lookup removed, its slot reused for
   another name, and the original query drained with its own question, all
   through `Dns.step`.
6. Step 5: `replaceZones`, the zone snapshot handle in `Asked` and
   `Origin::Query` with `availableAddresses` travelling with it (Astra
   17:09 DNS-H2), `ZonesValid` decided in Rust, `primaryAuthorityPlan`
   with fuel `workLimit`; the two-zone witness. Once zones can be
   non-empty, `answer_step`, `answer_all_spec` and expiry need the real
   plan (`answerQuestion_no_zone` stops applying), so the whole authority
   path lands as one input. Started in round 27: the design is under
   "Step 5 design" below, and its one spec obligation that is not Rust
   (deciding `RDataOnLoad` from literal octets) is proved
   (`DnsZoneLoad.provisioned_onLoad_iff`). Round 28: the Rust flat-name
   reads are done (`zones.rs`, `FlatNames.lean`). Round 29: the zone set's
   layout (`RecordAt`, `RecordsAt`, `ZoneAt`, `zoneAt_wire`), the split
   `zone_valid_iff` (`Zone.Valid ↔ ZoneFieldsOk ∧ ZoneRest`), and the
   checks that need no comparison of records: `zone_fields_ok_spec`
   (all of `ZoneFieldsOk`) and `has_apex_ns_spec` (`ZoneRest`'s first
   clause). Next, in this order:
   - the rest of `ZoneRest`, each a scan over the records in the
     pattern of `has_apex_ns_loop_spec`: exactly one SOA, owned by the
     origin, whose MNAME is the primary (MNAME is the first name of the
     SOA RDATA, at the RDATA start, `FlatAt`); `A6PadsOnLoad` (TYPE 38,
     CLASS 1: the prefix length octet and the first address octet);
     `RDataOnLoad` as `length < 2^16` under `Provisioned`
     (`provisioned_onLoad_iff`; the 4-octet length field is already read
     by `record_end`); one TTL per set and no duplicates (pairs of
     records: `sameSet` needs `covered`, the first two RDATA octets of
     TYPE 24 and 46; `sameRecord` needs `Dns.RData.canon` of literal
     RDATA, which folds the case of the names inside it, so a
     per-format name walk); the CNAME rule; `Dns.ZoneNxtUnique`. The
     scans after the SOA one are good Sol jobs once one pair scan is
     proved.
   - then `zones_valid`: every zone (a walk of zones with `zone_end`),
     the pairwise origin/CLASS rule, `localTargetsOK`;
   - the authority functions, `availableAddresses`, then
     `Input::ReplaceZones` with `Rel.zones` as a view and the answer path
     on the real plan.
7. Step 6: `wake` is done (round 25, `wake_spec`, `WakeRun.lean`). Left:
   remove `Covered` (needs `message` and `replaceZones`), Holds and Room,
   and the Machines lift (`core/verification/Machine.lean` takes `wake :
   A → Option U64`, which `wake_spec` gives through `sat`).
8. Performance, must-fix (owner, 18:55): the codec (`protocols/dns`)
   encode was 3.1 times and decode 3.4 times hickory-proto's instructions
   on a 44-octet message. Round 26 (`958ca07725`) removed the per-message
   tables and moves: with kept storage encode is 10842 (1.9 times) and
   decode 5456 (3.1 times). What is left: (a) the shared codec's
   `layout!` reader, 1740 instructions for the 12-octet header (posted on
   every board; the fix is a `rebuild/codec-perf` branch from main, not
   this lane's files: a bulk `run` for fixed-width integer fields and a
   settle that does not re-test every field per octet, with
   `CodecMeaning` re-proved); once it lands, `ReadMessage::run` can hand
   header octets to the header reader in bulk (tried in round 26: no
   effect today, because the `u16` parsers' `run` takes nothing);
   (b) encode's second pass, which re-parses the assembled message to
   check it (kept, as the owner asked); a cheaper check would validate
   while emitting, which changes when errors appear, so it needs a design
   choice. Since 23:45 (coordinator) (a) has an owner,
   `rebuild/codec-perf`; merge its commits when they are posted (none
   past main at the end of round 29). Table: `engine-dns-target/msgs/dns-codec-perf-r26.md`. Also on the
   engine side: `outstanding` (used by `close_if_idle` and `wake`) scans
   the asked queue, every lookup's attempts and the output queue per
   connection; a per-connection count of outstanding work would make it
   constant time, and belongs with the cleanup commit's scan work (open
   item 1).

## Step 4 design (round 13), with its translation spike

Spike: `src/message.rs` (no caller yet) translates with no axioms (494
generated lines), and `DnsEngineRust/Message.lean` proves `octet_spec`
and `truncated_spec` (TC is `Dns.decodeHeader`'s `tc` of the handle's
octets).

- The received message is `message::Message<B, R>`: the octets behind an
  owned handle `B: Octets` (one method, `octets(&self) -> &[u8]`; Aeneas
  makes it a structure with one function, no law), the question's
  position, and at most `R` record rows (owner-name position, type, class,
  TTL, RDATA start and end), answers first, then authority, then
  additional, with the three counts. `Input::Message { route, message,
  size_bytes }` moves the handle into the engine.
- Its view is the decoded message: `msgView m = the ok value of
  Dns.decodeWith receiverProfile (octetsView (octets m))`. The spec's
  `InputBelow` for `.message` already says the bytes decode to `m`. The
  engine never decodes: the rows are the decoder's positions. What the
  engine needs of a message, `MessageFits` (an `InputFits` clause, owner
  decision 1): the handle returns its octets, the octets decode, the
  rows are the positions `decodeRecords` visits, at most `R` rows. The
  codec adapter in the layers builds it (brief step 6 gives the adapter to
  the layers), so no codec law stands in the engine proof.
- Each read is the decoder's read of the same octets, proved once:
  header fields (`truncated_spec` done; ID, QR, AA, RCODE the same
  shape), a row's fixed fields (`be16`/`be32` at the decoder's position),
  and names through `name_is`: it follows pointers (each goes to an
  earlier name field, so fuel = message length suffices) and compares
  labels without ASCII case (`foldCase`, `Dns.Name.canon`). Its theorem:
  for a position where `readLabels` succeeds with the decoder's table,
  `name_is` is `sameName` of the decoded name and the engine's name.
- `classify` (`DnsEngineSpec.lean:1193`) needs exactly: TC, RCODE, OPT
  present (a row of type 41 among the additional rows), the answer rows'
  name (`name_is` against `current`), type, class and TTL, the authority
  rows' types, AA, and for `chase` a CNAME row's target, which is a name
  field at `data_start` (`name_is` there). Design the reply code around
  that list (`src/reply.rs`).
- `Result.data` hands rows back: `Output::Result { handle, message, rows
  }` carries the handle `B` back with the indexes of the data rows; its
  view is the decoded records at those rows. Open point for the design
  commit: `Output` and the queue then hold `B` (no longer `Copy`), and a
  queued result holds its message until drained, so the engine holds at
  most `Q` messages. The alternative is one held message, with the result
  drained before the next message is taken (the spec queues results, so
  that needs an Interface room rule, not an engine shortcut).
- `aliases` and `seen` are the only copies: owned CNAME rows (owner name,
  TTL, target) in a per-lookup area sized from `workLimit`
  (`DnsAliasCapacity.lean`).
- The engine type gains `B` and `R`: every `Dns L S A C Q P X` in the
  proofs gains them, mechanically. Do it in the design commit with
  `Output::Respond`, the Rust `Asked` row, and `Rel.asked`,
  `Rel.nextHandle` (and `zones`, step 5) as real views (correction 6).

## Step 5 design (round 27)

The brief: zones are trusted configuration, held through an owned handle
the world supplies and cloned into each held question; `ZonesValid`
decided in Rust; `answerQuestion` runs `primaryAuthorityPlan` with fuel
`workLimit`. The layout below is this lane's; the handle-ownership point
at the end is open.

- The zone set is literal octets behind the handle (the `message::Octets`
  trait the engine already has). Per zone: the origin name (labels with
  their length octets, then the root octet), CLASS (2 octets), the
  primary name, the record count (4), then the records. Per record: the
  owner name, TYPE (2), CLASS (2), TTL (4), RDATA length (4, not 2:
  literal RDATA can pass 2^16 octets, and that record then fails
  `RDataOnLoad`), and the RDATA in literal form (`flatRData`: names in
  full, no pointers). The engine reads names and fields in place, as it
  reads a received message.
- The view decodes those octets. For an accepted set it is exactly the
  spec's zones: `ZonesValid` contains `RDataOnLoad`, which says the
  literal RDATA decodes back to the record's RDATA.
- `RDataOnLoad` from the octets. The engine sees `flatRData r.rdata`,
  not `r.rdata`, and two RDATA values can share a literal form, so it
  cannot compare. Round 27 proved that it never needs to:
  `DnsZoneLoad.provisioned_onLoad_iff` says that for every record of a
  set the host provisions (`Provisioned`, the `InputBelow` clause of
  `replaceZones`), `RDataOnLoad r ↔ (flatRData r.rdata).length < 2^16`.
  The engine checks the length. The proof goes through `Encodes`
  (`Dns.decode` reads every RDATA inside its message,
  `decode_records_from`); `RDataValid` alone is not enough
  (`caa_window_past_end`: a decode window past the octets' end).
- Names the wire cannot hold (an empty label, a label longer than 255
  octets) are invalid, so a set holding one is rejected whatever else it
  holds. `encode` writes such a name as one reserved invalid form and the
  proof shows the outcome (`rejectZones`) is the same, as `normName` does
  for lookup names (round 15).
- Order: flat-name reads in Rust (`same_name` and `below` on two names in
  the octets, with core's `fold_case`), each with its spec; the
  `Zone.Valid` checks (`A6PadsOnLoad`, `ZoneNxtUnique`, the SOA and NS
  rules, TTL and duplicate rules), `localTargetsOK`; `bestZone`,
  `Zone.cuts`/`cutFor`/`authoritative`/`eligible`/`exists`/`source`,
  `answerIn`, `dnameFor`, `primaryAnswerIn` and `primaryAuthorityPlan`;
  `availableAddresses`; then `Input::ReplaceZones`, `Rel.zones` as a view,
  `askedView` reading the row's snapshot, and `answer_step`,
  `answer_all_spec` and expiry on the real plan, with the two-zone
  witness (Astra 17:09 DNS-H2).
- Open: how a held question keeps its snapshot. The brief says clone the
  handle into the row, which puts a `Clone` bound on the handle type
  (Aeneas translates it as a trait method; for the slice handle of the
  runs it copies the slice). The other choice is a small snapshot table
  with a count of the rows that use each entry. The brief's choice is the
  default unless Fable says otherwise.
- Cost: an answer walks the zone octets (the spec does the same over its
  lists). An index over owner names is a later performance step that
  keeps the same view.

## For the layers owner

- `UdpProvisioned` (`layers/DnsLayers.lean`) assumes UDP holds a binding
  of every source address on every usable port; the fix is a per-query
  bind in the DNS-over-UDP adapter (owner decision 11). Astra DNS-D2.
- Fable round-7 finding 6: no witness for `reachable_connect_opens`'s
  host hypotheses.
- Fable round-7 finding 7: `witnessUdp` is hand-built and stops at
  `sendResult`; build it by bind transitions once decision 11 lands.

## For the trace-check owner

- Add an `adUnauthenticated` clause to `Diagnose.lean` using
  `DnsTrace.adRuleFailures` (`AdRule.lean`), if the clause list should
  cover server-specific rules.

## Owner decisions (crm/ideas/lane-decisions-20261118.md, all made)

- Decision 1: machine limits as an explicit run hypothesis (`InputFits`
  and `Runs` in `Closing.lean`), fail closed past them (`tick_refused`;
  `rustEngine` leaves the state unchanged on an input outside `InputFits`;
  `reduceUdp_refused` for inputs outside `InputBelow`). Non-vacuous:
  `default_fits` and `engine_send_run`. The DNS engine spec's `InputBelow`
  is unchanged; the clock limit is 2^62 ms.
- Decision 11: per-query port binding in the layers package; RFC 5452 9.2
  MUSTs in the DNS protocol spec (Astra DNS-D1).

Spec items found, not changed: `ServerRoute` lets a UDP reply go from a
unicast address of another family than the client's when the listener is
not a unicast address (server side, no Rust yet). Spec decision 6 (one
draw slot) left as it is.

## Checks at the end of round 28

Engine: cargo test (47 unit, `difftest` 31 pass and 1 ignored), clippy
`-D warnings` (`--no-deps`, all targets), fmt; `cargo xtask aeneas
engine-dns` regenerated, `--check` unchanged, no `axiom` in the
translation. Full package `lake build --wfail` on the merge, after the
queue change and after `consume_attempt` (no `sorryAx`); `#print axioms`
on `same_name_spec`, `below_spec`, `finish_spec`, `send_spec`,
`restart_spec`, `rel_clear_row`, `rel_set_row`, `consume_attempt_spec`,
`step_refines`, `rust_start`, `rust_refines`: `propext`,
`Classical.choice`, `Quot.sound`. Gate (`gate.sh`, once,
record `verify-runs/1795071461815164509.json`, this worktree, commit
`a1b3b9d48f`): translations passed, then the same infrastructure refusal
as rounds 26 and 27 ("Lake did not complete its protocol" at Mathlib's
post-update hooks during workspace startup,
`lake-workspaces/c46cf623fa420f5e/startup.log`). No Lean error from this
package; the package's own `lake build --wfail` passes. For
infrastructure.

## Checks at the end of round 27

No Rust changed. `cargo xtask aeneas --check engine-dns`: unchanged.
Full package `lake build --wfail` (4967 jobs, no `sorryAx`), with the new
`DnsZoneLoad` target; `#print axioms` on `wake_opening`,
`decodeRData_reloads`, `decode_records_from`, `reloads_of_canon`,
`wireValid_reloads`, `provisioned_onLoad_iff`: `propext`,
`Classical.choice`, `Quot.sound` (some only the first and last). Gate
(`gate.sh`, once, record `verify-runs/1795066921816533284.json`, this
worktree, commit `8b58f0e08b`): translations passed, then the same
infrastructure refusal as round 26 ("Lake did not complete its protocol"
at Mathlib's post-update hooks during workspace startup,
`lake-workspaces/c46cf623fa420f5e/startup.log`). No Lean error from this
package. For infrastructure.

## Checks at the end of round 26

Engine: cargo test (44 unit, `difftest` 31 pass and 1 ignored with its
verdict), clippy `-D warnings` (`--no-deps`, all targets), fmt; `cargo
xtask aeneas engine-dns` (only `label_is_loop` changes, importing core's
`fold_case`), no `^axiom`; full package `lake build --wfail` (4964 jobs,
no `sorryAx`); layers package builds; `#print axioms` on `wake_opening`,
`wake_idle`, `fold_spec`: `propext`, `Classical.choice`, `Quot.sound`.
Codec (`fictionet-proto-dns`): cargo test (30), clippy, fmt; `cargo xtask
aeneas proto-dns` then `--check` unchanged, the same 12 translation
axioms as before; `protocols/dns/verification/proofs` `lake build
--wfail` (4101 jobs, script `engine-dns-target/lake-proto.sh`);
`cargo check -p fictionet --all-targets`. Gate (`gate.sh`, once, record
`verify-runs/1795062655852194573.json`, this worktree, commit
`ec381f390a`): refused as infrastructure, a different failure from
rounds 12 to 25: "Lake did not complete its protocol" during the gate
workspace's startup (log `lake-workspaces/c46cf623fa420f5e/startup.log`:
stale `protocols/ssh` build files removed, missing spec manifests, then
Mathlib's post-update hooks, where it stops). No Lean error from this
package. For infrastructure.

## Checks at the end of round 25

cargo test (44 unit tests pass; `difftest` 31 pass, 1 ignored with its
verdict), clippy `-D warnings` (`--no-deps`, all targets), fmt, `cargo
xtask aeneas engine-dns` then `--check` (unchanged), no `^axiom` in the
translation, full `lake build --wfail` of the package (4942 jobs, no
`sorryAx`), `#print axioms` on `serve_query_cases`, `rel_next_handle`,
`limit_keep`, `refused_witness`, `close_if_idle_spec`,
`close_idle_spec`, `next_to_view`, `opens_wake_view`,
`lookup_wake_spec`, `lookups_wake_loop_spec`,
`connections_wake_loop_spec`, `wake_spec`, `wake_start`, `wake_held`,
`referral_loop_spec`, `referral_spec`: `propext`, `Classical.choice`,
`Quot.sound` only. After the classify change (`dc03807c95`) the
package and the layers package (`layers.sh`, 3784 jobs) both build;
`specs/endtoend` and `protocols/dns/verification/proofs` do not mention
`classify`. Gate (`gate.sh`, once,
record `verify-runs/1795058693468024605.json`, this worktree, commit
`c4334fa266`): the same pin-check refusal as rounds 12 to 24 (`expected
the pinned Aeneas Lean library at
aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`),
no Lean error. For infrastructure.

## Checks at the end of round 24

cargo test (43 pass), clippy `-D warnings` (`--no-deps`, all targets),
fmt, `cargo xtask aeneas engine-dns` then `--check` (unchanged), no
`^axiom` in the translation, full `lake build --wfail` of the package
(4928 jobs, no `sorryAx`), `#print axioms` on `serve_query_refused`,
`keep_inv`, `held_reach`, `held_start`, `held_answer_run`,
`held_expire_run`, `held_tick_run`, `reachable_served`,
`reachable_remoteServed`, `authority_has_loop_spec`,
`authority_has_spec`, `referral_spec`: `propext`, `Classical.choice`,
`Quot.sound` only. Gate (`gate.sh`, once, record
`verify-runs/1795057082492837816.json`, path of this worktree, commit
`36cfa7e8dc`, translations unchanged): the same pin-check refusal as
rounds 12 to 23 (`expected the pinned Aeneas Lean library at
aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`),
no Lean error. For infrastructure.

Process note: one command this round ran a bare `cat > /dev/null` by
mistake (it read an empty stdin and wrote nothing). Nothing in the
repository was affected.

## Checks at the end of round 23

cargo test (42 pass), clippy `-D warnings` (`--no-deps`, all targets),
fmt, `cargo xtask aeneas engine-dns` then `--check` (unchanged), no
`^axiom` in the translation, full `lake build --wfail` of the package
(4918 jobs, no `sorryAx`), `#print axioms` on `connected_spec`,
`expire_asked_loop_spec`, `expire_asked_spec`, `advance_spec`,
`plan_no_zone`, `answerQuestion_no_zone`, `answer_row_spec`,
`answer_all_loop_spec`, `answer_all_spec`, `answer_step`, `tick_step`,
`step_refines`, `rust_refines`, `engine_send_run`,
`engine_malformed_run`, `engine_stale_answer_run`, `keep_question_spec`,
`keep_question_refused`, `serve_query_spec`: `propext`,
`Classical.choice`, `Quot.sound` only. Gate (`gate.sh`, once, record
`verify-runs/1795055046878302289.json`, path of this worktree, commit
`f402578421`, translations unchanged): the same pin-check refusal as
rounds 12 to 22 (`expected the pinned Aeneas Lean library at
aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`),
no Lean error. For infrastructure.

Process note: three commands this round used a redirect from or to
`/dev/null` with no effect (`cat >> /dev/null < /dev/null`, a `sed -i
'…r /dev/stdin'` fed `/dev/null`, a bare `cat > /dev/null`). Nothing in
the repository was affected.

## Checks at the end of round 22

cargo test (39 pass), clippy `-D warnings` (`--no-deps`, all targets),
fmt, `cargo xtask aeneas engine-dns` then `--check` (unchanged), no
`^axiom` in the translation, full `lake build --wfail` of the package
(4892 jobs, no `sorryAx`), `#print axioms` on `opts_up_to_two_spec`,
`other_version_spec`, `last_question_type_spec`, `immediate_error_spec`,
`server_size_ok_spec`, `server_action_spec`, `specAct_drop`,
`specAct_respond`, `specAct_keep`: `propext`, `Classical.choice`,
`Quot.sound`. Gate (`gate.sh`, once, record
`verify-runs/1795047875376424797.json`, path of this worktree, commit
`f2eb3c23f0`, translations unchanged): the same pin-check refusal as
rounds 12 to 21 (`expected the pinned Aeneas Lean library at
aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`),
no Lean error. For infrastructure.

Process note: one command this round ran `python3 -I /dev/null` by
mistake (it ran nothing). Nothing in the repository was affected.

## Checks at the end of round 21

cargo test (37 pass), clippy `-D warnings` (`--no-deps`, all targets),
fmt, `cargo xtask aeneas engine-dns` then `--check` (unchanged), no
`^axiom` in the translation, full `lake build --wfail` of the package
(4876 jobs, no `sorryAx`), `#print axioms` on `spend_spec`,
`rel_set_row`, `rel_clear_row`, `reduce_row_spec`, `restart_spec`,
`retry_with`, `retry_classic_spec`, `retry_tcp_spec`, `others_live_rows`,
`others_tried_rows`, `othersLive_view`, `othersTried_view`,
`leave_round_spec`, `leaveRound_view`, `removedView_mark`,
`remove_server_spec`: at most `propext`, `Classical.choice`,
`Quot.sound`. Gate (`gate.sh`, once, record
`verify-runs/1795047246957253838.json`, path of this worktree, commit
`c55c2b6434`): the same pin-check refusal as rounds 12 to 20 (`expected
the pinned Aeneas Lean library at
aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`),
no Lean error. For infrastructure.

Process note: three commands this round broke the shell rules by
mistake, all no-ops: `cat >> src/tests.rs.new < /dev/null` (an empty
file, deleted at once), a `python3 -c "print(1)"` discarded to
/dev/null, and a `cat > /dev/null < /dev/null`. Nothing in the
repository was affected.

## Checks at the end of round 20

cargo test (33 pass), clippy `-D warnings` (`--no-deps`, all targets),
fmt, `cargo xtask aeneas engine-dns` then `--check` (unchanged), no
`^axiom` in the translation, full `lake build --wfail` of the package
(4860 jobs), `#print axioms` on `new_starts`, `accepts_admitted`,
`new_initial_of_accepts`, `accepts_admitted_exists`, `badOctets_view`,
`malformed_run`, `engine_malformed_run`, `rust_refines`: at most
`propext`, `Classical.choice`, `Quot.sound`. Gate (`gate.sh`, once,
record `verify-runs/1795045897829304424.json`, path of this worktree,
commit `09794396c1`): the same pin-check refusal as rounds 12 to 19
(`expected the pinned Aeneas Lean library at
aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`),
no Lean error. For infrastructure.

Process note: one command this round used an empty heredoc by mistake; it
created an empty file under the target's `tmp/`, deleted at once. Nothing
in the repository was affected.

## Checks at the end of round 19

cargo test (32 pass), clippy `-D warnings` (`--no-deps`, all targets,
bench included), fmt, `cargo xtask aeneas engine-dns` then `--check`
(unchanged), no `^axiom` in the translation, full `lake build --wfail` of
the package (4852 jobs), `#print axioms` on `listening_spec`,
`connected_spec`, `query_header_spec`, `reply_route_spec`,
`malformed_step`, `step_refines`, `encode_view`, `failView_encode`,
`rust_step`, `rust_refines`, `default_fits`, `accepts_admitted_exists`,
`engine_send_run`: at most `propext`, `Classical.choice`, `Quot.sound`.
Gate (`gate.sh`, once, record `verify-runs/1795044951388165144.json`,
path of this worktree, translations unchanged): the same pin-check
refusal as rounds 12 to 18 (`expected the pinned Aeneas Lean library at
aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`),
no Lean error. For infrastructure. The record's commit is `264d1d8a0a`:
the gate started before the round's commit, on the same tree.

Process note: three commands this round broke the shell rules by mistake:
an empty `cat >> file < /dev/null` (appended nothing), a `python3 -I
/dev/stdin < /dev/null` that ran nothing, and a no-op `python3
-I -c "print(1)"` inside a grep command. Nothing in the repository was
affected.

## Checks at the end of round 18

cargo test (31 pass), clippy `-D warnings` (`--no-deps`, all targets),
fmt, `cargo xtask aeneas engine-dns` then `--check` (unchanged), no
`^axiom` in the translation, full `lake build --wfail` of the package
(4830 jobs), `#print axioms` on every new theorem
(`messageFits_of_count`, `send_run_reply`, `find_from_spec`,
`remove_all_spec`, `push_front_spec`, `remembered_spec`,
`predicted_spec`, `saturating_sub_val`, `recordRtt_udp`,
`sole_send_spec`, `rtt_mean_spec`, `remember_spec`, `record_rtt_spec`,
`classify_header_spec`): at most `propext`, `Classical.choice`,
`Quot.sound`. Gate (`gate.sh`, once, record
`verify-runs/1795043152399067071.json`, path of this worktree, commit
`79ff781b33`): the same pin-check refusal as rounds 12 to 17 (`expected
the pinned Aeneas Lean library at
aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`),
no Lean error. For infrastructure.

Process note: at the start of this round one command again used an empty
heredoc by mistake; it created and at once deleted an empty file under
the target directory. Nothing in the repository was affected.

## Checks at the end of round 17

cargo test (26 pass), clippy `-D warnings` (`--no-deps`, all targets),
fmt, `cargo xtask aeneas engine-dns` then `--check` (unchanged), no
`^axiom` in the translation, full `lake build --wfail` of the package
(4816 jobs), `#print axioms` on every new theorem (`records_le_of_below`,
`records_room`, `messageFits_of_below`, `messageFits_of_below_records`,
`replyMsg_fits`, and the twelve of `Reply.lean` through
`reply_lookup_spec`): at most `propext`, `Classical.choice`,
`Quot.sound`. Gate (`gate.sh`, once, record
`verify-runs/1795041817149575960.json`, path of this worktree, commit
`da57e5fd91`, translations passed): the same pin-check refusal as rounds
12 to 16 (`expected the pinned Aeneas Lean library at
aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`),
no Lean error. For infrastructure.

Process note: one command this round used an empty heredoc by mistake; it
created and at once deleted an empty file under the target's `tmp/`.
Nothing in the repository was affected.

## Checks at the end of round 16

cargo test (25 pass), clippy `-D warnings` (`--no-deps`, all targets),
fmt, `cargo xtask aeneas engine-dns` then `--check` (unchanged), no
`^axiom` in the translation (the new `message_Message_opt_ttl_loop.lean`
included), full `lake build --wfail` of the package (4798 jobs),
`#print axioms` on every new theorem (`readLabels_ends`, `Ends.unique`,
`decodeName_reads`, `decodeRData_reads`, `decodeRecords_reads`,
`decodeWith_reads`, `decodeWith_question`, `name_is_at`,
`messageFits_below`, `messageFits_of_below`, `answer_row`,
`authority_row`, `additional_row`, `replyMsg_fits`, `name_is_cname`,
`opt_ttl_spec`, `has_opt_spec`, `full_rcode_spec`): at most `propext`,
`Classical.choice`, `Quot.sound`. Gate (`gate.sh`, once, record
`verify-runs/1795040639957791276.json`, commit `ac75cae560` of this
worktree, translations passed): the same pin-check refusal as rounds 12
to 15 (`expected the pinned Aeneas Lean library at
aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`),
no Lean error. For infrastructure.

## Checks at the end of round 15

No Rust change this round. cargo test (24 pass), clippy `-D warnings`
(`--no-deps`, all targets), fmt, `cargo xtask aeneas --check engine-dns`
(unchanged), full `lake build --wfail` of the package (4792 jobs),
`#print axioms` on `port_run`, `pointer_val`, `name_is_loop_spec`,
`name_is_spec`, `readLabels_reads`, `decodeName_reads`,
`decodeRData_reads`, `decodeWith_reads`, `walk_reads`, `name_is_reads`,
`name_is_question`, `suffixAt_encodeName`, `engine_send_run`: only
`propext`, `Classical.choice`, `Quot.sound`. Gate (`gate.sh`, once, record
`verify-runs/1795039245679986518.json`, commit `327715a0aa` of this
worktree): the same pin-check refusal as rounds 12 to 14, no Lean error.
For infrastructure.

## Checks at the end of round 14

No Rust change this round. cargo test (24 pass), clippy `-D warnings`
(`--no-deps`, all targets), fmt, `cargo xtask aeneas --check engine-dns`
(unchanged), full `lake build --wfail` of the package (4785 jobs),
`#print axioms` on `port_run` and the five header reads: only `propext`,
`Classical.choice`, `Quot.sound`. Gate (`gate.sh`, record
`verify-runs/1795037882430283096.json`, commit `01a989fc10` of this
worktree, translations unchanged): the same pin-check refusal as rounds 12
and 13 (`expected the pinned Aeneas Lean library at
aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`);
no Lean error. For infrastructure.

## Checks at the end of round 13

cargo test (24 pass), clippy `-D warnings` (`--no-deps`, all targets),
fmt, `cargo xtask aeneas engine-dns` then `--check` (unchanged), no
`^axiom` in the translation, full `lake build --wfail` of the package
(4780 jobs) and of `layers` (3784 jobs), `#print axioms` on every new
theorem and run (`lost_run`, `witness`, `witness_steps`, `octet_spec`,
`truncated_spec`: only `propext`, `Classical.choice`, `Quot.sound`).

Round 13 gate (`gate.sh`, record `verify-runs/1795037066783333024.json`,
commit `b942ca285e` of this worktree, translations passed): the same
pin-check refusal as round 12, below; no Lean error.

Round 12 gate (`gate.sh`, record `verify-runs/1795035380155971087.json`,
commit `1c0ebfd03f` of this worktree, translations passed): did not reach a
proof. Lake startup in `engine-dns-target/lean-backend` still says it
expects the pinned Aeneas Lean library at
`aeneas-private/.fictionet-comp-work__engine-dns/gate-aeneas/backends/lean`.
That path exists now and is the one the record names (commit
`6a57732d7c`), so the refusal is the gate's own pin check, not a Lean
error. For infrastructure. The Mac gate is not used in this lane.
