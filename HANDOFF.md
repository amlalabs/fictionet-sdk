# IP engine lane: handoff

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

No Agent tool was available in rounds 7 to 11, so the brief's forks (A: IPv6
Rust, B: receive proofs, C: send proofs) have not started. `Rel` changed in
round 11 (d4e170b67f: `Rel.issued`; step shapes conclude `HandlesStep`), and
the `Ip` fields in a636f96342 (`ids` replaces `next_id4`); fork from
a636f96342 or later.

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

Re-read in round 10: no new findings since round 8.

| Finding | Verdict | Commit |
|---|---|---|
| IP-1 ICMP head blocks an exactly fitting successor | Confirmed, fixed | 14a8026df2 |
| IP-2 zero-row history charges discarded rows | Confirmed, fixed | 6d334c788d |
| IP-3 Identification exhaustion tested globally | Confirmed, fixed | 14a8026df2 |
| IP-4 settings theorems allow refuse-everything | Confirmed, fixed | 6d334c788d |
| IP-5 history keeps the whole backing buffer | Confirmed, fixed | f7a25bc90d |
| IP-D1 `emitIcmp` arguments; no-route payload free | Confirmed. Spec fixed: `emitIcmp` has no arguments (1843f5ef1f); the refusal's payload is the encoded message, `IcmpEncoded o payload`, proved for the Rust by `request_of_spec` (d3dc2052f1, Fable round-9 finding 3) | 1843f5ef1f, d3dc2052f1 |
| IP-D1 (rest) refusal implies no admissible choice; failed attempt keeps the message | Open: `emit_icmp_refines` (step 7). Its encoding leaf, `icmp_header_spec`, is proved (d3dc2052f1). | |
| IP-D2 Identification from a global counter; atomic path exposes `next_id4` | Confirmed. Rust fixed (a636f96342): seeded stream, per-tuple check, refusal only at true per-tuple exhaustion, retry draws again, resumption once a `Recent` row expires (`expires > now` test), atomic ID 0. Open: the spec half (named source and observer assumption, `IdDrawn`), next item 1. | a636f96342 |
| IP-S1 lift storage operations into `Rel` once (`insert_after`, `move_to_back`, multi-chain frame) | Confirmed as the order of next item 3. The reuse risk it names (a reused row must not answer an old serial) is closed by serial handles, `Rel.issued` and `HandlesStep`/`HandlesRun` (d4e170b67f). | |
| IP-S2 congestion completeness (`tick_least`, then `packet4_least`) before more option lemmas | Confirmed; it is next items 5 and 6. No option leaf was added this round. | |
| IP-S3 split IPv6 work at call boundaries; entropy before proving IPv4 emission | Confirmed. Entropy Rust done first (a636f96342) so no counter-based ID is proved. IPv6 fork A not started (no Agent tool). | |
| Speed review, cross-engine 1 to 5 | Process advice. 1: `UpperStep`/`LowerStep` are the shell; kept. 2: the `bind_ok` pattern is used as described (`release_refines`); no shared kit extracted yet. 3: the `Links` frame lemmas are next item 3. 4 and 5: no change needed now. | |
| IP-D3 IPv6 branches refused | Confirmed, open: step 4 (fork A). | |
| IP-D4 `BufferLaws.fresh` for every usize; spans; Jumbo bound | `fresh`: confirmed, fixed (6a96621ae6). Backing accounting: rejected for received buffers (see round 8). Jumbo bound: under decision 1, step 10. | |

## Spec inputs (19 `Message` constructors)

- Rust and a two-sided step theorem (6): `setTtl`, `setHopLimit`,
  `takeReceived`, `takeTransmitted`, `releaseDelivery`, `sourceFor`.
- Rust only (13): `packet4`, `packet6` (IPv6 extension headers, fragments,
  Jumbo and Too Big with discovery refused), `linkFailure`, `tick`, `send`
  (IPv6 Jumbo and `sendFragments6` missing), `emitIcmp`
  (`emitIcmp6Fragments` missing), `probe` (stub: returns false),
  `portUnreachable4`, `portUnreachable6`, `maxSizes`, `probeSucceeded`,
  `redirect`, `advise`.
- Neither: none.

Rounds 10 and 11 added none to the first list. Round 11 went to the five
Fable round-10 findings (finding 5 needed a spec invariant over every
reachable state and a uniqueness proof, `IpIcmpEncodable.lean`) and to the
Rust half of the Astra must-fix IP-D2, which the round rules put before new
step theorems. `emitIcmp`'s no-route side now has its spec facts
(`no_route_refused`, `icmpEncoded_unique`).

## IP-D2 (decision 2, second half): Rust done, spec open

What RFC 6864 and RFC 7739 ask: a non-atomic IPv4 datagram's ID is not
reused for its (source, destination, protocol) within one MDL (RFC 6864 4.3,
a MUST: the spec's `FreshId` and `remember` state it); IDs SHOULD be
unpredictable (RFC 7739 5; decision 2: stated as that SHOULD in the engine
spec, the engine chooses to meet it, a counter must not satisfy it). Atomic
datagrams may carry any ID (RFC 6864 4.1).

Done in Rust (a636f96342), as described under round 11. The allocation:
first draw checked by one scan; on a hit, the tuple's bitmap, up to 8 draws
in all, then the first free value after the last draw. Refusal exactly when
all 65536 are live for the tuple. The stream moves only on commit.

Spec half, still to do (next item 1):

1. **Machine.** `Machine` gains `ids : EntropySpec.Stream` (the core spec
   stream: seed and position; `Interface.start` takes the seed from
   `Config`, which gains `idSeed`). Many positional `⟨..⟩` Machine literals
   (RfcExamples, IpSatisfiable) and `{ s with .. }` proofs move; do it in one
   commit.
2. **IdDrawn.** For a non-atomic send, the ID is the `fresh_id` choice over
   the stream: the first of the draws (low 16 bits of each `random_u32`,
   at most 8) free for the tuple, else the first free after the last; the
   successor's `ids` is advanced by the draws used. Atomic: ID 0. A counter
   fails it. Keep `FreshId` (the MUST) as is; `IdDrawn` is the engine's
   SHOULD, in the engine spec, citing RFC 7739 5.
3. **IdealIdStream.** A named assumption, same shape as DNS's
   `IdealEntropy`: the observer sees every packet sent and received, not
   the seed; under ChaCha20's PRF assumption each draw is uniform over
   0-65535 and independent of the observed traffic.
4. **Rel.** `EntropyProofs.view s.ids = m.ids` and `EntropyProofs.Inv
   Generator.chacha20 () s.ids` (core `Entropy.lean`; `new_related` already
   gets both from `with_generator_spec`).
5. **Proofs touched.** `send_refines`, `emit_icmp_refines`, the `FreshId`
   users in `IpSpecDone`/`IpProgress`/`IpSatisfiable`, the witness runs.
   Core gives `random_u32_spec` for the draws (with `chacha20_computes`).

## Next, in order

1. IP-D2 spec half, as above.
2. Fable 5 floor, budget half: the state budget admits the reassembly of a
   576-octet datagram and its delivery. Define the peak charge from the spec
   storage functions (`Reassembly.storage` with 70 eight-octet fragments
   plus the zero record, then the delivery and its `deliver` output), add it
   to `Config.Valid`, `Checks`, `config::valid`, the host. Pairs with
   `packet4_least`.
3. Rest of step 1, each as `UpperStep` (concluding `HandlesStep`):
   `maxSizes` (needs `known_mtu`, `emtu_s4`, `emtu_s6`, `connected4`,
   `on_link_to6` against the spec; use `emit_spec`), `advise`, `redirect`,
   `probeSucceeded`; the `Links` lemmas `insert_after` and `move_to_back`
   keep `LinksOk`/`ChainHolds` (Astra IP-S1: one frame lemma per mutator).
   Put them in `IpRustQueries.lean` next to `sourceFor`.
4. Step 2 (fork A, no Lean): IPv6 Rust in new files (`walk6.rs`,
   `reassembly6.rs`, Packet Too Big in `pmtu.rs`, Jumbo send,
   `sendFragments6`, `emitIcmp6Fragments`, `probe4/6`, `probeRefused`),
   property tests against the spec functions.
5. Step 3: `tick_refines` with `tick_least`.
6. Step 4: `packet4_refines` as `LowerStep` (hypothesis
   `s.next_serial.val < 2^64 - 1`; prove `HandlesStep`, the new delivery's
   `HandleFresh`, `Rel.issued` for the new row, and `HandleIssued s'
   (.Deliver d h)` for every `Deliver` it queues: Fable round-10 finding 4),
   with `stamp4_spec` (Fable 4) and `packet4_least`. Every ICMP message it
   queues (echo replies, `report`/`error_action`) proves the `OutgoingIn`
   conjuncts. Then the witness runs (Fable round-10 finding 3, round-8
   finding 2): (a) an echo request in, `Rel` with a non-empty ICMP queue,
   `emit_icmp`, `take_transmitted`; (b) a delivery, `take_received`,
   `release_issued` taken (`m.delivered` from `[d]` to `[]`), then refused,
   with the run as a `HandlesRun`.
7. Step 5: `send_refines` with `put_options4_spec` (Fable 4; WIP in
   `engine-ip-scratch/wip/IpRustPutOptions.lean`), `emit_icmp_refines`
   (IP-D1 rest; encoding `icmp_header_spec`, refusal `request_of_spec`;
   the spec side of "refused only when no route" is `no_route_refused` and
   `icmpEncoded_unique` in `IpIcmpEncodable.lean`). `Rel` gives each
   waiting message `OutgoingIn`, hence an encoding through
   `icmp_header_spec`, so the step theorem needs no run hypothesis.
   `port_unreachable4/6` prove the `OutgoingIn` conjuncts of the message
   they queue.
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

- Gate, round 11 (`engine-ip-scratch/gate-r11.log`, record
  `engine-ip-target/verify-runs/1795038172528238479.json`, this worktree at
  a636f96342): translations pass; `engines/ip/verification`,
  `engines/link/ip-verification`, `engines/udp/verification`,
  `engines/dhcp/udp-verification` and `engines/dns/verification/layers`
  build. `specs/endtoend` fails in `ControlRun.lean:36`, `:55`, `:69` and
  `HttpPhysical.lean:68`, the same four as in rounds 8 to 10 (`forgetDelivery`
  by value, `send4` shape, maximum recursion at `ip_send`). All four belong
  to the end-to-end lane and were not edited here.
- No Agent tool in round 11 either, so forks A to C have not started.
- Keyed table for routes, paths and `recent` (the ID check is an O(H) scan
  per send), item sizes, engine in place, benchmarks: after step 9.
- Strict lints: `rebuild/lints` not in main as of 64c137f81d.
