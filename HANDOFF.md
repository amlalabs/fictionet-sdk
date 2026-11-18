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

No Agent tool was available in rounds 7 to 10, so the brief's forks (A: IPv6
Rust, B: receive proofs, C: send proofs) have not started. `Rel` changed in
round 10 (d3dc2052f1: `OutgoingIn` states type, reserved octets, family and
draft bound); fork from d3dc2052f1 or later.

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
| IP-D2 Identification from a global counter; atomic path exposes `next_id4` | Confirmed, open. Design below (next item 1); not implemented. | |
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

Round 10 added none to the first list: the round went to the four Fable
round-9 findings, and finding 3 needed the encoding proof
(`IpRustEncode.lean`), which is also the encoding step of `emitIcmp`.

## IP-D2 design (decision 2, second half): proposal, not implemented

What RFC 6864 and RFC 7739 ask: a non-atomic IPv4 datagram's ID is not
reused for its (source, destination, protocol) within one MDL (RFC 6864 4.3,
a MUST: the spec's `FreshId` and `remember` already state it); IDs SHOULD be
unpredictable (RFC 7739 5; decision 2: stated as that SHOULD in the engine
spec, the engine chooses to meet it, a counter must not satisfy it). Atomic
datagrams (DF set, not fragmented) may carry any ID (RFC 6864 4.1).

1. **Source.** core's `entropy::Stream` (ChaCha20), seeded at construction
   from a new `config.id_seed : [u8; 32]` that the stack draws from its root
   stream (one fork per engine). No per-send driver input, so sans-I/O and
   `step_progress` are unaffected. Two forks: one for non-atomic IDs, one for
   atomic IDs, so atomic traffic reveals nothing about the non-atomic draws
   (Astra IP-D2). `next_id4` goes away.
2. **Allocation.** Draw 16 bits. If the (tuple, ID) is live in `recent`,
   draw again, at most 8 draws; after that, probe upward from the last draw
   for an ID free for the tuple (at most 65536 probes). The probe finds a
   free ID or proves true exhaustion (65536 live IDs for the tuple), and
   only exhaustion refuses: the refusal side of `send_refines` is then
   exactly "no fitting FreshId". A retry is a new send and draws again; the
   `recent` entry expires after one MDL and the ID is free again.
3. **Cost.** Membership in `recent` for a tuple is a scan of `H` rows today,
   so a draw costs O(H). The keyed table for routes and paths (deferred to
   after step 10) gives `recent` a keyed lookup too; until then the cost is
   bounded by 8 scans plus the rare probe.
4. **Spec.** `Machine` gains the two stream positions (seed and counter, as
   `EntropySpec` states a stream). `FreshId` gains `IdDrawn`: the ID is the
   first draw of the non-atomic stream that is free for the tuple, else the
   probe's result, and the step advances the stream by the draws used.
   Unpredictability is a named assumption `IdealIdStream`: the observer sees
   every packet the engine sends and receives, but not the seed; under the
   generator's PRF assumption each draw is uniform over 0-65535 and
   independent of all observed traffic (same shape as DNS's `IdealEntropy`).
   A counter fails `IdDrawn`.
5. **Proofs touched.** `send_refines`, `emit_icmp_refines` (step 7) and the
   witness runs; the `FreshId` users in `IpSpecDone`/`IpProgress` gain the
   stream in their state.

This choice (an engine-held stream, not DNS's `Input.entropy` draw queue)
is mine; DNS takes draws as inputs because its port and ID binding live in
the layers package. Fable or the owner may prefer one shape for both.

## Next, in order

1. IP-D2 per the design above (Rust, spec `IdDrawn`/`IdealIdStream`, the
   tests: two tuples, true single-tuple exhaustion).
2. Fable 5 floor, budget half: the state budget admits the reassembly of a
   576-octet datagram and its delivery. Define the peak charge from the spec
   storage functions (`Reassembly.storage` with 70 eight-octet fragments
   plus the zero record, then the delivery and its `deliver` output), add it
   to `Config.Valid`, `Checks`, `config::valid`, the host. Pairs with
   `packet4_least`.
3. Rest of step 1, each as `UpperStep`: `maxSizes` (needs `known_mtu`,
   `emtu_s4`, `emtu_s6`, `connected4`, `on_link_to6` against the spec; use
   `emit_spec`), `advise`, `redirect`, `probeSucceeded`; the `Links` lemmas
   `insert_after` and `move_to_back` keep `LinksOk`/`ChainHolds`. Put them
   in `IpRustQueries.lean` next to `sourceFor`.
4. Step 2 (fork A, no Lean): IPv6 Rust in new files (`walk6.rs`,
   `reassembly6.rs`, Packet Too Big in `pmtu.rs`, Jumbo send,
   `sendFragments6`, `emitIcmp6Fragments`, `probe4/6`, `probeRefused`),
   property tests against the spec functions.
5. Step 3: `tick_refines` with `tick_least`.
6. Step 4: `packet4_refines` as `LowerStep` (hypothesis
   `s.next_serial.val < 2^64 - 1`; prove `HandlesKept`, the new delivery's
   `HandleFresh`, and `HandleIssued s' (.Deliver d h)` for every `Deliver`
   it queues: Fable round-8 finding 1 part 2 and round-9 finding 2), with
   `stamp4_spec` (Fable 4) and `packet4_least`. Every ICMP message it
   queues (echo replies, `report`/`error_action`) proves the `OutgoingIn`
   conjuncts (`QueuedKind`, `RestOk`, one family, `8 + data ≤ maxDraft`).
   Then witness run 1 (Fable round-8 finding 2): delivery, `take_received`,
   `release_issued` taken, then refused.
7. Step 5: `send_refines` with `put_options4_spec` (Fable 4; WIP in
   `engine-ip-scratch/wip/IpRustPutOptions.lean`), `emit_icmp_refines`
   (IP-D1 rest; its encoding is `icmp_header_spec`, its refusal
   `request_of_spec`, both in `IpRustEncode.lean`). `port_unreachable4/6`
   prove the `OutgoingIn` conjuncts of the message they queue.
8. Step 6: IPv6 proofs.
9. Step 7 under decision 1: `supports`, input domain (usize lengths, clock
   and serial below 2^64), `Obligations`, `Machines.Refines`, `Starts`, the
   horizon.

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
- `UpperStep` is the last conjunct of the drain theorems' conclusion only in
  the settings; in the drains it is followed by the head fact, so destructure
  it as a nested pattern.

## Open

- Gate, round 10 (`engine-ip-scratch/gate-r10.log`, record
  `engine-ip-target/verify-runs/1795035672680648701.json`, this worktree at
  d3dc2052f1): `engines/ip/verification`, `engines/link/ip-verification`,
  `engines/udp/verification`, `engines/dhcp/udp-verification` and
  `engines/dns/verification/layers` build. `specs/endtoend` fails in
  `ControlRun.lean:36`, `:55`, `:69` and `HttpPhysical.lean:68`, the same
  four as in rounds 8 and 9 (`forgetDelivery` by value, `send4` shape,
  maximum recursion at `ip_send`). All four belong to the end-to-end lane
  and were not edited here.
- No Agent tool in round 10 either, so forks A to C have not started.
- Keyed table for routes, paths and `recent`, item sizes, engine in place,
  benchmarks: after step 9.
- Strict lints: `rebuild/lints` not in main as of 64c137f81d.
