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
  against the private library (points the tracked manifest at it for the
  build and restores it after; never commit it changed).
- `gate.sh`: `cargo xtask verify engines/ip/verification`. Do not run
  `lake.sh` while it runs (same `.lake`).
- `splice.py TARGET START END FILE`: replace lines [START, END) with a file.
- `cargo bench -p fictionet-engine-ip --bench engine`: divan with `bench-support`.

No Agent tool was available in rounds 7 and 8, so the brief's forks (A: IPv6
Rust, B: receive proofs, C: send proofs) have not started. `Rel` changed in
round 8 (6a96621ae6, `HandleFresh`); fork from that commit or later.

## Round 8 (6a96621ae6): what changed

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
| 5 | Spec allows more silent drops (`Fits` premise; one row per table) | Confirmed, open. Plan: in `Config.Valid`, the RFC 791 / RFC 1122 3.3.2 floor (every host reassembles a 576-octet datagram: at least 70 fragment rows, ceil(556 / 8), one slot, and budget for it and its delivery), with `Checks`/`config::valid`/`checks_valid` and the witness host (F >= 70) changed together; plus `packet4_least` (step 4), which shows the engine drops only when nothing fits. No RFC floor exists for transmit rows. |
| 6 | Path MTU history keeps 548/1232 octets and H rows | Quote length: confirmed and fixed (6a96621ae6), the quote is compared on the kept octets. IPv6 deep upper header: with the quote cut to 1232 like the history, a conforming quote (RFC 4443 2.4(c)) matches exactly as it did on main. Row count: rejected, a capacity choice of the engine spec (owner capacity rule); RFC 1191 / 8201 require no history. |

## Review findings (GPT-6.2-Astra, `reviews-62b/findings/rebuild-engine-ip.md`)

| Finding | Verdict | Commit |
|---|---|---|
| IP-1 ICMP head blocks an exactly fitting successor | Confirmed, fixed | 14a8026df2 |
| IP-2 zero-row history charges discarded rows | Confirmed, fixed | 6d334c788d |
| IP-3 Identification exhaustion tested globally | Confirmed, fixed | 14a8026df2 |
| IP-4 settings theorems allow refuse-everything | Confirmed, fixed | 6d334c788d |
| IP-5 history keeps the whole backing buffer | Confirmed, fixed | f7a25bc90d |
| IP-D1 `emitIcmp` arguments; no-route payload free | Confirmed, open (next first). `emitIcmpNoRoute` has no premise on `payload`, yet the refused `o.request payload` is observable; the Rust refuses with `request_of`, whose payload is the message data (`o.message.data`), not an encoded message. Do decision 2: `Message.emitIcmp` with no arguments; add a spec function for the refusal's payload (the data the Rust gives, or require `IcmpEncoded`, then change `request_of`), prove `request_of` matches; keep `IcmpEncoded`, `Emits4/6`, `Fragments4/6`, next hop, history and queue delta for the sends; fix `IpEchoEncoded.lean:587` and `specs/endtoend/Connections.lean:143` (`.emitIcmp _ _` to `.emitIcmp`; one token in the end-to-end lane's file, say so). | |
| IP-D2 Identification from a global counter; atomic path exposes `next_id4` | Confirmed, open. Decision 2 asks for unpredictable IDs from the entropy source. Design needed: an entropy input to the sans-I/O engine (a caller-supplied draw per send or a keyed per-tuple generator), non-reuse per tuple for one MDL including retries (the `recent` table already checks this), an independent policy for atomic datagrams (RFC 6864 4.1 permits any), bounded cost, collision versus exhaustion. Spec: the RFC 7739 SHOULD in the engine spec with a named source assumption. | |
| IP-D3 IPv6 branches refused | Confirmed, open: brief step 2 (fork A). Keep the cases in the theorem; the IPv4 shortest-quote argument does not cover IPv6 errors. | |
| IP-D4 `BufferLaws.fresh` for every usize; spans; Jumbo bound | `fresh`: confirmed, fixed (6a96621ae6, `n ≤ maxDraft`; each call site's bound is proved with its step). Backing buffer accounting: rejected for received buffers (the caller's packet, held as given; the engine charges what it references, and IP-5 copied the history prefix). 2^62 clock: headroom for `now + 2 * mdl` (mdl < 2^33). Jumbo bound: confirmed, recorded under decision 1 above for step 7. | |

## Spec inputs (19 `Message` constructors)

- Rust and a two-sided step theorem (5): `setTtl`, `setHopLimit`,
  `takeReceived`, `takeTransmitted`, `releaseDelivery`.
- Rust only (14): `packet4`, `packet6` (IPv6 extension headers, fragments,
  Jumbo and Too Big with discovery refused), `linkFailure`, `tick`, `send`
  (IPv6 Jumbo and `sendFragments6` missing), `emitIcmp`
  (`emitIcmp6Fragments` missing), `probe` (stub: returns false),
  `portUnreachable4`, `portUnreachable6`, `maxSizes`, `probeSucceeded`,
  `sourceFor`, `redirect`, `advise`.
- Neither: none.

## Next, in order

1. IP-D1 and decision 2's first half (above), then IP-D2's design.
2. Fable 5's `Config.Valid` reassembly floor.
3. Rest of step 1: `sourceFor` (add `valid : (conf s.config Q S F H).Valid`
   to `Rel`, from `checks_valid` in `new_related`), `maxSizes` (needs
   `known_mtu`/`emtu_s4`/`emtu_s6`/`connected4`/`on_link_to6` against the
   spec; use `emit_spec`), `advise`, `redirect`, `probeSucceeded`; `Links`
   lemmas `insert_after` and `move_to_back` keep `LinksOk`/`ChainHolds`
   (same shape as `remove_chain`). Each as `UpperStep`.
4. Step 2 (fork A, no Lean): IPv6 Rust in new files (`walk6.rs`,
   `reassembly6.rs`, Packet Too Big in `pmtu.rs`, Jumbo send,
   `sendFragments6`, `emitIcmp6Fragments`, `probe4/6`, `probeRefused`),
   property tests against the spec functions.
5. Step 3: `tick_refines` with `tick_least`.
6. Step 4: `packet4_refines` as `LowerStep` (hypothesis
   `s.next_serial.val < 2^64 - 1`; prove `HandlesKept` and the new delivery's
   `HandleFresh`), with `stamp4_spec` (Fable 4) and `packet4_least`.
7. Step 5: `send_refines` with `put_options4_spec` (Fable 4), `emit_icmp_refines`.
8. Step 6: IPv6 proofs.
9. Step 7 under decision 1: `supports`, input domain (usize lengths, clock
   and serial below 2^64), `Obligations`, `Machines.Refines`, `Starts`, the
   horizon.
Witness runs 1 to 4 of the brief come with steps 3 to 5.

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

- Gate, round 8 (`gate-r8b.log`, record
  `engine-ip-target/verify-runs/1795031335495075017.json`, this worktree):
  `engines/ip/verification`, `engines/link/ip-verification`,
  `engines/udp/verification`, `engines/dhcp/udp-verification` and
  `engines/dns/verification/layers` build. `specs/endtoend` fails in
  `ControlRun.lean:36` and `:55` (positional `forgetDelivery`, approved
  decision 3) and `:69` (`Transition.send4` now records through
  `Machine.record`, 0437cac95b). End-to-end lane; not edited here. The first
  round-8 run failed only because the WIP `IpRustPutOptions.lean` was in the
  package; it was moved out.
- Keyed table for routes and paths, item sizes, engine in place,
  benchmarks: after step 7.
- Strict lints: `rebuild/lints` not in main as of eaa84bddbf.
