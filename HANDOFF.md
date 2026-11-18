# IP engine lane: handoff

Branch `rebuild/engine-ip` in this worktree. The brief is
`fictionet/crm/ideas/lane-briefs-fable-20261118/ip.md` (Fable, 2026-11-18).
It replaces the IP section of `rust-engines-review-fable-20261118.md`; that
review's "Header for every round-3 brief" still applies. Owner decisions 1
(`Obligations` for fixed-size engines) and 2 (`Message.emitIcmp` naming its
output) are not decided as of 2026-11-18: step 7 (`Obligations`,
`Machines.Refines`, `Starts`) and `emit_icmp_refines` wait on them.

Scratch scripts (not in the repo):
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-ip-scratch/`.

- `env.sh`: sources `cand6j-env.sh` from inside this worktree, so
  `AENEAS_LEAN` is this worktree's private Aeneas Lean library
  (`aeneas-private/engine-ip/aeneas-lean-private`). Every script sources it.
- `cargo.sh`: cargo test, clippy `--no-deps -D warnings`, fmt `--check`.
- `aeneas.sh [--check]`: `cargo xtask aeneas engine-ip` with the pinned translators.
- `aeneas-all.sh`: one Aeneas run without `-abort-on-error`, every failure listed.
- `lake.sh [targets]`: `lake build --wfail` of `engines/ip/verification`
  against the private library. The tracked `lake-manifest.json` names the
  shared library; the script points it at the private copy for the build and
  copies the tracked file back after. Never commit it changed. The first
  build after a fresh private copy rebuilds core and codec (about 40 min).
- `lake-iso.sh`: the older isolated copy (`engine-ip-target/lean-backend`);
  `lake.sh` replaces it.
- `gate.sh` (run with `bash gate.sh`): `cargo xtask verify engines/ip/verification`.
  About 20 to 30 minutes. Do not run `lake.sh` while it runs (same `.lake`).
- `cargo bench -p fictionet-engine-ip --bench engine`: divan with `bench-support`.

No Agent tool was available in round 7, so the brief's forks (A: IPv6
Rust, B: receive proofs, C: send proofs) were not started. They can start
now: `Rel` is fixed (commit 2af00f02b5).

## Review findings (GPT-6.2-Astra, `reviews-62b/findings/rebuild-engine-ip.md`)

Each re-confirmed against the code, the spec and the RFC (round 3). Round 7
found no finding without a verdict.

| Finding | Verdict | Commit |
|---|---|---|
| IP-1 ICMP head blocks an exactly fitting successor | Confirmed, fixed: `transmit` and `refuse_first` check room for the successor with the head's storage freed; test at exact fit and one below | 14a8026df2 |
| IP-2 zero-row history charges discarded rows | Confirmed, fixed: `Config.Valid.history` (spec) and `config::valid` refuse H = 0 with discovery on | 6d334c788d |
| IP-3 Identification exhaustion tested globally | Confirmed, fixed: the history holds min(H, 65536) rows (`recentRows`), so the counter's value is always free for every tuple (RFC 6864 4.3) and a send is refused only when the table is full | 14a8026df2 |
| IP-4 settings theorems allow refuse-everything | Confirmed, fixed: the false arm states no admitted successor exists (`setTtl_none`, `setHopLimit_none`) | 6d334c788d |
| IP-5 history keeps the whole backing buffer | Confirmed, fixed: `sent_prefix` copies the kept prefix into its own buffer unless the frame's buffer is exactly that; test checks every row's buffer | f7a25bc90d |

## Done (brief order)

Corrections:
1. `Config.Valid` gives every table a row (7f74198fd0, round 6). Done.
2. `Rel` invariants (2af00f02b5): every `Held` inside its buffer (`HeldIn`
   and the per-kind predicates; frames and sent packets also `head_len <=
   72`), `recent`/`sent` expiries non-decreasing, `SlotsDistinct m`, one
   route per (family, destination, TOS), one path per (family, source,
   destination, TOS), `m.now < 2^62`. The delivery-handle fact is not a
   field: it follows from `ChainHolds`/`LinksOk` (`Names`,
   `delivered_at_spec`). `new_related`, `set_ttl_refines`,
   `set_hop_limit_refines` re-proved.
3. `BufferLaws` stated once (`IpRustView.lean`); `slice_laws` proves
   `sliceBuffer` meets it (field `finish` is the seal law; `seal` is a
   Lean keyword).
4. Witness host: gateway 192.0.2.254, UDP bit in `upper4`/`upper6`,
   `discover4 = true`. The witness runs themselves are still to do (below).
5. `tick` at 2^62: nothing to change in Rust; the clock bound is now in
   `Rel.clock` and the top theorem must carry it (owner decision 1).
6. No action.

Step 1, `IpRustStep.lean` (2af00f02b5), two-sided under `Rel` and
`BufferLaws` only:
- `take_received_refines`, `take_transmitted_refines` (the item handed out
  is the spec queue's head; an empty queue: unchanged, no spec step).
- `release_refines`, for every handle: a handle naming an outstanding
  delivery gives `Admitted (.releaseDelivery d) (m.forgetDelivery k)` and
  `Rel`; any other handle leaves the engine unchanged and names no delivery.
Support: `IpRustCharge.lean` (every engine charge equals the spec storage
of the item's view), `IpRustLinks.lean` (`remove_chain`, `remove_spec`:
the `Links` removal lemma, free list included).

`put_options4`: the stopped round's file is committed as WIP (532ecbc1a5),
not a build target. `loop1_spec` ends at `done`; `put_options4_spec` is
not written. The brief says finish it, then stop leaf work.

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

## Next, in the brief's order

1. Rest of step 1: `sourceFor` (needs `conf s.config` validity: add
   `valid : (conf s.config Q S F H).Valid` to `Rel`, or prove the first
   listed local address is `Assignable` from `config::valid`), `maxSizes`
   (needs `known_mtu`/`emtu_s4`/`emtu_s6`/`connected4`/`on_link_to6` equal
   to the spec; output storage is 0, so the false side is `emit_spec`'s),
   `advise`, `redirect`, `probeSucceeded`. Use `emit_spec`
   (`IpRustSettings.lean`) for every message that queues one output. The
   `Links` lemmas still to write: `insert_after` and `move_to_back` keep
   `LinksOk`/`ChainHolds` (same shape as `remove_chain`, via
   `chainRows_of` and `chainRows_congr`).
2. Step 2 (fork A, no Lean): IPv6 Rust in new files (`walk6.rs`,
   `reassembly6.rs`, `pmtu.rs` Packet Too Big, `send.rs` Jumbo,
   `sendFragments6`, `emitIcmp6Fragments`, `probe4/6`, `probeRefused`),
   property tests against the spec functions, Parameter Problem pointers.
3. Step 3: `tick_refines` with `tickFull`, and the spec lemma `tick_least`.
4. Step 4: `packet4_refines` (lemmas in the brief's order) and
   `packet4_least`; stop and report if `least4` is not least.
5. Step 5: `send_refines` (IPv4 arms); `emit_icmp_refines` waits on owner
   decision 2.
6. Step 6: IPv6 proofs after step 2.
7. Step 7 waits on owner decision 1.
Witness runs (brief "Checks"): 1 (UDP in, take, release, again,
`port_unreachable4`, `emit_icmp`, take) needs `packet4_refines`; 2 needs
`send_refines`; 3 needs the fragment path; 4 needs `tick_refines`.

## Lean notes from round 7

- `simp only` does not reduce `let (a, b) := (x, y)` matches left by
  `bind_ok`; state the run as an equation (`run : f s = ok (..)`) and
  prove it with full `simp [..]`, then `refine ⟨_, _, run, ..⟩`.
- Projections of structure literals built by the views (`(delivery bytes
  d).storage` fields) are not reduced by `simp only`; state `rfl` lemmas
  (`delivery_storage_eq`, ...) and rewrite with them.
- A hypothesis named `ok` shadows `Result.ok`.
- `if_neg`/`if_pos` are deprecated here: use `ite_no`/`ite_yes`
  (`IpRustLinks.lean`).
- omega can produce an ill-typed term in a large context (seen in
  `remove_chain`); `clear * - h1 h2; omega` fixes it.

## Open

- Gate, round 7: `cargo xtask verify engines/ip/verification` at 2af00f02b5 was
  killed by the 20 GB cap (exit 137) after about 75 minutes, while building
  the whole combined workspace (HTTP/1, HTTP/2, `specs/endtoend`) against
  the fresh private Aeneas library. `lake build --wfail` of
  `engines/ip/verification` passed. Rerun the gate first next round (the
  private library is now built, so it should fit), and check the record
  names this worktree.

- Gate: `specs/endtoend/ControlRun.lean:36` still calls `forgetDelivery`
  with a delivery (approved decision 3 made it positional). End-to-end
  lane; not edited here.
- Keyed table for routes and paths, item sizes, engine in place,
  benchmarks: after step 7 (brief, "Do not spend time on").
- Strict lints: `rebuild/lints` not in main as of 5d3e2f1069.
