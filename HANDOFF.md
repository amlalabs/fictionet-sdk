# IP engine lane: handoff

Branch `rebuild/engine-ip` in this worktree. The brief is
`fictionet/crm/ideas/rust-engines-review-fable-20261118.md` ("## IP", then the
addendum, the round-3 header and the cross-engine findings). Scratch scripts
(not in the repo): `/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-ip-scratch/`.

- `cargo.sh`: cargo test, clippy `--no-deps -D warnings` (core's own clippy
  warnings are not this lane's), fmt `--check`.
- `aeneas.sh [--check]`: `cargo xtask aeneas engine-ip` with the pinned translators.
- `aeneas-all.sh`: one Aeneas run without `-abort-on-error`, every failure listed.
- `lake.sh [targets]`: `lake build --wfail` of `engines/ip/verification`, 20 GB cap.
- `cargo bench -p fictionet-engine-ip --bench engine`: divan with
  `bench-support` (round 5); instructions per call print after divan's table.
  `bench.sh` is retired.
- `lake-iso.sh [targets]`: `lake build --wfail` against this lane's own copy
  of the Lean backend (`engine-ip-target/lean-backend`, Mathlib copied from
  `~/tools/aeneas-xcrate`, same revisions). Use it while the shared
  `gate-aeneas` Mathlib is being rebuilt by other lanes (round 5 saw it
  rebuilt over and over, `Init.olean` among them, so `lake.sh` failed on
  missing `.olean` files). It points `lake-manifest.json` at the copy for the
  build and copies the tracked file back after; never commit it changed.
- `gate.sh` (run with `bash gate.sh`): `cargo xtask verify engines/ip/verification`.
  About 20 to 30 minutes.

## Review findings (GPT-6.2-Astra, `reviews-62b/findings/rebuild-engine-ip.md`)

Each re-confirmed against the code, the spec and the RFC.

| Finding | Verdict | Commit |
|---|---|---|
| IP-1 ICMP head blocks an exactly fitting successor | Confirmed, fixed: `transmit` and `refuse_first` check room for the successor with the head's storage freed; test at exact fit and one below | 14a8026df2 |
| IP-2 zero-row history charges discarded rows | Confirmed, fixed: `Config.Valid.history` (spec) and `config::valid` refuse H = 0 with discovery on | 6d334c788d |
| IP-3 Identification exhaustion tested globally | Confirmed, fixed: the history holds min(H, 65536) rows (`recentRows`), so the counter's value is always free for every tuple (RFC 6864 4.3) and a send is refused only when the table is full | 14a8026df2 |
| IP-4 settings theorems allow refuse-everything | Confirmed, fixed: the false arm states no admitted successor exists (`setTtl_none`, `setHopLimit_none`) | 6d334c788d |
| IP-5 history keeps the whole backing buffer | Confirmed, fixed: `sent_prefix` copies the kept prefix into its own buffer unless the frame's buffer is exactly that; test checks every row's buffer | f7a25bc90d |

## Done

Steps 1 and 2 (earlier in round 3): spec changes 1 to 3 (table capacities,
bounded sent history, release by position) with every spec theorem re-proved;
`Config.Valid` gained `rows` and `history` (RFC 1122 3.2.2.3; RFC 1191 3,
RFC 8201 4) and `SlotsDistinct` is kept by every transition; linked tables,
one-pass reassembly, drafts, handles, refusal rules, tick, API, history ring.

Step 3, IPv4 rows, Rust (this session), each with tests, translated, `lake
build` clean:

- `badOption` and `sourceRouteFailed` (`options.rs`: `options_fault4` follows
  `frameIpv4Options` then `ipv4OptionErrors` in order; `route_open4`).
  Commit 332b6697a2.
- Clean options delivered with every Timestamp stamped (`stampHeader4`,
  `reflectOption4`), in whole and reassembled datagrams. 332b6697a2.
- Fragments with options: a fragment's data follows its own header; the
  offset-zero header is kept whole (`zero4of`, `reassembled4`,
  `finishOversize`). 3a56af03ac.
- Sends with options (`Sendable4`, `SendOptions4` in sender mode,
  `wireOptions4`/`originOptions4` stamping, padding to IHL, strict route only
  to a connected destination; IPv6 with options refused). Echo with options
  (`echoReply4`, `echoOptions4`, `returnRoute4`; data cut beside the options;
  `IcmpRoute` strict-route rule). `IcmpOutgoing.options` added and charged;
  the view maps `Send.options` and `IcmpOutgoing.options` (no longer pinned
  to `[]`). b18ddd87c0.
- Too Big with discovery on (`pmtu.rs`: `quoteMatches`, `receivedPmtu`,
  `legacyMtu`, `putPath`, `pathMtuChanged` then the transport error).
  e319bec2fb.
- Source fragmentation (`sendFragments4`) and ICMP fragments
  (`emitIcmp4Fragments`), including history eviction across fragments. This
  removes the addendum's stall (576-octet errors with `mtu4` < 576).
  914ded252a.

Translation notes for this code (add to the Aeneas guide): a local named like
a module (`options` in a crate with `mod options`) shadows the Lean namespace
and breaks every call into that module; a borrow of a field slice kept
across an `if` join fails "Could not match the contexts" (move the work into
a helper taking the slice); an `Option` local built by `if .. Some(..) else
None` then matched fails to elaborate (`none` pattern with metavariables): use
a flag.

Proofs: existing proofs still build: `IpRustView.Rel`, `IpRustSettings`
(both sides), `IpRustStarts`, `IpRustValid`, `IpRustRun` (constructor and
`set_ttl` on a concrete host).

Round 4 (this session): main merged (3b1fbe3413, no IP changes).
`IpRustOptions.lean`: `options_fault4_spec`, the translated
`options_fault4` equals `IpSpec.optionsFault4` on any received header of
IHL*4 octets (at least 20, all present); step lemmas for `byte_at`,
`framing_fault`, `option_end`, `timestamp_rule`, `route_rule`,
`option_rule`, `earlier`; spec side `faultFrom` (the loop's meaning from an
offset), `rule_spec` (option_rule is the head of `ipv4OptionErrors`),
`errors_pt`, area lemmas. Commit b81c987c94. The machinery (`area`,
`faultFrom`, `interp_single`/`interp_tlv`, the loop shape) carries over to
`stamps4` and `sendable_options4`, which walk the same way. Then
`route_open4_spec`: on options with no fault, the translated `route_open4`
is `IpSpec.routeOpen4` (`openFrom`, `incomplete_spec`, `all_single`).
Gate (`cargo xtask verify engines/ip/verification`, record names this
worktree at b81c987c94): `engines/ip/verification` passed;
`specs/endtoend` failed in `ControlRun.lean` (the known `forgetDelivery`
by position item, end-to-end lane) and `HttpPhysical.lean:68` (maximum
recursion; not an IP file). Review findings IP-1 to IP-5: verdicts were
recorded in round 3 (table above); nothing new.

## Fable finding from round 3 (witness runs), status

Finding: the only witness run (`IpRust.run`, `IpRustRun.lean:108`) is the
constructor then `set_ttl 7`; nothing sends, receives or emits, so no
witness exercises the unpinned `options` fields or the step-3 paths. Asked
fix: witness runs on `host`/`sliceBuffer` of (a) a send with IPv4 options
ending with the frame's octets equal to the spec's, (b) an Echo Request
with options answered with options, (c) a send above `mtu4` giving two or
more frames, each ending in `Rel`. Not resolved yet: each run goes through
the two-sided `send_refines` / `packet4_refines` step theorems (cross-engine
finding 11), which do not exist. Round 4 proved the first two leaves on that path
(`options_fault4`, `route_open4`). Chain still needed for (a): `sendable4` (needs
`sendable_options4`, `strict_route4`, `header_end4` against `Sendable4`),
`put_options4` against `wireOptions4`, `write_head` against `Emits4`,
`fresh_id`, `transmit` and the queue push, then `send_refines` (both
sides), then the run. For (b): `stamps4`/`stamp4`,
`echo_options4`, `whole4`, `emit_icmp`/`encode_icmp`. For (c):
`transmit_fragments`/`fragment_frame` against `sendFragments4`. Nothing
was weakened; `IpRust.run` stands as it was.

## Not taken yet (return false, state unchanged)

IPv6: extension headers (`walk`, `options`), fragments and reassembly,
Jumbo receive and send, Packet Too Big with discovery on (`receive.rs`
`packet6`), IPv6 source fragmentation and `emitIcmp6Fragments` (a too large
IPv6 message still stalls `emit_icmp`). Probes (`Message::Probe`,
`send.rs` `probe`). Redirect from a service is wired (`Message::Redirect`).

## Next, in the brief's order

1. Step 3, IPv6 rows: header chain walk with Parameter Problem codes, options
   by action bits, Router Alert, fragment checks, atomic fragments,
   reassembly (overlap abandons and keeps its marker until timeout), timeout
   only with offset zero, fragmented ND dropped, Jumbo receive and send,
   Packet Too Big, source fragmentation, `emitIcmp6Fragments`. Then probes
   (`ProbeSendable`).
2. Step 4: `Rel` invariants still to add: every `Held` range inside its
   buffer (the new `sent_prefix` and `fragment_frame` index on it); `recent`
   and `sent` expiries non-decreasing; one route per family, destination and
   TOS (distinct slot keys are in the spec, `SlotsDistinct`). `Links` lemmas
   first (insert_after, remove, move_to_back keep `LinksOk`/`ChainHolds`).
   Then one theorem per translated function and `<message>_refines` with both
   sides; for the "no result fits" side each message needs the spec lemma
   giving its least storage (addendum correction 1). Then `Obligations`, then
   `Machines.Refines` and `Starts` (Holds, Room, Wake on core's
   `TimerTable`). The option code in `options.rs` is small pure functions over
   the header: prove each equal to its spec function (`optionsFault4` and
   `routeOpen4` done in round 4; then `stampHeader4`, `wireOptions4`,
   `SendOptions4`, `echoOptions4`) first; they are the leaves of the packet
   proofs. Then the witness runs the round-3 Fable check asked for (see
   "Fable finding from round 3" above) as soon as `send_refines` exists.
3. Main has every benchmark on divan with `bench-support`; move
   `benches/engine.rs` to that pattern, then step 6 (add receive with
   options, fragmented sends, Too Big against a full history).
4. Step 5 witness runs.

## Open

- Keyed table for routes and paths: per-send scans run over the current fill
  (up to H); `too_big4` scans the history (H) and the paths. Core has no
  constant-time keyed table yet (cross-engine finding 6).
- Item sizes: `IcmpOutgoing` grew by one `Held` (options); `Head` carries a
  40-octet options array on the stack only. Engine returned by value from
  `new` (cross-engine finding 10).
- `specs/endtoend` `ControlRun.lean` still needs `forgetDelivery` by position
  (end-to-end lane).
- DNS decision 6 (draw slot) is not this lane's; no change made.
