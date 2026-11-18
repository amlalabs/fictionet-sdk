# IP engine lane: handoff

Branch `rebuild/engine-ip` in this worktree. The brief is
`fictionet/crm/ideas/rust-engines-review-fable-20261118.md` ("## IP", then the
addendum, the round-3 header and the cross-engine findings). Scratch scripts
(not in the repo): `/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-ip-scratch/`.

- `aeneas.sh [--check]`: `cargo xtask aeneas engine-ip` with the pinned translators.
- `aeneas-all.sh`: one Aeneas run without `-abort-on-error`, every failure listed.
- `lake.sh [targets]`: `lake build --wfail` of `engines/ip/verification`, 20 GB cap.
- `bench.sh`: instructions per operation, (I(2R) - I(R)) / R under `perf stat`.
  Its workload list predates round 3; add `receive4held` and `reassemble8`.
- `gate.sh` (run with `bash gate.sh`): `cargo xtask verify engines/ip/verification`.
  It builds an aggregate of every package that shares dependencies (HTTP/2,
  end-to-end, ...), about 20 to 30 minutes.

## Done

Step 1 (round 3, commit 0437cac95b): the three approved spec changes (table
capacities in `Config` and `Machine.Fits`, the bounded sent history, release by
position), with every affected spec theorem re-proved.

Step 2, Rust first (round 3), done:
- `Links<T, N>` (`types.rs`): stable rows linked into chains, free list, use
  counts. Deliveries, reassemblies, and one fragment table shared by every
  reassembly (`F` is now the total fragment rows, the spec's `fragmentRows`).
- Reassembly: each reassembly's fragments are a chain sorted by start with an
  `arrival` number (the spec's list order); one pass (`scan`) gives the reach,
  the end check, the ECN codepoints and the insertion point. Room is checked for
  the one result, with the reassembly's storage freed (`release` row threaded
  through `dispatch4` and every handler under it). CE with Not-ECT abandons at
  once (`Receive4.ecnConflict`).
- `Buffer` (`buffer.rs`): `draft`/`write`/`seal`, law stated once; the scratch
  vector is gone. Reassembled datagrams are written once into a draft.
- Handles: a delivery's handle is its row and use count. Release and Port
  Unreachable go by handle, with no byte comparison (`PortUnreachable4/6` now
  carry the handle and the link metadata).
- Sent history: `Fifo::push_over`, only with discovery on for the family, only
  the quote prefix (548 / 1232), storage without the next hop (it was counted
  before, which disagreed with the spec).
- Refusal rules: `Packet4`/`Packet6` return taken for every implemented path;
  a result that does not fit leaves the state unchanged (`Admitted.congested`).
  Errors try the longest quote, then the shortest (header + 8). A whole non-DF
  datagram whose delivery does not fit retries with the same-identity
  reassembly released (`Receive4.whole` flush).
- Tick: never refused below `TIME_LIMIT`; long quotes, else short quotes, else
  `Machine.expire` (clock, releases, credits, nothing queued).
- API: `Send.options`, `Message::Probe`, `Message::Redirect`; read-only
  queries `max_sizes`, `source`, `is_local` (UDP's `Ip` trait).
- `Ip::new` refuses tables of more than `END` (2^32 - 1) rows.
- Tests: 16 property tests, including equal deliveries released by their own
  handles, Port Unreachable by handle, sustained sends at a fixed clock past
  the history, a full engine taking packets unchanged, and a tick whose reports
  do not fit.

Lean (round 3): `IpRustView.Rel` covers the new layout: `ChainHolds` (a chain
holds a list, links, tail, prev), `LinksOk` (table well formed for its chains:
disjoint, held rows are chain rows, count, free list), `Arranged` (fragments
sorted by start, arrival order is the spec list, `held` is their storage),
`sentBytes`, and `sizes`. `IpRustSettings` (setTtl, setHopLimit both sides,
through `emit_freeing`) and `IpRustStarts` (`links_new`, `new_related`) are
re-proved. `IpRustValid` (`valid_spec`, `new_starts`) and `IpRustRun` (the
witness run: constructor on a concrete host, then `set_ttl 7` as `setTtl 7`)
are back in the package. `config::valid` is now one `&` of every check (and
`age_valid`), so `valid_checks` needs no case split; the round-1 `split_ifs`
proof timed out. The run's buffers are `Slice U8` (`sliceBuffer`).

Gate (round 3): engines/ip, link/ip, udp, dhcp/udp and dns layers build.
`specs/endtoend` fails in `ControlRun.lean` (lines 36, 55, 69): line 36 passes a delivery to
`forgetDelivery`, which since the approved step-1 change takes a position.
That package belongs to the end-to-end lane; it needs
`forgetDelivery ((received s t).delivered.length - 1)` or an index lemma, and
line 69 (`Transition.send4`) to state `sent` as `Machine.record`.

Instructions per operation (round 3, `perf stat`, R = 100000, Q 64, S 8,
F 16, H 2048): receive4 1276, receive4held (63 deliveries outstanding) 1278,
receive6 1485, echo4 2664, send4 913 (fixed clock), reassemble4 3673 per
datagram, reassemble8 9226 per datagram.

## Not taken yet (return false, state unchanged; theorems are partial here)

IPv4 options (receive and `Send.options`), ICMP Too Big with discovery on
(both families), IPv6 extension headers, fragments and Jumbo, source
fragmentation, probes (`Message::Probe`), ICMP fragments. `emit_icmp` still
stalls when the head message exceeds `emtuS4` (needs `emitIcmp4Fragments`).

## Open from step 2

- Keyed table for routes and paths: the per-send scans still run over the
  current fill (up to H). Not started; core has no constant-time keyed table.
- Item sizes (bench prints them): delivery 208, reassembly 176, output 256,
  frame 144, message 160, path 128, sent 120, icmp 112, route 80, recent 64,
  fragment 48, address 32. Most of the excess is `Address` (a `u128` aligns it
  to 32 bytes); `V6([u32; 4])` would make it 20 but touches every address
  function. Engine 919,872 bytes at the bench's sizes; `new` returns it by
  value (cross-engine finding 10).
- Slot lookup by key is a walk of the slot chain (S rows).

## Next, in the brief's order

1. Step 3 rows, IPv4 first: bad option, incomplete source route, clean options
   with stamping, fragments with options, Echo with options, sends with
   options, Too Big, source fragmentation; then IPv6; then sends and probes.
2. Step 4: invariants in `Rel` still to add: every `Held` range inside its
   buffer; `recent`/`sent` expiries non-decreasing; distinct slot keys; one
   route per family, destination and TOS. Then per-function theorems and
   `<message>_refines` with both sides; `Links` lemmas (insert_after, remove,
   move_to_back preserve `LinksOk`/`ChainHolds`) come first, since every
   delivery and reassembly proof uses them.
3. Main (merged at 9be173b9e7) has every benchmark on divan with `bench-support`;
   move `benches/engine.rs` to that pattern before step 6.
4. Step 5 witness runs, step 6 measurements (`bench.sh` with the new
   workloads; populate routes and paths).
