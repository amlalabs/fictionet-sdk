# IP engine lane: handoff

Branch `rebuild/engine-ip` in this worktree. Scratch scripts (not in the repo):
`/home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-ip-scratch/`.

- `aeneas.sh [--check]`: `cargo xtask aeneas engine-ip` with the pinned translators
  (cand6j env) and this lane's target dir `engine-ip-target`.
- `aeneas-all.sh`: one Aeneas run without `-abort-on-error`, every failure listed.
- `lake.sh [targets]`: `lake build --wfail` of `engines/ip/verification` on the
  shared Lean slot (flock), 20 GB cap.
- `bench.sh`: instructions per operation, (I(2R) - I(R)) / R under `perf stat`.
- `gate.sh`: `cargo xtask verify engines/ip engines/ip/verification`.

## Rust (engines/ip)

`fictionet-engine-ip`, `Ip<B, Q, S, F, H>`. Files: `config.rs` (Config, `valid`),
`engine.rs` (state, `new`, `step`, settings, queries, routes, tick, errors),
`receive.rs` (IPv4/IPv6 receive, ICMP), `reassembly.rs` (IPv4 reassembly,
`Buffer` trait), `send.rs` (sends, ICMP encoder step, Redirects), `types.rs`
(`Held`, `Rows`, `Fifo`), `wire.rs`, `tests.rs`, `benches/engine.rs`.

Aeneas shape rules this crate needed (beyond the guide):
- In a `&mut self` function never `match self.table.get(i)`; read through a
  `&self` accessor that passes the row reference whole to a helper.
- Never `let (a, b) = match ...` (fatal CFailure); bind the match to one name
  and project, or call a function returning the tuple.
- Never a parameter named like its module (`config` in `config.rs`).
- Arrays of `Option<T>` read in loops fail ("expand enumerations"); config
  lists are `List { items: [T; 8], len }`.

Answered busy (state unchanged) and not implemented yet: IPv4 options, IPv6
extension headers and fragments, Jumbo Payloads, source fragmentation, PMTU
changes from Too Big, probes, `tickFull`, congestion drops.

## Lean (engines/ip/verification)

Committed and building: `IpRustView` (conf, value views, `Rel`),
`IpRustSettings` (setTtl and setHopLimit refinement), `IpRustStarts` (byte
lemmas, list loops, empty tables, `new_related`).

Drafts, not in the package (the gate fails on Lean files no target builds):
`engine-ip-scratch/wip/IpRustValid.lean` (`valid_spec`: `config.valid c S`
is `IpSpec.Config.Valid (conf c S)`; `new_starts`) and
`engine-ip-scratch/wip/IpRustRun.lean` (non-vacuity: concrete valid host,
the translated constructor, then `set_ttl 7` taken as `setTtl 7`). Copy
both back and add their `lean_lib` lines. Errors left in the last build
(`engine-ip-scratch/lake8.log`):
- `a16_split` line 22: drop the unused `List.map_append`. `a16_split`,
  `a8_inj`, `a16_inj` otherwise pass.
- `usable_spec`: drop the trailing `<;> omega` (unused).
- `own6_loop`: the `split_ifs <;> simp_all <;> omega` leaves goals where
  `simp_all` did not use `hxv`/`hyv`; do the branches by hand as in
  `has32_loop`.
- `locals_loop`, `source6_loop` lines 151/177: `simp only [good, ...]` made
  no progress; the condition is `decide (LocalOk ..) = true` after
  `local4_valid_spec`; rewrite with `decide_eq_true good` instead.
- `valid_checks`: `split_ifs <;> simp_all` times out; split the ifs one at a
  time (`by_cases` on each Nat condition) with explicit `simp only`.
- `legacy_ok`: the `find?` predicate is simp-normalized to
  `decide (x < current) && decide (x < corrected)`; state the `none` case
  with that predicate before `omega`.

Next proofs, in order of value: `take_received` / `take_transmitted` (needs
an invariant that every `Held` range lies in its buffer, and a lemma that
`output_storage` / `frame_storage` equal the spec's storage), `source_for4/6`,
`max_sizes4/6`, `release`, `tick`, then the packet paths.
