# engine-dhcp handoff (branch rebuild/engine-dhcp)

Env: `source /home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-dhcp-env.sh`
(cand6j pins, own target dir `engine-dhcp-target`, own TMPDIR).
Scripts in `../engine-dhcp-msg/`: `lean.sh` (full `lake build --wfail` under
lean-slot-a and MemoryMax=20G), `check.sh File.lean` (one file via
`lake env lean`, same caps), `checks.sh` (fmt, clippy, test, `xtask aeneas`
and `--check`, then the gate `cargo xtask verify engines/dhcp/verification`).

## Round 2 (checks at this tip: fmt, clippy --no-deps, test, xtask aeneas and --check, lake build --wfail, and the gate, record naming this worktree, all pass; clippy with deps fails in fictionet-core, not this lane)
- Merged main 769771ef41 (no DHCP files changed; the merge built clean).
- `Within` now bounds the entropy index and try count by `2 * limit` (the
  clock still by `limit`). A public call enters with all three within `LIMIT`
  (the Rust `within`), and makes only a few draws, so every step inside stays
  in range. Composite step lemmas state the slack they need, for example
  `a.entropyIndex + 1 ≤ 2 * limit` in `begin_renewal_spec`.
- `DhcpClientSend`: `message_spec` (all 8 kinds = `clientMessage` +
  `clientDestination`, through `KindRel`), `emit_spec`, `new_transaction_spec`,
  `schedule_retry_spec` (with `retry_center_spec`), `schedule_renewal_spec`.
- `DhcpClientTimers`: `begin_renewal_spec` = `beginRenewal`, via
  `begin_renewal_eq` and `renewalStart`. Pattern for the rest: name the
  starting state with a `def` so it survives `cases`, then chain the step
  lemmas with explicit witnesses.

## Done (all standard axioms only)
- `engines/dhcp`: the DHCP client engine (Rust, no_std, translates).
- `DhcpClientStart.new_starts`: Starts.
- `DhcpClientTimer`: room, queued, `timer_spec` (= `timerKind`).
- `DhcpClientSteps`: `EntropyRel`, `draw_spec`, `push_spec`, `clear_offers_spec`.
- `DhcpClientExpiry`: `restart_spec`, `expire_spec`, `fire_expiry`.
- `DhcpClientSend`, `DhcpClientTimers` as above.
- `DhcpClientExamples`: `msgOf`, non-vacuity (`new_related`, `new_fire`).

## Remaining, in order
1. Timers: `start` (clear_offers + new_transaction + reboot/discover emit +
   schedule_retry; see `restart_spec` for the cleared-offer rows), `choose`
   (+ `first_acceptable` loop), reject-offers `retry`, `retry`/`retry_send`
   (per phase), `give_up` (+ `configure None` = `informDefaults`,
   `fallback_row` loop, `broadcastDefault`). Then `fire` for every timer kind.
   `KindRel (Select ..) (.select o)` needs the invariant that a stored
   offer's `server` is its message's server identifier
   (`(msg o.message).serverId = some (w32 o.server)`) and that the chosen
   offer's xid/yiaddr are the message's: add these to a Holds invariant.
2. Pump: spec lemma that after any `ClientTimer` except give-up-to-bound the
   next `timerKind` is none, and after that one the next firing ends it
   (chain <= 2); then `pump` (3 rounds) = `ClientPump`; then `tick` =
   `ClientAdvance` + pump. Count draws per call to discharge the slack.
3. Receive: option reads via `DhcpDecode.option_spec` -> `msgOf` fields;
   `values::valid`; `matches` = `replyMatches`; `facts`/`times` = `leaseFrom`;
   `acceptable`; `configure (some m)` = `configured`; `fuzz`; `accept_ack`,
   `inform_ack`, `nak`, `collect`.
4. Probe (`bind`, `decline`), commands (`boot`, `start_inform`,
   `begin_renewal`, `release`, networkChanged), drain (pop + pump). Then the
   per-action Refines and the Holds invariant, and a concrete run of the
   translated code through one acquisition meeting every hypothesis.
5. Benchmark (`../engine-dhcp-msg/bench.sh`, `perf stat -e instructions:u`
   at 100k and 1.1M iterations, difference per iteration), 2026-11-18:
   renew 4923, exchange 9616, discard 160 instructions per iteration. Renew
   and exchange are dominated by option reads into the 65507-octet scratch
   buffer; reading only the needed option bytes is the obvious next cut.
6. Server engine (not started): Rust + proofs. `Packed` needs an optimal
   packing proof.
