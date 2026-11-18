# engine-dhcp handoff (branch rebuild/engine-dhcp, tip fd05e7b7ff)

Env: `source /home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-dhcp-env.sh`
(cand6j pins, own target dir `engine-dhcp-target`, own TMPDIR).
Lean: `flock .../lean-slot-b.lock systemd-run --user --scope -p MemoryMax=20G lake build --wfail`
in `engines/dhcp/verification`. Gate: `cargo xtask verify engines/dhcp/verification engine-dhcp`.

## Done
- `engines/dhcp`: the DHCP client engine (Rust, no_std, translates with no axioms).
- Proofs over the translation (all standard axioms only):
  - `DhcpClientStart.new_starts`: Starts (constructor -> spec `{}`, refuses only unsound configs).
  - `DhcpClientTimer`: `output_room_spec`, `room_spec`, `queued_spec`, `timer_spec` (= `timerKind`).
  - `DhcpClientSteps`: `EntropyRel`, `draw_spec`, `push_spec`, `clear_offers_spec`.
  - `DhcpClientExpiry`: `restart_spec`, `expire_spec`, `fire_expiry` (ClientTimer.expire / candidateExpire / ClientPump.done).
  - `DhcpClientExamples`: `msgOf`, non-vacuity (`new_related`, `new_fire`).

## Remaining, in order
1. Send construction: `Client.message` = `clientMessage` + `clientDestination` for all 8 kinds
   (view `send`), `emit` = `emitClient`, `new_transaction`, `schedule_retry`, `schedule_renewal`.
2. Timers: `begin_renewal` (renew/rebind; room from `charge`), `start`, `choose`
   (+ `first_acceptable` loop), reject-offers `retry`, `retry`/`retry_send`, `give_up`
   (+ `configure None` = `informDefaults`, `fallback_row` loop).
3. Pump: spec lemma that after any `ClientTimer` except give-up-to-bound the next
   `timerKind` is none, and after that one the next firing ends it (chain <= 2, no
   invariant needed); then `pump` (3 rounds) = `ClientPump`; then `tick` = `ClientAdvance`+pump.
4. Receive: option reads via `DhcpDecode.option_spec` -> `msgOf` fields; `values::valid` =
   `(kindOf c).bind decode` isSome; `matches` = `replyMatches`; `facts`/`times` = `leaseFrom`;
   `acceptable`; `configure (some m)` = `configured`; `fuzz`; `accept_ack`, `inform_ack`, `nak`, `collect`.
5. Probe (`bind`, `decline`), commands (`boot`, `start_inform`, `begin_renewal`, `release`,
   networkChanged), drain (pop + pump). Then the per-action Refines and Holds invariant.
6. Server engine (not started): Rust + proofs. `Packed` needs an optimal packing proof.
