# engine-dhcp handoff (branch rebuild/engine-dhcp)

Env: `source /home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-dhcp-env.sh`
(cand6j pins, own target dir `engine-dhcp-target`, own TMPDIR).
Scripts in `../engine-dhcp-msg/`: `lean.sh [Target]` (`lake build --wfail`
of the engine proofs, MemoryMax=20G), `check.sh File.lean` (one file),
`proto.sh` / `pcheck.sh` (the codec's proofs package
`protocols/dhcp/verification/proofs`), `checks.sh` (fmt, clippy, test,
`xtask aeneas` and `--check`, then the gate), `gate.sh` (the gate alone,
`cargo xtask verify engines/dhcp/verification`, log in `gate.log`).
Translate only this crate with `cargo xtask aeneas engine-dhcp` (or
`proto-dhcp`).

The brief is "## DHCP" in
`crm/ideas/rust-engines-review-fable-20261118.md` (plus its round-3
header and cross-engine findings). No spec statement was changed for
DHCP; decisions 1 to 6 there concern IP, TCP, SSH and DNS. Round 4 made
`timer_charge` in `DhcpEngineSpec/ClientOutputBound.lean` public (it was
`private`; nothing else changed). `operation_charge` there is still
private; making it public the same way gives the charge after any
command (needed for the other commands, see below).

`cargo clippy -p fictionet-proto-dhcp --all-targets -D warnings` fails on
code this lane did not write (`benches/baseline/dhcp.rs`, the shared
`codec/tests/drive`, and `dhcp.rs` lines 208, 532, 618, 622, which are
the Aeneas-friendly shapes clippy dislikes). The lane's clippy runs on
`fictionet-engine-dhcp`.

## Fable findings on b575064179..1b1c49f778 (round 4), verdicts

1. `new_fire` was the only witness and did nothing. Open, first item
   below. Every hypothesis it listed is now an `Inv` field or a `Budget`,
   and `new_inv` shows `Client.new` meets them, but no concrete run yet
   takes the `b = true` branch of `fire_spec`.
2. `fire_spec` / `fire_ordinary_spec` did not re-establish their
   hypotheses. Fixed (824b821f19): `Inv msg c s a` (`DhcpClientInv`)
   holds `Within`, `startedAt ≤ now`, the output charge, `OfferFacts`,
   `ChosenFact` and `ReleaseAhead`; the counters that grow inside a call
   are `Budget n` (n more timer steps fit; `within()` at a call's start
   gives `Budget 3`). Both theorems now take `Inv` and `Budget (n + 1)`
   and their taken branch gives `ClientTimer ∧ Related ∧ Inv ∧ Budget n`,
   so `fire` applies to its own output (used by `pump_spec`). Spec half:
   `timer_effects`; Rust half: `Frame` (release_ahead, offer and chosen
   facts), now returned by restart, expire, fail, give_up, start, choose
   and `Keeps`. Still open from this finding: `OfferFact.acceptable` and
   `.server` are established only when the Receive proofs land
   (`collect` must give `OfferFact` for the row it writes; that needs
   `acceptable_spec` = `acceptableOffer`, and `word 54` = `serverId`).
   Today `Inv.blank` gives them vacuously at `new` (no rows) and every
   proved step keeps or clears the rows.
3. `ReleaseAhead` was not tied to any translated state. Fixed: it is the
   `ahead` field of `Inv`; `Inv.blank` (new: count 0, empty queue),
   `release_inv` (`ReleaseAhead.release`, d9bd4089b1), `Inv.pop` in
   `drain_spec` (`ReleaseAhead.pop`, e73edcabee), and every timer push
   (`ReleaseAhead.append_plain` in `Inv.timer`). Remaining pushing steps
   get it when they are proved (receive, probe, the other commands).
4. `addresses_spec` did not say which slot holds which address. Fixed
   (83b6d2464c): `x.bound.map w32 = a.lease.map (·.configuration.address)`
   and `x.releasing.map w32 = (a.releasing.filter …).map …` separately;
   the list equation is `addresses_list_spec`.

## Review findings (GPT-6.2-Astra, against 95dfd8c52d), verdicts

All three were verdicted and fixed in round 3; round 4 re-checked them
against the code and found nothing new.

- DHCP-1, must-fix, wake kept T1 after renewal began: confirmed, fixed in
  4502934712 (`wake_spec` = `wakeOf`, `due_iff`).
- DHCP-2, must-fix, `address()` dropped the released address while its
  DHCPRELEASE was queued: confirmed, fixed (`Client::addresses`,
  `release_ahead`); now slot by slot (`addresses_spec`) and with
  `ReleaseAhead` in `Inv`.
- DHCP-3, must-fix, a reading whose 'op' disagrees with its type could
  reach the engine: confirmed, fixed (`Received::new`,
  `received_new_spec`).

## Done (rounds 1 to 4)

Rust layout as in round 3 (one option pass, `step(action)`, `&self`
accessors). No Rust change in round 4.

Proved over the translation (standard axioms only):
`new_starts` / `new_inv` (Related and Inv at `new`), `start_spec`,
`choose_spec`, `retry_spec`, `begin_renewal_spec`, `expire_spec`,
`restart_spec`, `give_up_spec`, `timer_spec`, `room_spec`,
`output_room_spec`, `queued_spec`, `wake_spec`, `addresses_spec`,
`received_new_spec`, option reads (`DhcpClientRead`), `valid_spec`,
`defaults_spec`, `fire_ordinary_spec` and `fire_spec` (with Inv/Budget),
`pump_spec` (the whole `ClientPump`, Inv kept), `tick_spec`
(`ClientAdvance`, or refused with the state unchanged exactly past
`LIMIT`), `drain_spec` (drainEmpty / drain then pump as
`ClientTransition`; past LIMIT the output is taken without the pump),
`release_inv`, `command_release_spec` (Consumed = release then pump;
Busy = spec `busy` exactly when no room; Refused only past LIMIT or with
no spec operation).

Spec-only: `DhcpClientChain.no_three_timers` (with positive retry delays
no three `ClientTimer` steps follow one another, so the Rust's three
pump rounds are the whole pump), `after_timer`, `after_renewal`,
`timer_effects`. `Settled c a` (`DhcpClientDrain`): no timer step
enabled; every pump result is settled (`settled_of_pump`), `{}` is
settled, and from a settled state the pump goes nowhere
(`Settled.pump_eq`).

Trusted-input hypotheses (stay named): `EntropyRel`, `Faithful cl msg`
(the caller's `B: Clone`), `AsBytes` (its `AsRef<[u8]>`), `OUT + 6 ≤
Usize.max`. Calls between steps carry `Related`, `Inv` and `Settled`.

## Remaining, in order

1. Witness runs (Fable finding 1), through the translated code:
   - `Client.new`, `command Boot(None)`, then `fire` on the state `tick
     1000` builds (`{ s with now := 1000 }`) returning `true` with one
     DHCPDISCOVER queued, instantiating `fire_spec`. Needs
     `command_boot_spec` (next item). A concrete `B` is easiest as
     `Slice U8` with `as_ref`/`clone` returning their argument (then
     `Faithful` and `AsBytes` hold by `rfl`), `msg := msgOf id`.
     `Examples.spec` with the bounded draw 0 gives `nextAt = some 1000`
     after boot; `timerKind` of the concrete spec states decides.
   - A real payload for which `Received.new` returns `some`, and one with
     a request 'op' and a reply type returning `none`.
   - A state with a collected offer where `fire` takes
     `ClientTimer.choose` (needs a collected row with `OfferFact`; build
     by `receive` once Receive is proved, or by hand with `Related` and
     `Inv` shown).
   - `wake` returning `some 1000` after boot.
   - `addresses` with a non-empty `releasing` (after `command Release`;
     reaching a lease needs ACK or the reboot fallback).
   Replace `Examples.new_fire`, which only shows the idle case.
2. Commands, two-sided like `command_release_spec`: Boot (restart_spec
   plus the InitReboot branch), NetworkChanged (stop notice, boot),
   Inform (new_transaction, emit, schedule_retry; refused for phase not
   STOPPED or address 0), RenewEarly (begin_renewal_spec; refused unless
   BOUND with a lease). Make `operation_charge` public for their charge,
   or prove each charge as in `release_inv`.
3. Receive. Rust first: `configure`'s fallback loop is a `&mut self` loop
   on the whole client (`configure_loop` takes about fifty fields); move
   it to a function over the index, scratch and fallback table only. In
   `fire`, `let (o1, address) ← match self.lease` is a tuple bind
   (worked around with `{ s with lease := x } = s`); a `&self` accessor
   would remove it. `release` has the same shape from `Option::take`
   (worked around in `release_spec` by an explicit equation proved with
   `rw [hL]; rfl`). Then: `identified` + xid test = `replyMatches` (RFC
   6842 section 3); `acceptable_spec` = `acceptableOffer`;
   `accept_ack`, `inform_ack`, `nak`, `collect` (must establish
   `OfferFact` for its row: closes the rest of Fable finding 2);
   `input` for all five `ClientInputStep` cases; `receive` with room and
   `fullReceive`. Add `Decoded` of each stored `Received` to `Inv` so
   `msg = msgOf bytes` and `OfferFact.xid/yiaddr` hold by construction.
   Add "a candidate only while REQUESTING or REBOOTING" to `Inv` if the
   probe proofs need it.
4. Probe (clear, conflict, fullProbe, staleProbe), two-sided.
5. Closing theorem: `ClientObligations.start` and `.step` over
   `Related ∧ Inv ∧ Settled`, the Machines lift with `wake` = `wakeOf`
   (proved). The `step(action)` wrapper maps `Answer`/`Observation` as in
   `command_release_spec`.
6. Encoder in `protocols/dhcp` (RFC 2131 Table 5, RFC 2132, RFC 3396)
   with `sendSound` and `sendComplete`.
7. Server engine: `ServerTransition` with the 19 receive cases, probe,
   storage phases and `Packed`.

## Notes

Bench (round 3, `cargo bench -p fictionet-engine-dhcp --bench client`),
instructions per call: renew 2,318, renew with a 1,400-octet ACK and 30
fallback rows 6,441, exchange and release 5,146, discard 113. size_of:
Client<Buf,8,32> 5,936; Output<Buf> 104; Offer 56; Lease 160;
Configuration 96; Received 48. No Rust change since.

Proof-writing notes: in a `{ s with ... }` spanning lines, put each field
on its own line after `with`. A `let (a, b) := ..` from `Option::take`
blocks `simp`; state the call's equation with the match taken and prove
it by `unfold; rw [h]; rfl`. `split_ifs` fails on `timerKind`'s Bool
`if`s; use `simp only [timerKind, ite_eq_iff, Option.some.injEq,
reduceCtorEq, and_false, or_false, false_or] at hk` then `simp_all`, or
`cases hc : cond` one condition at a time (`early_false`). A nested
`by` inside `try (exact ⟨.., by simp, ..⟩)` logs its error instead of
failing; use `refine` then the tactic. `rcases .. ⟨rfl, ..⟩` on
`f = OFFERS` substitutes the const generic away; keep the equation.
Generalize the spec intermediate before `obtain ⟨xs, hq, rfl⟩ :=
h.queue`. U32 bit operations: `(x ||| ~~~m).bv = x.bv ||| ~~~m.bv` by
`rfl`, then `BitVec.toNat_or` / `toNat_not` (see `w32_broadcast_of`).
