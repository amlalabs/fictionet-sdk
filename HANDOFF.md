# engine-dhcp handoff (branch rebuild/engine-dhcp)

Env: `source /home/souvik/Projects/amlalabs/.fictionet-comp-work/engine-dhcp-env.sh`
(cand6j pins, own target dir `engine-dhcp-target`, own TMPDIR).
Scripts in `../engine-dhcp-msg/`: `lean.sh [Target]` (`lake build --wfail`
of the engine proofs, MemoryMax=20G), `check.sh File.lean` (one file),
`proto.sh` / `pcheck.sh` (the codec's proofs package
`protocols/dhcp/verification/proofs`), `checks.sh` (fmt, clippy, test,
`xtask aeneas` and `--check`, then the gate
`cargo xtask verify engines/dhcp/verification`). Translate only this crate
with `cargo xtask aeneas engine-dhcp` (or `proto-dhcp`).

The brief is "## DHCP" in
`crm/ideas/rust-engines-review-fable-20261118.md` (plus its round-3
header and cross-engine findings). No spec change was needed or made for
DHCP; decisions 1 to 6 there concern IP, TCP, SSH and DNS.

## Round 3 (tip checks: fmt, clippy --no-deps -D warnings, test, xtask aeneas and --check, lake build --wfail, the gate with a record naming this worktree; main merged at e186a5e884)

Rust first (all done):
- `protocols/dhcp`: `Index` (one pass over the option areas: count up to
  two, first position and length per code) and `locate` (in place for one
  instance, gathered by `option` only for RFC 3396 splits). Proved:
  `DhcpIndex.build_spec`, `locate_spec` (codec proofs package).
- Engine reads options through the index, built once per message of the
  current transaction; 4-octet options come from the payload.
- `Configuration.selected` (32 octets) became `vendor: bool`; the
  fallback broadcast and mask are found once in `new`.
- `Action`/`Observation` and `Client::step`. Calls no longer pump on entry:
  every call ends pump-stable (must become part of `Inv`, see below).
- Tuple binds removed where proofs stepped through them: `start` reads
  `reboot_address` / `known_or_broadcast`; `retry_send` dispatches on
  `resend()` (`Resend::Backoff/Renewal/Nothing`); `retry` reads
  `retransmission_xid`, `retransmission_draws`, `retry_request_at`. Use
  the same `&self`-accessor shape for `give_up`, `accept_ack`, `apply`.
- Bench on divan + bench-support (`cargo bench -p fictionet-engine-dhcp
  --bench client`). Instructions per call: renew 2,318 (was 4,923),
  renew with a 1,400-octet ACK and 30 fallback rows 6,441, exchange and
  release 5,146 (was 9,616), discard 113 (was 160). size_of: Client<Buf,8,32>
  5,936; Output<Buf> 104; Offer 56; Lease 160; Configuration 96;
  Received 48.

Proofs added (standard axioms only):
- `Related` now holds `fixed : Fixed c s` (an abbrev over `FixedParts`:
  config, filtered PRL, scratch length, fallback broadcast and mask), so a
  state updated in other fields keeps it by `h.fixed`. `new_starts` proves
  the new fields (`fallback_row_spec`, `first_mask_spec`).
- `new_transaction_spec` returns `Fresh s s'` (only xid, last_xid,
  entropy_index, tries, request_at change).
- `DhcpClientStartTimer.start_spec` = `startClient`.
- `DhcpClientChoose.first_acceptable_spec`, `choose_spec` = `chooseOffer`.
  Named facts: `OfferFact`/`OfferFacts` (a stored offer's server,
  acceptability, xid, yiaddr agree with its message) and `Faithful`
  (the trusted `B: Clone` gives a payload the spec reads alike).
- `DhcpClientRetry.retry_send_spec` (every phase) and `retry_spec` =
  `retryClient`, for all three identifier policies.

Proof-writing notes: in a `{ s with ... }` spanning lines, put each field on
its own line after `with` (continuation lines left of the first field fail
to parse). A `let (a, b) ← match ..` in the translation blocks `simp` and
`exact`; fix it in the Rust with a `&self` accessor, as above. Generalize the
spec intermediate (`generalize hn : newTransaction .. = n`) before
`obtain ⟨xs, hq, rfl⟩ := h2.queue` to avoid unfolding `view` everywhere.

## Remaining, in the brief's order
1. `Inv` beside `Related` (new file, imported by the timer files): the
   counter bounds now taken as hypotheses (`Within`, `hidx`, `htries`,
   `started_at ≤ limit`); `OfferFacts` for every row and the same fact for
   `chosen`; each stored `Received`'s reading is `dhcp::decode` of its
   payload (then `msg = msgOf` meets `OfferFact.xid/yiaddr` by
   construction); candidate only while REQUESTING or REBOOTING;
   pump-stable (`ClientPump c r a a` by `done` or `full`). Prove it at
   `new` and preserved by every call.
2. Timers: the reject-offers branch of `fire_ordinary` (clear_offers,
   choose_at none, then `retry_spec`; spec `ClientTimer.rejectOffers`
   needs `∀ o ∈ offers, acceptableOffer = false` from
   `first_acceptable_spec` + `OfferFacts`), `give_up_spec` (informDefaults
   via `configure None`, the remembered-lease fallback with Lease clone
   under `Faithful`, restart), then `fire_spec` for every `TimerKind`,
   including the refusal side: `fire_ordinary` returning false when there
   is no output room is `ClientPump.full`.
3. Pump: spec lemma that at most two timer steps chain, then `pump_spec`
   (three rounds) and `tick_spec` (`ClientAdvance`).
4. Receive: option reads through `locate_spec` to `msgOf`; `identified`
   + xid test = `replyMatches` (RFC 6842 section 3); `accept_ack`,
   `inform_ack`, `nak`, `collect` (which must establish `OfferFact`);
   `input` for all five cases.
5. Probe, commands (refused only when no transition is enabled), drain.
   Note the spec's `ClientObservation` has no `refused`: Rust `Refused`
   must be proved "no enabled spec step, state unchanged", or past LIMIT
   (the named clock hypothesis).
6. Closing theorem: `ClientObligations.start` and `.step` under the one
   named clock and entropy bound, `Inv` preserved, the Machines lift with
   `wake` = the earliest due timer.
7. Encoder in `protocols/dhcp` (RFC 2131 Table 5, RFC 2132, RFC 3396) with
   `sendSound` and `sendComplete`.
8. Server engine: `ServerTransition` with the 19 receive cases, probe,
   storage phases and `Packed`.

Witness runs still to write, through the translated decoder on real
payload bytes: full acquisition, renew/rebind/expiry, NAK while
requesting, conflict and DECLINE, INFORM, reboot falling back to the
remembered lease. Today `DhcpClientExamples` only shows `new` and an idle
`fire`.
