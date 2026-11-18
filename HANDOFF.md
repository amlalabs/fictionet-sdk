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
header and cross-engine findings). No spec change was needed or made for
DHCP; decisions 1 to 6 there concern IP, TCP, SSH and DNS.

`cargo clippy -p fictionet-proto-dhcp --all-targets -D warnings` fails on
code this lane did not write (`benches/baseline/dhcp.rs`, the shared
`codec/tests/drive`, and `dhcp.rs` lines 208, 532, 618, 622, which are
the Aeneas-friendly shapes clippy dislikes). The lane's clippy runs on
`fictionet-engine-dhcp`.

## Review findings (GPT-6.2-Astra, against 95dfd8c52d), verdicts

- DHCP-1, must-fix, wake kept T1 after renewal began: confirmed (old
  `wake` took T1 and T2 in every phase with a lease; `timerKind` acts on
  T1 only while BOUND, T2 only while BOUND or RENEWING). Fixed in
  4502934712: `wake` follows the `timerKind` guards; `DhcpClientWake`
  proves `wake_spec` (the translated `wake` is `wakeOf`) and
  `timerKind_isSome` / `due_iff` (a timer is due exactly when the clock
  reaches `wakeOf`). Test `wake_alone_drives_renewal_rebinding_and_expiry`.
- DHCP-2, must-fix, `address()` dropped the released address while its
  DHCPRELEASE was queued: confirmed (spec `ClientState.addresses` keeps
  it, RFC 2131 section 4.4.6). Fixed: `Client::addresses` and the
  `release_ahead` count (4502934712); `DhcpClientAddresses.addresses_spec`
  proves it equals `ClientState.addresses` under `ReleaseAhead`, which
  holds at the start and is kept by appends, `pop` and `release`
  (e5ac79e2b4). Folding `ReleaseAhead` into each call's proof is part of
  `Inv` (below).
- DHCP-3, must-fix, a reading whose 'op' disagrees with its type could
  reach the engine: confirmed (`Deliverable` excludes `opMismatch`, RFC
  2131 section 3.1). Fixed: `Received` fields are private, `Received::new`
  decodes and checks `Message::direction_ok`;
  `DhcpClientReceived.received_new_spec` proves it gives a message exactly
  for a `Deliverable` payload, holding the payload and its decoded
  reading (4502934712). Test `a_reply_type_with_a_request_op_is_not_received`.

## Done (rounds 1 to 3)

Rust layout (brief's "Rust first"): one option pass (`dhcp::Index`,
`locate`), 4-octet options from the payload, small `Configuration`,
`step(action)`, `&self` accessors in place of tuple binds in `start`,
`retry_send`, `retry`, and now `give_up` (`inform_or_zero`,
`give_up_inform`, `may_fall_back`, `remembered_copy`, `fall_back`,
`fail`); `defaults_configuration` is a `&self` builder and `configure`
takes the message alone. Bench on divan + bench-support (numbers in the
round-3 notes below).

Proved over the translation (standard axioms only): `new_starts`,
`start_spec`, `choose_spec`, `retry_send_spec`, `retry_spec`,
`begin_renewal_spec`, `expire_spec`, `restart_spec`, `timer_spec`
(= `timerKind`), `room_spec`, `output_room_spec`, `queued_spec`,
`wake_spec`, `addresses_spec`, `received_new_spec`, option reads
(`DhcpClientRead`: `msgOf_eq`, `client_locate_spec`, `word_spec`,
`duration_option_spec`), `valid_spec` (`DhcpClientValid`),
`defaults_spec` (= `informDefaults`), `give_up_spec` (= `giveUpClient`,
every phase), `fire_ordinary_spec`, and `fire_spec`: one `ClientTimer`
step for every `TimerKind` (expire, candidateExpire, rebind, renew,
choose, rejectOffers, start, retry, giveUp), or no step with the state
unchanged and `ClientPump.done` / `ClientPump.full`.

Hypotheses still taken by these theorems, all to become `Inv` fields:
`Within a`, `a.entropyIndex + 2 ≤ 2 * limit`, `a.tries + 1 ≤ 2 * limit`,
`s.started_at.val ≤ limit`, `charge a ≤ c.outputCapacity`,
`OfferFacts msg c s`, the chosen offer's `OfferFact`, `ReleaseAhead`.
Trusted-input hypotheses (stay named): `EntropyRel`, `Faithful cl msg`
(the caller's `B: Clone`), `AsBytes` (its `AsRef<[u8]>`), `OUT + 6 ≤
Usize.max`. The clock and entropy-index bound is the one named clock
hypothesis of the closing theorem.

## Remaining, in the brief's order

1. `Inv` beside `Related` (new file): the counter bounds above (the
   entropy index needs the named clock/entropy bound, since commands can
   draw without time passing); `OfferFacts` for every row and the chosen
   offer; each stored `Received` meets `Decoded` (so `msg = msgOf bytes`
   and `OfferFact.xid/yiaddr` hold by construction); `ReleaseAhead`;
   output `charge ≤ capacity`; candidate only while REQUESTING or
   REBOOTING; pump-stable (`ClientPump c r a a`, from `fire_spec`'s
   refusal side). Prove it at `new` and preserved by each call as the
   call proofs land.
2. Timers: done (`fire_spec`). Remaining only through `Inv`.
3. Pump: spec lemma that at most two timer steps chain (the Rust runs
   three rounds), then `pump_spec` (from `fire_spec`) and `tick_spec`
   (`ClientAdvance`).
4. Receive. Rust first: `configure`'s fallback loop is a `&mut self` loop
   on the whole client (translation `configure_loop` takes about fifty
   fields as a tuple); move it to a function over the index, scratch and
   fallback table only. In `fire`, `let (o1, address) ← match
   self.lease` is a tuple bind (proofs work around it with
   `{ s with lease := x } = s`); a `&self` accessor would remove it.
   Then: option reads to `msgOf`; `identified` + xid test =
   `replyMatches` (RFC 6842 section 3); `accept_ack`, `inform_ack`,
   `nak`, `collect` (which must establish `OfferFact`); `input` for all
   five cases.
5. Probe, commands (refused only when no transition is enabled, the
   two-sided rule), drain (its pop keeps `ReleaseAhead` by
   `ReleaseAhead.pop`; `release` by `ReleaseAhead.release`). The spec's
   `ClientObservation` has no `refused`: Rust `Refused` must be proved
   "no enabled spec step, state unchanged", or past LIMIT.
6. Closing theorem: `ClientObligations.start` and `.step`, `Inv`
   preserved, the Machines lift with `wake` = `wakeOf` (proved).
7. Encoder in `protocols/dhcp` (RFC 2131 Table 5, RFC 2132, RFC 3396)
   with `sendSound` and `sendComplete`.
8. Server engine: `ServerTransition` with the 19 receive cases, probe,
   storage phases and `Packed`.

Witness runs still to write, through the translated decoder on real
payload bytes: full acquisition, renew/rebind/expiry, NAK while
requesting, conflict and DECLINE, INFORM, reboot falling back to the
remembered lease. Today `DhcpClientExamples` only shows `new` and an idle
`fire`.

## Round-3 notes

Bench (`cargo bench -p fictionet-engine-dhcp --bench client`),
instructions per call at round 3: renew 2,318 (was 4,923), renew with a
1,400-octet ACK and 30 fallback rows 6,441, exchange and release 5,146
(was 9,616), discard 113 (was 160). size_of: Client<Buf,8,32> 5,936;
Output<Buf> 104; Offer 56; Lease 160; Configuration 96; Received 48.
Not re-measured after this round's changes (`release_ahead` adds 8
octets to the client; `give_up`/`configure` changes are off the hot
paths).

Proof-writing notes: in a `{ s with ... }` spanning lines, put each field
on its own line after `with`. A `let (a, b) ← match ..` in the
translation blocks `simp` and `exact`; fix it in the Rust with a `&self`
accessor. Generalize the spec intermediate before `obtain ⟨xs, hq, rfl⟩
:= h.queue`. `rcases .. ⟨rfl, ..⟩` on `f = OFFERS` substitutes the const
generic away; keep the equation. `simp only [hroom]` with `hroom :
ClientOutputRoom c a` rewrites that proposition in the goal to `True` /
`False`. U32 bit operations: `(x ||| ~~~m).bv = x.bv ||| ~~~m.bv` by
`rfl`, then `BitVec.toNat_or` / `toNat_not` (see `w32_broadcast_of`).
