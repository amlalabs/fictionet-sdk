# TLS spec completion: handoff (round 17, 2026-11-18)

Branch rebuild/tls-complete-history. The full history is in the CRM note
crm/ideas/tls-complete-opus-20261117.md. The brief is Fable's
crm/ideas/lane-briefs-fable-20261118/tls.md, with the owner's decisions
in crm/ideas/lane-decisions-20261118.md (decision 8 for TLS; decision 1
for every top theorem). Scripts, logs, commit messages and the QUIC work in
progress are in `.fictionet-comp-work/tls-r17-scratch/`:
- `build.sh [module ...]` runs `lake build --wfail` for engines/tls in the
  Lean slice (20 GB cap), after sourcing cand6j-env.sh from the worktree;
- `gate.sh <packages>` runs `cargo xtask verify` the same way;
- `quic-wip/` holds the correction-1 versions of TlsQuicInterface.lean and
  TlsQuicServiceExample.lean (see "In progress").

Wait for builds with an until-loop on the log's last line ("Build
completed" or "build failed"). `pgrep -f "lake build"` matches other lanes.

## Done this round
- **Gate of 1d875f6bbc (S4, S9).** The first gate run got past the old
  Mathlib "permission denied" (it compiled the TLS modules), then died in a
  global out-of-memory kill at 10:16:42 (another lane's lean process; no
  verification record written). The second gate run covers 1d875f6bbc and
  the S10 commit together and passed: every package builds (record
  tls-r3-target/verify-runs/1795029289462496776.json).
- **ab8df8a53a, S10: the send cursor (RFC 8446 section 5.1).** Built and gated
  (`lake build --wfail`, all of engines/tls, no sorry). See "Changed engine
  definitions" for the shapes. New file TlsSendCursor.lean:
  - `send_any_limit`: from an empty queue with nothing held, any one-step
    send of `m` also goes out as the send with every effect held, then one
    `.flush` and one drain per effect, for any `outputLimit ≥ 1`; the caller
    observes exactly the one-step send's effects in order and the final
    state is the same.
  - `flush_path`, `Step.flush_only` (a flush changes nothing but the held
    list: no sealing, no sequence or transcript change),
    `Step.flush_progress` (each flush releases at least one effect, the
    oldest), `SendChunks.length_le`, `Step.send_outgoing_le`,
    `Step.sendFlight_outgoing_le` (held list ≤ encoded octets + 3, or
    + 1 + 2 per message for a flight).
  - TLS-D3 points: per-flush progress (`flush_progress`); 2^14 ceiling
    (`Step.wireBound` now covers held records too); no key-epoch crossing
    and exactly-once transcript and sequence changes (records sealed at the
    send, `flush_only`); final ordered bytes (`send_any_limit`). D3's
    "buffered bytes independent of the flight's length" is false for this
    interface: the caller hands the whole message to `.send`, so its unsent
    records must be held. The strongest true form is the per-send bound
    above; the closed form in config terms belongs to check 1.

## Verdicts
- S10: confirmed (round 14), fixed in ab8df8a53a.
- TLS-D1: re-confirmed by reading `EventStep` (took/sent skip the checks,
  refused is a free self-loop, `fresh` allows set Finished flags). Fix in
  progress (below).
- TLS-D1, new finding while fixing: `handshakeService` (a215b54a49) is not
  a real handshake under the checked walk. (1) The client takes the
  server's Certificate, but the example crypto validates X.509 against
  `trustStore = ⟨[], []⟩`, so `certificateFailure` gives an alert. (2) The
  client sends Finished `clientFin = replicate 32 1`, but the engine's own
  verify_data under the example HMAC is `replicate 32 0`.

## Changed engine definitions (for the Codex TLS lane)
`State.outgoing : List Effect` replaces `State.outgoingFragment`; `Effect`
moved above `State` (unchanged). New `Emit`, `Input.flush`, `Step.flush`.
`Step.send` and `Step.sendFlight` require `c.outgoing = []` and end in an
`Emit` (the result state and emitted effects are its outputs).
`Step.application`, `earlyApplication`, `ccs`, `close` and `cancel` require
`c.outgoing = []`. `Abort` seals its alert from `{ c with outgoing := [] }`;
`Step.close` no longer resets the fragment. `StepL` mirrors all of this.
Proof side: `StateBounded` lost its `outgoingFragment` conjunct (every
destructuring has one name fewer); `Step.wireBound` and
`Step.applicationBound` take the held list's bound and return the new one.

## In progress: correction 1 (checked QUIC walk), not committed
`tls-r17-scratch/quic-wip/TlsQuicInterface.lean` builds (lake build
TlsQuicInterface). It has:
- `RefusedWith` (Fable's text); `EventStep.sent` and `.took` with every
  engine check; `.took` also requires `w.encodable m` (QUIC hands TLS bytes
  that decode to a grammar message, so a taken message is encodable; this
  is what makes `receiveLevel` provable); `.refused` requires `RefusedWith`
  and erases the state.
- `FreshState c := ∃ now shares counter, c = {nowMs, localShares,
  randomCounter}`; `QuicTlsService.fresh` uses it (no Finished flag, no
  secret, no message).
- `receiveLevel` is no longer a field; it is the theorem
  `QuicTlsService.receiveLevel` (same statement).
- Theorems: `Walk.refused_last` (stronger than the brief: no event of any
  kind follows a refusal), `Walk.peerFinished_taken`,
  `Walk.complete_authentic` (both Finished done ⇒ the peer's Finished was
  taken at Handshake, before connected, with the engine's Finished check),
  `RefusedWith.keyUpdate` (alert 10; needs the KeyUpdate well formed: a
  malformed one is decode_error 50 under Fable's `RefusedWith`, so the
  brief's form without that premise is false), `EventStep.sent_step`,
  `EventStep.took_receive`, `encode_inj_encodable`; `encode_frame`,
  `encode_inj`, `encode_type_eq` moved here from the example file.
- `quic-wip/TlsQuicServiceExample.lean` (does not build yet): the
  `receiveLevel` field proofs are gone, the `fresh` proofs use
  `FreshState`, and `clientService`'s send step uses `quicSendChecks` and
  `quicEncodable`. Its receive step needs `clientTookChecks` (the client's
  checks of the example ServerHello); the staged simp leaves only the
  key-share existential, whose witness is `[⟨29, publicValue 29⟩]`.
- Left: finish `clientService`, then `ticketService`/`plainService`/
  `sentinelService` (server: took ClientHello, sent ServerHello, EE,
  Finished, ticket, each with its checks) and `handshakeService`; the handshake service needs a server-certificate X.509
  fixture that authenticates under some trust store and `clientFin` set to
  the engine's own verify_data. Then the negative example (a Finished with
  one flipped octet: no `took`, and `RefusedWith … 51`), `#print axioms`,
  commit, and message the coordinator one line with the sha.
- Then `serverFor : Bool → ServerPolicy` (decision 8): protocol
  `SentHandshakeEventOk`, `EarlyTrafficBound`, `ConnectionRunOk` take it,
  applied to `(historyRetry history).isSome` (false for the first hello's
  answer, and the early-data clause reads `serverFor false`). Engine:
  `LabeledRun.serverFor b` = the policy at the answering step whose history
  has retry flag `b`; uniqueness by position is simpler than
  `answer_unique` (two answers with the same flag: if the first is a retry,
  the second's history holds it, so flags differ; if not, the hello stages
  are over).

## Next, in order
1. Finish correction 1 (above), commit, gate, message the coordinator.
2. `serverFor : Bool → ServerPolicy`.
3. The 100,000-octet Certificate witness for S10 with `outputLimit = 6`:
   a config `{certConfig with credentials := [chain of 820 copies of
   certLeaf], ticketLimit := 0, outputLimit := 6}` (every entry must be
   X.509 for `certificateChecks`), the certRun prefix under it, and
   `send_any_limit` on the Certificate step. A `SendChunks` existence lemma
   for 2^14-octet chunks under the handshake key is the reusable part (also
   needed by `client_flight_enabled`).
4. Then tls.md's order: Certificate and CertificateRequest sender events,
   `sentEventsOk`, the receive half and `connectionRunOk`, byte and work
   bounds, `client_flight_enabled` (now through `flush_path`),
   `handshake_complete`, decision 1 on every top theorem, delete the stub
   `clientPolicy` and `ClientEarlyDataOk_of_offer`.

## Main not merged
Main breaks quic-conn's QuicTlsFit until the QUIC lane's fit lands.
