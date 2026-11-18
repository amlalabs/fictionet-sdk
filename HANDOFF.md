# TLS spec completion: handoff (round 16, 2026-11-18)

Branch rebuild/tls-complete-history. The full history is in the CRM note
crm/ideas/tls-complete-opus-20261117.md. The next-round brief is Fable's
crm/ideas/lane-briefs-fable-20261118/tls.md, with the owner's decisions
in crm/ideas/lane-decisions-20261118.md (decision 8 for TLS; decision 1
applies to every top theorem). Scripts, logs and commit messages are in
`.fictionet-comp-work/tls-r16-scratch/`:
- `build.sh` runs lake for engines/tls with the worktree's private Aeneas
  copy (it sources cand6j-env.sh from inside the worktree);
- `gate.sh` runs the gate the same way;
- `gate-shared.sh` runs the gate against the shared Aeneas checkout.

Gate note: `cargo xtask verify` rejects the private Aeneas copy. Its
`.lake/packages` is a symlink into the shared checkout, and xtask/Lake.lean
compares the realPath of the aeneas package with `$AENEAS_LEAN`, so the
check fails ("expected the pinned Aeneas Lean library"). That is why
`gate-shared.sh` exists. The coordinator should fix either the env script
or the check.

## Done this round
- a215b54a49: the QUIC client walk through both Finished messages
  (`handshakeService`), `Tls.body_inj` and the body grammar injectivity
  lemmas. Built and gated.
- f8303b79e7: the trace-check items. RFC 8879 is out of scope, with
  theorems, and EOF without close_notify is truncation. Built and gated.
- S4 and S9: the WIP commit f47c686133, finished and built in the commit
  after it (see the log). Fixes needed to build: a keyword clash
  (`matches`), the three-way failure in `certificateFailure_revoked_sound`,
  a missing flight arm in `Step.encryptedExtensionsChecked`, and
  `StepL.flight_events`. The last one gained the hypothesis
  `notHello : ∀ sh, messages ≠ [.serverHello sh]`, because the new
  `invalidSelectedBinderFlight` step logs no events. Its old statement was
  false for that step; both callers discharge it with `simp`.

## Review verdicts
- S4: confirmed, fixed.
- S9: confirmed, fixed. Alert 48 on the revoked fixture is narrowed to
  `issuer` of a same-DER non-leaf target (`revoked_fixture_issuer`). Per
  Fable, the DER injectivity that would close it fully is not to be
  pursued.
- S10: confirmed (`SendChunks` emits one effect per record and
  `Transition.input` caps effects at `outputLimit`). Open; it is step 1
  below.
- Astra decisions review, TLS-D1: confirmed. `EventStep.took` and `.sent`
  skip the handshake checks, and `.refused` is a premise-free self-loop.
  `fresh` checks only the phase and the four secrets, so one state with
  both Finished flags set and no events gives `completed = true`. Fix with
  Fable's correction 1, and also require the fresh state's Finished flags
  false (better: a reachable initial QUIC-mode state).
- TLS-D2: confirmed. dd957ffaed lets a second hello equal the first when it
  carries pre_shared_key, so a ClientHello-keyed `serverFor` is not
  buildable. Fix with decision 8 (`serverFor : Bool → ServerPolicy` keyed
  by retry). The §4.1.4 no-change rejection and the §4.2.11.2 recomputation
  on the actual transcript still need theorems.
- TLS-D3: confirmed. The `owed` branch of `reachable_no_deadlock`
  (TlsProgress.lean:567) is `.internalFailure`. Fold its points into step 1
  (per-flush progress, the 2^14 ceiling, no key-epoch crossing,
  exactly-once transcript and sequence changes) and into
  `client_flight_enabled` (many flushes and drains, not one input).

## Next, in Fable's order with the decisions
1. S10, the send cursor with `.flush` (decision 8), including the D3
   points. Design note: seal the whole message's records at send time,
   with the keys and sequence numbers then current, and queue the sealed
   wire tail for `.flush`. A boundary message's commit then cannot put its
   tail under the next epoch.
2. Correction 1 (checked QUIC walk, `RefusedWith`, terminal refusal,
   TLS-D1's fresh-state hole, alert codes) and correction 4 /
   decision 8 (`serverFor : Bool → ServerPolicy`). Tell the coordinator
   the shas; QUIC updates QuicTlsFit.
3. Certificate and CertificateRequest sender events.
4. `LabeledRun.sentEventsOk`.
5. The receive half, then `LabeledRun.connectionRunOk`.
6. Check 1 byte bound; 7. check 5 work bound; 8. `client_flight_enabled`;
   9. `handshake_complete`. Decision 1 (a supported domain of machine
   limits, failing closed) applies to each top theorem.
Also: delete the stub `clientPolicy` and `ClientEarlyDataOk_of_offer`.

## Main not merged
Main breaks quic-conn's QuicTlsFit until the QUIC lane's fit lands.
