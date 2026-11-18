# TLS spec completion: handoff (round 16, 2026-11-18)

Branch rebuild/tls-complete-history. The full history is in the CRM note
crm/ideas/tls-complete-opus-20261117.md. Scripts, logs and commit messages
are in `.fictionet-comp-work/tls-r16-scratch/` (`build.sh`, `gate.sh`).
The gate is engines/tls/verification, protocols/tls/verification/spec,
engines/quic-conn/verification, engines/quic-streams/verification and
specs/agreement; add protocols/x509/verification/spec,
protocols/x509/verification and protocols/keys/verification/spec for
the S9 commit.

## Done this round (built and gated)
- a215b54a49: the QUIC client walk through both Finished messages
  (`handshakeService`), `Tls.body_inj` and the body grammar injectivity
  lemmas.
- f8303b79e7: the trace-check items. RFC 8879 is out of scope (with
  theorems), and EOF without close_notify is truncation
  (`transport_end_truncated`).

## In progress: f47c686133 (WIP, NOT built or gated)
S4 (`Step.invalidSelectedBinderFlight`) and S9 (`Failure.identity`, the
three-category `ServiceOk.failure`, the new `x509Service`, and the fixture
theorems). The shared Aeneas/Mathlib tree under
`deepfix/gate-aeneas/backends/lean/.lake` was being rebuilt by other lanes,
so the build failed on missing Mathlib oleans, not on this code. A
background X.509 spec build was running (log
`tls-r16-scratch/x1.log`). Next: build protocols/x509/verification/spec,
then the whole engines/tls package, fix errors, run the gate (with the
x509 packages), and amend the commit message to drop "WIP".
Likely fix points: `checkCertificate_not_pathInput` (`repeat' split`),
`walk_target_not_pathInput`, the `x509Service_ok` failure proof, and any
`cases` on Step that the sed pass missed.

## Main not merged
Main (3b1fbe3413) breaks quic-conn's QuicTlsFit, which main still builds
against the pre-S11 QuicTlsService. The QUIC lane is adapting it on
rebuild/quic-complete. Merge main once that lands.

## Next, in order
1. Finish the S4 and S9 commit, as above.
2. S10: an incremental send cursor (re-confirmed: `Step.send` needs every
   record in one step, and `Transition.input` needs all effects within
   `outputLimit`, so a Certificate over 98,304 octets has no send with
   outputLimit 6).
3. Goal 3: the CertificateRequest and Certificate sender events.
4. Goal 4: `AcceptedReceiveRunOk`, `EarlyTrafficBound`,
   `Tls.ConnectionRunOk`, with the environment's transport matching the
   config.
5. Goal 5: the rest of the memory bound, the work bound, and parser
   completeness (`Tls.body_inj` is the body part).
