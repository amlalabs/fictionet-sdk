import TlsClientEnabled

/-! # The server's own messages: the pieces that do not wait on a decision

`server_messages_enabled` (supervisor, iteration 3, item 3) needs a
Certificate that passes `SentCertificate` from what the ServerHello
established, which `UsableCredential` does not give (board, N-A2), and the
totality of the hello needs an abort reason for a failed selected binder
(N-A1). The last message of the server's flight does not depend on either:
its Finished, at `.serverFinished` after a CertificateVerify, or at
`.serverAuth` with a PSK selected (RFC 8446 section 2, Figure 1; sections
4.4.4 and 2.2).
-/

namespace TlsEngine

noncomputable section

/-- The server's own Finished value (RFC 8446 section 4.4.4). -/
def serverOwnFinished (w : Codec) (k : Crypto) (c : State) : Bytes :=
  finished w k c.hash (finishedBase c .server) (authenticationTranscript c)

/-- RFC 8446 section 4.4.4: the server's Finished, wherever `nextPhase`
takes it before the connection is up. It sets `serverFinished` (the
application secrets are installed, section 7.1) and does not fail. -/
theorem finished_server_own {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (supported : Supported w k cfg) (server : cfg.side = .server)
    (order : nextPhase w c .server (.finished (serverOwnFinished w k c)) = some .clientStart)
    (phase : c.phase ≠ .connected) :
    OwnMessages w k cfg c [.finished (serverOwnFinished w k c)]
        (commitMessage w k cfg c .server (.finished (serverOwnFinished w k c)) .clientStart) ∧
      (commitMessage w k cfg c .server (.finished (serverOwnFinished w k c)) .clientStart).serverFinished =
        true ∧
      (commitMessage w k cfg c .server (.finished (serverOwnFinished w k c)) .clientStart).failed =
        c.failed := by
  have length : (serverOwnFinished w k c).length = c.hash.length :=
    supported.records.hmacLength _ _ _
  refine ⟨?_, ?_, commit_failed ..⟩
  · rw [← server]
    refine .cons (p := .clientStart) (by rw [server]; exact order) ?_ ?_ ?_
      (by rw [server]; exact .nil _)
    · rw [server]
      simp only [Good, handshakeChecks, messageChecks, List.singleton_append, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, order, Option.isSome_some]
      exact ⟨trivial, length, rfl⟩
    · rw [server]
      simp [SenderChecks]
    · have := hash_length_le c.hash
      refine ⟨trivial, ?_⟩
      simp only [Tls.Body.enc, length]
      omega
  · rw [commitMessage_proj State.serverFinished (fun _ _ => rfl) (fun _ _ _ => rfl)]
    simp [applyMessage, phase, installApplication]

/-- The server's Finished at `.serverFinished`, after its CertificateVerify. -/
theorem finished_server_afterVerify {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (supported : Supported w k cfg) (server : cfg.side = .server)
    (phase : c.phase = .serverFinished) :
    OwnMessages w k cfg c [.finished (serverOwnFinished w k c)]
        (commitMessage w k cfg c .server (.finished (serverOwnFinished w k c)) .clientStart) ∧
      (commitMessage w k cfg c .server (.finished (serverOwnFinished w k c)) .clientStart).serverFinished =
        true :=
  let r := finished_server_own supported server (by simp [nextPhase, phase]) (by simp [phase])
  ⟨r.1, r.2.1⟩

/-- RFC 8446 section 2.2: with a PSK selected, the server's Finished
follows its EncryptedExtensions directly, at `.serverAuth`. -/
theorem finished_server_psk {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (supported : Supported w k cfg) (server : cfg.side = .server)
    (phase : c.phase = .serverAuth) (psk : c.selectedPsk.isSome = true) :
    OwnMessages w k cfg c [.finished (serverOwnFinished w k c)]
        (commitMessage w k cfg c .server (.finished (serverOwnFinished w k c)) .clientStart) ∧
      (commitMessage w k cfg c .server (.finished (serverOwnFinished w k c)) .clientStart).serverFinished =
        true :=
  let r := finished_server_own supported server (by simp [nextPhase, phase, psk]) (by simp [phase])
  ⟨r.1, r.2.1⟩

#print axioms finished_server_own
#print axioms finished_server_afterVerify
#print axioms finished_server_psk

end

end TlsEngine
