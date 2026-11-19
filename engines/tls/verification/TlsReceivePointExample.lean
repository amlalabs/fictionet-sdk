import TlsReceivePoint
import TlsMainAuthExample

/-! # A received Finished checked against the run's keys, on real runs

On `cvRun` and `mainAuthRun` the client receives the server's Finished.
`LabeledRun.peerFinishedAt` finds the state that checked it, and
`KeysAgree.peerHandshake` says the server handshake traffic secret of the
environment is the one that state held: the check read `env.keys`.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- `cvRun`: the server Finished in the client's log was accepted at a
state whose server handshake traffic secret is `cvKeysEnvironment`'s. -/
theorem cvRun_peerFinished :
    ∃ r : LabeledRun postCodec crypto postConfig, r.toRun = cvRun ∧
      ∃ (i : Nat) (v : Bytes), (hist (r.trace 10))[i]? = some ⟨true, .finished v⟩ ∧
        ∃ c', (nextPhase postCodec c' .server (.finished v)).isSome ∧
          Good (handshakeChecks postCodec crypto postConfig c' .server (.finished v)) ∧
          baseHandshakeKey cvKeysEnvironment.keys .server = handshakeSecretOf c' .server := by
  obtain ⟨r, hr, keys, _, _⟩ := cvRun_sentEventsOk
  have states : ∀ m, r.states m = postStates m := fun m => congrArg (fun x => x.states m) hr
  obtain ⟨i, v, at_⟩ := r.serverFinished_mem (n := 10) (by rw [states]; rfl)
    (by rw [states]; decide)
  obtain ⟨m, lt, le, lt'⟩ := r.stepOf (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨c', order, checked, secret, _⟩ := r.peerFinishedAt lt le lt' at_
  have key := keys.peerHandshake m i v lt le lt' at_ (r.serverFinished_open at_)
  refine ⟨r, hr, i, v, at_, c', order, checked, ?_⟩
  exact key.trans secret.symm

#print axioms cvRun_peerFinished

/-- `mainAuthRun`: the same for the client that also answered a
CertificateRequest in the main handshake. -/
theorem mainAuthRun_peerFinished :
    ∃ r : LabeledRun postCodec crypto postConfig, r.toRun = mainAuthRun ∧
      ∃ (i : Nat) (v : Bytes), (hist (r.trace 9))[i]? = some ⟨true, .finished v⟩ ∧
        ∃ c', (nextPhase postCodec c' .server (.finished v)).isSome ∧
          Good (handshakeChecks postCodec crypto postConfig c' .server (.finished v)) ∧
          baseHandshakeKey mainKeysEnvironment.keys .server = handshakeSecretOf c' .server := by
  obtain ⟨r, hr, keys, _, _⟩ := mainAuthRun_sentEventsOk
  have states : ∀ m, r.states m = mainStates m := fun m => congrArg (fun x => x.states m) hr
  have past : finishedStage (stageOf mAnswered) = true := by
    unfold stageOf
    rw [show mAnswered.phase = .connected from rfl]
    rfl
  obtain ⟨i, v, at_⟩ := r.serverFinished_mem (n := 9) (by rw [states]; exact mainStates_failed 9)
    (by rw [states]; exact past)
  obtain ⟨m, lt, le, lt'⟩ := r.stepOf (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨c', order, checked, secret, _⟩ := r.peerFinishedAt lt le lt' at_
  have key := keys.peerHandshake m i v lt le lt' at_ (r.serverFinished_open at_)
  refine ⟨r, hr, i, v, at_, c', order, checked, ?_⟩
  exact key.trans secret.symm

#print axioms mainAuthRun_peerFinished

end

end HandshakeExample

end TlsEngine
