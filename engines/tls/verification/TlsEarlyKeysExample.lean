import TlsEarlyRefusalExample
import TlsServerFinishedExample

/-! # `earlyRun`'s key schedule

`KeysAgree` on `earlyRun` up to step 7, with an environment whose keys are
written down by value (RFC 8446 section 7.1 under `keyedCrypto`, where every
hash and HMAC is zeros), not read off the run: the server's own Finished
(step 3) was sent under the server handshake traffic secret, and the
client's Finished (step 6) was checked under the client handshake traffic
secret. -/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- The client application traffic secret. -/
def clientApplicationValue : Bytes :=
  xorPad (List.replicate 32 0)
    (HkdfLabelEncoding (text "tls13 " ++ text "c ap traffic") (List.replicate 32 0) 32) 32

/-- The engine environment of `earlyRun`, with its key schedule by value. -/
def earlyEnvironment : Tls.HandshakeEnvironment :=
  { engineEnvironment earlyCodec keyedCrypto earlyConfig earlySupported.records exampleBase with
    keys := ⟨handshakeSecretValue, serverHandshakeValue, fun _ => clientApplicationValue⟩ }

theorem earlyEnvironment_agrees :
    EngineEnvironment earlyCodec keyedCrypto earlyConfig earlyEnvironment :=
  ⟨rfl, rfl, rfl, rfl, engineEnvironment_clientPskHash (w := earlyCodec) (k := keyedCrypto)
    (services := earlySupported.records) (base := exampleBase)⟩

theorem eAnswered_secrets : eAnswered.clientHandshakeSecret = handshakeSecretValue ∧
    eAnswered.serverHandshakeSecret = serverHandshakeValue ∧
    eAnswered.masterSecret = List.replicate 32 0 ∧ eAnswered.hash = .sha256 := by
  have suite : keyedCrypto.suite pskReply.cipherSuite = some (keyedInfo .sha256) := rfl
  have phase := eHeardIs.2.2.2.1
  simp only [eAnswered, commitMessage, applyMessage, pskReply_not_retry, ↓reduceIte,
    installHandshake, suite]
  simp [append, phase, keyed_derive, keyed_extract, keyedInfo, info, handshakeSecretValue,
    serverHandshakeValue, Tls.HashAlg.length]

theorem eExtended_serverHandshake : eExtended.serverHandshakeSecret = serverHandshakeValue := by
  have phase := eAnsweredIs.2.2.2.1
  simp [eExtended, commitMessage, applyMessage, bumpWrite, append, eAnswered_secrets.2.1, phase,
    earlyConfig, pskConfig, serverConfig]

theorem eEnded_secrets (s : Bytes) (early : eFinished.earlyRead = some ⟨.early, s, 0⟩) :
    eEnded.clientHandshakeSecret = handshakeSecretValue ∧
    eEnded.clientApplicationSecret = clientApplicationValue := by
  have ⟨client, _, master, hash⟩ := eAnswered_secrets
  have read := eEoedRead_eq s early
  have phase := eAnsweredIs.2.2.2.1
  simp [eEnded, read, commitMessage, applyMessage, append, eFinished, eExtended, bumpWrite,
    installApplication, setTraffic, client, master, hash, phase, keyed_derive,
    clientApplicationValue, Tls.HashAlg.length, earlyConfig, pskConfig, serverConfig]

theorem earlyStates_failed (j : Nat) : (earlyStates j).failed = false := by
  obtain ⟨s, early⟩ := eFinished_earlyRead
  rcases j with _ | _ | _ | _ | _ | _ | _ | j
  · rfl
  · exact eHeardIs.1
  · exact eAnsweredIs.1
  · exact eExtendedIs.1
  · exact eFinishedIs.1
  · rw [show earlyStates 5 = eData from rfl, eData_fields s early]; exact eFinishedIs.1
  · exact (eEnded_fields s early).1
  · exact eConnectedIs.2.2.2

/-- `KeysAgree` on `earlyRun` up to step 7, on independently written keys. -/
theorem earlyRun_finishedKeys :
    ∃ r : LabeledRun earlyCodec keyedCrypto earlyConfig, r.toRun = earlyRun ∧
      KeysAgree earlyCodec keyedCrypto earlyConfig earlyEnvironment r 7 := by
  obtain ⟨r, hr⟩ := earlyRun.labeled
  obtain ⟨s, early⟩ := eFinished_earlyRead
  have input : ∀ m, r.inputs m = earlyInputs m := fun m => congrArg (fun x => x.inputs m) hr
  have states : ∀ m, r.states m = earlyStates m := fun m => congrArg (fun x => x.states m) hr
  have server : earlyConfig.side = .server := rfl
  have running : ∀ j, (r.states j).failed = false := fun j => by
    rw [states]; exact earlyStates_failed j
  -- The client Finished is logged by step 6: only state 7 is connected.
  have six : ∀ m i v, m < 7 → i < (hist (r.trace (m + 1))).length →
      (hist (r.trace 7))[i]? = some ⟨false, .finished v⟩ → m = 6 := by
    intro m i v lt lt' at_
    have conn := r.clientFinishedStep lt lt' at_ (running _)
    rw [states] at conn
    rcases m with _ | _ | _ | _ | _ | _ | _ | m
    · change eHeard.phase = _ at conn; rw [eHeardIs.2.2.2.1] at conn; cases conn
    · change eAnswered.phase = _ at conn; rw [eAnsweredIs.2.2.2.1] at conn; cases conn
    · change eExtended.phase = _ at conn; rw [eExtendedIs.2.2.2.1] at conn; cases conn
    · change eFinished.phase = _ at conn; rw [eFinishedIs.2.2.2.2.2.2.2.1] at conn; cases conn
    · change eData.phase = _ at conn
      rw [eData_fields s early] at conn
      simp [eFinishedIs.2.2.2.2.2.2.2.1] at conn
    · change eEnded.phase = _ at conn; rw [(eEnded_fields s early).2.2.2.2.2.2.1] at conn
      cases conn
    · rfl
    · omega
  refine ⟨r, hr, ?_⟩
  constructor
  · intro m i v lt le lt' at_ _
    have sends := (r.finishedStep lt le lt' at_).1
    rw [input] at sends
    rcases m with _ | _ | _ | _ | _ | _ | _ | m
    all_goals try (simp [SendsFinished, earlyInputs] at sends; done)
    · rw [states]
      simp [baseHandshakeKey, handshakeSecretOf, earlyEnvironment, earlyStates, server,
        eExtended_serverHandshake]
  · exact r.serverApplication server _ 7
  · intro m i v lt _ lt' at_ _
    have peer : (!fromServerOf earlyConfig) = false := by simp [fromServerOf, server]
    rw [peer] at at_
    obtain rfl := six m i v lt lt' at_
    rw [states]
    simp [baseHandshakeKey, handshakeSecretOf, earlyEnvironment, earlyStates, Side.peer, server,
      (eEnded_secrets s early).1]
  · intro m i v lt _ lt' at_ _
    have peer : (!fromServerOf earlyConfig) = false := by simp [fromServerOf, server]
    rw [peer] at at_
    obtain rfl := six m i v lt lt' at_
    rw [states]
    simp [earlyEnvironment, earlyStates, (eEnded_secrets s early).2]

#print axioms earlyEnvironment_agrees
#print axioms earlyRun_finishedKeys

end

end HandshakeExample

end TlsEngine
