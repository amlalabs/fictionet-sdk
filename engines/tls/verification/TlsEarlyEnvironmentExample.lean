import TlsEarlyEnvironment
import TlsEarlyKeysExample

/-! # The early environment of `earlyRun` (review 1907 must-fix 1)

Review 1907 showed that `earlyEnvironment` inherited `exampleBase`'s early
fields (no early parameters, an identity decryptor, an empty IV), so no
frame list with `earlyRun`'s early record could satisfy the server half of
`Tls.EarlyTrafficBound`. `earlyRunEnvironment` is `earlyEnvironment` bound
to the run's first ClientHello (`bindEarly`), and it still agrees with the
engine. For the first offered identity (`earlyPsk` selects
`earlyPskEntry`), its early parameters are the PSK's suite and ALPN, and
the run's read crypto for the early key at step 7, where the early data and
EndOfEarlyData have been read, is the environment's decryptor and IV for
that identity and suite. The key is the one the server installed from the
ClientHello at step 1. -/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- The handshake environment of `earlyRun`'s connection. -/
def earlyRunEnvironment : Tls.HandshakeEnvironment :=
  bindEarly earlyCodec keyedCrypto earlyConfig zeroRttHello earlyEnvironment

theorem earlyRunEnvironment_agrees :
    EngineEnvironment earlyCodec keyedCrypto earlyConfig earlyRunEnvironment :=
  bindEarly_agrees zeroRttHello earlyEnvironment_agrees

theorem earlyRun_earlyPsk : earlyPsk earlyCodec earlyConfig zeroRttHello = some earlyPskEntry := by
  decide

/-- The early key the server installs at step 1, from the ClientHello. -/
theorem eHeard_early :
    eHeard.earlyRead = some ⟨.early, earlyMaterial earlyCodec keyedCrypto earlyPskEntry zeroRttHello, 0⟩ ∧
      eHeard.earlySuite = earlyPskEntry.suite ∧ eHeard.earlyHash = earlyPskEntry.hash := by
  have has : Has zeroRttHello.exts 42 := by
    simp [Has, findExt, zeroRttHello, Tls.ClientHello.exts]
  simp only [eHeard, commitMessage, applyMessage, serverStart, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, installEarly, earlyRun_earlyPsk]
  simp [has, append, earlyConfig, pskConfig, serverConfig, earlyMaterial]

/-- RFC 8446 sections 4.2.10 and 7.3, on `earlyRun`: the first offered
identity's early parameters are its PSK's suite and ALPN, and the run reads
early records with the environment's decryptor and IV for that identity and
suite. -/
theorem earlyRun_earlyBound (r : LabeledRun earlyCodec keyedCrypto earlyConfig)
    (hr : r.toRun = earlyRun) :
    ∃ first, selectedIdentity earlyCodec zeroRttHello 0 = some first ∧
      earlyRunEnvironment.earlyParameters first.identity =
        some (earlyPskEntry.suite, earlyPskEntry.alpn) ∧
      (r.readCrypto 7).decrypt .early =
        earlyRunEnvironment.earlyDecrypt first.identity earlyPskEntry.suite ∧
      (r.readCrypto 7).iv .early = earlyRunEnvironment.earlyIv first.identity earlyPskEntry.suite := by
  have known := earlyRun_earlyPsk
  unfold earlyPsk at known
  obtain ⟨first, selected, found⟩ := Option.bind_eq_some_iff.mp known
  have states : r.states 1 = eHeard := congrArg (fun x => x.states 1) hr
  obtain ⟨read, suite, hash⟩ := eHeard_early
  have at_ : r.readAt 1 .early =
      some ⟨.early, earlyMaterial earlyCodec keyedCrypto earlyPskEntry zeroRttHello, 0⟩ := by
    simp [LabeledRun.readAt, heldTraffic, readKeys, states, read, trafficName]
  have info : keyedCrypto.suite earlyPskEntry.suite = some (keyedInfo .sha256) := rfl
  obtain ⟨dec, iv⟩ := r.earlyRead_bound (n := 7) earlyEnvironment (by decide) at_ found rfl rfl
    (by rw [states]; exact suite) (by rw [states]; exact hash) info
  exact ⟨first, selected, bindEarly_parameters found, dec, iv⟩

#print axioms earlyRunEnvironment_agrees
#print axioms earlyRun_earlyBound

end

end HandshakeExample

end TlsEngine
