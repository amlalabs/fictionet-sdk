import TlsClientFlight
import TlsClientFlightRun

/-! # Witnesses for `client_flight_enabled` on `mainAuthRun`

Fable's `client_flight_enabled` decision, witness 3: the general theorems'
hypotheses hold on a real run. `mainAuthRun` (TlsMainAuthExample.lean) is a
client asked for a certificate by the server; its state `mFinished`
(`mainAuthRun.states 8`) holds the server's Finished and owes its flight,
and `mHeld` is the state after it sent its empty Certificate with every
effect held, the state that refutes the old one-input statement
(`client_flight_enabled_false`).

- `mHeld_owes`, `mFinished_owes`: `ClientOwes` holds at both.
- `mHeld_flight_enabled`, `mFinished_flight_enabled`: `client_flight_enabled`
  under `postSupported` at both reachable endpoints.
- `mFinished_flight_enabled_with`: `client_flight_enabled_with` at
  `mFinished` for the run's own Certificate (the empty one, section 4.4.2).
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

attribute [local simp] postConfig config start shared pAfterHello
  pAfterServerHello pAfterExtensions readTraffic writeTraffic
attribute [local simp]
  recordTraffic trafficSuite helloOf serverOf earlyPsk selectedIdentity
  selectedIndex selectedShare selectedPsk agreement extract derive expandLabel
attribute [local simp]
  zeros finished finishedBase authenticationTranscript authenticationCertificate
  certificateType certificateExtensions certificateFailure requestFor
  authenticationKey certificateKey peerKeyOf
attribute [local simp]
  publicValid spkiValid postCodec postExtension crypto info clientHello postHello serverHello
  encryptedExtensions certificate verify finishedBytes mainRequest mainCertificate
  Tls.ClientHello.exts Tls.ServerHello.exts Side.peer
attribute [local simp]
  findExt Has ExtIs extension sigs certSigs offered grouped modes
attribute [local simp] Tls.HashAlg.length Tls.suiteHash
attribute [local simp] placeVersions placeGroups placeSchemes placeShares
  placeCertificateTypes placeVersion placeShare placeCertificateType
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt helloChecks
  commonHelloChecks ServerChecks eeChecks certificateChecks cvChecks requestChecks
attribute [local simp] extChecks extTypes placements interpreted
attribute [local simp]
  Responses nextPhase SenderChecks SentHello SentCertificate legacySignature
  unallocatedSignature sha1 recordChecks contentChecks boundaryMessage compatibilityEffects
  messageEffects nameOf
attribute [local simp] mRecv mRequested mCertified mVerified mFinished mResponding mPlanned
  commitMessage applyMessage append bumpRead bump installApplication setTraffic

theorem mFinished_owes : ClientOwes postConfig mFinished := by
  simp [ClientOwes]

theorem mHeld_owes : ClientOwes postConfig mHeld := by
  simp [ClientOwes, mHeld, bumpWrite]

/-- Witness 3: `client_flight_enabled` at the held send. -/
theorem mHeld_flight_enabled :
    ∃ actions observations e' flight,
      Path postCodec crypto postConfig ⟨mHeld, []⟩ actions observations e' ∧
      (∀ a ∈ actions, Own a) ∧ ClientFlight flight ∧
      sends actions =
        (if mHeld.earlyAccepted = true ∧ mHeld.earlyEnded = false
          then [.send .endOfEarlyData] else []) ++ [.sendFlight flight] ∧
      e'.connection.failed = false ∧ e'.connection.clientFinished = true ∧
      e'.connection.outgoing = [] ∧ e'.output = [] :=
  client_flight_enabled postSupported mHeld_reachable mHeld_owes

/-- Witness 3: `client_flight_enabled` at `mainAuthRun.states 8`. -/
theorem mFinished_flight_enabled :
    ∃ actions observations e' flight,
      Path postCodec crypto postConfig ⟨mFinished, []⟩ actions observations e' ∧
      (∀ a ∈ actions, Own a) ∧ ClientFlight flight ∧
      sends actions =
        (if mFinished.earlyAccepted = true ∧ mFinished.earlyEnded = false
          then [.send .endOfEarlyData] else []) ++ [.sendFlight flight] ∧
      e'.connection.failed = false ∧ e'.connection.clientFinished = true ∧
      e'.connection.outgoing = [] ∧ e'.output = [] :=
  client_flight_enabled postSupported mFinished_reachable mFinished_owes

/-- Witness 3: `client_flight_enabled_with` at `mainAuthRun.states 8`, for
the run's own Certificate (the empty one: the client has no certificate the
request fits, section 4.4.2). Its four premises are the ones `heldStep`
discharges for the same send. -/
theorem mFinished_flight_enabled_with :
    ∃ actions observations e' rest,
      Path postCodec crypto postConfig ⟨mFinished, []⟩ actions observations e' ∧
      (∀ a ∈ actions, Own a) ∧ ClientFlight (.certificate mainCertificate :: rest) ∧
      sends actions = [.sendFlight (.certificate mainCertificate :: rest)] ∧
      e'.connection.failed = false ∧ e'.connection.clientFinished = true ∧
      e'.connection.ownCertificate = some mainCertificate ∧
      e'.connection.outgoing = [] ∧ e'.output = [] :=
  client_flight_enabled_with postSupported mFinished_reachable mFinished_owes mainCertificate
    .clientFinished (by simp +decide) (by simp +decide) (by simp +decide)
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateG, Tls.listVec,
      Tls.Bound.Holds, Tls.vec, Tls.be])

#print axioms mHeld_flight_enabled
#print axioms mFinished_flight_enabled
#print axioms mFinished_flight_enabled_with

end

end HandshakeExample

end TlsEngine
