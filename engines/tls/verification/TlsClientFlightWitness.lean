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
- `mFinished_flight_enabled_cert`: `client_flight_enabled_with` at `mFinished`
  for the credential's chain under the main request's context
  (`mainClientCertificate`, nonempty): the flight is Certificate,
  CertificateVerify (signed through `CredentialsOk`) and Finished.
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
the empty Certificate this run chooses (section 4.4.2 lets a client answer
with an empty list). Its four premises are the ones `heldStep` discharges
for the same send. The nonempty choice at this state is witnessed by
`mFinished_flight_enabled_cert` below. -/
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

/-! ## A nonempty client Certificate on the same run

`mainRequest` has the empty context of a main-handshake request (RFC 8446
section 4.3.2), so the client answers it with the credential's chain under
that context (section 4.4.2); `clientCertificate` carries the post-handshake
context `[1]` and does not fit here. -/

/-- The credential's chain under the main request's (empty) context. -/
def mainClientCertificate : Certificate := ⟨[], [⟨certLeaf, []⟩]⟩

attribute [local simp] postRequest certCredential mainClientCertificate

theorem mainClientCertificate_order :
    nextPhase postCodec mFinished .client (.certificate mainClientCertificate) =
      some .clientVerify := by
  simp +decide

theorem mainClientCertificate_checked :
    Good (handshakeChecks postCodec crypto postConfig mFinished .client
      (.certificate mainClientCertificate)) := by
  simp +decide [Responses]
  exact certLeaf_x509v3

/-- Sections 4.2.3, 4.4.2 and 4.4.2.2: the credential fits the request
(ed25519 offered and listed, the leaf begins its own path). -/
theorem mainClientCertificate_sent :
    SentCertificate postCodec crypto postConfig mFinished .client mainClientCertificate := by
  have es : certificateExtensions mFinished .client mainClientCertificate =
      postRequest.extensions := by
    simp [Option.filter]
  refine Or.inr ⟨certCredential, List.mem_singleton_self _, rfl, ?_, ?_, ?_, ?_⟩
  · simp +decide
  · intro _ i a b _ hb
    cases i <;> simp at hb
  · dsimp only
    rw [es]
    refine ⟨fun _ => requestFits, fun h => by simp at h, fun _ => requestFits,
      fun _ x _ bp => by simp at bp, fun _ x _ bp => by simp at bp, fun h => by simp at h,
      fun h => by simp at h, fun entry mem e emem => ?_⟩
    simp only [mainClientCertificate, List.mem_singleton] at mem
    subst mem
    cases emem
  · intro leaf rest _
    refine ⟨fun _ => rfl, fun _ _ names has => ?_, fun _ fs has => ?_⟩
    · rw [es] at has
      simp at has
    · rw [es] at has
      obtain ⟨d, found, _⟩ := has
      simp [Tls.findExt, Tls.ExtType.oidFilters] at found

theorem mainClientCertificate_encodable :
    postCodec.encodable (.certificate mainClientCertificate) := by
  refine ⟨?_, by decide +kernel⟩
  simp [Tls.Body.syn, Tls.certificateG, Tls.listVec, Tls.certificateEntryG,
    Tls.Bound.Holds, Tls.vec, Tls.extsG, Tls.be, Tls.lenWidth, leaf_length]

/-- Witness 3 for `client_flight_enabled_with` with a nonempty Certificate:
at `mainAuthRun.states 8` the client sends the credential's chain, then the
CertificateVerify that `CredentialsOk` signs (section 4.4.3), then its
Finished, by its own actions alone. -/
theorem mFinished_flight_enabled_cert :
    ∃ actions observations e' rest,
      Path postCodec crypto postConfig ⟨mFinished, []⟩ actions observations e' ∧
      (∀ a ∈ actions, Own a) ∧ ClientFlight (.certificate mainClientCertificate :: rest) ∧
      sends actions = [.sendFlight (.certificate mainClientCertificate :: rest)] ∧
      e'.connection.failed = false ∧ e'.connection.clientFinished = true ∧
      e'.connection.ownCertificate = some mainClientCertificate ∧
      e'.connection.outgoing = [] ∧ e'.output = [] ∧
      ∃ cv fin, rest = [.certificateVerify cv, .finished fin] := by
  obtain ⟨actions, observations, e', rest, path, owned, shape, sent, failed, finished, own,
    outgoing, output, full⟩ :=
    client_flight_enabled_with_verify postSupported mFinished_reachable mFinished_owes
      mainClientCertificate .clientVerify mainClientCertificate_order
      mainClientCertificate_checked mainClientCertificate_sent mainClientCertificate_encodable
  exact ⟨actions, observations, e', rest, path, owned, shape, sent, failed, finished, own,
    outgoing, output, full (by simp)⟩

#print axioms mHeld_flight_enabled
#print axioms mFinished_flight_enabled
#print axioms mFinished_flight_enabled_with
#print axioms mFinished_flight_enabled_cert

end

end HandshakeExample

end TlsEngine
