import TlsMainAuthExample
import TlsProgress

/-! # Spec done check 6: can a client that owes its Finished send it?

tls.md (correction 2) planned `client_flight_enabled`: at every reachable
client between the server's Finished and its own, with the write side open
and room in the output queue, one `.sendFlight` input reaches
`clientFinished = true`. As stated it is false, for three reasons:

1. **A held send.** Section 5.1 and the send cursor: a send may leave its
   records in `State.outgoing` for `.flush`, and no new send is taken while
   they wait (`Step.sendFlight` needs `c.outgoing = []`). On `mainAuthRun`
   the client sends its empty Certificate with every effect held; it then
   owes its Finished, has an empty output queue, and no `.sendFlight` input
   has a transition (`client_flight_enabled_false`).
2. **EndOfEarlyData.** Section 4.5: a client whose early data was accepted
   sends EndOfEarlyData after the server's Finished, under the early key,
   and its next messages under the handshake key. EndOfEarlyData ends a key
   epoch (`boundaryMessage`), so it is the last message of its flight, and
   no flight from `.clientStart` with early data accepted sets
   `clientFinished` (`Step.sendFlight_eoed_owed`).
3. **Record room.** Section 5.5: the handshake write key has no update
   (section 4.6.3 updates only application keys), so once a client has
   sent `recordLimit` records under it, no handshake message has a record
   (`Step.sendFlight_exhausted`). `Supported` used to allow
   `recordLimit = 2`. Since Fable's decision it asks
   `handshakeRecords < recordLimit`, and `Step` sends each message in the
   fewest records, so a full flight always fits under the key.
-/

namespace TlsEngine

/-! ## A run's states are reachable -/

/-- A run whose every step's effects fit the output queue reaches each of its
states with an empty queue: each input is taken from an empty queue and its
effects drained. -/
theorem Run.reachable_of_fits {w : Codec} {k : Crypto} {cfg : Config} (r : Run w k cfg) :
    ∀ n, (∀ i < n, (r.effects i).length ≤ cfg.outputLimit) →
      Reachable w k cfg ⟨r.states n, []⟩
  | 0, _ => by
    rw [r.initial]
    exact Reachable.initial
  | n + 1, fits => by
    have prev := Run.reachable_of_fits r n (fun i lt => fits i (by omega))
    have few := fits n (by omega)
    have queue : (if (r.states (n + 1)).failed && !(r.states n).failed then r.effects n
        else [] ++ r.effects n) = r.effects n := by
      split <;> simp
    have t := Transition.input (r.states n) (r.states (n + 1)) [] (r.effects n) (r.inputs n)
      (r.step n) (by rw [queue]; exact few)
    rw [queue] at t
    exact (Path.drain w k cfg (r.states (n + 1)) (r.effects n)).reachable (Reachable.step prev t)

/-! ## The three obstacles, for any configuration -/

/-- Section 5.1: a client sends a flight only with no held records. (A
server's `.sendFlight [serverHello]` with a failed binder aborts whatever is
held, `Step.invalidSelectedBinderFlight`.) -/
theorem Step.sendFlight_idle {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} (client : cfg.side = .client)
    (step : Step w k cfg c (.sendFlight messages) d effects) : c.outgoing = [] := by
  cases step with
  | sendFlight => assumption
  | invalidSelectedBinderFlight => simp_all

theorem Transition.sendFlight_idle {w : Codec} {k : Crypto} {cfg : Config} {e e' : Endpoint}
    {messages : List Body} {o : Observation} (client : cfg.side = .client)
    (t : Transition w k cfg e (.input (.sendFlight messages)) o e') : e.connection.outgoing = [] := by
  cases t with
  | input _ _ _ _ _ step _ => exact step.sendFlight_idle client

theorem Emit.clientFinished {d d' : State} {effects emitted : List Effect}
    (emit : Emit d effects d' emitted) : d'.clientFinished = d.clientFinished := by
  cases emit <;> rfl

/-- Sections 4.5 and 5.1: with early data accepted, a client at
`.clientStart` owes EndOfEarlyData first. It ends its key epoch, so it is a
flight of its own, and the flight leaves `clientFinished` as it was. -/
theorem LocalFlight.eoed_owed {w : Codec} {k : Crypto} {cfg : Config} {c planned : State}
    {messages : List Body} {effects : List Effect} (client : cfg.side = .client)
    (start : c.phase = .clientStart) (accepted : c.earlyAccepted = true)
    (owes : c.clientFinished = false)
    (flight : LocalFlight w k cfg c messages planned effects) : planned.clientFinished = false := by
  cases flight with
  | last _ m phase order =>
    rw [client] at order
    cases m <;> simp [nextPhase, start, accepted, owes] at order
    rw [commitMessage_proj (fun u => u.clientFinished) (fun _ _ => rfl) (fun _ _ _ => rfl)]
    simp [applyMessage, owes]
  | more _ _ m _ phase _ boundary order =>
    rw [client] at order
    cases m <;> simp [nextPhase, start, accepted, owes] at order
    simp [boundaryMessage] at boundary

theorem Step.sendFlight_eoed_owed {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} (client : cfg.side = .client)
    (start : c.phase = .clientStart) (accepted : c.earlyAccepted = true)
    (owes : c.clientFinished = false)
    (step : Step w k cfg c (.sendFlight messages) d effects) : d.clientFinished = false := by
  cases step with
  | invalidSelectedBinderFlight => simp_all
  | sendFlight =>
    have flight := ‹LocalFlight _ _ _ _ _ _ _›
    have emit := ‹Emit _ _ _ _›
    have owed := flight.eoed_owed client start accepted owes
    rw [emit.clientFinished]
    exact owed

theorem recordTraffic_handshake (cfg : Config) (c : State) :
    recordTraffic cfg c 22 = writeTraffic cfg c := by
  simp [recordTraffic]

/-- A handshake record goes out in plaintext or under a key with room for
one more record (sections 5.1 and 5.5). -/
theorem SendRecord.handshake_room {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes wire : Bytes} (send : SendRecord w k cfg c 22 bytes d wire) :
    (writeTraffic cfg c).epoch = .plaintext ∨
      ∃ info, k.suite (trafficSuite c (writeTraffic cfg c)) = some info ∧
        (writeTraffic cfg c).sequence < info.recordLimit := by
  rw [← recordTraffic_handshake]
  cases send with
  | plain => exact Or.inl (by assumption)
  | encrypted _ info _ suite _ _ _ room =>
    exact Or.inr ⟨info, suite, by rw [recordReserve_handshake] at room; omega⟩

theorem SendChunks.handshake_room {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes : Bytes} {effects : List Effect} (chunks : SendChunks w k cfg c bytes d effects)
    (nonempty : bytes ≠ []) :
    (writeTraffic cfg c).epoch = .plaintext ∨
      ∃ info, k.suite (trafficSuite c (writeTraffic cfg c)) = some info ∧
        (writeTraffic cfg c).sequence < info.recordLimit := by
  cases chunks with
  | done => exact absurd rfl nonempty
  | more =>
    rename_i record _
    exact record.handshake_room

theorem LocalFlight.ne_nil {w : Codec} {k : Crypto} {cfg : Config} {c planned : State}
    {messages : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c messages planned effects) : messages ≠ [] := by
  cases flight <;> simp

theorem flatMap_encode_ne_nil (w : Codec) {messages : List Body} (nonempty : messages ≠ []) :
    messages.flatMap w.encode ≠ [] := by
  cases messages with
  | nil => exact absurd rfl nonempty
  | cons m rest =>
    intro h
    have := congrArg List.length h
    rw [List.flatMap_cons, List.length_append, Codec.encode_length] at this
    simp at this

/-- Sections 5.1 and 5.5: when a client's write key is protected and spent,
no flight has a record, so no flight is sent. -/
theorem Step.sendFlight_exhausted {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} (client : cfg.side = .client)
    (keyed : (writeTraffic cfg c).epoch ≠ .plaintext)
    (spent : ∀ info, k.suite (trafficSuite c (writeTraffic cfg c)) = some info →
      info.recordLimit ≤ (writeTraffic cfg c).sequence)
    (step : Step w k cfg c (.sendFlight messages) d effects) : False := by
  cases step with
  | invalidSelectedBinderFlight => simp_all
  | sendFlight =>
    have flight := ‹LocalFlight _ _ _ _ _ _ _›
    have chunks := ‹SendChunks _ _ _ _ _ _ _›
    rcases chunks.handshake_room (flatMap_encode_ne_nil w flight.ne_nil) with
      plain | ⟨info, suite, room⟩
    · exact keyed plain
    · exact absurd (spent info suite) (by omega)


/-! ## The held send on a real run -/

namespace HandshakeExample

noncomputable section

/-- The client's empty Certificate alone, in one record under its handshake
key. -/
def heldWire : Bytes :=
  recordBytes ⟨23, 0x0303, inner 22 (encode (.certificate mainCertificate)) 0⟩

def heldEffects : List Effect :=
  [.wire heldWire] ++ compatibilityEffects postCodec postConfig mFinished
      [.certificate mainCertificate] ++
    messageEffects postCodec crypto postConfig mFinished .client (.certificate mainCertificate)

/-- After the Certificate, with all its effects held for `.flush`. -/
def mHeld : State :=
  { commitMessage postCodec crypto postConfig (bumpWrite postConfig mFinished 22) .client
      (.certificate mainCertificate) .clientFinished with outgoing := heldEffects }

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

/-- Sections 4.4.2 and 5.1: the client sends its empty Certificate and holds
every effect of the send. -/
theorem heldStep :
    Step postCodec crypto postConfig mFinished (.send (.certificate mainCertificate)) mHeld [] := by
  have record : SendRecord postCodec crypto postConfig mFinished 22
      (encode (.certificate mainCertificate)) (bumpWrite postConfig mFinished 22) heldWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk]
  have chunk : SendChunks postCodec crypto postConfig mFinished
      (postCodec.encode (.certificate mainCertificate))
      (bumpWrite postConfig mFinished 22) [.wire heldWire] := by
    simpa only [List.append_nil, encode_eq] using
      SendChunks.more mFinished _ _ (encode (.certificate mainCertificate)) [] heldWire []
        (by decide +kernel) record (SendChunks.done _)
  exact Step.send mFinished _ (.certificate mainCertificate) .clientFinished [.wire heldWire]
    (by simp) (by simp) (by simp) (by simp +decide) (by simp +decide) (by simp +decide)
    (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateG, Tls.listVec,
      Tls.Bound.Holds, Tls.vec, Tls.be])
    chunk chunk.one_record (by simp) mHeld [] (Emit.held _ [] heldEffects (by simp [heldEffects]))

theorem mainEffects_fit : ∀ i < 8, (mainAuthRun.effects i).length ≤ postConfig.outputLimit := by
  intro i lt
  match i, lt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp [mainAuthRun, mainEffects, mRecvEffects, postEffects]

theorem mFinished_reachable : Reachable postCodec crypto postConfig ⟨mFinished, []⟩ :=
  Run.reachable_of_fits mainAuthRun 8 mainEffects_fit

theorem mHeld_reachable : Reachable postCodec crypto postConfig ⟨mHeld, []⟩ := by
  have t := Transition.input mFinished mHeld [] [] _ heldStep (by simp)
  have same : (if mHeld.failed && !mFinished.failed then ([] : List Effect) else [] ++ []) = [] := by
    split <;> rfl
  rw [same] at t
  exact Reachable.step mFinished_reachable t

/-- The planned statement of tls.md (correction 2), for one configuration. -/
def ClientFlightEnabled (w : Codec) (k : Crypto) (cfg : Config) : Prop :=
  ∀ e, Reachable w k cfg e → cfg.side = .client →
    (e.connection.serverFinished = true ∧ e.connection.clientFinished = false) →
    e.connection.failed = false →
    (e.connection.writeClosed = false ∧ e.connection.writeCanceled = false) →
    e.output.length + (cfg.ticketLimit + 6) ≤ cfg.outputLimit →
    ∃ messages e', messages ≠ [] ∧
      Transition w k cfg e (.input (.sendFlight messages)) .silent e' ∧
      e'.connection.failed = false ∧ e'.connection.clientFinished = true

/-- `client_flight_enabled` as planned is false: `mHeld` meets every
hypothesis, and its held Certificate records keep any flight out. -/
theorem client_flight_enabled_false : ¬ ClientFlightEnabled postCodec crypto postConfig := by
  intro enabled
  obtain ⟨messages, e', _, t, _⟩ := enabled ⟨mHeld, []⟩ mHeld_reachable rfl
    (by simp [mHeld, bumpWrite]) (by simp [mHeld, bumpWrite]) (by simp [mHeld, bumpWrite]) (by simp)
  have idle := t.sendFlight_idle rfl
  simp [mHeld, heldEffects] at idle

#print axioms client_flight_enabled_false
#print axioms Step.sendFlight_eoed_owed
#print axioms Step.sendFlight_exhausted

end

end HandshakeExample

end TlsEngine
