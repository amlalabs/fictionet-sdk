import TlsEarlyRunExample

/-! # The refusal on `earlyRun`

RFC 8446 section 4.2.10: "If the server fails to decrypt a 0-RTT record
following an accepted "early_data" extension, it MUST terminate the
connection with a "bad_record_mac" alert as per Section 5.2." Appendix
A.2: the server reads under the early key until it receives
EndOfEarlyData. At `earlyRun.states 4` (early data accepted, EndOfEarlyData
not yet read) a client alert protected under the client handshake traffic
key at sequence 0 does not open under the early key, so every step on it
is `Abort … 20`: the state is `erase` and the effects are a bad_record_mac
alert record, `.log 20`, `.failed 20` and `.closeWrite`. Shown for
user_canceled (⟨1, 90⟩) and handshake_failure (⟨2, 40⟩), and the step
exists. Fable's tls-a1-alerts-tick decision, witness 2. -/

namespace TlsEngine

namespace HandshakeExample

noncomputable section


/-- Under `keyedCrypto` every hash and HMAC is zeros, so a derived secret
is its HkdfLabel XOR the secret, whatever the transcript. -/
theorem keyed_derive (h : Tls.HashAlg) (secret : Bytes) (label : String) (transcript : Bytes) :
    derive earlyCodec keyedCrypto h secret label transcript =
      xorPad secret (HkdfLabelEncoding (text "tls13 " ++ text label) (List.replicate h.length 0)
        h.length) h.length := rfl

theorem keyed_extract (h : Tls.HashAlg) (salt ikm : Bytes) :
    extract keyedCrypto h salt ikm = List.replicate h.length 0 := rfl

/-- The client early traffic secret (RFC 8446 section 7.1). -/
def earlySecretValue : Bytes :=
  xorPad (List.replicate 32 0)
    (HkdfLabelEncoding (text "tls13 " ++ text "c e traffic") (List.replicate 32 0) 32) 32

/-- The client handshake traffic secret. -/
def handshakeSecretValue : Bytes :=
  xorPad (List.replicate 32 0)
    (HkdfLabelEncoding (text "tls13 " ++ text "c hs traffic") (List.replicate 32 0) 32) 32

theorem eHeard_earlyRead : eHeard.earlyRead = some ⟨.early, earlySecretValue, 0⟩ := by
  have known : earlyPsk earlyCodec earlyConfig zeroRttHello = some earlyPskEntry := by
    decide
  have has : Has zeroRttHello.exts 42 := by
    simp [Has, findExt, zeroRttHello, Tls.ClientHello.exts]
  simp only [eHeard, commitMessage, applyMessage, serverStart, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, installEarly, known]
  simp [has, append, earlyConfig, pskConfig, serverConfig, keyed_derive, keyed_extract, earlyPskEntry,
    externalPsk, earlySecretValue, Tls.HashAlg.length]

theorem pskReply_not_retry : pskReply.random ≠ earlyCodec.retryRandom := by decide

theorem eAnswered_keys : eAnswered.earlyRead = eHeard.earlyRead ∧
    eAnswered.read = ⟨.handshake, handshakeSecretValue, 0⟩ := by
  have suite : keyedCrypto.suite pskReply.cipherSuite = some (keyedInfo .sha256) := rfl
  have phase := eHeardIs.2.2.2.1
  simp only [eAnswered, commitMessage, applyMessage, pskReply_not_retry, ↓reduceIte,
    installHandshake, suite]
  simp [append, phase, earlyConfig, pskConfig, serverConfig, keyed_derive, keyed_extract,
    keyedInfo, info, handshakeSecretValue, Tls.HashAlg.length]

theorem eFinished_keys : eFinished.earlyRead = some ⟨.early, earlySecretValue, 0⟩ ∧
    eFinished.read = ⟨.handshake, handshakeSecretValue, 0⟩ := by
  have has : Has acceptingExtensions 42 := by simp [Has, findExt, acceptingExtensions]
  have ⟨early, read⟩ := eAnswered_keys
  have phase := eAnsweredIs.2.2.2.1
  simp [eFinished, eExtended, commitMessage, applyMessage, installApplication, setTraffic,
    bumpWrite, append, has, early, read, phase,
    eHeard_earlyRead, earlyConfig, pskConfig, serverConfig]

theorem keyed_expandLabel (h : Tls.HashAlg) (secret label context : Bytes) (length : Nat) :
    expandLabel earlyCodec keyedCrypto h secret label context length =
      xorPad secret (HkdfLabelEncoding (text "tls13 " ++ label) context length) length := rfl

theorem eFinished_readTraffic :
    readTraffic earlyConfig eFinished = ⟨.early, earlySecretValue, 0⟩ := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, accepted, ended, _⟩ := eFinishedIs
  simp [readTraffic, accepted, ended, eFinished_keys.1, earlyConfig, pskConfig, serverConfig]

/-- The client handshake traffic key and nonce at sequence 0 give another
tag than the client early traffic key and nonce at sequence 0. -/
theorem refusal_tags :
    tag (keyBytes earlyCodec keyedCrypto eFinished eFinished.read earlyInfo)
        (nonce earlyCodec keyedCrypto eFinished eFinished.read earlyInfo) ≠
      tag (keyBytes earlyCodec keyedCrypto eFinished (readTraffic earlyConfig eFinished) earlyInfo)
        (nonce earlyCodec keyedCrypto eFinished (readTraffic earlyConfig eFinished) earlyInfo) := by
  rw [eFinished_keys.2, eFinished_readTraffic]
  simp only [keyBytes, nonce, keyed_expandLabel]
  decide +kernel

/-- A record of type `kind` with `content`, protected under the client
handshake traffic key at sequence 0, as the server at `eFinished` would
read it after EndOfEarlyData. -/
def handshakeKeyed (kind : UInt8) (content : Bytes) : TLSPlaintext :=
  sealedUnder eFinished eFinished.read kind content

/-- RFC 8446 section 4.2.10 and Appendix A.2: at `eFinished` every step on
a record protected under the client handshake traffic key is `Abort … 20`:
the state is `erase eFinished` and the effects are a bad_record_mac alert
record, then `.log 20`, `.failed 20`, `.closeWrite`. -/
theorem handshakeKeyed_refused {kind : UInt8} {content : Bytes}
    (short : (inner kind content 0).length + tagLength ≤ 16640) {d : State} {effects : List Effect}
    (step : Step earlyCodec keyedCrypto earlyConfig eFinished
      (.record (recordBytes (handshakeKeyed kind content))) d effects) :
    d = erase eFinished ∧ ∃ wire, effects = [.wire wire, .log 20, .failed 20, .closeWrite] := by
  obtain ⟨failed, closed, _, _, writeClosed, suite, _, _, _, _, _, accepted, ended, _⟩ :=
    eFinishedIs
  have fragment : (handshakeKeyed kind content).fragment.length ≤ 16640 := by
    simpa [handshakeKeyed, sealedUnder, keyedSeal_length] using short
  have decoded := decodeRecord_complete _ fragment
  have traffic := eFinished_readTraffic
  cases step with
  | receive _ _ _ r _ _ _ dec record =>
    rw [show recordBytes (handshakeKeyed kind content) =
      Tls.tlsPlaintextG.enc (handshakeKeyed kind content) from rfl, decoded] at dec
    cases dec
    have abort := ReceiveRecord.early_bad_mac (info := earlyInfo) accepted
      (by simp only [goodNil, goodCons, recordChecks, traffic]
          simpa [handshakeKeyed, sealedUnder] using fragment)
      rfl (by simp only [keyedCrypto, suite]; rfl) (by rw [traffic]; simp) (by rw [traffic]; simp)
      (keyedOpen_other _ refusal_tags) record
    cases abort with
    | alert => exact ⟨rfl, _, rfl⟩
    | held => rename_i _ heldWire; simp [eFinished_outgoing] at heldWire
    | closed => rename_i shut; rw [writeClosed] at shut; cases shut
    | exhausted =>
      rename_i _ spent
      have ⟨epoch, sequence⟩ := eFinished_write
      have plain : recordTraffic earlyConfig eFinished 21 = eFinished.write := by
        simp [recordTraffic, earlyConfig, pskConfig, serverConfig]
      rw [plain, sequence] at spent
      rcases spent with spent | spent
      · simp at spent
      · have limit := spent earlyInfo (by
          simp [trafficSuite, epoch, suite, keyedCrypto]; exact ⟨_, rfl, rfl⟩)
        simp [earlyInfo, keyedInfo, info] at limit
  | malformedRecord _ _ _ _ _ _ _ dec _ =>
    rw [show recordBytes (handshakeKeyed kind content) =
      Tls.tlsPlaintextG.enc (handshakeKeyed kind content) from rfl, decoded] at dec
    cases dec
  | ignored =>
    rename_i stopped
    rcases stopped with h | h
    · rw [failed] at h; cases h
    · rw [closed] at h; cases h

/-- The refusal is a step: the server answers with a bad_record_mac alert
under its application key at sequence 0. -/
theorem handshakeKeyed_abort {kind : UInt8} {content : Bytes}
    (short : (inner kind content 0).length + tagLength ≤ 16640) :
    ∃ d effects, Step earlyCodec keyedCrypto earlyConfig eFinished
      (.record (recordBytes (handshakeKeyed kind content))) d effects := by
  obtain ⟨failed, closed, _, _, writeClosed, suite, _, _, _, _, client, accepted, _⟩ :=
    eFinishedIs
  obtain ⟨epoch, sequence⟩ := eFinished_write
  have fragment : (handshakeKeyed kind content).fragment.length ≤ 16640 := by
    simpa [handshakeKeyed, sealedUnder, keyedSeal_length] using short
  have traffic := eFinished_readTraffic
  have plain : recordTraffic earlyConfig { eFinished with outgoing := [] } 21 = eFinished.write := by
    simp [recordTraffic, earlyConfig, pskConfig, serverConfig]
  have send : SendRecord earlyCodec keyedCrypto earlyConfig { eFinished with outgoing := [] } 21
      (Tls.alertG.enc ⟨2, 20⟩)
      (bumpWrite earlyConfig { eFinished with outgoing := [] } 21)
      (earlyCodec.recordBytes ⟨23, 0x0303, keyedCrypto.aeadSeal
        (trafficSuite { eFinished with outgoing := [] } eFinished.write)
        (keyBytes earlyCodec keyedCrypto { eFinished with outgoing := [] } eFinished.write earlyInfo)
        (nonce earlyCodec keyedCrypto { eFinished with outgoing := [] } eFinished.write earlyInfo)
        (earlyCodec.header 23 0x0303 ((inner 21 (Tls.alertG.enc ⟨2, 20⟩) 0).length + tagLength))
        (inner 21 (Tls.alertG.enc ⟨2, 20⟩) 0)⟩) := by
    have sent := SendRecord.encrypted (w := earlyCodec) (k := keyedCrypto) (cfg := earlyConfig)
      { eFinished with outgoing := [] } 21 (Tls.alertG.enc ⟨2, 20⟩) 0 earlyInfo _
      (by rw [plain]; simp [trafficSuite, epoch, suite, keyedCrypto]; exact ⟨_, rfl, rfl⟩)
      (by rw [plain, epoch]; simp) (by decide)
      (by rw [plain, sequence]; decide) (by rw [plain, sequence]; decide)
      (by decide) (by decide) rfl
      (by simp [keyedCrypto, keyedSeal_length, inner, Tls.alertG, tagLength])
      (by simp [SendContentOk, Tls.alertG])
    rw [plain] at sent
    exact sent
  refine ⟨_, _, Step.receive _ _ _ _ _ failed closed
    (by simp [ReadsRecords, OwesFlight, earlyConfig, pskConfig, serverConfig, eFinishedIs.2.2.2.2.2.2.2.1,
      eFinished_outgoing]) (decodeRecord_complete _ fragment)
    (ReceiveRecord.badMac _ _ _ earlyInfo _ ?_ rfl (by simp only [keyedCrypto, suite]; rfl)
      (by rw [traffic]; simp) ?_ (keyedOpen_other _ refusal_tags)
      (Abort.alert _ _ _ _ writeClosed (by simp [eFinished_outgoing]) send))⟩
  · simp only [goodNil, goodCons, recordChecks, traffic]
    simpa [handshakeKeyed, sealedUnder] using fragment
  · intro skip
    have := skip.2.2.1
    rw [accepted] at this
    cases this

/-- Witness 2: at `earlyRun.states 4`, any alert
under the client handshake traffic key ends the connection with
bad_record_mac, and nothing else. -/
theorem earlyRun_refuses_any (level description : UInt8) :
    (∃ d effects, Step earlyCodec keyedCrypto earlyConfig (earlyRun.states 4)
      (.record (recordBytes (handshakeKeyed 21 (Tls.alertG.enc ⟨level, description⟩)))) d effects) ∧
    ∀ d effects, Step earlyCodec keyedCrypto earlyConfig (earlyRun.states 4)
      (.record (recordBytes (handshakeKeyed 21 (Tls.alertG.enc ⟨level, description⟩)))) d effects →
      d = erase eFinished ∧ ∃ wire, effects = [.wire wire, .log 20, .failed 20, .closeWrite] := by
  have short : (inner 21 (Tls.alertG.enc ⟨level, description⟩) 0).length + tagLength ≤ 16640 := by
    simp [inner, Tls.alertG, tagLength]
  exact ⟨handshakeKeyed_abort short, fun _ _ step => handshakeKeyed_refused short step⟩

/-- Fable's two alerts: user_canceled and handshake_failure. -/
theorem earlyRun_refuses :
    (∀ d effects, Step earlyCodec keyedCrypto earlyConfig (earlyRun.states 4)
      (.record (recordBytes (handshakeKeyed 21 (Tls.alertG.enc ⟨1, 90⟩)))) d effects →
      d = erase eFinished ∧ ∃ wire, effects = [.wire wire, .log 20, .failed 20, .closeWrite]) ∧
    (∀ d effects, Step earlyCodec keyedCrypto earlyConfig (earlyRun.states 4)
      (.record (recordBytes (handshakeKeyed 21 (Tls.alertG.enc ⟨2, 40⟩)))) d effects →
      d = erase eFinished ∧ ∃ wire, effects = [.wire wire, .log 20, .failed 20, .closeWrite]) :=
  ⟨(earlyRun_refuses_any 1 90).2, (earlyRun_refuses_any 2 40).2⟩

/-! ## `keyedCrypto` tells keys and sequences apart

RFC 8446 sections 5.2 and 5.3: each direction has its own key, and each
record its own nonce. On the server's real keys after its ServerHello, a
record sealed under one direction's handshake key does not open under the
other's, and a record sealed at sequence 0 does not open at sequence 1. -/

/-- The server handshake traffic secret. -/
def serverHandshakeValue : Bytes :=
  xorPad (List.replicate 32 0)
    (HkdfLabelEncoding (text "tls13 " ++ text "s hs traffic") (List.replicate 32 0) 32) 32

theorem eAnswered_write : eAnswered.write = ⟨.handshake, serverHandshakeValue, 0⟩ := by
  have suite : keyedCrypto.suite pskReply.cipherSuite = some (keyedInfo .sha256) := rfl
  have phase := eHeardIs.2.2.2.1
  simp only [eAnswered, commitMessage, applyMessage, pskReply_not_retry, ↓reduceIte,
    installHandshake, suite]
  simp [append, phase, earlyConfig, pskConfig, serverConfig, keyed_derive, keyed_extract,
    keyedInfo, info, serverHandshakeValue, Tls.HashAlg.length]

theorem directions_separate :
    tag (keyBytes earlyCodec keyedCrypto eAnswered eAnswered.read earlyInfo)
        (nonce earlyCodec keyedCrypto eAnswered eAnswered.read earlyInfo) ≠
      tag (keyBytes earlyCodec keyedCrypto eAnswered eAnswered.write earlyInfo)
        (nonce earlyCodec keyedCrypto eAnswered eAnswered.write earlyInfo) := by
  rw [eAnswered_keys.2, eAnswered_write]
  simp only [keyBytes, nonce, keyed_expandLabel]
  decide +kernel

theorem sequences_separate :
    tag (keyBytes earlyCodec keyedCrypto eAnswered eAnswered.read earlyInfo)
        (nonce earlyCodec keyedCrypto eAnswered eAnswered.read earlyInfo) ≠
      tag (keyBytes earlyCodec keyedCrypto eAnswered (bump eAnswered.read) earlyInfo)
        (nonce earlyCodec keyedCrypto eAnswered (bump eAnswered.read) earlyInfo) := by
  rw [eAnswered_keys.2]
  simp only [bump, keyBytes, nonce, keyed_expandLabel]
  decide +kernel

/-- A client handshake record does not open as a server handshake record,
nor at the next sequence. -/
theorem keyed_separates (plaintext : Bytes) :
    keyedOpen (keyBytes earlyCodec keyedCrypto eAnswered eAnswered.write earlyInfo)
        (nonce earlyCodec keyedCrypto eAnswered eAnswered.write earlyInfo)
        (keyedSeal (keyBytes earlyCodec keyedCrypto eAnswered eAnswered.read earlyInfo)
          (nonce earlyCodec keyedCrypto eAnswered eAnswered.read earlyInfo) plaintext) = none ∧
    keyedOpen (keyBytes earlyCodec keyedCrypto eAnswered (bump eAnswered.read) earlyInfo)
        (nonce earlyCodec keyedCrypto eAnswered (bump eAnswered.read) earlyInfo)
        (keyedSeal (keyBytes earlyCodec keyedCrypto eAnswered eAnswered.read earlyInfo)
          (nonce earlyCodec keyedCrypto eAnswered eAnswered.read earlyInfo) plaintext) = none :=
  ⟨keyedOpen_other _ directions_separate, keyedOpen_other _ sequences_separate⟩

#print axioms keyed_separates
#print axioms refusal_tags
#print axioms handshakeKeyed_refused
#print axioms handshakeKeyed_abort
#print axioms earlyRun_refuses_any
#print axioms earlyRun_refuses

end

end HandshakeExample

end TlsEngine
