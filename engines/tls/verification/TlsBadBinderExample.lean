import TlsServerHelloExample
import TlsPskRetryExample

/-! # A server run whose selected binder fails

The hypotheses of `LabeledRun.badBinderReplyOk` are met by a concrete engine
run: a server configured with one external PSK accepts a ClientHello that
offers it with a binder that does not validate, and is asked to answer with
a ServerHello selecting that PSK. The step aborts with decrypt_error, a
reply `Tls.ServerReplyOk` allows (RFC 8446 sections 4.2.11 and 4.2.11.2).
The run's state after the ClientHello also meets the hypotheses of
`answerPolicy_pskTicket`.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- The offered PSK with a binder that does not validate: under the
example's crypto services the binder is 32 zero octets, and this one is 32
octets of one. -/
def badOffered : Tls.OfferedPsks := ⟨[⟨[1], 0⟩], [List.replicate 32 1]⟩

/-- `badOffered` on the wire (RFC 8446 section 4.2.11). -/
def badOfferedBytes : Bytes :=
  [0, 7, 0, 1, 1, 0, 0, 0, 0, 0, 33, 32] ++ List.replicate 32 1

/-- A ClientHello offering the external PSK with psk_ke and a bad binder. -/
def badHello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some [
    ⟨43, [2, 3, 4]⟩, ⟨45, [1, 0]⟩, ⟨41, badOfferedBytes⟩]⟩

/-- A ServerHello selecting the offered PSK, with psk_ke. -/
def pskReply : ServerHello :=
  ⟨0x0303, List.replicate 32 0, [], 0x1301, 0, some [⟨43, [3, 4]⟩, ⟨41, [0, 0]⟩]⟩

/-- The PSK example's extension decoder, also decoding the bad offer and a
ServerHello's selected identity. -/
def badExtension (place : Place) (kind : UInt16) (bytes : Bytes) : Option ExtValue :=
  match place, kind with
  | .ch, 41 => if bytes = badOfferedBytes then some (.offeredPsks badOffered)
      else pskExtension place kind bytes
  | .sh, 41 => if bytes = [0, 0] then some (.selectedPsk 0) else none
  | _, _ => pskExtension place kind bytes

/-- The retry example's message decoder, also decoding `badHello`. -/
def badMessage (bytes : Bytes) : Decode :=
  if bytes = encode (.clientHello badHello) then .message (.clientHello badHello) []
  else retryMessage bytes

def badCodec : Codec := { pskCodec with decode := badMessage, extension := badExtension }

theorem badOfferedParses : Tls.offeredPsksG.Parses badOfferedBytes badOffered := by
  simp +decide [Tls.offeredPsksG, Tls.identitiesG, Tls.bindersG, Tls.pskIdentityG, Tls.listVec,
    Tls.opaqueVec, Tls.vec, Tls.Grammar.Parses, Tls.Bound.Holds, Tls.u32, Tls.be, badOffered]

theorem selectedParses : Tls.preSharedKeySH.Parses [0, 0] 0 := by
  simp +decide [Tls.preSharedKeySH, Tls.Grammar.Parses, Tls.u16G]

theorem badExtension_cases {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : badExtension p t b = some v) :
    (p = .ch ∧ t = 41 ∧ b = badOfferedBytes ∧ v = .offeredPsks badOffered) ∨
    (p = .sh ∧ t = 41 ∧ b = [0, 0] ∧ v = .selectedPsk 0) ∨
    pskExtension p t b = some v := by
  unfold badExtension at h
  split at h
  · split at h
    · cases h; exact Or.inl ⟨rfl, rfl, by assumption, rfl⟩
    · exact Or.inr (Or.inr h)
  · split at h
    · cases h; exact Or.inr (Or.inl ⟨rfl, rfl, by assumption, rfl⟩)
    · cases h
  · exact Or.inr (Or.inr h)

theorem badExtension_old {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : pskExtension p t b = some v) (fresh : ¬ (p = .ch ∧ t = 41 ∧ b = badOfferedBytes))
    (sh : ¬ (p = .sh ∧ t = 41)) : badExtension p t b = some v := by
  unfold badExtension
  split
  · split
    · exact absurd ⟨rfl, rfl, by assumption⟩ fresh
    · exact h
  · exact absurd ⟨rfl, rfl⟩ sh
  · exact h

theorem badCodec_extensions : CodecExtensions badCodec := by
  have old := pskCodec_extensions
  constructor
  · intro p t b v inter dec
    rcases badExtension_cases dec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h
    · exact ⟨rfl, rfl, badOfferedParses⟩
    · exact ⟨rfl, rfl, selectedParses⟩
    · exact old.sound p t b v inter h
  · intro p t b v inter dec
    rcases badExtension_cases dec with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | h
    · rfl
    · rfl
    · have ctx := old.context p t b v inter h
      refine badExtension_old ctx ?_ ?_
      · rintro ⟨hp, rfl, rfl⟩
        rcases pskExtension_cases h with ⟨_, _, hb, _⟩ | ⟨_, ht, _⟩ | h'
        · simp +decide at hb
        · cases ht
        · simp +decide [retryExtension, extension] at h'
      · rintro ⟨hp, rfl⟩
        rcases pskExtension_cases ctx with ⟨hp', _⟩ | ⟨hp', _⟩ | h'
        · rw [hp] at hp'; cases hp'
        · rw [hp] at hp'; cases hp'
        · rw [hp] at h'; simp [retryExtension, extension] at h'

theorem badHello_encodable : badCodec.encodable (.clientHello badHello) := by
  dsimp only [Codec.encodable, Tls.Body.syn, Tls.clientHelloG, Tls.extsG,
    Tls.listVec, Tls.extensionG, Tls.Bound.Holds]
  simp +decide [badHello, badOfferedBytes]

theorem badFraming : CodecFraming badCodec := by
  have old := retryFraming
  refine ⟨fun bytes m rest decoded => ?_, fun frame len => ?_⟩
  · simp only [badCodec, badMessage] at decoded
    split_ifs at decoded with h
    · injection decoded with hm hr
      subst hm hr
      exact ⟨by simp only [List.append_nil]; exact h, badHello_encodable⟩
    · exact old.1 bytes m rest decoded
  · simp only [badCodec, badMessage]
    split_ifs
    · simp
    · exact old.2 frame len

theorem badSupported : Supported badCodec crypto pskConfig := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, _, a19,
    a20, a21, _, a23⟩ := pskSupported
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    badFraming, a19, a20, ⟨a21.1, a21.2, a21.3, a21.4, a21.5, a21.6, a21.7⟩, badCodec_extensions, a23⟩

/-! ## The run -/

def badRecord : TLSPlaintext := ⟨22, 0x0301, encode (.clientHello badHello)⟩

def badStart : State := { nowMs := pskConfig.startTimeMs }

/-- The server after accepting `badHello`. -/
def badHeard : State :=
  { commitMessage badCodec crypto pskConfig badStart .client (.clientHello badHello)
      .answerHello with incomingFragment := [] }

/-- The alert record the abort sends: decrypt_error (RFC 8446 section 6.2). -/
def alertWire : Bytes := recordBytes ⟨21, 0x0303, Tls.alertG.enc ⟨2, 51⟩⟩

def badStates : Nat → State
  | 0 => badStart | 1 => badHeard | _ => erase badHeard

def badInputs : Nat → Input
  | 0 => .record (recordBytes badRecord)
  | 1 => .send (.serverHello pskReply)
  | _ => .record []

def badEffects : Nat → List Effect
  | 0 => messageEffects badCodec crypto pskConfig badStart .client (.clientHello badHello) ++ []
  | 1 => [.wire alertWire, .log 51, .failed 51, .closeWrite]
  | _ => []

attribute [local simp] badCodec badExtension badMessage pskCodec pskExtension pskConfig
  externalPsk crypto info Tls.ClientHello.exts Tls.ServerHello.exts retryCodec retryExtension
  extension findExt Has ExtIs helloOf modes Tls.HashAlg.length Tls.suiteHash

@[local simp] theorem encode_bad (w : Codec) (m : Body) : w.encode m = encode m := rfl

/-- What the server holds after accepting `badHello`. -/
theorem badHeard_fields :
    badHeard.failed = false ∧ badHeard.writeClosed = false ∧ badHeard.writeCanceled = false ∧
    badHeard.phase = .answerHello ∧ badHeard.hello = some badHello ∧
    badHeard.firstHello = some badHello ∧ badHeard.retry = none ∧ badHeard.localShares = [] ∧
    badHeard.write.epoch = .plaintext := by
  simp +decide [badHeard, badStart, commitMessage, applyMessage, installEarly, earlyPsk,
    selectedIdentity, append, badHello, badOfferedBytes, badOffered]

/-- Nothing the server sealed is held when it refuses the binder. -/
theorem badHeard_outgoing : badHeard.outgoing = [] := by
  simp +decide [badHeard, badStart, commitMessage, applyMessage, installEarly, earlyPsk,
    selectedIdentity, append, badHello, badOfferedBytes, badOffered]

theorem badDecoded :
    badCodec.decode (encode (.clientHello badHello)) = .message (.clientHello badHello) [] := by
  simp

theorem badWhole : Frame (encode (.clientHello badHello)) (encode (.clientHello badHello)) [] := by
  have valid := (badFraming.1 _ _ [] badDecoded).2
  exact ⟨by simp, by simpa using frameLength_encode badCodec _ valid.2 []⟩

theorem offeredDecodes : badExtension .ch 41 badOfferedBytes = some (.offeredPsks badOffered) := by
  simp [badExtension]

/-- The server's receive checks of `badHello` (RFC 8446 sections 4.1.2 and
4.2) pass: its binder is checked only when the server selects the PSK. -/
theorem badHelloChecks :
    Good (handshakeChecks badCodec crypto pskConfig badStart Side.client (.clientHello badHello)) := by
  simp only [handshakeChecks, messageChecks, helloChecks, extChecks]
  simp only [goodCons, List.cons_append, List.nil_append, List.append_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [nextPhase, badStart]
  · decide
  · simp +decide
  · simp [badHello, interpreted, badOfferedBytes]
  · simp [badHello]
  · simp [badHello]
  · exact ⟨[0x0304], ⟨[2, 3, 4], by simp [badHello], rfl⟩, by simp⟩
  · rfl
  · simp [badHello]
  · simp [badHello]
  · simp [badHello]
  · simp [badHello]
  · intro o ho
    obtain ⟨d, f, dec⟩ := ho
    simp [badHello] at f
    subst f
    change badExtension .ch 41 badOfferedBytes = _ at dec
    rw [offeredDecodes] at dec
    cases dec
    rfl
  · refine ⟨by simp [badHello], ?_, by simp [badStart, goodNil, goodCons, quicChecks, serverConfig, config]⟩
    intro ns h
    obtain ⟨d, f, _⟩ := h
    simp [badHello] at f

theorem badReceiveStep :
    Step badCodec crypto pskConfig badStart (badInputs 0) badHeard (badEffects 0) := by
  have accept := ReceiveHandshake.accept (w := badCodec) (k := crypto) (cfg := pskConfig)
    badStart (.clientHello badHello) [] .answerHello
    (by simp [serverConfig, badStart, nextPhase, Side.peer])
    (by simpa [serverConfig, Side.peer] using badHelloChecks)
    (by simp)
  have consume := Consume.message badStart _ _ (encode (.clientHello badHello))
    (encode (.clientHello badHello)) [] (.clientHello badHello) _ [] 0
    badWhole badDecoded accept (Consume.empty _)
  have deliver := Deliver.handshake (w := badCodec) (k := crypto) (cfg := pskConfig)
    badStart _ (encode (.clientHello badHello)) _ _ (by rfl)
    (by simp [contentChecks, encode, Tls.handshakeG, Tls.u8, goodCons, goodNil, badStart]) consume
  have record := ReceiveRecord.plain (w := badCodec) (k := crypto) (cfg := pskConfig)
    badStart _ badRecord _ (by decide +kernel)
    (by simp +decide [recordChecks, goodCons, goodNil])
    (by rfl) (by simpa [badRecord] using deliver)
  exact Step.receive badStart _ (recordBytes badRecord) badRecord _
    (by rfl) (by rfl) (by simp [ReadsRecords, OwesFlight, serverConfig, badStart]) (by decide +kernel) record

theorem badHelloOf : helloOf badHeard = badHello := by
  simp [badHeard_fields.2.2.2.2.1]

/-- RFC 8446 section 4.2.11.2: the bad binder does not validate. -/
theorem binderFails :
    ¬ SelectedBinder badCodec crypto pskConfig badHeard.nowMs badHeard (helloOf badHeard) pskReply := by
  intro sb
  obtain ⟨o, identity, p, eo, hid, byId, _, hb⟩ :=
    sb 0 (by simp +decide)
  rw [badHelloOf] at eo hb
  have same : o = badOffered :=
    extIs_unique eo ⟨badOfferedBytes, by simp [badHello], offeredDecodes⟩
  subst same
  simp [badOffered] at hid
  subst hid
  simp [pskByIdentity] at byId
  subst byId
  simp +decide at hb

theorem pskReplyNotRetry : pskReply.random ≠ badCodec.retryRandom := by
  simp +decide

theorem badServerChecks : Good (commonHelloChecks badCodec crypto badHeard pskReply ++
      ServerChecks badCodec crypto pskConfig badHeard pskReply) := by
  obtain ⟨_, _, _, _, _, _, retry, shares, _⟩ := badHeard_fields
  simp only [commonHelloChecks, ServerChecks, extChecks, badHelloOf, retry, shares,
    List.cons_append, List.nil_append, goodCons, goodNil, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · simp [pskReply, badHello]
  · rfl
  · simp [pskReply]
  · simp [pskReply]
  · simp [pskReply]
  · exact ⟨[3, 4], by simp [pskReply], rfl⟩
  · simp [pskReply, Tls.Suite.aes128GcmSha256]
  · decide
  · simp +decide
  · simp [pskReply, interpreted]
  · simp [pskReply, badHello, Responses, extTypes]
  · simp [pskReply]
  · simp [pskReply]
  · intro old h; cases h
  · intro entry h
    simp [selectedShare, pskReply] at h
  · intro i h
    simp [selectedIndex, pskReply] at h
    subst h
    refine ⟨externalPsk, ⟨[1], 0⟩, ?_, ?_, ?_⟩
    · simp [selectedIdentity, badHello]
      rfl
    · simp [pskByIdentity]
    · simp [pskReply, Tls.Suite.aes128GcmSha256]
  · intro _
    simp [pskReply, badHello, modes]
    exact ⟨[0], rfl, List.mem_singleton_self _⟩
  · intro entry h
    simp [selectedShare, pskReply] at h

theorem badSenderChecks : SenderChecks badCodec crypto pskConfig badHeard.nowMs badHeard .server
    (.serverHello pskReply) := by
  simp only [SenderChecks, SentServerHello, badHelloOf, pskReplyNotRetry, ↓reduceIte]
  refine ⟨⟨rfl, by simp [pskReply, serverConfig, config], ⟨by simp [pskReply], ?_, ?_, ?_⟩, ?_⟩,
    fun h => absurd (by simp [serverConfig, config]) h⟩
  · intro entry h
    simp [selectedShare, pskReply] at h
  · intro p h
    simp [selectedPsk, selectedIndex, selectedIdentity, pskReply, badHello, pskByIdentity,
      badOffered] at h
    subst h
    exact Or.inl rfl
  · intro h
    simp [selectedPsk, selectedIndex, selectedIdentity, pskReply, badHello, pskByIdentity,
      badOffered] at h
  · intro e he
    simp [pskReply] at he
    rcases he with rfl | rfl
    · exact ⟨Or.inl rfl, serverReply_bodies.1⟩
    · refine ⟨Or.inr (Or.inr rfl), ?_⟩
      unfold Tls.ExtBodyValid
      repeat (first | exact Or.inl ⟨rfl, rfl, 0, selectedParses⟩ | apply Or.inr)

theorem badAbortStep :
    Step badCodec crypto pskConfig badHeard (badInputs 1) (erase badHeard) (badEffects 1) := by
  obtain ⟨failed, closed, _, phase, _, _, _, _, epoch⟩ := badHeard_fields
  have abort : Abort badCodec crypto pskConfig badHeard 51 (erase badHeard) (badEffects 1) :=
    Abort.alert badHeard { badHeard with outgoing := [] } 51 alertWire closed
      (by simp [badHeard_outgoing])
      (SendRecord.plain (w := badCodec) (k := crypto) (cfg := pskConfig)
        { badHeard with outgoing := [] } 21 (Tls.alertG.enc ⟨2, 51⟩) 0x0303
        (by rw [recordTraffic_alert_server _ (by simp [serverConfig])]; exact epoch) (by decide) (by decide) (Or.inl rfl)
        (by simp +decide [SendContentOk]))
  exact Step.invalidSelectedBinder badHeard (erase badHeard) pskReply (badEffects 1)
    failed closed (by simp [serverConfig]) phase pskReplyNotRetry
    (by simp +decide) badServerChecks badSenderChecks binderFails abort

/-- Review finding S4 (RFC 8446 section 4.2.11): asked to send the same
ServerHello as a flight of one, the server takes the same fatal step, to
the same erased state with the same effects as the direct send, and every
step it can take on that request is that decrypt_error abort. -/
theorem badFlightAbortStep :
    Step badCodec crypto pskConfig badHeard (.sendFlight [.serverHello pskReply]) (erase badHeard)
        (badEffects 1) ∧
      ∀ d effects, Step badCodec crypto pskConfig badHeard (.sendFlight [.serverHello pskReply])
        d effects → Abort badCodec crypto pskConfig badHeard 51 d effects := by
  obtain ⟨failed, closed, _, phase, _, _, _, _, epoch⟩ := badHeard_fields
  have abort : Abort badCodec crypto pskConfig badHeard 51 (erase badHeard) (badEffects 1) :=
    Abort.alert badHeard { badHeard with outgoing := [] } 51 alertWire closed
      (by simp [badHeard_outgoing])
      (SendRecord.plain (w := badCodec) (k := crypto) (cfg := pskConfig)
        { badHeard with outgoing := [] } 21 (Tls.alertG.enc ⟨2, 51⟩) 0x0303
        (by rw [recordTraffic_alert_server _ (by simp [serverConfig])]; exact epoch) (by decide) (by decide) (Or.inl rfl)
        (by simp +decide [SendContentOk]))
  refine ⟨Step.invalidSelectedBinderFlight badHeard (erase badHeard) pskReply (badEffects 1)
    failed closed (by simp [serverConfig]) phase pskReplyNotRetry
    (by simp +decide) badServerChecks badSenderChecks binderFails abort, fun d effects step => ?_⟩
  exact (step.badBinder (Or.inr rfl) pskReplyNotRetry binderFails).2.2.2.2.2

#print axioms badFlightAbortStep

/-- The failed server ignores every later record. -/
theorem erasedFailed : (erase badHeard).failed = true := rfl

/-- RFC 8446 sections 4.2.11 and 4.2.11.2: a server configured with one
external PSK accepts a ClientHello whose binder for it does not validate,
is asked to select that PSK, and aborts with decrypt_error; the records
after it are ignored. -/
def binderRun : Run badCodec crypto pskConfig where
  states := badStates
  inputs := badInputs
  effects := badEffects
  supported := badSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact badReceiveStep
    | 1 => exact badAbortStep
    | n + 2 => exact Step.ignored (erase badHeard) [] (Or.inl erasedFailed)

#print axioms binderRun

/-- The hypotheses of `LabeledRun.badBinderReplyOk` are met: in a labeling
of the run, step 1 is asked to send a ServerHello selecting a PSK whose
binder fails; it aborts with decrypt_error, a reply `Tls.ServerReplyOk`
allows under the engine's server policy. -/
theorem binderRun_badBinderReplyOk :
    ∃ r : LabeledRun badCodec crypto pskConfig,
      r.toRun = binderRun ∧ r.inputs 1 = .send (.serverHello pskReply) ∧
      Abort badCodec crypto pskConfig (r.states 1) 51 (r.states 2) (r.effects 1) ∧
      ∃ ch, (Tls.historyClientHellos (hist (r.trace 1))).getLast? = some ch ∧
        Tls.ServerReplyOk (answerPolicy badCodec crypto pskConfig badSupported.records
          (r.states 1) (selectedIndex badCodec pskReply))
          (Tls.historyRetry (hist (r.trace 1))) ch (.abort 51) := by
  obtain ⟨r, hr⟩ := binderRun.labeled
  have limits : PskLimits pskConfig := fun p m => by
    simp at m
    subst m
    simp
  have input : r.inputs 1 = .send (.serverHello pskReply) := congrArg (fun x => x.inputs 1) hr
  have state : r.states 1 = badHeard := congrArg (fun x => x.states 1) hr
  have bad := binderFails
  rw [← state] at bad
  exact ⟨r, hr, input, r.badBinderReplyOk limits (Or.inl input) (by simp +decide) bad⟩

#print axioms binderRun_badBinderReplyOk

/-- The hypotheses of `answerPolicy_pskTicket` are met in the run's state
after the ClientHello: the offer's identity at index 0, an external PSK,
has no stored ticket, and the policy holds none for it. -/
theorem binderRun_pskTicket :
    (answerPolicy badCodec crypto pskConfig badSupported.records (binderRun.states 1) none).pskTicket 0 =
      (ticketStore pskConfig [1]).map (fun stored =>
        (stored.1, (answerPolicy badCodec crypto pskConfig badSupported.records (binderRun.states 1)
          none).answeredAt - stored.2)) := by
  have eo : ExtIs badCodec (helloOf (binderRun.states 1)).exts 41 (.offeredPsks badOffered) := by
    show ExtIs badCodec (helloOf badHeard).exts 41 (.offeredPsks badOffered)
    rw [badHelloOf]
    simp +decide
  exact answerPolicy_pskTicket (identity := ⟨[1], 0⟩) eo rfl

#print axioms binderRun_pskTicket

end

end HandshakeExample

end TlsEngine
