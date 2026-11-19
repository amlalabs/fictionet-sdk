import TlsKeyUpdateExample
import TlsAbortOrder
import TlsFlightEnabled

/-! # Decision 12 on a real run: a fatal alert waits for a held KeyUpdate

The review's case on `connected` of `acceptedRun`. The client sends a
KeyUpdate and holds its record for `.flush`. A peer record has no step while
it is held (`kuHeld_no_read`): it stays in the transport. After the flush,
the client reads a handshake message it must refuse with unexpected_message:
an EncryptedExtensions after the handshake, whose first check in
`handshakeChecks` fails (no next phase). This example's codec decodes only
the messages of `acceptedRun`, so a CertificateRequest here would be a
decode_error; the EncryptedExtensions takes the same unexpected_message path
of RFC 8446 section 6.2. The alert record leaves after the KeyUpdate record,
under the new key at sequence 0 (`kuAlert_path`).
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

attribute [local simp] connected afterFinished afterVerify afterCertificate afterExtensions
  afterServerHello afterHello shared start config keyUpdated keyUpdateBumped
  commitMessage applyMessage setTraffic bumpWrite bumpRead bump append

/-- `connected` with its KeyUpdate record held. -/
def kuHeld : State := { keyUpdated with outgoing := keyUpdateEffects }

/-- After the flush. -/
def kuFlushed : State := { kuHeld with outgoing := [] }

/-- The state the alert is sealed from: the read side of the record taken. -/
def kuRead : State := bumpRead config { kuFlushed with earlySkipEnded := true }

set_option linter.unusedSimpArgs false

theorem keyUpdateEffects_eq : keyUpdateEffects = [.wire keyUpdateWire] := by
  simp [keyUpdateEffects, compatibilityEffects, messageEffects]

theorem kuFlushed_facts :
    kuFlushed.failed = false ∧ kuFlushed.readClosed = false ∧ kuFlushed.writeClosed = false ∧
    kuFlushed.readCanceled = false ∧ kuFlushed.incomingFragment = [] ∧
    kuFlushed.phase = .connected ∧ kuFlushed.outgoing = [] ∧
    kuFlushed.serverFinished = true ∧ kuFlushed.clientFinished = true := by
  simp [kuFlushed, kuHeld]

/-- The key KeyUpdate installed: the next application generation, at
sequence 0 (RFC 8446 section 4.6.3). -/
theorem kuFlushed_write :
    kuFlushed.write = ⟨.application true,
      expandLabel codec crypto connected.hash connected.write.secret (text "traffic upd") []
        connected.hash.length, 0⟩ := by
  simp [kuFlushed, kuHeld]

/-- The KeyUpdate is sent and every effect of it held for `.flush`. -/
theorem kuHeldStep :
    Step codec crypto config connected (.send (.keyUpdate 0)) kuHeld [] := by
  have record : SendRecord codec crypto config connected 22 (encode (.keyUpdate 0))
      keyUpdateBumped keyUpdateWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk]
  have chunk : SendChunks codec crypto config connected (encode (.keyUpdate 0))
      keyUpdateBumped [.wire keyUpdateWire] := by
    simpa only [List.append_nil] using
      SendChunks.more connected keyUpdateBumped keyUpdateBumped (encode (.keyUpdate 0)) []
        keyUpdateWire [] (by decide +kernel) record (SendChunks.done keyUpdateBumped)
  exact Step.send connected keyUpdateBumped (.keyUpdate 0) .connected [.wire keyUpdateWire]
    (by rfl) (by rfl) (by rfl) (by rfl)
    (by simp +decide [handshakeChecks, messageChecks, Good])
    (by trivial) (by simp +decide [Codec.encodable, Tls.Body.syn, Tls.keyUpdateG])
    chunk chunk.one_record (by rfl) kuHeld []
    (Emit.held keyUpdated [] keyUpdateEffects (by simp [keyUpdateEffects_eq]))

/-- The peer's EncryptedExtensions, again, under the server's application
key at sequence 0. -/
def eeWire : Bytes := recordBytes (peerRecord (.encryptedExtensions encryptedExtensions))

/-- Decision 12: while the KeyUpdate record is held, the peer record has no
step and stays in the transport. -/
theorem kuHeld_no_read (d : State) (effects : List Effect) :
    ¬ Step codec crypto config kuHeld (.record eeWire) d effects :=
  held_no_read (c := kuHeld) (by simp [kuHeld, keyUpdateEffects_eq])
    (by simp [kuHeld]) (by simp [kuHeld])

/-- The client's unexpected_message record, sealed under the new key at
sequence 0 (the example's AEAD returns its input). -/
def kuAlertWire : Bytes := recordBytes ⟨23, 0x0303, inner 21 (Tls.alertG.enc ⟨2, 10⟩) 0⟩

theorem kuRead_alert :
    SendRecord codec crypto config { kuRead with outgoing := [] } 21
      (Tls.alertG.enc ⟨2, 10⟩) (bumpWrite config { kuRead with outgoing := [] } 21)
      kuAlertWire := by
  apply SendRecord.encrypted (padding := 0) (info := info)
  all_goals simp +decide [SendContentOk, kuRead, kuFlushed, kuHeld]

/-- The key the alert is sealed under: the KeyUpdate's key, at sequence 0. -/
theorem kuRead_alertKey : recordTraffic config { kuRead with outgoing := [] } 21 = kuFlushed.write := by
  simp [recordTraffic, writeTraffic, kuRead, kuFlushed, kuHeld]

/-- After the flush, the record is read and refused: the client seals
unexpected_message under the new key and fails. -/
theorem kuFlushed_refuses :
    Step codec crypto config kuFlushed (.record eeWire) (erase kuRead)
      [.wire kuAlertWire, .log 10, .failed 10, .closeWrite] := by
  obtain ⟨failed, readClosed, writeClosed, canceled, fragment, phase, outgoing, _, done⟩ :=
    kuFlushed_facts
  have decoded : codec.decode (encode (.encryptedExtensions encryptedExtensions)) =
      .message (.encryptedExtensions encryptedExtensions) [] := by decide +kernel
  have abort : Abort codec crypto config kuRead 10 (erase kuRead)
      [.wire kuAlertWire, .log 10, .failed 10, .closeWrite] :=
    Abort.alert _ _ 10 kuAlertWire (by simp [kuRead, kuFlushed, kuHeld])
      (by simp [kuRead, kuFlushed]) kuRead_alert
  have consume : Consume codec crypto config kuRead
      (kuRead.incomingFragment ++ encode (.encryptedExtensions encryptedExtensions)) (erase kuRead)
      [.wire kuAlertWire, .log 10, .failed 10, .closeWrite]
      (encode (.encryptedExtensions encryptedExtensions)).length := by
    have frag : kuRead.incomingFragment = [] := by simp [kuRead, kuFlushed, kuHeld]
    rw [frag, List.nil_append]
    exact Consume.rejected _ _ _ _ [] (.encryptedExtensions encryptedExtensions) 10 _
      (whole _ decoded) decoded
      (by simp [handshakeChecks, fault, nextPhase, kuRead, kuFlushed, kuHeld]) abort
  apply Step.receive _ _ _ (peerRecord (.encryptedExtensions encryptedExtensions)) _
    failed readClosed ⟨by simp [OwesFlight, done], outgoing⟩ (by decide +kernel)
  apply ReceiveRecord.encrypted (info := info)
    (clear := inner 22 (encode (.encryptedExtensions encryptedExtensions)) 0)
    (content := encode (.encryptedExtensions encryptedExtensions)) (kind := 22)
  rotate_right
  · exact Deliver.handshake kuRead _ _ _ _ (by simp [kuRead, kuFlushed, kuHeld])
      (by simp +decide [contentChecks, kuRead, kuFlushed, kuHeld, good_cons, good_nil]) consume
  all_goals simp +decide [recordChecks, readTraffic, kuFlushed, kuHeld, peerRecord, crypto, good_cons, good_nil,
    inner, splitInner, ccsWindow]

/-- The path of the review's case: the KeyUpdate is sent and held, the
flush releases it to the queue, the record is read and refused, and the
queue drains. The KeyUpdate record leaves first; the alert record follows
it (`queueAfter` keeps the queued record ahead of the alert), sealed under
the new key at sequence 0. -/
theorem kuAlert_path :
    Path codec crypto config ⟨connected, []⟩
      [.input (.send (.keyUpdate 0)), .input .flush, .input (.record eeWire),
        .drain, .drain, .drain, .drain, .drain]
      [.silent, .silent, .silent,
        .output (some (.wire keyUpdateWire)), .output (some (.wire kuAlertWire)),
        .output (some (.log 10)), .output (some (.failed 10)), .output (some .closeWrite)]
      ⟨erase kuRead, []⟩ := by
  have sent := Transition.input (w := codec) (k := crypto) (cfg := config) connected kuHeld [] []
    _ kuHeldStep (by simp)
  rw [queueAfter_nil] at sent
  have flush := Transition.input (w := codec) (k := crypto) (cfg := config) kuHeld kuFlushed []
    keyUpdateEffects .flush
    (Step.flush kuHeld keyUpdateEffects [] (by simp [kuHeld]) (by simp [keyUpdateEffects_eq])
      (by simp [kuHeld]))
    (by simp [keyUpdateEffects_eq])
  rw [queueAfter_nil] at flush
  have queue : queueAfter kuFlushed (erase kuRead) keyUpdateEffects
      [.wire kuAlertWire, .log 10, .failed 10, .closeWrite] =
      [.wire keyUpdateWire, .wire kuAlertWire, .log 10, .failed 10, .closeWrite] := by
    simp [queueAfter, erase, kuFlushed_facts.1, keyUpdateEffects_eq, Effect.isWire, List.filter_cons]
  have read := Transition.input (w := codec) (k := crypto) (cfg := config) kuFlushed (erase kuRead) keyUpdateEffects _ _ kuFlushed_refuses
    (by rw [queue]; simp)
  rw [queue] at read
  exact Path.cons sent (Path.cons flush (Path.cons read
    (Path.drain codec crypto config (erase kuRead) _)))

/-- `connected` is where `acceptedRun` arrives, from the initial endpoint,
so the path above extends a real run. -/
theorem connected_reachable : Reachable codec crypto config ⟨connected, []⟩ :=
  Run.reachable_of_fits acceptedRun 8 (by
    intro i lt
    match i, lt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [acceptedRun, effects])

/-- The endpoint after the alert is reachable too. -/
theorem kuAlert_reachable : Reachable codec crypto config ⟨erase kuRead, []⟩ :=
  kuAlert_path.reachable connected_reachable

#print axioms kuAlert_reachable
#print axioms kuHeld_no_read
#print axioms kuFlushed_write
#print axioms kuRead_alertKey
#print axioms kuFlushed_refuses
#print axioms kuAlert_path

end

end HandshakeExample

end TlsEngine
