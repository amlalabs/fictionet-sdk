import TlsReadAfterClose
import TlsLargeCertificateExample
import TlsTicketExample
import TlsCompleteness
import TlsFlightEnabled

/-! # Decision 19: a closed write side reads, on real runs

RFC 8446 section 6.1: closing the write side "does not have any effect on
its read side".

- The client of `acceptedRun`, in its window (the server's Finished
  verified, its own not sent), closes (`closeStep`): close_notify under its
  handshake key, then `.closeWrite`. It then reads the server's
  close_notify under the server application key at sequence 0
  (`peerCloseStep`): `.peerAlert 0`, `.cleanEnd`, and the transport end that
  follows is the clean end and nothing else (`client_close_then_read`).
  Without the peer's close_notify the transport end is truncation and
  nothing else (`client_close_truncated`).
- The same client, closed in its window, receives the server's 0.5-RTT
  application data before the close_notify (`halfRttStep`,
  `client_close_halfRtt`). The record opens under the server application
  key and is refused with unexpected_message: a client reads application
  data only after its own Finished (the protocol's `MainComplete`). The
  write side is closed, so the abort is `Abort.closed`, with no alert
  record, and nothing else (`halfRtt_abort_unique`). This is the run
  decision 19 asks for.
- The server of `ticketRun`, holding the ClientHello (`.answerHello`),
  closes with a plaintext close_notify and reads the client's plaintext
  close_notify (`server_close_then_read`).
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

set_option linter.unusedSimpArgs false

/-! ## The client, closed in its window -/

theorem afterFinished_reachable : Reachable codec crypto config ⟨afterFinished, []⟩ :=
  Run.reachable_of_fits acceptedRun 7 (by
    intro i lt
    match i, lt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [acceptedRun, effects, config])

/-- The client's close_notify, under its handshake key at sequence 0 (the
example AEAD returns its input). -/
def closeWire : Bytes := recordBytes ⟨23, 0x0303, inner 21 (Tls.alertG.enc ⟨1, 0⟩) 0⟩

/-- The client after its close_notify, still in its window. -/
def closedClient : State := { bumpWrite config afterFinished 21 with writeClosed := true }

theorem closeStep :
    Step codec crypto config afterFinished .close closedClient [.wire closeWire, .closeWrite] := by
  have record : SendRecord codec crypto config afterFinished 21 (Tls.alertG.enc ⟨1, 0⟩)
      (bumpWrite config afterFinished 21) closeWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk]
  exact Step.close _ _ _ rfl rfl record rfl

theorem closedClientIs : closedClient.failed = false ∧ closedClient.readClosed = false ∧
    closedClient.readCanceled = false ∧ closedClient.incomingFragment = [] ∧
    closedClient.outgoing = [] ∧ closedClient.writeClosed = true ∧
    closedClient.serverFinished = true ∧ closedClient.clientFinished = false ∧
    closedClient.suite = 0x1301 ∧
    readTraffic config closedClient = ⟨.application false, finishedBytes, 0⟩ := by
  simp +decide [closedClient, bumpWrite, bump, readTraffic, afterFinished, afterVerify,
    afterCertificate, afterExtensions, afterServerHello, afterHello, shared, start, config]

/-- The client as it delivers a record it opened: only the skip flag and the
read sequence move. -/
def closedOpened : State := { closedClient with earlySkipEnded := true, read := bump closedClient.read }

theorem closedBumped : bumpRead config { closedClient with earlySkipEnded := true } =
    closedOpened := by
  simp [bumpRead, config, closedOpened]

theorem alert_length (a : Tls.AlertMsg) : (Tls.alertG.enc a).length = 2 := rfl

/-- Decision 19: it still owes its Finished, and reads. -/
theorem closedClient_reads : ReadsRecords config closedClient ∧
    closedClient.serverFinished = true ∧ closedClient.clientFinished = false :=
  ⟨read_after_local_close closedClientIs.2.2.2.2.2.1 closedClientIs.2.2.2.2.1,
    closedClientIs.2.2.2.2.2.2.1, closedClientIs.2.2.2.2.2.2.2.1⟩

/-- The server's close_notify under its application key at sequence 0. -/
def peerClose : TLSPlaintext := ⟨23, 0x0303, inner 21 (Tls.alertG.enc ⟨1, 0⟩) 0⟩

/-- The client once the server's close_notify is read. -/
def closedRead : State :=
  { closedOpened with readClosed := true, incomingFragment := [] }

/-- An encrypted record of kind `kind` under the client's read key in
`closedClient`. -/
theorem closedClient_opens (kind : UInt8) (content : Bytes) (fits : (inner kind content 0).length ≤ 16385)
    (nonzero : kind ≠ 0)
    (good : Good (recordChecks config closedClient ⟨23, 0x0303, inner kind content 0⟩))
    {d : State} {effects : List Effect}
    (deliver : Deliver codec crypto config
      closedOpened
      kind content d effects) :
    ReceiveRecord codec crypto config closedClient ⟨23, 0x0303, inner kind content 0⟩ d effects := by
  obtain ⟨_, _, _, _, _, _, _, _, suite, traffic⟩ := closedClientIs
  apply ReceiveRecord.encrypted (info := info) (clear := inner kind content 0)
    (content := content) (kind := kind)
  · exact good
  · rfl
  · simp only [crypto, suite]; rfl
  · simp [traffic]
  · simp [traffic]
  · rfl
  · exact fits
  · simp [inner, splitInner, nonzero]
  · rw [closedBumped]; exact deliver

theorem peerCloseStep :
    Step codec crypto config closedClient (.record (recordBytes peerClose)) closedRead
      [.peerAlert 0, .cleanEnd] := by
  obtain ⟨failed, readOpen, _, fragment, _, _, _, _, _, traffic⟩ := closedClientIs
  apply Step.receive _ _ _ peerClose _ failed readOpen closedClient_reads.1
    (decodeRecord_complete _ (by decide))
  apply closedClient_opens 21 _ (by decide) (by decide)
    (by simp [recordChecks, traffic, peerClose, goodCons, goodNil, inner, alert_length])
  apply Deliver.closure _ _ ⟨1, 0⟩ _ rfl rfl
  simp [contentChecks, goodCons, goodNil, closedOpened, fragment, decodeAlert, Tls.alertG]

theorem closedRead_only_clean {d : State} {effects : List Effect}
    (step : Step codec crypto config closedRead .transportEnd d effects) :
    d = closedRead ∧ effects = [] := by
  cases step with
  | cleanEnd => exact ⟨rfl, rfl⟩
  | truncatedEnd readOpen => simp [closedRead] at readOpen

/-- Decision 19: the client closes in its window, drains its close_notify
and `.closeWrite`, reads the server's close_notify (`.peerAlert 0`,
`.cleanEnd`), and the transport end is the clean end. -/
theorem client_close_then_read :
    Reachable codec crypto config ⟨closedRead, []⟩ ∧
    Path codec crypto config ⟨afterFinished, []⟩
      [.input .close, .drain, .drain, .input (.record (recordBytes peerClose)), .drain, .drain,
        .input .transportEnd]
      [.silent, .output (some (.wire closeWire)), .output (some .closeWrite), .silent,
        .output (some (.peerAlert 0)), .output (some .cleanEnd), .silent]
      ⟨closedRead, []⟩ ∧
    (∀ d effects, Step codec crypto config closedRead .transportEnd d effects →
      d = closedRead ∧ effects = []) := by
  have close := Path.input_drain closeStep (by simp [config])
  have read := Path.input_drain peerCloseStep (by simp [config])
  have ended := Path.input_drain (Step.cleanEnd (w := codec) (k := crypto) (cfg := config)
    closedRead (by simp [closedRead])) (by simp)
  have path := close.append (read.append ended)
  exact ⟨path.reachable afterFinished_reachable, path, fun _ _ => closedRead_only_clean⟩

/-- The companion: with no close_notify from the server, the transport end
of the closed client is truncation, and nothing else. -/
theorem client_close_truncated :
    Path codec crypto config ⟨afterFinished, []⟩
      [.input .close, .drain, .drain, .input .transportEnd, .drain, .drain, .drain]
      [.silent, .output (some (.wire closeWire)), .output (some .closeWrite), .silent,
        .output (some .truncatedEnd), .output (some (.failed 80)), .output (some .closeWrite)]
      ⟨erase closedClient, []⟩ ∧
    (∀ d effects, Step codec crypto config closedClient .transportEnd d effects →
      d = erase closedClient ∧ effects = [.truncatedEnd, .failed 80, .closeWrite]) := by
  obtain ⟨failed, readOpen, _⟩ := closedClientIs
  have close := Path.input_drain closeStep (by simp [config])
  have ended := Path.input_drain (Step.truncatedEnd (w := codec) (k := crypto) (cfg := config)
    closedClient readOpen failed) (by simp [config])
  refine ⟨close.append ended, fun d effects step => ?_⟩
  cases step with
  | cleanEnd readClosed => rw [readOpen] at readClosed; cases readClosed
  | truncatedEnd => exact ⟨rfl, rfl⟩

/-! ## The 0.5-RTT run decision 19 asks for -/

/-- The server's application data, under its application key at sequence 0,
sent after its Finished and before the client's (RFC 8446 section 2,
Figure 1, "[Application Data]"). -/
def halfRttBytes : Bytes := [104, 105]

def halfRtt : TLSPlaintext := ⟨23, 0x0303, inner 23 halfRttBytes 0⟩


/-- The protocol's `DataAllowed` for a client is `MainComplete`, its own
Finished. The closed client has not sent it, so the record is refused
with unexpected_message. -/
theorem halfRtt_fault :
    fault (contentChecks codec config closedOpened 23 halfRttBytes) = some 10 := by
  obtain ⟨_, _, _, fragment, _, _, finished, notFinished, _⟩ := closedClientIs
  simp [contentChecks, fault, closedOpened, fragment, appAllowed, earlyAllowed,
    finished, notFinished, config, halfRttBytes]

/-- Decision 19's open case, on the engine as committed (`appAllowed` for a
client's read needs its own Finished): the record opens under the server
application key at sequence 0 and is refused with unexpected_message. The
write side is closed, so the abort is `Abort.closed`: no alert record,
`.log 10`, `.failed 10`. -/
theorem halfRttStep :
    Step codec crypto config closedClient (.record (recordBytes halfRtt)) (erase closedOpened)
      [.log 10, .failed 10] := by
  obtain ⟨failed, readOpen, canceled, _, _, _, _, _, _, traffic⟩ := closedClientIs
  apply Step.receive _ _ _ halfRtt _ failed readOpen closedClient_reads.1
    (decodeRecord_complete _ (by decide))
  apply closedClient_opens 23 _ (by decide) (by decide)
    (by simp [recordChecks, traffic, halfRtt, goodCons, goodNil, inner, halfRttBytes])
  exact Deliver.rejected _ _ 23 halfRttBytes 10 _ (Or.inl (by simp [closedOpened, canceled]))
    halfRtt_fault (Abort.closed _ 10 (by simp [closedOpened, closedClientIs.2.2.2.2.2.1]))

/-- On a closed write side every abort is `Abort.closed` (decision 22), so
the refusal above has one end state and one list of effects. -/
theorem halfRtt_abort_unique {d : State} {effects : List Effect}
    (abort : Abort codec crypto config closedOpened 10 d effects) :
    d = erase closedOpened ∧ effects = [.log 10, .failed 10] :=
  abort.of_closed (by simp [closedOpened, closedClientIs.2.2.2.2.2.1])

/-- The same path with the 0.5-RTT record ahead of the close_notify: the
client closes, drains, and the record ends the connection. -/
theorem client_close_halfRtt :
    Reachable codec crypto config ⟨erase closedOpened, []⟩ ∧
    Path codec crypto config ⟨afterFinished, []⟩
      [.input .close, .drain, .drain, .input (.record (recordBytes halfRtt)), .drain, .drain]
      [.silent, .output (some (.wire closeWire)), .output (some .closeWrite), .silent,
        .output (some (.log 10)), .output (some (.failed 10))]
      ⟨erase closedOpened, []⟩ := by
  have close := Path.input_drain closeStep (by simp [config])
  have read := Path.input_drain halfRttStep (by simp [config])
  have path := close.append read
  exact ⟨path.reachable afterFinished_reachable, path⟩

/-! ## Review 2307 item 2, re-confirmed: a pending close marker is dropped -/

/-- The client closes, the transport takes only the close_notify record, and
an internal failure follows. The failure is `Abort.closed` (no wire), so
`queueAfter` drops the pending `.closeWrite`: the observations never show
it. -/
theorem close_marker_dropped :
    Path codec crypto config ⟨afterFinished, []⟩
      [.input .close, .drain, .input .internalFailure, .drain, .drain, .drain]
      [.silent, .output (some (.wire closeWire)), .silent, .output (some (.log 80)),
        .output (some (.failed 80)), .output none]
      ⟨erase closedClient, []⟩ := by
  obtain ⟨failed, _, _, _, _, closed, _⟩ := closedClientIs
  have close := Transition.input (w := codec) (k := crypto) (cfg := config) afterFinished
    closedClient [] _ .close closeStep (by simp [config])
  rw [queueAfter_nil] at close
  have queue : queueAfter closedClient (erase closedClient) [.closeWrite] [.log 80, .failed 80] =
      [.log 80, .failed 80] := by
    simp [queueAfter, erase, failed, Effect.isWire]
  have fail := Transition.input (w := codec) (k := crypto) (cfg := config) closedClient
    (erase closedClient) [.closeWrite] _ .internalFailure
    (Step.internalFailure _ _ _ failed (Abort.closed _ 80 closed)) (by rw [queue]; simp [config])
  rw [queue] at fail
  exact Path.cons close (Path.cons (Transition.drain _ _ _) (Path.cons fail
    (Path.cons (Transition.drain _ _ _) (Path.cons (Transition.drain _ _ _)
      (Path.cons (Transition.empty _) (Path.nil _))))))

/-! ## The server, closed before its reply -/

theorem pskHeard_reachable : Reachable ticketCodec crypto pskConfig ⟨pskHeard, []⟩ :=
  Run.reachable_of_fits ticketRun 1 (by
    intro i lt
    match i, lt with
    | 0, _ => simp [ticketRun, ticketEffectsAt, pskReceiveEffects, compatibilityEffects,
        messageEffects, pskConfig, serverConfig, config])

/-- The server's plaintext close_notify. -/
def serverCloseWire : Bytes := recordBytes ⟨21, 0x0303, Tls.alertG.enc ⟨1, 0⟩⟩

def closedServer : State := { pskHeard with writeClosed := true }

/-- The client's plaintext close_notify. -/
def clientClose : TLSPlaintext := ⟨21, 0x0303, Tls.alertG.enc ⟨1, 0⟩⟩

def closedServerRead : State := { closedServer with readClosed := true, incomingFragment := [] }

theorem pskHeard_more : pskHeard.readClosed = false ∧ pskHeard.outgoing = [] ∧
    pskHeard.incomingFragment = [] ∧ pskHeard.earlyAccepted = false := by
  simp +decide [pskHeard, commitMessage, applyMessage, installEarly, earlyPsk, serverStart,
    serverConfig, config, append, pskByIdentity]

theorem server_close_then_read :
    pskHeard.phase = .answerHello ∧
    ReadsRecords pskConfig closedServer ∧
    Reachable ticketCodec crypto pskConfig ⟨closedServerRead, []⟩ ∧
    Path ticketCodec crypto pskConfig ⟨pskHeard, []⟩
      [.input .close, .drain, .drain, .input (.record (recordBytes clientClose)), .drain, .drain,
        .input .transportEnd]
      [.silent, .output (some (.wire serverCloseWire)), .output (some .closeWrite), .silent,
        .output (some (.peerAlert 0)), .output (some .cleanEnd), .silent]
      ⟨closedServerRead, []⟩ := by
  obtain ⟨failed, open_, _, phase, _, _, _, _, _, _, epoch, _⟩ := pskHeardIs
  obtain ⟨readOpen, outgoing, fragment, declined⟩ := pskHeard_more
  have plain : (readTraffic pskConfig closedServer).epoch = .plaintext := by
    have readPlain : pskHeard.read.epoch = .plaintext := by
      simp +decide [pskHeard, commitMessage, applyMessage, installEarly, earlyPsk, serverStart,
        serverConfig, config, append, pskByIdentity]
    simp [readTraffic, closedServer, declined, readPlain]
  have reads : ReadsRecords pskConfig closedServer := read_after_local_close rfl outgoing
  have record : SendRecord ticketCodec crypto pskConfig pskHeard 21 (Tls.alertG.enc ⟨1, 0⟩)
      pskHeard serverCloseWire :=
    SendRecord.plain _ 21 _ 0x0303 (by simp [recordTraffic, writeTraffic, epoch, pskConfig,
      serverConfig, config]) (by decide) (by decide) (Or.inl rfl)
      (by simp [SendContentOk, Tls.alertG])
  have close := Path.input_drain (Step.close _ _ _ failed open_ record outgoing)
    (by simp [pskConfig, serverConfig, config])
  have receive : Step ticketCodec crypto pskConfig closedServer (.record (recordBytes clientClose))
      closedServerRead [.peerAlert 0, .cleanEnd] := by
    apply Step.receive closedServer _ _ clientClose _ failed readOpen reads
      (decodeRecord_complete _ (by decide))
    apply ReceiveRecord.plain _ _ _ _ (by decide)
      (by simp [recordChecks, plain, clientClose, goodCons, goodNil, alert_length]) plain
    apply Deliver.closure _ _ ⟨1, 0⟩ _ rfl rfl
    simp [contentChecks, goodCons, goodNil, closedServer, fragment, decodeAlert, Tls.alertG,
      clientClose]
  have read := Path.input_drain receive (by simp [pskConfig, serverConfig, config])
  have ended := Path.input_drain (Step.cleanEnd (w := ticketCodec) (k := crypto) (cfg := pskConfig)
    closedServerRead rfl) (by simp)
  have path := close.append (read.append ended)
  exact ⟨phase, reads, path.reachable pskHeard_reachable, path⟩

#print axioms client_close_then_read
#print axioms client_close_truncated
#print axioms halfRttStep
#print axioms client_close_halfRtt
#print axioms server_close_then_read
#print axioms close_marker_dropped

end

end HandshakeExample

end TlsEngine
