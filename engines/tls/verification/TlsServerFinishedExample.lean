import TlsSentEventsExample
import TlsReceivePointExample

/-! # A server receives the client's main Finished

RFC 8446 section 2.2, Figure 3, the server's side to the end: `ticketRun`'s
PSK server, after its NewSessionTicket, receives the client's Finished under
the client handshake traffic key and is connected (section 4.4.4). Its log
then holds a client Finished, so `KeysAgree.peerHandshake` is met with a
real key: `ticketFinishedRun_peerFinished` shows the Finished was checked
against `ticketFinishedEnvironment`'s client handshake traffic secret.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

@[local simp] theorem encode_eq_sf (w : Codec) (m : Body) : w.encode m = encode m := rfl

attribute [local simp] pskCodec pskExtension pskConfig ticketCodec ticketExtension ticketMessage
  serverConfig config
attribute [local simp] crypto info Side.peer recordTraffic writeTraffic readTraffic trafficSuite

/-- The client's Finished, the first record under the client handshake
traffic key (the example's AEAD returns its input). -/
def clientFinishedRecord : TLSPlaintext := ⟨23, 0x0303, inner 22 (encode (.finished finishedBytes)) 0⟩

/-- The server's state once the record is opened. -/
def pskRead : State := bumpRead pskConfig { pskTicketed with earlySkipEnded := true }

/-- The server after the client's Finished: connected. -/
def pskConnected : State :=
  { commitMessage ticketCodec crypto pskConfig pskRead .client (.finished finishedBytes) .connected with
      incomingFragment := [] }

def pskConnectedEffects : List Effect :=
  messageEffects ticketCodec crypto pskConfig pskRead .client (.finished finishedBytes)

theorem pskTicketedIs : pskTicketed.failed = false ∧ pskTicketed.readClosed = false ∧
    pskTicketed.readCanceled = false ∧ pskTicketed.incomingFragment = [] ∧
    pskTicketed.read.epoch = .handshake ∧ pskTicketed.read.sequence = 0 ∧
    pskTicketed.suite = 0x1301 ∧ pskTicketed.earlyAccepted = false ∧
    pskTicketed.phase = .clientStart ∧ pskTicketed.initialRequest = none ∧
    pskTicketed.serverFinished = true ∧ pskTicketed.clientFinished = false ∧
    pskTicketed.hash = .sha256 ∧ pskTicketed.tickets = [] := by
  simp +decide [pskTicketed, pskFinished, pskExtended, pskAnswered, pskHeard, commitMessage,
    applyMessage, installEarly, earlyPsk, installHandshake, installApplication, setTraffic,
    bumpWrite, bump, serverStart, append, pskByIdentity, pskHello, externalPsk, pskReply, ticket,
    helloOf, Has, findExt]

/-- The server's flight has left: nothing it sealed is held. -/
theorem pskTicketed_outgoing : pskTicketed.outgoing = [] := by
  simp +decide [pskTicketed, pskFinished, pskExtended, pskAnswered, pskHeard, commitMessage,
    applyMessage, installEarly, earlyPsk, installHandshake, installApplication, setTraffic,
    bumpWrite, bump, serverStart, append, pskByIdentity, pskHello, externalPsk, pskReply, ticket,
    helloOf, Has, findExt]

/-- Opening the record bumps the client handshake read sequence. -/
theorem pskRead_eq : pskRead = { pskTicketed with earlySkipEnded := true, read := bump pskTicketed.read } := by
  unfold pskRead bumpRead
  split
  · next h => simp [pskTicketedIs.2.2.2.2.2.2.2.1] at h
  · rfl

theorem pskFinishedWhole :
    Frame (encode (.finished finishedBytes)) (encode (.finished finishedBytes)) [] := by
  have decoded : ticketCodec.decode (encode (.finished finishedBytes)) =
      .message (.finished finishedBytes) [] := by decide +kernel
  have valid := (ticketFraming.1 _ _ [] decoded).2
  exact ⟨by simp, by simpa using frameLength_encode ticketCodec _ valid.2 []⟩

/-- RFC 8446 section 4.4.4: the client's Finished is the next message, and
its verify_data checks out (under the example's crypto every HMAC is 32
zero octets). -/
theorem clientFinishedChecks :
    nextPhase ticketCodec pskRead pskConfig.side.peer (.finished finishedBytes) = some .connected ∧
    Good (handshakeChecks ticketCodec crypto pskConfig pskRead pskConfig.side.peer
      (.finished finishedBytes)) := by
  obtain ⟨_, _, _, _, _, _, _, early, phase, request, server, client, hash, _⟩ := pskTicketedIs
  rw [pskRead_eq]
  constructor
  · simp [nextPhase, phase, early, request]
  · simp +decide [goodNil, goodCons, handshakeChecks, messageChecks, early, phase,
      request, server, client, hash, finished, finishedBytes]

/-- RFC 8446 sections 4.4.4 and 5.2: the server opens the client's Finished
under the client handshake traffic key, checks it, and is connected. -/
theorem clientFinishedStep :
    Step ticketCodec crypto pskConfig pskTicketed (.record (recordBytes clientFinishedRecord))
      pskConnected pskConnectedEffects := by
  obtain ⟨failed, closed, canceled, fragment, epoch, sequence, suite, early, _⟩ := pskTicketedIs
  have decoded : ticketCodec.decode (encode (.finished finishedBytes)) =
      .message (.finished finishedBytes) [] := by decide +kernel
  apply Step.receive _ _ _ clientFinishedRecord _ failed closed
    (by simp [ReadsRecords, OwesFlight, pskTicketedIs.2.2.2.2.2.2.2.2.1, pskTicketed_outgoing])
    (by decide +kernel)
  apply ReceiveRecord.encrypted (info := info) (clear := inner 22 (encode (.finished finishedBytes)) 0)
    (content := encode (.finished finishedBytes)) (kind := 22)
  · simp +decide [recordChecks, goodNil, goodCons, epoch, early]
  · rfl
  · simp only [crypto, suite]; rfl
  · simp [epoch, early]
  · simp [sequence, early]
  · simp [clientFinishedRecord]
  · decide +kernel
  · simp [inner, splitInner]
  · change Deliver ticketCodec crypto pskConfig pskRead 22 (encode (.finished finishedBytes))
      pskConnected pskConnectedEffects
    have canceled' : pskRead.readCanceled = false := by rw [pskRead_eq]; exact canceled
    have fragment' : pskRead.incomingFragment = [] := by rw [pskRead_eq]; exact fragment
    apply Deliver.handshake _ _ _ _ _ canceled'
    · simp +decide [contentChecks, goodNil, goodCons, fragment']
    · rw [fragment', List.nil_append]
      rw [show pskConnectedEffects = pskConnectedEffects ++ [] from (List.append_nil _).symm]
      exact Consume.message pskRead _ _ (encode (.finished finishedBytes))
        (encode (.finished finishedBytes)) [] (.finished finishedBytes) _ [] 0
        pskFinishedWhole decoded
        (ReceiveHandshake.accept _ (.finished finishedBytes) [] .connected
          clientFinishedChecks.1 clientFinishedChecks.2 (fun _ => rfl))
        (Consume.empty _)

theorem pskConnectedTickets : pskConnected.tickets = [] := by
  have tickets := pskTicketedIs.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp +decide [pskConnected, pskRead_eq, commitMessage, applyMessage, tickets]

/-! ## The run -/

def ticketFinishedStates : Nat → State
  | 0 => serverStart | 1 => pskHeard | 2 => pskAnswered | 3 => pskExtended | 4 => pskFinished
  | 5 => pskTicketed | _ => pskConnected

def ticketFinishedInputs : Nat → Input
  | 5 => .record (recordBytes clientFinishedRecord)
  | _ + 6 => .tick 0
  | n => ticketInputs n

def ticketFinishedEffects : Nat → List Effect
  | 5 => pskConnectedEffects
  | _ + 6 => []
  | n => ticketEffectsAt n

/-- RFC 8446 section 2.2, the server's side of a PSK-only handshake to the
end: `ticketRun`, then the client's Finished; the clock inputs after it
change nothing. -/
def ticketFinishedRun : Run ticketCodec crypto pskConfig where
  states := ticketFinishedStates
  inputs := ticketFinishedInputs
  effects := ticketFinishedEffects
  supported := ticketSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact pskReceiveStep
    | 1 => exact pskReplyStep
    | 2 => exact pskExtensionsStep
    | 3 => exact pskFinishedStep
    | 4 => exact ticketStep
    | 5 => exact clientFinishedStep
    | _ + 6 =>
      have h := Step.tick (w := ticketCodec) (k := crypto) (cfg := pskConfig) pskConnected 0
        (by set_option linter.unusedSimpArgs false in simp [pskConnected, connected, afterFinished, afterVerify, afterCertificate, afterExtensions, afterServerHello, afterHello, shared, start, pskRead, pskTicketed, pskFinished, pskExtended, pskAnswered, pskHeard, serverStart, serverConfig, config, pskConfig, commit_nowMs, bumpWrite_nowMs, sentFlight_nowMs, bumpRead_nowMs, clockLimit])
      rwa [tick_idle pskConnected _ pskConnectedTickets] at h

#print axioms ticketFinishedRun

/-! ## The keys -/

/-- `finishedEnvironment` with the run's keys: the client handshake
traffic secret the server held when the client's Finished arrived, the
server handshake traffic secret it held before its own Finished, and the
client application traffic secret it held then. -/
def ticketFinishedEnvironment : Tls.HandshakeEnvironment :=
  { finishedEnvironment with
    keys := ⟨pskTicketed.clientHandshakeSecret, pskExtended.serverHandshakeSecret,
      fun _ => pskTicketed.clientApplicationSecret⟩ }

theorem ticketFinishedStates_failed (j : Nat) : (ticketFinishedStates j).failed = false := by
  have t := pskTicketedIs.1
  rcases j with _ | _ | _ | _ | _ | _ | j
  · rfl
  · exact pskHeardIs.1
  · exact pskAnsweredIs.1
  · exact pskExtendedIs.1
  · exact pskFinishedIs.1
  · exact t
  · simp only [ticketFinishedStates, pskConnected, pskRead_eq, commit_failed]
    exact t


/-- `KeysAgree` on `ticketFinishedRun` up to step 6, with every clause
read on real keys: the server's own Finished (step 3) and the client's
Finished (step 5). -/
theorem ticketFinishedRun_keys :
    ∃ r : LabeledRun ticketCodec crypto pskConfig, r.toRun = ticketFinishedRun ∧
      KeysAgree ticketCodec crypto pskConfig ticketFinishedEnvironment r 6 := by
  obtain ⟨r, hr⟩ := ticketFinishedRun.labeled
  have input : ∀ m, r.inputs m = ticketFinishedInputs m := fun m => congrArg (fun x => x.inputs m) hr
  have states : ∀ m, r.states m = ticketFinishedStates m :=
    fun m => congrArg (fun x => x.states m) hr
  have server : pskConfig.side = .server := rfl
  have running : ∀ j, (r.states j).failed = false := fun j => by
    rw [states]; exact ticketFinishedStates_failed j
  -- The client Finished is logged by step 5: only state 6 is connected.
  have five : ∀ m i v, m < 6 → i < (hist (r.trace (m + 1))).length →
      (hist (r.trace 6))[i]? = some ⟨false, .finished v⟩ → m = 5 := by
    intro m i v lt lt' at_
    have conn := r.clientFinishedStep lt lt' at_ (running _)
    rw [states] at conn
    rcases m with _ | _ | _ | _ | _ | m
    all_goals first | omega | (exfalso; revert conn; decide)
  refine ⟨r, hr, ?_⟩
  constructor
  · intro m i v lt le lt' at_ _
    have sends := (r.finishedStep lt le lt' at_).1
    rw [input] at sends
    rcases m with _ | _ | _ | _ | _ | _ | m
    all_goals try (simp [SendsFinished, ticketFinishedInputs, ticketInputs] at sends; done)
    · rw [states]
      simp [baseHandshakeKey, handshakeSecretOf, ticketFinishedEnvironment,
        ticketFinishedStates]
  · exact r.serverApplication server _ 6
  · intro m i v lt _ lt' at_ _
    have peer : (!fromServerOf pskConfig) = false := by simp [fromServerOf]
    rw [peer] at at_
    obtain rfl := five m i v lt lt' at_
    rw [states]
    simp [baseHandshakeKey, handshakeSecretOf, ticketFinishedEnvironment,
      ticketFinishedStates, Side.peer]
  · intro m i v lt _ lt' at_ _
    have peer : (!fromServerOf pskConfig) = false := by simp [fromServerOf]
    rw [peer] at at_
    obtain rfl := five m i v lt lt' at_
    rw [states]
    rfl

#print axioms ticketFinishedRun_keys

/-- `ticketFinishedRun`: the client's main Finished in the server's log was
accepted at a state whose client handshake traffic secret is
`ticketFinishedEnvironment`'s, before the main handshake was complete. The
check read `env.keys`. -/
theorem ticketFinishedRun_peerFinished :
    ∃ r : LabeledRun ticketCodec crypto pskConfig, r.toRun = ticketFinishedRun ∧
      ∃ (i : Nat) (v : Bytes), (hist (r.trace 6))[i]? = some ⟨false, .finished v⟩ ∧
        ¬ Tls.MainComplete ((hist (r.trace 6)).take i) ∧
        ∃ c', (nextPhase ticketCodec c' .client (.finished v)).isSome ∧
          Good (handshakeChecks ticketCodec crypto pskConfig c' .client (.finished v)) ∧
          baseHandshakeKey ticketFinishedEnvironment.keys .client = handshakeSecretOf c' .client := by
  obtain ⟨r, hr, keys⟩ := ticketFinishedRun_keys
  have states : ∀ m, r.states m = ticketFinishedStates m :=
    fun m => congrArg (fun x => x.states m) hr
  have done : Tls.MainComplete (hist (r.trace 6)) :=
    (r.historyProgress 6 (by rw [states]; exact ticketFinishedStates_failed 6)).mainComplete_iff.mpr
      ((stageOf_connected _).mpr (by rw [states]; rfl))
  obtain ⟨i, v, at_, first⟩ := done.first
  have peer : (!fromServerOf pskConfig) = false := by simp [fromServerOf, pskConfig, serverConfig]
  have at' : (hist (r.trace 6))[i]? = some ⟨!fromServerOf pskConfig, .finished v⟩ := by
    rw [peer]; exact at_
  obtain ⟨m, lt, le, lt'⟩ := r.stepOf (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨c', order, checked, secret, _⟩ := r.peerFinishedAt lt le lt' at'
  have key := keys.peerHandshake m i v lt le lt' at' first
  exact ⟨r, hr, i, v, at_, first, c', order, checked, key.trans secret.symm⟩

#print axioms ticketFinishedRun_peerFinished

end

end HandshakeExample

end TlsEngine
