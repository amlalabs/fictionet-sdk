import TlsServerCertificateExample
import TlsCertificateRequest

/-! # A server that requests a client certificate

RFC 8446 sections 2 and 4.3.2: `certRun`'s server, after its
EncryptedExtensions, sends a CertificateRequest with an empty context and
"signature_algorithms" (ed25519). `requestRun_certificateRequestEventOk`
meets the hypotheses of `LabeledRun.certificateRequestEventOk` on that run
and gives its conclusion for the logged request.
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

@[local simp] theorem encode_eq_cr (w : Codec) (m : Body) : w.encode m = encode m := rfl

attribute [local simp] config recordTraffic writeTraffic readTraffic trafficSuite helloOf
attribute [local simp] crypto info clientHello Tls.ClientHello.exts Tls.ServerHello.exts Side.peer
attribute [local simp] retryCodec retryExtension extension findExt Has ExtIs sigs certSigs
  offered grouped modes
attribute [local simp] Tls.HashAlg.length Tls.suiteHash
attribute [local simp] goodNil goodCons handshakeChecks messageChecks quicChecks Tls.QuicExt commonHelloChecks
  ServerChecks extChecks extTypes placements interpreted Responses nextPhase SenderChecks
  selectedIndex selectedShare selectedPsk SelectedBinder recordChecks contentChecks
  boundaryMessage

/-- RFC 8446 section 4.3.2: a main-handshake CertificateRequest, with an
empty context and the one required extension, signature_algorithms
offering ed25519. -/
def serverRequest : CertificateRequest := ⟨[], [⟨13, [0, 2, 8, 7]⟩]⟩

def certRequested : State :=
  commitMessage retryCodec crypto certConfig (bumpWrite certConfig certExtended 22) .server
    (.certificateRequest serverRequest) .serverCertificate

def requestEffects : List Effect :=
  [.wire (handshakeWire (.certificateRequest serverRequest))] ++
    compatibilityEffects retryCodec certConfig certExtended [.certificateRequest serverRequest] ++
    messageEffects retryCodec crypto certConfig certExtended .server
      (.certificateRequest serverRequest)

theorem serverRequest_encodable : retryCodec.encodable (.certificateRequest serverRequest) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateRequestG, serverRequest,
    Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.vec, Tls.u16, Tls.be]

theorem certRequestStep :
    Step retryCodec crypto certConfig certExtended (.send (.certificateRequest serverRequest))
      certRequested requestEffects := by
  obtain ⟨failed, writeClosed, canceled, phase, hello, suite, psk, kind, epoch, sequence⟩ :=
    certExtendedIs
  have record : SendRecord retryCodec crypto certConfig certExtended 22
      (encode (.certificateRequest serverRequest)) (bumpWrite certConfig certExtended 22)
      (handshakeWire (.certificateRequest serverRequest)) := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals (try simp +decide [SendContentOk, recordTraffic, writeTraffic, trafficSuite, epoch,
      sequence, suite])
  have chunk : SendChunks retryCodec crypto certConfig certExtended
      (encode (.certificateRequest serverRequest)) (bumpWrite certConfig certExtended 22)
      [.wire (handshakeWire (.certificateRequest serverRequest))] := by
    simpa only [List.append_nil] using
      SendChunks.more certExtended _ _ (encode (.certificateRequest serverRequest)) []
        (handshakeWire (.certificateRequest serverRequest)) []
        (by decide +kernel) record (SendChunks.done _)
  have contexts : certExtended.requestContexts = [] := by
    simp +decide [certExtended, certAnswered, commitMessage, applyMessage, installHandshake,
      bumpWrite, certSharedIs, serverStart, serverReply, serverExtensions, append]
  exact Step.send certExtended _ (.certificateRequest serverRequest) .serverCertificate _ failed
    writeClosed canceled (by simp [phase, psk, certConfig, serverConfig])
    (by simp +decide [requestChecks, phase, psk, contexts, serverRequest, certConfig, serverConfig])
    (by
      refine ⟨(fun h => by rw [phase] at h; cases h), ?_, ?_, ?_, ?_⟩
      · intro ss h
        obtain ⟨d, found, dec⟩ := h
        have hd : findExt serverRequest.extensions 13 = some [0, 2, 8, 7] := by decide
        rw [hd] at found
        cases found
        have dec' : retryExtension .ch 13 [0, 2, 8, 7] = some (.schemes ss) := dec
        have known : retryExtension .ch 13 [0, 2, 8, 7] = some (.schemes [0x0807]) := by decide
        rw [known] at dec'
        cases dec'
        refine ⟨fun scheme mem => ?_, fun i j a b _ ha _ s1 => ?_⟩
        · simp only [List.mem_singleton] at mem
          subst mem
          exact ⟨by decide, Or.inl (by simp [certConfig, serverConfig, config])⟩
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
            subst ha
            exact absurd s1 (by decide)
          | succ i => simp at ha
      · intro ss h
        obtain ⟨d, found, _⟩ := h
        have hd : findExt serverRequest.extensions 50 = none := by decide
        rw [hd] at found
        cases found
      · intro e mem
        simp only [serverRequest, List.mem_singleton] at mem
        subst mem
        refine ⟨⟨(Tls.ExtType.signatureAlgorithms, [.ch, .cr]), by simp [Tls.extTable], rfl,
          by simp⟩, fun _ => ?_⟩
        unfold Tls.ExtBodyValid
        repeat (first
          | exact Or.inl ⟨rfl, Or.inr rfl, [0x0807], by
              simp +decide [Tls.signatureSchemeListG, Tls.u16Vec, Tls.vec, Tls.Grammar.Parses,
                Tls.Bound.Holds, Tls.u16, Tls.be]⟩
          | apply Or.inr)
      · intro fs h
        obtain ⟨d, found, _⟩ := h
        simp [serverRequest, Tls.findExt, Tls.ExtType.oidFilters] at found)
    serverRequest_encodable chunk chunk.one_record
    (by simp only [certExtended, bumpWrite_outgoing, certAnswered, certShared, certHeard,
      commitMessage_outgoing]; rfl) _ _ (Emit.all _ _)

theorem certRequestedTickets : certRequested.tickets = [] := by
  simp +decide [certRequested, certExtended, certAnswered, commitMessage, applyMessage,
    installHandshake, bumpWrite, certSharedIs, serverStart, serverReply, append]

def requestStates : Nat → State
  | 0 => serverStart | 1 => certHeard | 2 => certShared | 3 => certAnswered
  | 4 => certExtended | _ => certRequested

def requestInputs : Nat → Input
  | 4 => .send (.certificateRequest serverRequest)
  | _ + 5 => .tick 0
  | n => certInputs n

def requestRunEffects : Nat → List Effect
  | 4 => requestEffects
  | _ + 5 => []
  | n => certEffects n

/-- RFC 8446 section 2, Figure 1, the server's side through a
CertificateRequest; the clock inputs after it change nothing. -/
def requestRun : Run retryCodec crypto certConfig where
  states := requestStates
  inputs := requestInputs
  effects := requestRunEffects
  supported := certSupported
  initial := rfl
  step n := by
    match n with
    | 0 => exact certReceiveStep
    | 1 => exact certShareStep
    | 2 => exact certReplyStep
    | 3 => exact certExtensionsStep
    | 4 => exact certRequestStep
    | n + 5 =>
      have h := Step.tick (w := retryCodec) (k := crypto) (cfg := certConfig) certRequested 0
        (by set_option linter.unusedSimpArgs false in simp [certRequested, certExtended, certAnswered, certShared, certHeard, serverStart, serverConfig, config, certConfig, commit_nowMs, bumpWrite_nowMs, sentFlight_nowMs, clockLimit])
      rwa [tick_idle certRequested _ certRequestedTickets] at h

theorem _root_.TlsEngine.StepL.request_events {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {cr : CertificateRequest} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c (.send (.certificateRequest cr)) d effects obs) :
    obsEvents obs = [messageEvent cfg.side (.certificateRequest cr)] := by
  cases step with
  | send => exact committed_events _ _ _ _ _

/-- The hypotheses of `LabeledRun.certificateRequestEventOk` are met on
`requestRun`, and its conclusion holds: in a labeling of the run, the log
after step 4 holds the server's CertificateRequest, and in every handshake
environment it meets `Tls.CertificateRequestOk` for a context bound to the
log before it. -/
theorem requestRun_certificateRequestEventOk :
    ∃ r : LabeledRun retryCodec crypto certConfig, r.toRun = requestRun ∧
      ∃ i : Nat, (hist (r.trace 5))[i]? =
          some (⟨true, .certificateRequest serverRequest⟩ : Tls.HandshakeEvent) ∧
        ∀ env : Tls.HandshakeEnvironment, ∃ ctx,
          (Tls.HandshakeReceiver.certificateRequest ctx).Bound env ((hist (r.trace 5)).take i) true ∧
          Tls.CertificateRequestOk ctx.sent ctx.phase ctx.pskAuth ctx.earlierContexts
            serverRequest := by
  obtain ⟨r, hr⟩ := requestRun.labeled
  have input : r.inputs 4 = .send (.certificateRequest serverRequest) :=
    congrArg (fun x => x.inputs 4) hr
  have step := r.labeled 4
  rw [input] at step
  have events := step.request_events
  have succ : hist (r.trace 5) = hist (r.trace 4) ++ obsEvents (r.labels 4) := by
    rw [r.trace_succ, hist_pushAll]
  have at_ : (hist (r.trace 5))[(hist (r.trace 4)).length]? =
      some ⟨true, .certificateRequest serverRequest⟩ := by
    rw [succ, events, List.getElem?_append_right (Nat.le_refl _)]
    simp [messageEvent, certConfig, serverConfig]
  obtain ⟨m, _, _, _, all⟩ := r.certificateRequestEventOk (by simp [certConfig, serverConfig]) at_
  exact ⟨r, hr, _, at_, all⟩

#print axioms certRequestStep
#print axioms requestRun_certificateRequestEventOk

end

end HandshakeExample

end TlsEngine
