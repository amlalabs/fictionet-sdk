import TlsRuntimeRun

/-! # The engine's message log replays through the protocol's message order

`Tls.HandshakeHistory` (RFC 8446 sections 4, 4.4.1 and 4.6.2) replays the
completed handshake messages of a connection through
`Tls.HandshakeProgress.Next`, the protocol's message order. Both
`Tls.AcceptedReceiveRunOk` and `Tls.SentHandshakeEventOk`, and so
`Tls.ConnectionRunOk`, require that replay to exist for the history before
every message.

`progressOf` reads the protocol's progress off an engine state: the stage
from the engine phase and its negotiation flags, and the outstanding
post-handshake requests from the engine's request list and response. The
main theorem, `LabeledRun.history`, says the handshake log of every run
replays, and while the connection has not failed it replays to exactly
`progressOf` of the current state.
-/

namespace TlsEngine

/-! ## The protocol progress an engine state stands for

These definitions use the ordinary Bool decisions, as the protocol
specification does, so they compare with its terms directly. -/

/-- The phases after the server's main Finished. -/
def ServerDone (p : Phase) : Prop :=
  p = .clientStart ∨ p = .clientCertificate ∨ p = .clientVerify ∨ p = .clientFinished ∨
    p = .connected

/-- RFC 8446 sections 2 and 4: the next main-handshake message the state
waits for. After the server's Finished, as in
`Tls.HandshakeProgress.afterServerFinished`. -/
def stageOf (c : State) : Tls.HandshakeStage :=
  match c.phase with
  | .start | .retryHello => .clientHello
  | .answerHello => .serverHello
  | .encryptedExtensions => .encryptedExtensions
  | .serverAuth => if c.selectedPsk.isSome then .serverFinished else .certificateOrRequest
  | .serverCertificate => .serverCertificate
  | .serverVerify => .serverVerify
  | .serverFinished => .serverFinished
  | .clientStart =>
    if c.earlyAccepted then .endOfEarlyData
    else if c.initialRequest.isSome then .clientCertificate else .clientFinished
  | .clientCertificate => .clientCertificate
  | .clientVerify => .clientVerify
  | .clientFinished => .clientFinished
  | .connected => .connected

/-- RFC 8446 section 4.6.2: the unanswered post-handshake requests and the
response in progress. -/
def postOf (c : State) : Tls.PostAuth :=
  match c.response with
  | none => .idle (c.requests.map (·.context))
  | some r =>
    if r.awaitingVerify then .gotCertificate (c.requests.map (·.context)) true
    else if (r.certificate.map fun cert => cert.certificateList.isEmpty) = some true then
      .gotCertificate (c.requests.map (·.context)) false
    else .gotVerify (c.requests.map (·.context))

/-- The protocol's handshake progress an engine state stands for. -/
def progressOf (c : State) : Tls.HandshakeProgress where
  stage := stageOf c
  retried := c.retry.isSome
  psk := c.selectedPsk.isSome
  earlyAccepted := c.earlyAccepted
  certRequested := c.initialRequest.isSome
  postAuth := (findExt (helloOf c).exts 49).isSome
  post := postOf c

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false


/-- A post-handshake response in progress holds the Certificate it answers
with, and waits for exactly one of CertificateVerify or Finished. -/
def ResponseOk (r : AuthResponse) : Prop :=
  ∃ cert, r.certificate = some cert ∧
    ((r.awaitingVerify = true ∧ r.awaitingFinished = false ∧ cert.certificateList ≠ []) ∨
     (r.awaitingVerify = false ∧ r.awaitingFinished = true))

/-- Engine facts the replay needs: the completion flags follow the phase,
early acceptance is unset before EncryptedExtensions, request contexts are
distinct and remembered, and a response in progress is well formed. -/
structure Shape (c : State) : Prop where
  serverDone : c.serverFinished = true ↔ ServerDone c.phase
  clientDone : c.clientFinished = true ↔ c.phase = .connected
  beforeExtensions : c.phase = .start ∨ c.phase = .retryHello ∨ c.phase = .answerHello →
    c.earlyAccepted = false
  nodup : (c.requests.map (·.context)).Nodup
  known : ∀ r ∈ c.requests, r.context ∈ c.requestContexts
  response : ∀ r, c.response = some r → ResponseOk r

theorem Shape.start (now : Nat) : Shape ({ nowMs := now } : State) where
  serverDone := by simp [ServerDone]
  clientDone := by simp
  beforeExtensions := fun _ => rfl
  nodup := List.nodup_nil
  known := fun _ h => by cases h
  response := fun _ h => by cases h

theorem progressOf_start (now : Nat) : progressOf ({ nowMs := now } : State) = {} := rfl

/-! ## The fields a committed message changes -/

section Fields

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) (phase : Phase)

local macro "field" f:term : tactic => `(tactic| (
  rw [commitMessage_proj $f (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m <;>
    simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
      startResponse] <;>
    (repeat' split) <;> first | rfl | simp_all))

theorem commit_selectedPsk : (commitMessage w k cfg c s m phase).selectedPsk =
    match m with
    | .serverHello sh => if sh.random = w.retryRandom then c.selectedPsk
        else if (k.suite sh.cipherSuite).isSome then selectedIndex w sh else c.selectedPsk
    | _ => c.selectedPsk := by field (State.selectedPsk)

theorem commit_savedServerHello : (commitMessage w k cfg c s m phase).serverHello =
    match m with
    | .serverHello sh => if sh.random = w.retryRandom then c.serverHello
        else if (k.suite sh.cipherSuite).isSome then some sh else c.serverHello
    | _ => c.serverHello := by field (State.serverHello)

theorem commit_suite : (commitMessage w k cfg c s m phase).suite =
    match m with
    | .serverHello sh => if sh.random = w.retryRandom then c.suite
        else if (k.suite sh.cipherSuite).isSome then sh.cipherSuite else c.suite
    | _ => c.suite := by field (State.suite)

theorem commit_psk : (commitMessage w k cfg c s m phase).psk =
    match m with
    | .serverHello sh => if sh.random = w.retryRandom then c.psk
        else if (k.suite sh.cipherSuite).isSome then
          (selectedPsk w cfg (helloOf c) sh).map fun p => { p with secret := [] }
        else c.psk
    | _ => c.psk := by field (State.psk)

theorem commit_requestContexts : (commitMessage w k cfg c s m phase).requestContexts =
    match m with
    | .certificateRequest cr => c.requestContexts ++ [cr.context]
    | _ => c.requestContexts := by field (State.requestContexts)

theorem commit_requests : (commitMessage w k cfg c s m phase).requests =
    match m with
    | .certificateRequest cr => if c.phase = .connected then c.requests ++ [cr] else c.requests
    | .certificate cert => if c.phase = .connected then (startResponse w k cfg c s cert).requests
        else c.requests
    | _ => c.requests := by field (State.requests)

theorem commit_response : (commitMessage w k cfg c s m phase).response =
    match m with
    | .certificate cert => if c.phase = .connected then (startResponse w k cfg c s cert).response
        else c.response
    | .certificateVerify cv => if c.phase = .connected then
        c.response.map fun r =>
          { r with
            transcript := r.transcript ++ w.encode (.certificateVerify cv)
            awaitingVerify := false
            awaitingFinished := true }
        else c.response
    | .finished _ => if c.phase = .connected then none else c.response
    | _ => c.response := by field (State.response)

end Fields

theorem startResponse_found {w : Codec} {k : Crypto} {cfg : Config} {s : Side} {c : State} {cert : Certificate} {req : CertificateRequest}
    (found : c.requests.find? (fun r => r.context == cert.context) = some req) :
    (startResponse w k cfg c s cert).requests = c.requests.filter (fun r => r.context != cert.context) ∧
    (startResponse w k cfg c s cert).response = some
      { request := req
        transcript := c.initialTranscript ++ w.encode (.certificateRequest req) ++
          w.encode (.certificate cert)
        certificate := some cert
        key := certificateKey k cfg c s cert
        awaitingVerify := cert.certificateList != []
        awaitingFinished := cert.certificateList == [] } := by
  unfold startResponse
  rw [found]
  exact ⟨rfl, rfl⟩

/-! ## Reading the checks -/

theorem messageEvent_client (m : Body) : messageEvent .client m = ⟨false, m⟩ := by
  unfold messageEvent
  rw [decide_eq_false (by intro h; cases h)]

theorem messageEvent_server (m : Body) : messageEvent .server m = ⟨true, m⟩ := by
  unfold messageEvent
  rw [decide_eq_true rfl]

theorem has49 (es : List Extension) :
    ((findExt es 49).isSome = true ↔ Tls.HasExt es Tls.ExtType.postHandshakeAuth) :=
  has_iff es 49

/-- RFC 8446 section 4.2.11: a decoded pre_shared_key extension in a
ServerHello is a selected identity index. -/
theorem selectedIndex_isSome {w : Codec} (ext : CodecExtensions w) {sh : ServerHello}
    (decodes : ∀ e ∈ sh.exts, interpreted e.etype = true → (w.extension .sh e.etype e.data).isSome) :
    (selectedIndex w sh).isSome = true ↔ Tls.HasExt sh.exts Tls.ExtType.preSharedKey := by
  rw [show Tls.ExtType.preSharedKey = 41 from rfl, ← has_iff]
  unfold selectedIndex Has
  constructor
  · intro h
    cases hf : findExt sh.exts 41 with
    | none => rw [hf] at h; simp at h
    | some _ => rfl
  · intro h
    obtain ⟨bytes, hf⟩ := Option.isSome_iff_exists.mp h
    unfold findExt at hf
    obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp hf
    have member := List.mem_of_find?_eq_some found
    have kind : e.etype = 41 := by simpa using List.find?_some found
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (decodes e member (by rw [kind]; rfl))
    have parses := ext.sound .sh e.etype e.data v (by rw [kind]; rfl) hv
    rw [kind] at hv parses
    have hf' : findExt sh.exts 41 = some e.data := by unfold findExt; rw [found]; rfl
    rw [hf']
    simp only [Option.bind_some, hv]
    cases v <;> simp_all [ExtValue.Parses]

/-- RFC 8446 section 4.6.2: removing the answered request from distinct
contexts is the protocol's `erase`. -/
theorem map_filter_erase {l : List CertificateRequest} {x : Bytes}
    (nd : (l.map (·.context)).Nodup) :
    (l.filter (fun r => r.context != x)).map (·.context) = (l.map (·.context)).erase x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    obtain ⟨fresh, nd⟩ := nd
    by_cases h : a.context = x
    · subst h
      have keep : t.filter (fun r => r.context != a.context) = t := by
        apply List.filter_eq_self.mpr
        intro r mem
        have : r.context ≠ a.context := fun e => fresh (List.mem_map.mpr ⟨r, mem, e⟩)
        simpa using this
      simp [keep]
    · simp [h, ih nd]

theorem serverDone_progress {c : State} (done : ServerDone c.phase) :
    (progressOf c).serverFinished := by
  unfold Tls.HandshakeProgress.serverFinished
  simp only [progressOf, stageOf]
  rcases done with h | h | h | h | h <;> rw [h] <;> simp
  split_ifs <;> simp_all

theorem checked_of {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side} {m : Body}
    (checked : Good (handshakeChecks w k cfg c s m)) {p : Prop} {a : UInt8}
    (member : (p, a) ∈ messageChecks w k cfg c.nowMs c s m) : p :=
  checked (p, a) (List.mem_append_right _ member)

/-! ## One committed message -/

section Commit

variable {w : Codec} {k : Crypto} {cfg : Config} {c : State} {sender : Side} {phase : Phase}

local macro "fields" : tactic => `(tactic| (
  simp only [progressOf, stageOf, postOf, helloOf, commitMessage_phase, commit_retry,
    commit_selectedPsk, commit_earlyAccepted, commit_initialRequest, commit_hello, commit_response,
    commit_requests]))

local macro "shape_fields" : tactic => `(tactic| (
  simp only [commitMessage_phase, commit_serverFinished, commit_clientFinished,
    commit_earlyAccepted, commit_requests, commit_requestContexts, commit_response]))

/-- The phase and flags that do not change with a main-handshake message
before the connection completes. -/
theorem Shape.commitMain (shape : Shape c) {m : Body}
    (requests : (commitMessage w k cfg c sender m phase).requests = c.requests)
    (response : (commitMessage w k cfg c sender m phase).response = c.response)
    (contexts : c.requestContexts ⊆ (commitMessage w k cfg c sender m phase).requestContexts)
    (serverDone : (commitMessage w k cfg c sender m phase).serverFinished = true ↔ ServerDone phase)
    (clientDone : (commitMessage w k cfg c sender m phase).clientFinished = true ↔
      phase = .connected)
    (before : phase = .start ∨ phase = .retryHello ∨ phase = .answerHello →
      (commitMessage w k cfg c sender m phase).earlyAccepted = false) :
    Shape (commitMessage w k cfg c sender m phase) where
  serverDone := by rw [commitMessage_phase]; exact serverDone
  clientDone := by rw [commitMessage_phase]; exact clientDone
  beforeExtensions := by rw [commitMessage_phase]; exact before
  nodup := by rw [requests]; exact shape.nodup
  known := by rw [requests]; exact fun r mem => contexts (shape.known r mem)
  response := by rw [response]; exact shape.response

theorem commit_clientHello (shape : Shape c) {ch : ClientHello}
    (order : nextPhase w c sender (.clientHello ch) = some phase) :
    (progressOf c).Next (messageEvent sender (.clientHello ch))
        (progressOf (commitMessage w k cfg c sender (.clientHello ch) phase)) ∧
      Shape (commitMessage w k cfg c sender (.clientHello ch) phase) := by
  obtain ⟨rfl, hp, rfl⟩ := nextPhase_clientHello order
  have stage : (progressOf c).stage = .clientHello := by
    rcases hp with hp | hp <;> simp [progressOf, stageOf, hp]
  refine ⟨?_, ?_⟩
  · rw [messageEvent_client]
    have key : progressOf (commitMessage w k cfg c .client (.clientHello ch) .answerHello) =
        { progressOf c with stage := .serverHello, postAuth := (findExt ch.exts 49).isSome } := by
      fields
      simp
    rw [key]
    exact .clientHello _ ch _ stage (has49 ch.exts)
  · apply shape.commitMain <;> shape_fields
    · exact List.Subset.refl _
    · rw [shape.serverDone]; rcases hp with hp | hp <;> simp [ServerDone, hp]
    · rw [shape.clientDone]; rcases hp with hp | hp <;> simp [hp]
    · intro _
      exact shape.beforeExtensions (by rcases hp with hp | hp <;> simp [hp])

theorem commit_serverHello (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom) (shape : Shape c) {sh : ServerHello}
    (order : nextPhase w c sender (.serverHello sh) = some phase)
    (checked : Good (handshakeChecks w k cfg c sender (.serverHello sh))) :
    (progressOf c).Next (messageEvent sender (.serverHello sh))
        (progressOf (commitMessage w k cfg c sender (.serverHello sh) phase)) ∧
      Shape (commitMessage w k cfg c sender (.serverHello sh) phase) := by
  obtain ⟨rfl, hp, _⟩ := nextPhase_serverHello order
  simp only [nextPhase, hp] at order
  have stage : (progressOf c).stage = .serverHello := by simp [progressOf, stageOf, hp]
  have suite : (k.suite sh.cipherSuite).isSome = true :=
    checked_of checked (p := (k.suite sh.cipherSuite).isSome = true) (a := 47)
      (by simp [messageChecks, commonHelloChecks])
  rw [messageEvent_server]
  by_cases retry : sh.random = w.retryRandom
  · simp only [retry, ↓reduceIte] at order
    cases order
    have none_ : c.retry = none :=
      checked_of checked (p := c.retry = none) (a := 10)
        (by simp [messageChecks, RetryChecks, retry])
    have early : c.earlyAccepted = false := shape.beforeExtensions (Or.inr (Or.inr hp))
    refine ⟨?_, ?_⟩
    · have key : progressOf (commitMessage w k cfg c .server (.serverHello sh) .retryHello) =
          { progressOf c with stage := .clientHello, retried := true } := by
        fields
        simp [retry, early]
      rw [key]
      exact .retry _ sh stage (by simp [progressOf, none_])
        (by rw [Tls.ServerHello.IsRetry, ← retryRandom]; exact retry)
    · apply shape.commitMain <;> shape_fields
      · exact List.Subset.refl _
      · rw [shape.serverDone]; simp [ServerDone, hp]
      · rw [shape.clientDone]; simp [hp]
      · intro _; simp [retry]
  · simp only [retry, ↓reduceIte] at order
    cases order
    have decodes : ∀ e ∈ sh.exts, interpreted e.etype = true →
        (w.extension .sh e.etype e.data).isSome :=
      checked_of checked (a := 50)
        (by simp [messageChecks, ServerChecks, extChecks, retry])
    refine ⟨?_, ?_⟩
    · have key : progressOf (commitMessage w k cfg c .server (.serverHello sh) .encryptedExtensions) =
          { progressOf c with stage := .encryptedExtensions, psk := (selectedIndex w sh).isSome } := by
        fields
        simp [retry, suite]
      rw [key]
      exact .serverHello _ sh _ stage
        (by rw [Tls.ServerHello.IsRetry, ← retryRandom]; exact retry)
        (selectedIndex_isSome ext decodes)
    · apply shape.commitMain <;> shape_fields
      · exact List.Subset.refl _
      · rw [shape.serverDone]; simp [ServerDone, hp]
      · rw [shape.clientDone]; simp [hp]
      · intro h; simp at h

theorem commit_encryptedExtensions (shape : Shape c) {es : List Extension}
    (order : nextPhase w c sender (.encryptedExtensions es) = some phase) :
    (progressOf c).Next (messageEvent sender (.encryptedExtensions es))
        (progressOf (commitMessage w k cfg c sender (.encryptedExtensions es) phase)) ∧
      Shape (commitMessage w k cfg c sender (.encryptedExtensions es) phase) := by
  obtain ⟨rfl, hp, rfl⟩ := nextPhase_encryptedExtensions order
  have stage : (progressOf c).stage = .encryptedExtensions := by simp [progressOf, stageOf, hp]
  rw [messageEvent_server]
  refine ⟨?_, ?_⟩
  · have n := Tls.HandshakeProgress.Next.encryptedExtensions (progressOf c) es
      (decide (Has es 42)) stage (by rw [decide_eq_true_iff]; exact has_iff es 42)
    convert n using 1
    fields
    simp only [Tls.HandshakeProgress.mk.injEq, and_true]
    by_cases h : c.selectedPsk.isSome = true <;> simp [h]
  · apply shape.commitMain <;> shape_fields
    · exact List.Subset.refl _
    · rw [shape.serverDone]; simp [ServerDone, hp]
    · rw [shape.clientDone]; simp [hp]
    · intro h; simp at h

/-- The outstanding contexts grow by one request; the response is unchanged. -/
theorem postOf_request {c d : State} {cr : CertificateRequest}
    (response : d.response = c.response) (requests : d.requests = c.requests ++ [cr]) :
    postOf d = (postOf c).request cr.context := by
  unfold postOf
  rw [response, requests]
  cases c.response with
  | none => simp [Tls.PostAuth.request]
  | some r => simp only []; split_ifs <;> simp [Tls.PostAuth.request]

theorem commit_certificateRequest (shape : Shape c) {cr : CertificateRequest}
    (order : nextPhase w c sender (.certificateRequest cr) = some phase)
    (checked : Good (handshakeChecks w k cfg c sender (.certificateRequest cr))) :
    (progressOf c).Next (messageEvent sender (.certificateRequest cr))
        (progressOf (commitMessage w k cfg c sender (.certificateRequest cr) phase)) ∧
      Shape (commitMessage w k cfg c sender (.certificateRequest cr) phase) := by
  obtain ⟨rfl, ⟨hp, rfl⟩ | ⟨hp, rfl⟩⟩ := nextPhase_certificateRequest order
  · simp only [nextPhase, hp] at order
    have noPsk : c.selectedPsk = none := by
      by_contra h; simp [h] at order
    have stage : (progressOf c).stage = .certificateOrRequest := by
      simp [progressOf, stageOf, hp, noPsk]
    rw [messageEvent_server]
    refine ⟨?_, ?_⟩
    · have key : progressOf (commitMessage w k cfg c .server (.certificateRequest cr)
          .serverCertificate) =
          { progressOf c with stage := .serverCertificate, certRequested := true } := by
        fields
        simp [hp]
      rw [key]
      exact .request _ cr stage
    · refine shape.commitMain ?_ ?_ ?_ ?_ ?_ ?_
      · shape_fields; simp [hp]
      · shape_fields
      · shape_fields; exact fun x mem => List.mem_append_left _ mem
      · shape_fields; rw [shape.serverDone, hp]; simp [ServerDone]
      · shape_fields; rw [shape.clientDone, hp]; simp
      · intro h; simp at h
  · have post : (findExt (helloOf c).exts 49).isSome = true :=
      checked_of checked (p := c.phase = .connected → Has (helloOf c).exts 49) (a := 10)
        (by simp [messageChecks, requestChecks]) hp
    have fresh : cr.context ∉ c.requestContexts :=
      checked_of checked (a := 47) (by simp [messageChecks, requestChecks])
    have stage : (progressOf c).stage = .connected := by simp [progressOf, stageOf, hp]
    rw [messageEvent_server]
    refine ⟨?_, ?_⟩
    · have key : progressOf (commitMessage w k cfg c .server (.certificateRequest cr) .connected) =
          { progressOf c with post := (progressOf c).post.request cr.context } := by
        have p := postOf_request (c := c) (cr := cr)
          (d := commitMessage w k cfg c .server (.certificateRequest cr) .connected)
          (by rw [commit_response]) (by rw [commit_requests]; simp [hp])
        unfold progressOf
        rw [p]
        fields
        simp [hp]
      rw [key]
      exact .postRequest _ cr stage post
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · shape_fields; (rw [← hp]; exact shape.serverDone)
      · shape_fields; simpa [hp] using shape.clientDone
      · shape_fields; intro h; simp at h
      · shape_fields
        simp only [hp, ↓reduceIte]
        rw [List.map_append, List.nodup_append]
        refine ⟨shape.nodup, by simp, ?_⟩
        intro a ma b mb
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at mb
        subst mb
        intro e
        obtain ⟨r, mem, rfl⟩ := List.mem_map.mp ma
        exact fresh (e ▸ shape.known r mem)
      · shape_fields
        simp only [hp, ↓reduceIte]
        intro r mem
        rcases List.mem_append.mp mem with mem | mem
        · exact List.mem_append_left _ (shape.known r mem)
        · simp only [List.mem_singleton] at mem
          subst mem
          simp
      · shape_fields; exact shape.response

theorem commit_newSessionTicket (shape : Shape c) {t : NewSessionTicket}
    (order : nextPhase w c sender (.newSessionTicket t) = some phase) :
    (progressOf c).Next (messageEvent sender (.newSessionTicket t))
        (progressOf (commitMessage w k cfg c sender (.newSessionTicket t) phase)) ∧
      Shape (commitMessage w k cfg c sender (.newSessionTicket t) phase) := by
  obtain ⟨rfl, rfl, allowed⟩ := nextPhase_newSessionTicket order
  rw [messageEvent_server]
  refine ⟨?_, ?_⟩
  · have key : progressOf (commitMessage w k cfg c .server (.newSessionTicket t) c.phase) =
        progressOf c := by
      fields
    rw [key]
    refine .ticket _ t ?_
    rcases allowed with done | ⟨done, none_⟩
    · exact Or.inl (by simp [progressOf, stageOf, shape.clientDone.mp done])
    · exact Or.inr ⟨serverDone_progress (shape.serverDone.mp done), by simp [progressOf, none_]⟩
  · apply shape.commitMain <;> shape_fields
    · exact List.Subset.refl _
    · exact shape.serverDone
    · exact shape.clientDone
    · exact shape.beforeExtensions

theorem commit_keyUpdate (shape : Shape c) {r : UInt8}
    (order : nextPhase w c sender (.keyUpdate r) = some phase) :
    (progressOf c).Next (messageEvent sender (.keyUpdate r))
        (progressOf (commitMessage w k cfg c sender (.keyUpdate r) phase)) ∧
      Shape (commitMessage w k cfg c sender (.keyUpdate r) phase) := by
  obtain ⟨rfl, server, client⟩ := nextPhase_keyUpdate order
  have key : progressOf (commitMessage w k cfg c sender (.keyUpdate r) c.phase) = progressOf c := by
    fields
  refine ⟨?_, ?_⟩
  · rw [key]
    cases sender with
    | server =>
      rw [messageEvent_server]
      exact .serverKeyUpdate _ r (serverDone_progress (shape.serverDone.mp (server rfl)))
    | client =>
      rw [messageEvent_client]
      obtain ⟨done, none_⟩ := client rfl
      exact .clientKeyUpdate _ r (c.requests.map (·.context))
        (by simp [progressOf, stageOf, shape.clientDone.mp done])
        (by simp [progressOf, postOf, none_])
  · apply shape.commitMain <;> shape_fields
    · exact List.Subset.refl _
    · exact shape.serverDone
    · exact shape.clientDone
    · exact shape.beforeExtensions

theorem commit_certificate (shape : Shape c) {cert : Certificate}
    (order : nextPhase w c sender (.certificate cert) = some phase)
    (checked : Good (handshakeChecks w k cfg c sender (.certificate cert))) :
    (progressOf c).Next (messageEvent sender (.certificate cert))
        (progressOf (commitMessage w k cfg c sender (.certificate cert) phase)) ∧
      Shape (commitMessage w k cfg c sender (.certificate cert) phase) := by
  rcases nextPhase_certificate order with ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, _⟩ | ⟨rfl, hp, rfl⟩
  · -- The server's main-handshake Certificate.
    have notConn : c.phase ≠ .connected := by rcases hp with hp | hp <;> simp [hp]
    have stage : (progressOf c).stage = .certificateOrRequest ∨
        (progressOf c).stage = .serverCertificate := by
      rcases hp with hp | hp
      · simp only [nextPhase, hp] at order
        have noPsk : c.selectedPsk = none := by
          by_contra h; simp [h] at order
        left; simp [progressOf, stageOf, hp, noPsk]
      · right; simp [progressOf, stageOf, hp]
    rw [messageEvent_server]
    refine ⟨?_, ?_⟩
    · have key : progressOf (commitMessage w k cfg c .server (.certificate cert) .serverVerify) =
          { progressOf c with stage := .serverVerify } := by
        fields
        simp [notConn]
      rw [key]
      exact .serverCertificate _ cert stage
    · refine shape.commitMain ?_ ?_ ?_ ?_ ?_ ?_
      · shape_fields <;> simp [notConn]
      · shape_fields <;> simp [notConn]
      · shape_fields <;> exact List.Subset.refl _
      · shape_fields <;> rw [shape.serverDone] <;> rcases hp with hp | hp <;> simp [ServerDone, hp]
      · shape_fields <;> rw [shape.clientDone] <;> simp [notConn]
      · intro h; simp at h
  · -- The client's main-handshake Certificate.
    have notConn : c.phase ≠ .connected := by rcases hp with hp | hp <;> simp [hp]
    have info : (c.phase = .clientCertificate ∨
        (c.phase = .clientStart ∧ c.earlyAccepted = false ∧ c.initialRequest.isSome = true)) ∧
        phase = (if cert.certificateList = [] then .clientFinished else .clientVerify) := by
      rcases hp with hp | hp
      · simp only [nextPhase, hp] at order
        by_cases g : c.earlyAccepted = false ∧ c.initialRequest.isSome = true
        · simp only [g, and_self, ↓reduceIte, Option.some.injEq] at order
          exact ⟨Or.inr ⟨hp, g⟩, order.symm⟩
        · simp [g] at order
      · simp only [nextPhase, hp] at order
        exact ⟨Or.inl hp, (Option.some.inj order).symm⟩
    obtain ⟨where_, rfl⟩ := info
    have stage : (progressOf c).stage = .clientCertificate := by
      rcases where_ with hp | ⟨hp, early, req⟩
      · simp [progressOf, stageOf, hp]
      · simp [progressOf, stageOf, hp, early, req]
    have done : ServerDone c.phase := by
      rcases where_ with hp | ⟨hp, _⟩ <;> simp [ServerDone, hp]
    rw [messageEvent_client]
    refine ⟨?_, ?_⟩
    · have n := Tls.HandshakeProgress.Next.clientCertificate (progressOf c) cert stage
      convert n using 1
      fields
      simp only [notConn, ite_false, Tls.HandshakeProgress.mk.injEq, and_true]
      cases h : cert.certificateList <;> simp [h, progressOf]
    · refine shape.commitMain ?_ ?_ ?_ ?_ ?_ ?_
      · shape_fields <;> simp [notConn]
      · shape_fields <;> simp [notConn]
      · shape_fields <;> exact List.Subset.refl _
      · shape_fields <;> rw [shape.serverDone] <;> simp only [done, true_iff] <;>
          split <;> simp [ServerDone]
      · shape_fields <;> rw [shape.clientDone] <;> simp only [notConn, false_iff] <;>
          split <;> simp
      · intro h; split at h <;> simp at h
  · -- A post-handshake Certificate answering an outstanding request.
    simp only [nextPhase, hp] at order
    have idle : c.response = none := by
      by_contra h; simp [h] at order
    have requested : (if Side.client = Side.server then cert.context = []
        else (requestFor c .client cert.context).isSome = true) :=
      checked_of checked (a := 47) (by simp [messageChecks, certificateChecks])
    simp only [reduceCtorEq, ite_false] at requested
    unfold requestFor at requested
    simp only [reduceCtorEq, ite_false, hp, ite_true] at requested
    obtain ⟨req, found⟩ := Option.isSome_iff_exists.mp requested
    obtain ⟨requests', response'⟩ := startResponse_found (w := w) (k := k) (cfg := cfg) (s := .client) found
    have member : cert.context ∈ c.requests.map (·.context) := by
      have := List.find?_some found
      simp only [beq_iff_eq] at this
      exact List.mem_map.mpr ⟨req, List.mem_of_find?_eq_some found, this⟩
    have erased := map_filter_erase (x := cert.context) shape.nodup
    have stage : (progressOf c).stage = .connected := by simp [progressOf, stageOf, hp]
    rw [messageEvent_client]
    refine ⟨?_, ?_⟩
    · have key : progressOf (commitMessage w k cfg c .client (.certificate cert) .connected) =
          { progressOf c with
            post := .gotCertificate ((c.requests.map (·.context)).erase cert.context)
              (!cert.certificateList.isEmpty) } := by
        fields
        simp only [hp, ite_true, requests', response', erased]
        cases h : cert.certificateList <;> simp [h, progressOf]
      rw [key]
      exact .postCertificate _ cert _ stage (by simp [progressOf, postOf, idle]) member
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · shape_fields <;> rw [← hp] <;> exact shape.serverDone
      · shape_fields <;> simpa [hp] using shape.clientDone
      · shape_fields <;> intro h <;> simp at h
      · shape_fields <;> simp only [hp, ite_true, requests', erased] <;> exact shape.nodup.erase _
      · shape_fields <;> simp only [hp, ite_true, requests', List.mem_filter] <;>
          exact fun r mem => shape.known r mem.1
      · shape_fields <;> simp only [hp, ite_true, response', Option.some.injEq] <;>
          rintro r rfl <;> refine ⟨cert, rfl, ?_⟩ <;> cases h : cert.certificateList <;> simp [h]

theorem commit_certificateVerify (shape : Shape c) {cv : CertificateVerify}
    (order : nextPhase w c sender (.certificateVerify cv) = some phase) :
    (progressOf c).Next (messageEvent sender (.certificateVerify cv))
        (progressOf (commitMessage w k cfg c sender (.certificateVerify cv) phase)) ∧
      Shape (commitMessage w k cfg c sender (.certificateVerify cv) phase) := by
  rcases nextPhase_certificateVerify order with ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩ | ⟨rfl, hp, rfl⟩
  · rw [messageEvent_server]
    refine ⟨?_, ?_⟩
    · have key : progressOf (commitMessage w k cfg c .server (.certificateVerify cv) .serverFinished) =
          { progressOf c with stage := .serverFinished } := by
        fields
        simp [hp]
      rw [key]
      exact .serverVerify _ cv (by simp [progressOf, stageOf, hp])
    · refine shape.commitMain ?_ ?_ ?_ ?_ ?_ ?_
      · shape_fields
      · shape_fields <;> simp [hp]
      · shape_fields <;> exact List.Subset.refl _
      · shape_fields <;> rw [shape.serverDone, hp] <;> simp [ServerDone]
      · shape_fields <;> rw [shape.clientDone, hp] <;> simp
      · intro h; simp at h
  · rw [messageEvent_client]
    refine ⟨?_, ?_⟩
    · have key : progressOf (commitMessage w k cfg c .client (.certificateVerify cv) .clientFinished) =
          { progressOf c with stage := .clientFinished } := by
        fields
        simp [hp]
      rw [key]
      exact .clientVerify _ cv (by simp [progressOf, stageOf, hp])
    · refine shape.commitMain ?_ ?_ ?_ ?_ ?_ ?_
      · shape_fields
      · shape_fields <;> simp [hp]
      · shape_fields <;> exact List.Subset.refl _
      · shape_fields <;> rw [shape.serverDone, hp] <;> simp [ServerDone]
      · shape_fields <;> rw [shape.clientDone, hp] <;> simp
      · intro h; simp at h
  · simp only [nextPhase, hp] at order
    obtain ⟨r, current, verifying⟩ : ∃ r, c.response = some r ∧ r.awaitingVerify = true := by
      cases h : c.response with
      | none => simp [h] at order
      | some r =>
        refine ⟨r, rfl, ?_⟩
        by_contra v; simp [h, v] at order
    obtain ⟨cert, certified, shapeOk⟩ := shape.response r current
    obtain ⟨_, _, nonEmpty⟩ : r.awaitingVerify = true ∧ r.awaitingFinished = false ∧
        cert.certificateList ≠ [] := by
      rcases shapeOk with ok | ⟨bad, _⟩
      · exact ok
      · rw [verifying] at bad; cases bad
    rw [messageEvent_client]
    refine ⟨?_, ?_⟩
    · have key : progressOf (commitMessage w k cfg c .client (.certificateVerify cv) .connected) =
          { progressOf c with post := .gotVerify (c.requests.map (·.context)) } := by
        fields
        simp [hp, current, certified, nonEmpty]
      rw [key]
      exact .postVerify _ cv _ (by simp [progressOf, stageOf, hp])
        (by simp [progressOf, postOf, current, verifying])
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · shape_fields <;> rw [← hp] <;> exact shape.serverDone
      · shape_fields <;> simpa [hp] using shape.clientDone
      · shape_fields <;> intro h <;> simp at h
      · shape_fields <;> exact shape.nodup
      · shape_fields <;> exact shape.known
      · shape_fields <;> simp only [hp, ite_true, current, Option.map_some, Option.some.injEq] <;>
          rintro r' rfl <;> exact ⟨cert, certified, Or.inr ⟨rfl, rfl⟩⟩

theorem commit_finished (shape : Shape c) {v : Bytes}
    (order : nextPhase w c sender (.finished v) = some phase) :
    (progressOf c).Next (messageEvent sender (.finished v))
        (progressOf (commitMessage w k cfg c sender (.finished v) phase)) ∧
      Shape (commitMessage w k cfg c sender (.finished v) phase) := by
  rcases nextPhase_finished order with ⟨rfl, hp, rfl⟩ | ⟨rfl, ⟨hp, rfl⟩ | ⟨hp, rfl⟩⟩
  · -- The server's Finished.
    have notConn : c.phase ≠ .connected := by rcases hp with hp | hp <;> simp [hp]
    have stage : (progressOf c).stage = .serverFinished := by
      rcases hp with hp | hp
      · simp only [nextPhase, hp] at order
        have psk : c.selectedPsk.isSome = true := by
          by_contra h; simp [h] at order
        simp [progressOf, stageOf, hp, psk]
      · simp [progressOf, stageOf, hp]
    rw [messageEvent_server]
    refine ⟨?_, ?_⟩
    · have n := Tls.HandshakeProgress.Next.serverFinished (progressOf c) v stage
      convert n using 1
      fields
      simp [notConn, Tls.HandshakeProgress.afterServerFinished]
    · refine shape.commitMain ?_ ?_ ?_ ?_ ?_ ?_
      · shape_fields
      · shape_fields <;> simp [notConn]
      · shape_fields <;> exact List.Subset.refl _
      · shape_fields <;> simp [notConn, ServerDone]
      · shape_fields <;> simp only [notConn, ite_false, reduceCtorEq, ite_true] <;>
          rw [shape.clientDone] <;> simp [notConn]
      · intro h; simp at h
  · -- The client's main Finished.
    have notConn : c.phase ≠ .connected := by rcases hp with hp | hp <;> simp [hp]
    have stage : (progressOf c).stage = .clientFinished := by
      rcases hp with hp | hp
      · simp only [nextPhase, hp] at order
        have g : c.earlyAccepted = false ∧ c.initialRequest = none := by
          by_contra h; simp [h] at order
        simp [progressOf, stageOf, hp, g.1, g.2]
      · simp [progressOf, stageOf, hp]
    have done : ServerDone c.phase := by rcases hp with hp | hp <;> simp [ServerDone, hp]
    rw [messageEvent_client]
    refine ⟨?_, ?_⟩
    · have key : progressOf (commitMessage w k cfg c .client (.finished v) .connected) =
          { progressOf c with stage := .connected } := by
        fields
        simp [notConn]
      rw [key]
      exact .clientFinished _ v stage
    · refine shape.commitMain ?_ ?_ ?_ ?_ ?_ ?_
      · shape_fields
      · shape_fields <;> simp [notConn]
      · shape_fields <;> exact List.Subset.refl _
      · shape_fields
        simp only [notConn, ite_false, reduceCtorEq]
        rw [shape.serverDone]
        exact ⟨fun _ => by simp [ServerDone], fun _ => done⟩
      · shape_fields <;> simp [notConn]
      · intro h; simp at h
  · -- A post-handshake Finished ending a response.
    simp only [nextPhase, hp] at order
    obtain ⟨r, current, finishing⟩ : ∃ r, c.response = some r ∧ r.awaitingFinished = true := by
      cases h : c.response with
      | none => simp [h] at order
      | some r =>
        refine ⟨r, rfl, ?_⟩
        by_contra f; simp [h, f] at order
    obtain ⟨cert, certified, shapeOk⟩ := shape.response r current
    have verified : r.awaitingVerify = false := by
      rcases shapeOk with ⟨_, bad, _⟩ | ⟨ok, _⟩
      · rw [finishing] at bad; cases bad
      · exact ok
    rw [messageEvent_client]
    refine ⟨?_, ?_⟩
    · have key : progressOf (commitMessage w k cfg c .client (.finished v) .connected) =
          { progressOf c with post := .idle (c.requests.map (·.context)) } := by
        fields
        simp [hp]
      rw [key]
      refine .postFinished _ v _ (by simp [progressOf, stageOf, hp]) ?_
      simp only [progressOf, postOf, current, verified, certified]
      cases h : cert.certificateList.isEmpty <;> simp [h]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · shape_fields <;> simp only [hp, ↓reduceIte] <;> rw [← hp] <;> exact shape.serverDone
      · shape_fields <;> simpa [hp] using shape.clientDone
      · shape_fields <;> intro h <;> simp at h
      · shape_fields <;> exact shape.nodup
      · shape_fields <;> exact shape.known
      · shape_fields <;> simp [hp]

theorem commit_endOfEarlyData (shape : Shape c)
    (order : nextPhase w c sender .endOfEarlyData = some phase)
    (checked : Good (handshakeChecks w k cfg c sender .endOfEarlyData)) :
    (progressOf c).Next (messageEvent sender .endOfEarlyData)
        (progressOf (commitMessage w k cfg c sender .endOfEarlyData phase)) ∧
      Shape (commitMessage w k cfg c sender .endOfEarlyData phase) := by
  obtain ⟨rfl, hp, _⟩ := nextPhase_endOfEarlyData order
  simp only [nextPhase, hp] at order
  have early : c.earlyAccepted = true ∧ c.earlyEnded = false :=
    checked_of checked (a := 10) (by simp [messageChecks])
  have stage : (progressOf c).stage = .endOfEarlyData := by
    simp [progressOf, stageOf, hp, early.1]
  have phaseIs := (Option.some.inj order).symm
  subst phaseIs
  rw [messageEvent_client]
  refine ⟨?_, ?_⟩
  · have n := Tls.HandshakeProgress.Next.endOfEarlyData (progressOf c) stage
    convert n using 1
    fields
    by_cases h : c.initialRequest.isSome = true <;> simp [h, progressOf]
  · refine shape.commitMain ?_ ?_ ?_ ?_ ?_ ?_
    · shape_fields
    · shape_fields
    · shape_fields <;> exact List.Subset.refl _
    · shape_fields <;> rw [shape.serverDone, hp] <;> split <;> simp [ServerDone]
    · shape_fields <;> rw [shape.clientDone, hp] <;> split <;> simp
    · intro h; split at h <;> simp at h

/-- Every committed message is the protocol's next message, and the engine
facts carry over. -/
theorem commit_progress (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom) (shape : Shape c) {m : Body}
    (order : nextPhase w c sender m = some phase)
    (checked : Good (handshakeChecks w k cfg c sender m)) :
    (progressOf c).Next (messageEvent sender m)
        (progressOf (commitMessage w k cfg c sender m phase)) ∧
      Shape (commitMessage w k cfg c sender m phase) := by
  cases m with
  | clientHello ch => exact commit_clientHello shape order
  | serverHello sh => exact commit_serverHello ext retryRandom shape order checked
  | encryptedExtensions es => exact commit_encryptedExtensions shape order
  | certificateRequest cr => exact commit_certificateRequest shape order checked
  | certificate cert => exact commit_certificate shape order checked
  | certificateVerify cv => exact commit_certificateVerify shape order
  | finished v => exact commit_finished shape order
  | endOfEarlyData => exact commit_endOfEarlyData shape order checked
  | newSessionTicket t => exact commit_newSessionTicket shape order
  | keyUpdate r => exact commit_keyUpdate shape order

end Commit

/-! ## Steps that commit no message -/

/-- The fields `progressOf` and `Shape` read. -/
structure Keeps (c d : State) : Prop where
  phase : d.phase = c.phase
  retry : d.retry = c.retry
  selectedPsk : d.selectedPsk = c.selectedPsk
  earlyAccepted : d.earlyAccepted = c.earlyAccepted
  initialRequest : d.initialRequest = c.initialRequest
  hello : d.hello = c.hello
  response : d.response = c.response
  requests : d.requests = c.requests
  requestContexts : d.requestContexts = c.requestContexts
  serverFinished : d.serverFinished = c.serverFinished
  clientFinished : d.clientFinished = c.clientFinished
  serverHello : d.serverHello = c.serverHello
  suite : d.suite = c.suite
  psk : d.psk = c.psk

theorem Keeps.refl (c : State) : Keeps c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keeps.progress {c d : State} (v : Keeps c d) : progressOf d = progressOf c := by
  simp only [progressOf, stageOf, postOf, helloOf, v.phase, v.retry, v.selectedPsk,
    v.earlyAccepted, v.initialRequest, v.hello, v.response, v.requests]

theorem Keeps.shape {c d : State} (v : Keeps c d) (shape : Shape c) : Shape d where
  serverDone := by rw [v.serverFinished, v.phase]; exact shape.serverDone
  clientDone := by rw [v.clientFinished, v.phase]; exact shape.clientDone
  beforeExtensions := by rw [v.earlyAccepted, v.phase]; exact shape.beforeExtensions
  nodup := by rw [v.requests]; exact shape.nodup
  known := by rw [v.requests, v.requestContexts]; exact shape.known
  response := by rw [v.response]; exact shape.response

theorem Keeps.trans {c d e : State} (a : Keeps c d) (b : Keeps d e) : Keeps c e :=
  ⟨b.phase.trans a.phase, b.retry.trans a.retry, b.selectedPsk.trans a.selectedPsk,
    b.earlyAccepted.trans a.earlyAccepted, b.initialRequest.trans a.initialRequest,
    b.hello.trans a.hello, b.response.trans a.response, b.requests.trans a.requests,
    b.requestContexts.trans a.requestContexts, b.serverFinished.trans a.serverFinished,
    b.clientFinished.trans a.clientFinished, b.serverHello.trans a.serverHello,
    b.suite.trans a.suite, b.psk.trans a.psk⟩

theorem Keeps.write {c d : State} (same : SameButWrite c d) : Keeps c d := by
  unfold SameButWrite at same
  rw [same]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem commit_keeps {w : Codec} {k : Crypto} {cfg : Config} {c d : State} (s : Side) (m : Body)
    (phase : Phase) (same : SameButWrite c d) :
    Keeps (commitMessage w k cfg c s m phase) (commitMessage w k cfg d s m phase) := by
  unfold SameButWrite at same
  rw [same]
  constructor <;>
    simp only [commitMessage_phase, commit_retry, commit_selectedPsk, commit_earlyAccepted,
      commit_initialRequest, commit_hello, commit_response, commit_requests,
      commit_requestContexts, commit_serverFinished, commit_clientFinished,
      commit_savedServerHello, commit_suite, commit_psk] <;>
    cases m <;> simp [startResponse] <;> split_ifs <;> (try split) <;> rfl

/-! ## The handshake events of a trace -/

def obsEvents (obs : List Obs) : List Tls.HandshakeEvent :=
  obs.filterMap fun o => match o with
    | .handshake e => some e
    | _ => none

theorem hist_pushAll (snap : List Bytes) (tr : List Tls.RuntimeStep) (obs : List Obs) :
    hist (pushAll snap tr obs) = hist tr ++ obsEvents obs := by
  induction obs generalizing tr with
  | nil => simp [pushAll_nil, obsEvents]
  | cons o rest ih =>
    rw [pushAll_cons, ih]
    simp only [hist, Tls.runtimeHistory, push, List.filterMap_append]
    cases o <;> simp [Obs.steps, Obs.event, obsEvents]

theorem committed_events (w : Codec) (cfg : Config) (c : State) (s : Side) (m : Body) :
    obsEvents (committedObs w cfg c s m) = [messageEvent s m] := by
  cases m <;> simp only [committedObs, messageObs] <;> (try split) <;> (try split) <;>
    simp [obsEvents]

/-! ## The ServerHello held until EncryptedExtensions -/

/-- RFC 8446 sections 4.1.3, 4.2.11 and 7.1: while a connection waits for
EncryptedExtensions, the state holds the ServerHello that is the log's last
hello, with no hello after it, and the PSK index, cipher suite and
secret-erased PSK it selected, as `installHandshake` set them. -/
def HeldHello (w : Codec) (cfg : Config) (c : State) (history : List Tls.HandshakeEvent) : Prop :=
  c.phase = .encryptedExtensions →
    ∃ sh before after, c.serverHello = some sh ∧ sh.random ≠ w.retryRandom ∧
      history = before ++ ⟨true, .serverHello sh⟩ :: after ∧
      Tls.historyClientHellos after = [] ∧ Tls.historyServerHellos after = [] ∧
      c.selectedPsk = selectedIndex w sh ∧ c.suite = sh.cipherSuite ∧
      c.psk = (selectedPsk w cfg (helloOf c) sh).map fun p => { p with secret := [] }

theorem HeldHello.keep {w : Codec} {cfg : Config} {c d : State} {history : List Tls.HandshakeEvent}
    (held : HeldHello w cfg c history) (v : Keeps c d) : HeldHello w cfg d history := by
  intro hp
  obtain ⟨sh, before, after, saved, notRetry, split, noCh, noSh, sel, suite, psk⟩ :=
    held (v.phase.symm.trans hp)
  have hello : helloOf d = helloOf c := by simp only [helloOf, v.hello]
  exact ⟨sh, before, after, v.serverHello.trans saved, notRetry, split, noCh, noSh,
    v.selectedPsk.trans sel, v.suite.trans suite, by rw [v.psk, psk, hello]⟩

/-- Section 4: a message that leaves the connection waiting for
EncryptedExtensions is a ServerHello answering the ClientHello, or a
message that keeps the phase (KeyUpdate and NewSessionTicket). -/
theorem nextPhase_toEncryptedExtensions {w : Codec} {c : State} {s : Side} {m : Body}
    (order : nextPhase w c s m = some .encryptedExtensions) :
    (∃ sh, m = .serverHello sh ∧ s = .server ∧ c.phase = .answerHello ∧
      sh.random ≠ w.retryRandom) ∨
    (c.phase = .encryptedExtensions ∧ ((∃ r, m = .keyUpdate r) ∨ ∃ t, m = .newSessionTicket t)) := by
  cases m with
  | clientHello ch => cases (nextPhase_clientHello order).2.2
  | serverHello sh =>
    obtain ⟨rfl, hp, _⟩ := nextPhase_serverHello order
    simp only [nextPhase, hp] at order
    refine Or.inl ⟨sh, rfl, rfl, hp, fun h => ?_⟩
    simp [h] at order
  | encryptedExtensions es => cases (nextPhase_encryptedExtensions order).2.2
  | certificateRequest cr =>
    rcases (nextPhase_certificateRequest order).2 with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | certificate cert =>
    rcases nextPhase_certificate order with ⟨_, _, h⟩ | ⟨_, _, h | h⟩ | ⟨_, _, h⟩ <;> cases h
  | certificateVerify cv =>
    rcases nextPhase_certificateVerify order with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | finished v =>
    rcases nextPhase_finished order with ⟨_, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h
  | endOfEarlyData =>
    rcases (nextPhase_endOfEarlyData order).2.2 with h | h <;> cases h
  | newSessionTicket t => exact Or.inr ⟨(nextPhase_newSessionTicket order).2.1.symm, Or.inr ⟨t, rfl⟩⟩
  | keyUpdate r => exact Or.inr ⟨(nextPhase_keyUpdate order).1.symm, Or.inl ⟨r, rfl⟩⟩

/-- One committed message keeps `HeldHello`: a ServerHello sets it, and a
KeyUpdate or NewSessionTicket changes none of its fields and adds no hello
to the log. -/
theorem HeldHello.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {phase : Phase} {history : List Tls.HandshakeEvent}
    (held : HeldHello w cfg c history) (order : nextPhase w c s m = some phase)
    (checked : Good (handshakeChecks w k cfg c s m)) :
    HeldHello w cfg (commitMessage w k cfg c s m phase) (history ++ [messageEvent s m]) := by
  intro hp
  rw [commitMessage_phase] at hp
  subst hp
  rcases nextPhase_toEncryptedExtensions order with ⟨sh, rfl, rfl, _, notRetry⟩ | ⟨hp, kind⟩
  · have suite : (k.suite sh.cipherSuite).isSome = true :=
      checked_of checked (p := (k.suite sh.cipherSuite).isSome = true) (a := 47)
        (by simp [messageChecks, commonHelloChecks])
    have hello : helloOf (commitMessage w k cfg c .server (.serverHello sh) .encryptedExtensions) =
        helloOf c := by simp only [helloOf, commit_hello]
    refine ⟨sh, history, [], ?_, notRetry, by rw [messageEvent_server], rfl, rfl, ?_, ?_, ?_⟩
    · simp [commit_savedServerHello, notRetry, suite]
    · simp [commit_selectedPsk, notRetry, suite]
    · simp [commit_suite, notRetry, suite]
    · rw [hello]
      simp [commit_psk, notRetry, suite]
  · obtain ⟨sh, before, after, saved, notRetry, split, noCh, noSh, sel, suite, psk⟩ := held hp
    have quiet : Tls.historyClientHellos [messageEvent s m] = [] ∧
        Tls.historyServerHellos [messageEvent s m] = [] := by
      rcases kind with ⟨r, rfl⟩ | ⟨t, rfl⟩ <;> cases s <;>
        simp [messageEvent, Tls.historyClientHellos, Tls.historyServerHellos]
    have hello : helloOf (commitMessage w k cfg c s m .encryptedExtensions) = helloOf c := by
      rcases kind with ⟨r, rfl⟩ | ⟨t, rfl⟩ <;> simp only [helloOf, commit_hello]
    refine ⟨sh, before, after ++ [messageEvent s m], ?_, notRetry, by rw [split]; simp, ?_, ?_,
      ?_, ?_, ?_⟩
    · rcases kind with ⟨r, rfl⟩ | ⟨t, rfl⟩ <;> simp only [commit_savedServerHello, saved]
    · simp only [Tls.historyClientHellos, List.filterMap_append] at noCh quiet ⊢
      rw [noCh, quiet.1]; rfl
    · simp only [Tls.historyServerHellos, List.filterMap_append] at noSh quiet ⊢
      rw [noSh, quiet.2]; rfl
    · rcases kind with ⟨r, rfl⟩ | ⟨t, rfl⟩ <;> simp only [commit_selectedPsk, sel]
    · rcases kind with ⟨r, rfl⟩ | ⟨t, rfl⟩ <;> simp only [commit_suite, suite]
    · rw [hello]
      rcases kind with ⟨r, rfl⟩ | ⟨t, rfl⟩ <;> simp only [commit_psk, psk]

/-! ## The invariant -/

/-- The handshake log of a trace replays through the protocol's message
order, and while the connection runs it replays to `progressOf` of the
state, and a state waiting for EncryptedExtensions holds the log's last
ServerHello (`HeldHello`). -/
def Replays (w : Codec) (cfg : Config) (c : State) (tr : List Tls.RuntimeStep) : Prop :=
  (∃ s, Tls.HandshakeHistory (hist tr) s) ∧
  (c.failed = false → Tls.HandshakeHistory (hist tr) (progressOf c) ∧ Shape c ∧
    HeldHello w cfg c (hist tr))

theorem Replays.start {w : Codec} {cfg : Config} (now : Nat) :
    Replays w cfg ({ nowMs := now } : State) [] :=
  ⟨⟨{}, .start⟩, fun _ => ⟨by rw [progressOf_start]; exact .start, Shape.start now,
    fun h => by cases h⟩⟩

theorem Replays.quiet {w : Codec} {cfg : Config} {c d : State} {tr : List Tls.RuntimeStep}
    {obs : List Obs}
    (rep : Replays w cfg c tr) (quiet : obsEvents obs = [])
    (keep : d.failed = false → c.failed = false ∧ Keeps c d) (snap : List Bytes) :
    Replays w cfg d (pushAll snap tr obs) := by
  rw [Replays, hist_pushAll, quiet, List.append_nil]
  refine ⟨rep.1, fun f => ?_⟩
  obtain ⟨cf, v⟩ := keep f
  obtain ⟨h, sh, held⟩ := rep.2 cf
  exact ⟨v.progress ▸ h, v.shape sh, held.keep v⟩

theorem Replays.keep {w : Codec} {cfg : Config} {c d : State} {tr : List Tls.RuntimeStep}
    (rep : Replays w cfg c tr)
    (v : Keeps c d) (failed : d.failed = c.failed) : Replays w cfg d tr :=
  rep.quiet (obs := []) rfl (fun f => ⟨failed ▸ f, v⟩) []

theorem Replays.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side} {m : Body}
    {phase : Phase} {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom) (rep : Replays w cfg c tr)
    (running : c.failed = false) (order : nextPhase w c s m = some phase)
    (checked : Good (handshakeChecks w k cfg c s m)) (snap : List Bytes) :
    Replays w cfg (commitMessage w k cfg c s m phase) (pushAll snap tr (committedObs w cfg c s m)) := by
  obtain ⟨h, shape, held⟩ := rep.2 running
  obtain ⟨next, shape'⟩ := commit_progress ext retryRandom shape order checked
  have hh := Tls.HandshakeHistory.step _ _ _ _ h next
  rw [Replays, hist_pushAll, committed_events]
  exact ⟨⟨_, hh⟩, fun _ => ⟨hh, shape', held.commit order checked⟩⟩

theorem AbortL.replays {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} {obs : List Obs} {tr : List Tls.RuntimeStep}
    (abort : AbortL w k cfg c a d effects obs) (rep : Replays w cfg c tr) (snap : List Bytes) :
    Replays w cfg d (pushAll snap tr obs) :=
  rep.quiet (by cases abort <;> rfl) (fun f => by cases abort <;> simp [erase] at f) snap

/-! ## Every labeled step keeps the invariant -/

section Steps

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem ConsumeL.replays {c d : State} {bytes : Bytes} {effects : List Effect} {obs : List Obs}
    (consumed : ConsumeL w k cfg c bytes d effects obs work) {tr : List Tls.RuntimeStep}
    (ext : CodecExtensions w) (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (running : c.failed = false) (snap : List Bytes) :
    Replays w cfg d (pushAll snap tr obs) := by
  induction consumed generalizing tr with
  | empty c => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | «prefix» c bytes _ _ => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | message c d e bytes frame rest m first tail obs work _ _ received _ ih =>
    cases received with
    | accept phase order checked _ =>
      rw [pushAll_append]
      exact ih (rep.commit ext retryRandom running order checked snap)
        (by rw [commit_failed]; exact running)
  | malformed _ _ _ _ _ _ _ _ _ abort => exact abort.replays rep snap
  | unknown _ _ _ _ _ _ _ _ _ abort => exact abort.replays rep snap
  | rejected _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.replays rep snap
  | boundary _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.replays rep snap
  | optional _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.replays rep snap

theorem DeliverL.replays {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    {obs : List Obs} (delivered : DeliverL w k cfg c kind bytes d effects obs)
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (running : c.failed = false) (snap : List Bytes) :
    Replays w cfg d (pushAll snap tr obs) := by
  cases delivered with
  | handshake _ _ _ _ _ _ _ consumed => exact consumed.replays ext retryRandom rep running snap
  | application => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | canceledData => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | closure => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | canceled => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | fatal => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => by simp [erase] at f))
  | rejected _ _ _ _ _ _ _ _ abort => exact abort.replays rep snap
  | canceledRejected _ _ _ _ _ _ _ _ _ abort => exact abort.replays rep snap

theorem ReceiveRecordL.replays {c d : State} {r : TLSPlaintext} {effects : List Effect}
    {obs : List Obs} (received : ReceiveRecordL w k cfg c r d effects obs)
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (running : c.failed = false) (snap : List Bytes) :
    Replays w cfg d (pushAll snap tr obs) := by
  cases received with
  | ccs => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | plain _ _ _ _ _ _ _ delivered => exact delivered.replays ext retryRandom rep running snap
  | encrypted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered =>
    have v : Keeps c (bumpRead cfg { c with earlySkipEnded := true }) := by
      unfold bumpRead; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have f : (bumpRead cfg { c with earlySkipEnded := true }).failed = c.failed := by
      unfold bumpRead; split <;> rfl
    exact delivered.replays ext retryRandom (rep.keep v f) (f.trans running) snap
  | badHeader _ _ _ _ _ _ _ abort => exact abort.replays rep snap
  | badMac _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.replays rep snap
  | badInner _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.replays rep snap
  | skip => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | skipExceeded _ _ _ _ _ _ _ _ abort => exact abort.replays rep snap
  | exhausted _ _ _ _ _ abort => exact abort.replays rep snap

theorem LocalFlightL.replays {c d : State} {messages : List Body} {effects : List Effect}
    {obs : List Obs} (flight : LocalFlightL w k cfg c messages d effects obs)
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (running : c.failed = false) (snap : List Bytes) :
    Replays w cfg d (pushAll snap tr obs) := by
  induction flight generalizing tr with
  | last c m phase order checked _ _ =>
    exact rep.commit ext retryRandom running order checked snap
  | more c d m rest phase effects obs _ order checked _ _ _ ih =>
    rw [pushAll_append]
    exact ih (rep.commit ext retryRandom running order checked snap)
      (by rw [commit_failed]; exact running)

theorem StepL.replays {c d : State} {input : Input} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c input d effects obs) {tr : List Tls.RuntimeStep}
    (ext : CodecExtensions w) (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (snap : List Bytes) :
    Replays w cfg d (pushAll snap tr obs) := by
  cases step with
  | receive _ _ _ _ _ running _ _ _ received =>
    exact received.replays ext retryRandom rep running snap
  | malformedRecord _ _ _ _ _ _ _ _ _ abort => exact abort.replays rep snap
  | ignored => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | send sent m phase _ running _ _ order checked _ _ chunks _ _ _ _ emit =>
    refine emit.preserve (fun s => Replays w cfg s _) (fun _ _ h => h.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl) ?_
    have committed := rep.commit ext retryRandom running order checked snap
    exact committed.keep (commit_keeps _ _ _ chunks.same)
      (by rw [commit_failed, commit_failed, (chunks.sameView).failed])
  | sendFlight planned sent _ _ _ _ running _ _ flight _ _ _ _ _ emit =>
    refine emit.preserve (fun s => Replays w cfg s _) (fun _ _ h => h.keep ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl) ?_
    exact (flight.replays ext retryRandom rep running snap).keep (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl
  | flush => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | abortNegotiation _ _ _ _ _ _ abort => exact abort.replays rep snap
  | invalidSelectedBinder _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.replays rep snap
  | invalidSelectedBinderFlight _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.replays rep snap
  | share => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | application d _ _ _ _ _ _ sent =>
    (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => ⟨(sent.sameView).failed ▸ f, Keeps.write sent.same⟩))
  | earlyApplication d _ _ _ _ _ _ _ sent =>
    (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => ⟨(sent.sameView).failed ▸ f, (Keeps.write sent.same).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | ccs => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | close d _ _ _ sent =>
    (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => ⟨(sent.sameView).failed ▸ f, (Keeps.write sent.same).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | cancelClose d _ _ _ _ _ sent =>
    (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => ⟨(sent.sameView).failed ▸ f, (Keeps.write sent.same).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | cancel d _ _ _ _ _ sent =>
    (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => ⟨(sent.sameView).failed ▸ f, (Keeps.write sent.same).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | cleanEnd => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | truncatedEnd => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => by simp [erase] at f))
  | transportFailure =>
    (refine rep.quiet ?_ ?_ snap; (split <;> rfl); exact (fun f => by simp [erase] at f))
  | internalFailure _ _ _ _ abort => exact abort.replays rep snap
  | tick =>
    (refine rep.quiet ?_ ?_ snap; simp [tickObs, obsEvents]; exact (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | exporter => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
  | earlyExporter => (refine rep.quiet ?_ ?_ snap; rfl; exact (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))

end Steps

/-! ## Every run -/

theorem Supported.codecExtensions {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) : CodecExtensions w :=
  supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Supported.greaseFree {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) : GreaseFree cfg :=
  supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Supported.credentialsOk {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) : CredentialsOk k cfg :=
  supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Supported.freshOk {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) : FreshOk k :=
  supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- `GreaseFree` for a configuration with the same groups and ALPN list and
other credentials. -/
theorem GreaseFree.withCredentials {cfg cfg' : Config} (g : GreaseFree cfg)
    (groups : cfg'.groups = cfg.groups) (alpn : cfg'.alpn = cfg.alpn)
    (creds : ∀ cred ∈ cfg'.credentials, ∀ s ∈ cred.schemes, ¬ Tls.IsGrease s) :
    GreaseFree cfg' :=
  ⟨groups ▸ g.1, creds, alpn ▸ g.2.2⟩

theorem Supported.retryRandom {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) : w.retryRandom = Tls.helloRetryRequestRandom :=
  supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem LabeledRun.replays {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg) :
    ∀ n, Replays w cfg (r.states n) (r.trace n)
  | 0 => by
    rw [r.initial]
    exact Replays.start cfg.startTimeMs
  | n + 1 => (r.labeled n).replays r.supported.codecExtensions r.supported.retryRandom
      (LabeledRun.replays r n) _

/-- RFC 8446 sections 4 and 4.4.1: the handshake messages an engine run
has sent and verified, in order, replay through the protocol's message
order `Tls.HandshakeProgress.Next`. -/
theorem LabeledRun.history {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg)
    (n : Nat) : ∃ s, Tls.HandshakeHistory (hist (r.trace n)) s :=
  (r.replays n).1

/-- While a connection runs, the replay ends at the progress its state stands for. -/
theorem LabeledRun.historyProgress {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (n : Nat) (running : (r.states n).failed = false) :
    Tls.HandshakeHistory (hist (r.trace n)) (progressOf (r.states n)) :=
  ((r.replays n).2 running).1

/-- A replayed history is the protocol's next message after every prefix. -/
theorem _root_.Tls.HandshakeHistory.each {history : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (replay : Tls.HandshakeHistory history s) :
    ∀ (i : Nat) (e : Tls.HandshakeEvent), history[i]? = some e →
      ∃ before after, Tls.HandshakeHistory (history.take i) before ∧ before.Next e after := by
  induction replay with
  | start => intro i e h; simp at h
  | step history s next e _ step ih =>
    intro i e' h
    by_cases lt : i < history.length
    · rw [List.getElem?_append_left lt] at h
      rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
      exact ih i e' h
    · have eq : i = history.length := by
        have := (List.getElem?_eq_some_iff.mp h).1
        simp only [List.length_append, List.length_singleton] at this
        omega
      subst eq
      rw [List.getElem?_append_right (Nat.le_refl _)] at h
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [List.take_left' rfl]
      exact ⟨s, next, by assumption, step⟩

/-- RFC 8446 sections 4 and 4.4.1, the first clause of
`Tls.SentHandshakeEventOk` and the history clause of
`Tls.AcceptedReceiveRunOk`: every handshake message of an engine run, sent
or verified, is a protocol-permitted next message after the actual history
before it. -/
theorem LabeledRun.eachEvent {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg)
    (n i : Nat) (e : Tls.HandshakeEvent) (at_ : (hist (r.trace n))[i]? = some e) :
    ∃ before after, Tls.HandshakeHistory ((hist (r.trace n)).take i) before ∧
      before.Next e after := by
  obtain ⟨s, replay⟩ := r.history n
  exact replay.each i e at_

#print axioms LabeledRun.historyProgress
#print axioms LabeledRun.eachEvent

/-! ## The hypotheses are met -/

theorem StepL.prepareShare_obs {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {group : UInt16} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c (.prepareShare group) d effects obs) : obs = [] := by
  cases step; rfl

theorem StepL.sendHello_obs {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {ch : ClientHello} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c (.send (.clientHello ch)) d effects obs) :
    obs = committedObs w cfg c cfg.side (.clientHello ch) := by
  cases step; rfl

/-- The accepted client handshake of `HandshakeExample` meets the
hypotheses of `LabeledRun.eachEvent` with an actual message: after its
first two steps the handshake log holds the ClientHello the client sent,
and that message is the protocol's next message. -/
theorem HandshakeExample.firstEvent :
    ∃ r : LabeledRun HandshakeExample.codec HandshakeExample.crypto HandshakeExample.config,
      r.toRun = HandshakeExample.acceptedRun ∧
      (hist (r.trace 2))[0]? = some ⟨false, .clientHello HandshakeExample.clientHello⟩ ∧
      ∃ before after, Tls.HandshakeHistory ((hist (r.trace 2)).take 0) before ∧
        before.Next ⟨false, .clientHello HandshakeExample.clientHello⟩ after := by
  obtain ⟨r, hr⟩ := HandshakeExample.acceptedRun.labeled
  have in0 : r.inputs 0 = .prepareShare 29 := congrArg (fun x => x.inputs 0) hr
  have in1 : r.inputs 1 = .send (.clientHello HandshakeExample.clientHello) :=
    congrArg (fun x => x.inputs 1) hr
  have step0 := r.labeled 0
  have step1 := r.labeled 1
  rw [in0] at step0
  rw [in1] at step1
  have l0 := step0.prepareShare_obs
  have l1 := step1.sendHello_obs
  have events : hist (r.trace 2) = [⟨false, .clientHello HandshakeExample.clientHello⟩] := by
    simp only [LabeledRun.trace, hist_pushAll, l0, l1, committed_events]
    simp [hist, Tls.runtimeHistory, obsEvents, HandshakeExample.config, messageEvent_client]
  have at_ : (hist (r.trace 2))[0]? = some ⟨false, .clientHello HandshakeExample.clientHello⟩ := by
    rw [events]; rfl
  exact ⟨r, hr, at_, r.eachEvent 2 0 _ at_⟩

#print axioms HandshakeExample.firstEvent

end

end TlsEngine
