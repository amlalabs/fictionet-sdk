import TlsCertificateVerify

/-! # The CertificateRequest case of `Tls.SentHandshakeEventOk`

RFC 8446 sections 4.2, 4.2.5, 4.3.2 and 4.6.2: a CertificateRequest a
server sends has an empty context in the main handshake and a context new to
the connection, carries "signature_algorithms", follows the extension table
with valid bodies, and is not sent in the main handshake by a server that
authenticates with a PSK, nor after it to a client that did not offer
"post_handshake_auth".

The protocol reads the context's inputs off the log
(`Tls.HandshakeReceiver.certificateRequest`): the last ClientHello, whether
the main handshake is complete, whether the ServerHello selected a PSK, and
the contexts of the earlier requests. The engine reads them off its state;
`NegotiationHeld` joins the request contexts and `Tls.HandshakeHistory.pskOf`
the PSK choice.
-/

namespace TlsEngine

/-- RFC 8446 sections 4.1.3 and 4.2.11: a replayed log's PSK flag is whether
its ServerHello (the one that is not a HelloRetryRequest) carries
"pre_shared_key". Before that ServerHello, every ServerHello in the log is a
retry. -/
theorem _root_.Tls.HandshakeHistory.pskOf {h : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (hh : Tls.HandshakeHistory h s) :
    ((s.stage = .clientHello ∨ s.stage = .serverHello) →
      ∀ sh ∈ Tls.historyServerHellos h, sh.IsRetry) ∧
    ∀ sh ∈ Tls.historyServerHellos h, ¬ sh.IsRetry →
      (s.psk = true ↔ Tls.HasExt sh.exts Tls.ExtType.preSharedKey) := by
  induction hh with
  | start => simp [Tls.historyServerHellos]
  | step history s next e _ next ih =>
    obtain ⟨early, psk⟩ := ih
    have snoc : Tls.historyServerHellos (history ++ [e]) = Tls.historyServerHellos history ++
        (match e.fromServer, e.body with | true, .serverHello sh => [sh] | _, _ => []) := by
      unfold Tls.historyServerHellos
      rw [List.filterMap_append]
      rcases e with ⟨f, b⟩
      cases f <;> cases b <;> rfl
    rw [snoc]
    cases next with
    | clientHello ch _ stage _ =>
      simp only [List.append_nil]
      exact ⟨fun _ => early (Or.inl stage), psk⟩
    | retry sh stage _ isRetry =>
      refine ⟨fun _ x mem => ?_, fun x mem notRetry => ?_⟩
      · rcases List.mem_append.mp mem with mem | mem
        · exact early (Or.inr stage) x mem
        · simp only [List.mem_singleton] at mem; subst mem; exact isRetry
      · rcases List.mem_append.mp mem with mem | mem
        · exact absurd (early (Or.inr stage) x mem) notRetry
        · simp only [List.mem_singleton] at mem; subst mem; exact absurd isRetry notRetry
    | serverHello sh flag stage notRetry has =>
      refine ⟨fun h' => by simp at h', fun x mem xNot => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact absurd (early (Or.inr stage) x mem) xNot
      · simp only [List.mem_singleton] at mem; subst mem; exact has
    | encryptedExtensions _ _ stage _ =>
      simp only [List.append_nil]
      refine ⟨fun h' => ?_, psk⟩
      split at h' <;> simp at h'
    | _ =>
      simp only [List.append_nil]
      refine ⟨fun h' => ?_, psk⟩
      exfalso
      rcases h' with h' | h' <;>
        (try simp only [Tls.HandshakeProgress.afterServerFinished] at h') <;>
        (try split_ifs at h') <;> simp_all [Tls.HandshakeProgress.serverFinished]

/-- A replayed log that is not empty has a last ClientHello. -/
theorem _root_.Tls.HandshakeHistory.lastHello {h : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (hh : Tls.HandshakeHistory h s) (nonempty : h ≠ []) :
    ∃ ch, (Tls.historyClientHellos h).getLast? = some ch := by
  cases h with
  | nil => exact absurd rfl nonempty
  | cons e rest =>
    obtain ⟨ch0, rfl⟩ := hh.head (e := e) rfl
    cases hl : (Tls.historyClientHellos (⟨false, .clientHello ch0⟩ :: rest)).getLast? with
    | some ch => exact ⟨ch, rfl⟩
    | none => simp [Tls.historyClientHellos] at hl

/-- Spec done check 2, the CertificateRequest case of
`Tls.SentHandshakeEventOk` (RFC 8446 sections 4.2, 4.2.5, 4.3.2 and 4.6.2):
a CertificateRequest a server logged at index `i` was added by an earlier
step `m`. In every handshake environment there is a CertificateRequest
context bound to the log before it (the last ClientHello, the main or
post-handshake phase, the PSK choice and the earlier contexts, all read off
the log), and the request meets `Tls.CertificateRequestOk` for it. -/
theorem LabeledRun.certificateRequestEventOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (server : cfg.side = .server) {n i : Nat} {cr : CertificateRequest}
    (at_ : (hist (r.trace n))[i]? = some ⟨true, .certificateRequest cr⟩) :
    ∃ m, m < n ∧ (hist (r.trace m)).length ≤ i ∧ i < (hist (r.trace (m + 1))).length ∧
      ∀ env : Tls.HandshakeEnvironment, ∃ ctx,
        (Tls.HandshakeReceiver.certificateRequest ctx).Bound env ((hist (r.trace n)).take i) true ∧
        Tls.CertificateRequestOk ctx.sent ctx.phase ctx.pskAuth ctx.earlierContexts cr := by
  have own : fromServerOf cfg = true := by simp [fromServerOf, server]
  obtain ⟨m, lt, le, atM, pre⟩ := r.eventStep at_
  have jlt : i - (hist (r.trace m)).length < (obsEvents (r.labels m)).length :=
    (List.getElem?_eq_some_iff.mp atM).1
  have succ : hist (r.trace (m + 1)) = hist (r.trace m) ++ obsEvents (r.labels m) := by
    rw [r.trace_succ, hist_pushAll]
  refine ⟨m, lt, le, by rw [succ, List.length_append]; omega, fun env => ?_⟩
  obtain ⟨c', cp⟩ := r.commitAt atM (by rw [own])
  rw [← take_of_eventStep le jlt pre] at cp
  generalize hH : (hist (r.trace n)).take i = H at cp ⊢
  have ext := r.supported.codecExtensions
  obtain ⟨_, _, _, helloNone, held, _, _⟩ := cp.transcript cp.running
  obtain ⟨hello, _, _, _, _, _, _⟩ := cp.auth cp.running
  obtain ⟨contexts, _, _, _⟩ := cp.negotiation cp.running
  obtain ⟨phase, order⟩ := Option.isSome_iff_exists.mp cp.order
  obtain ⟨_, phases⟩ := nextPhase_certificateRequest order
  have checked : Good (handshakeChecks w k cfg c' cfg.side (.certificateRequest cr)) := cp.checked
  have sender : SenderChecks w k cfg c'.nowMs c' cfg.side (.certificateRequest cr) := cp.sender
  unfold SenderChecks at sender
  obtain ⟨_, sigsOk, certSigsOk, allowed, filters⟩ := sender
  -- The log holds the ServerHello, so a ClientHello: the last is the held one.
  have notEarly : ¬ (c'.phase = .start ∨ c'.phase = .retryHello ∨ c'.phase = .answerHello) := by
    rcases phases with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp
  obtain ⟨sh, saved⟩ := Option.ne_none_iff_exists'.mp (fun none_ => notEarly (helloNone.mpr none_))
  obtain ⟨_, shMem, _⟩ := held sh saved
  have nonempty : H ≠ [] := by
    rintro rfl
    simp [Tls.historyServerHellos] at shMem
  obtain ⟨ch, lastCh⟩ := cp.replays.lastHello nonempty
  have helloIs : helloOf c' = ch := by simp [helloOf, hello, lastCh]
  have mainIff : Tls.MainComplete H ↔ c'.phase = .connected :=
    cp.replays.mainComplete_iff.trans (stageOf_connected c')
  -- The checks the engine made.
  have reqDecodes : ∀ e ∈ cr.extensions, interpreted e.etype = true →
      (w.extension .cr e.etype e.data).isSome :=
    checked_of checked (a := 50) (by simp [messageChecks, requestChecks, extChecks])
  have nodup : (extTypes cr.extensions).Nodup :=
    checked_of checked (a := 47) (by simp [messageChecks, requestChecks, extChecks])
  have has13 : Has cr.extensions 13 :=
    checked_of checked (a := 109) (by simp [messageChecks, requestChecks])
  have postAuth : c'.phase = .connected → Has (helloOf c').exts 49 :=
    checked_of checked (a := 10) (by simp [messageChecks, requestChecks])
  have noPsk : c'.phase ≠ .connected → c'.selectedPsk = none :=
    checked_of checked (a := 10) (by simp [messageChecks, requestChecks])
  have empty : c'.phase ≠ .connected → cr.context = [] :=
    checked_of checked (a := 47) (by simp [messageChecks, requestChecks])
  have fresh : cr.context ∉ c'.requestContexts :=
    checked_of checked (a := 47) (by simp [messageChecks, requestChecks])
  open Classical in
  refine ⟨⟨env.recognition false, ch, if c'.phase = .connected then .post else .main,
    decide (∃ sh ∈ Tls.historyServerHellos H, ¬ sh.IsRetry ∧
      Tls.HasExt sh.exts Tls.ExtType.preSharedKey),
    (Tls.historyRequests H).map (·.context)⟩,
    ⟨rfl, rfl, lastCh, ?_, decide_eq_true_iff, rfl⟩, ?_⟩
  · by_cases conn : c'.phase = .connected <;> simp [conn, mainIff]
  refine ⟨cp.encodable.1, nodup, ?_, ?_, ?_, ?_, (has_iff _ _).mp has13,
    fun e he => Or.inl (allowed e he), ?_, filters⟩
  · intro main
    have notConn : c'.phase ≠ .connected := fun conn => by simp [conn] at main
    exact empty notConn
  · simp only
    rw [← contexts]
    exact fresh
  · intro main
    have notConn : c'.phase ≠ .connected := fun conn => by simp [conn] at main
    have none_ := noPsk notConn
    simp only [decide_eq_false_iff_not]
    rintro ⟨sh', mem, notRetry, has⟩
    have flag := ((cp.replays.pskOf).2 sh' mem notRetry).mpr has
    simp [progressOf, none_] at flag
  · intro post
    have conn : c'.phase = .connected := by
      by_contra notConn
      simp [notConn] at post
    rw [← helloIs]
    exact (has_iff _ _).mp (postAuth conn)
  · -- no unallocated legacy scheme in either list
    intro ss lists s mem
    rcases lists with h | h
    · have ev : ExtIs w cr.extensions 13 (.schemes ss) :=
        extIs_of_proto ext reqDecodes rfl Tls.signatureSchemeListG_prefixFree ExtValue.schemes
          (fun d v pv => by cases v <;> simp [ExtValue.Parses] at pv ⊢; exact pv) h
      exact unallocated_sound ((sigsOk ss ev).1 s mem).1
    · have ev : ExtIs w cr.extensions 50 (.schemes ss) :=
        extIs_of_proto ext reqDecodes rfl Tls.signatureSchemeListG_prefixFree ExtValue.schemes
          (fun d v pv => by cases v <;> simp [ExtValue.Parses] at pv ⊢; exact pv) h
      exact unallocated_sound ((certSigsOk ss ev).1 s mem).2

#print axioms Tls.HandshakeHistory.pskOf
#print axioms LabeledRun.certificateRequestEventOk

end TlsEngine
