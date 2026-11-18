import TlsCertificateEvent

/-! # The client's Certificate case of `Tls.SentHandshakeEventOk`

RFC 8446 sections 4.2.3, 4.2.5, 4.4.2 and 4.4.2.3: the client's Certificate
answers a CertificateRequest that is still outstanding, carries its
context, is either empty or starts with the client's own end-entity
certificate, has the negotiated certificate type, is signed with schemes the
request advertised, matches the request's recognized OID filters, and
carries only extensions the request carried.

The request is the main handshake's (`AuthHeld`: the engine's
`initialRequest`, which is outstanding since no client Certificate precedes
it, `HandshakeHistory.noClientCertificate`) or a post-handshake one
(`PostHeld`: every held request is outstanding).
-/

namespace TlsEngine

/-- RFC 8446 sections 4 and 4.4.2: a client Certificate occurs in the log
only once the client's main flight is past its Certificate (the stage is
clientVerify, clientFinished or connected). -/
theorem noClientCertificate {H : List Tls.HandshakeEvent} {s : Tls.HandshakeProgress}
    (h : Tls.HandshakeHistory H s) :
    Tls.historyCertificates false H ≠ [] →
      s.stage = .clientVerify ∨ s.stage = .clientFinished ∨ s.stage = .connected := by
  induction h with
  | start => intro ne; simp [Tls.historyCertificates] at ne
  | step H s next e _ nx ih =>
    intro ne
    have split_ : Tls.historyCertificates false (H ++ [e]) =
        Tls.historyCertificates false H ++ Tls.historyCertificates false [e] := by
      simp [Tls.historyCertificates, List.filterMap_append]
    rw [split_] at ne
    cases nx with
    | clientCertificate _ _ =>
      dsimp only
      split <;> simp
    | postCertificate _ _ stage _ _ => exact Or.inr (Or.inr stage)
    | _ =>
      have old : Tls.historyCertificates false H ≠ [] := by
        simpa [Tls.historyCertificates] using ne
      rcases ih old with h | h | h <;> simp_all

/-- A request in a log with no client Certificate is outstanding. -/
theorem mem_outstanding_of_noCert {H : List Tls.HandshakeEvent} {cr : CertificateRequest}
    (mem : (⟨true, .certificateRequest cr⟩ : Tls.HandshakeEvent) ∈ H)
    (none_ : Tls.historyCertificates false H = []) : cr ∈ Tls.outstandingRequests H := by
  induction H with
  | nil => cases mem
  | cons a t ih =>
    have noneT : Tls.historyCertificates false t = [] := by
      have : Tls.historyCertificates false (a :: t) =
          Tls.historyCertificates false [a] ++ Tls.historyCertificates false t := by
        simp [Tls.historyCertificates, List.filterMap_cons]
        split <;> simp
      rw [this] at none_
      exact List.append_eq_nil_iff.mp none_ |>.2
    unfold Tls.outstandingRequests
    rcases List.mem_cons.mp mem with rfl | m
    · simp [noneT]
    · have inT := ih m noneT
      rcases a with ⟨fa, ba⟩
      cases fa <;> cases ba <;> simp only [inT]
      split <;> simp [inT]

theorem request_mem_of_historyRequests {H : List Tls.HandshakeEvent} {cr : CertificateRequest}
    (mem : cr ∈ Tls.historyRequests H) :
    (⟨true, .certificateRequest cr⟩ : Tls.HandshakeEvent) ∈ H := by
  obtain ⟨e, he, f⟩ := List.mem_filterMap.mp mem
  rcases e with ⟨fe, be⟩
  cases fe <;> cases be <;> simp at f
  subst f
  exact he

/-- Spec done check 2, the client's Certificate case of
`Tls.SentHandshakeEventOk` (RFC 8446 sections 4.2.3, 4.2.5, 4.4.2 and
4.4.2.3): a Certificate a client logged at index `i` was added by an earlier
step `m`. In every handshake environment whose certificate services agree
with the engine's (`SigningEnvironment`, `CertificateEnvironment`), the log
before it holds the server's EncryptedExtensions, whose negotiated client
certificate type the Certificate has, and an outstanding CertificateRequest
with the Certificate's context, which the Certificate meets
`Tls.ClientCertificateOk` for, with the client's own leaf certificate when
it is not empty. -/
theorem LabeledRun.clientCertificateEventOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (client : cfg.side = .client) {n i : Nat} {cert : Certificate}
    (at_ : (hist (r.trace n))[i]? = some ⟨false, .certificate cert⟩) :
    ∃ m, m < n ∧ (hist (r.trace m)).length ≤ i ∧ i < (hist (r.trace (m + 1))).length ∧
      ∀ env : Tls.HandshakeEnvironment, SigningEnvironment k cfg env →
        CertificateEnvironment k cfg env →
        ∃ own certificateType ee,
          (cert.certificateList = [] ∨ own ∈ env.ownCertificates false) ∧
          (⟨true, .encryptedExtensions ee⟩ : Tls.HandshakeEvent) ∈ (hist (r.trace n)).take i ∧
          Tls.NegotiatedCertificateType ee false certificateType ∧
          ∃ cr ∈ Tls.outstandingRequests ((hist (r.trace n)).take i), cr.context = cert.context ∧
            Tls.ClientCertificateOk cr env.facts own cert certificateType := by
  have own : fromServerOf cfg = false := by simp [fromServerOf, client]
  obtain ⟨m, lt, le, atM, pre⟩ := r.eventStep at_
  have jlt : i - (hist (r.trace m)).length < (obsEvents (r.labels m)).length :=
    (List.getElem?_eq_some_iff.mp atM).1
  have succ : hist (r.trace (m + 1)) = hist (r.trace m) ++ obsEvents (r.labels m) := by
    rw [r.trace_succ, hist_pushAll]
  refine ⟨m, lt, le, by rw [succ, List.length_append]; omega, fun env signing certEnv => ?_⟩
  obtain ⟨c', cp⟩ := r.commitAt atM (by rw [own])
  rw [← take_of_eventStep le jlt pre] at cp
  generalize hH : (hist (r.trace n)).take i = H at cp ⊢
  have ext := r.supported.codecExtensions
  have services : CertificateServicesOk k cfg := r.supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, initReq, _⟩ := cp.auth cp.running
  obtain ⟨_, _, after, types⟩ := cp.negotiation cp.running
  obtain ⟨phase, order⟩ := Option.isSome_iff_exists.mp cp.order
  have phases : c'.phase = .clientStart ∨ c'.phase = .clientCertificate ∨ c'.phase = .connected := by
    rcases nextPhase_certificate order with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · rw [client] at h; cases h
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  -- The EncryptedExtensions and the negotiated type.
  have notEarly : ¬ BeforeExtensions c'.phase := by
    unfold BeforeExtensions
    rcases phases with h | h | h <;> rw [h] <;> simp
  obtain ⟨ee, eeMem⟩ := after notEarly
  have negotiated := (types ee eeMem).1
  rw [own] at negotiated
  have typeIs : certificateType cfg c' cfg.side = c'.ownCertificateType := by
    simp [certificateType]
  -- The engine's checks of its Certificate.
  have checked : Good (handshakeChecks w k cfg c' cfg.side (.certificate cert)) := cp.checked
  have ctxCheck : if cfg.side = .server then cert.context = [] else
      (requestFor c' cfg.side cert.context).isSome :=
    checked_of checked (a := 47) (by simp [messageChecks, certificateChecks])
  have typeOk : certificateType cfg c' cfg.side = 0 ∨ certificateType cfg c' cfg.side = 2 :=
    checked_of checked (a := 43) (by simp [messageChecks, certificateChecks])
  have rpkLen : certificateType cfg c' cfg.side = 2 → cert.certificateList.length ≤ 1 :=
    checked_of checked (a := 47) (by simp [messageChecks, certificateChecks])
  have syntax_ : ∀ entry ∈ cert.certificateList,
      k.certificateSyntax (certificateType cfg c' cfg.side) entry.certData = true :=
    checked_of checked (a := 42) (by simp [messageChecks, certificateChecks])
  have entryChecks : ∀ entry ∈ cert.certificateList,
      Good (extChecks w .cert entry.extensions (some (certificateExtensions c' cfg.side cert))) :=
    fun entry mem q qm => checked q (List.mem_append_right _ (by
      simp only [messageChecks, certificateChecks]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨entry, mem, qm⟩)))))
  rw [typeIs] at typeOk rpkLen syntax_
  rw [client] at ctxCheck
  simp only [reduceCtorEq, ↓reduceIte] at ctxCheck
  -- The request the Certificate answers, outstanding in the log.
  obtain ⟨cr, found⟩ := Option.isSome_iff_exists.mp ctxCheck
  have answered : ∃ cr', requestFor c' .client cert.context = some cr' ∧
      cr' ∈ Tls.outstandingRequests H ∧ cr'.context = cert.context := by
    refine ⟨cr, found, ?_⟩
    by_cases conn : c'.phase = .connected
    · simp only [requestFor, reduceCtorEq, ↓reduceIte, conn] at found
      have mem := List.mem_of_find?_eq_some found
      have ctxEq := List.find?_some found
      obtain ⟨_, outstanding, _⟩ := (cp.post cp.running).2 conn
      exact ⟨outstanding cr mem, by simpa using ctxEq⟩
    · simp only [requestFor, reduceCtorEq, ↓reduceIte, conn] at found
      obtain ⟨hi, ctxEq⟩ := Option.filter_eq_some_iff.mp found
      obtain ⟨reqMem, _⟩ := initReq cr hi
      have stage : (progressOf c').stage ≠ .clientVerify ∧ (progressOf c').stage ≠ .clientFinished ∧
          (progressOf c').stage ≠ .connected := by
        simp only [progressOf, stageOf]
        rcases phases with h | h | h
        · rw [h]
          simp only [hi, Option.isSome_some, ↓reduceIte]
          split <;> simp
        · rw [h]; simp
        · exact absurd h conn
      have none_ : Tls.historyCertificates false H = [] := by
        by_contra ne
        rcases noClientCertificate cp.replays ne with h | h | h
        · exact stage.1 h
        · exact stage.2.1 h
        · exact stage.2.2 h
      exact ⟨mem_outstanding_of_noCert (request_mem_of_historyRequests reqMem) none_,
        by simpa using ctxEq⟩
  obtain ⟨cr', found', outstanding, ctxEq⟩ := answered
  rw [found] at found'
  cases found'
  have es : certificateExtensions c' cfg.side cert = cr.extensions := by
    simp [certificateExtensions, client, found]
  -- The credential the engine sent, or an empty Certificate.
  have sender : SenderChecks w k cfg c'.nowMs c' cfg.side (.certificate cert) := cp.sender
  unfold SenderChecks SentCertificate at sender
  have nbp : ∀ x, ¬ env.facts.beginsPath x → k.beginsPath x = false := by
    intro x h
    cases hb : k.beginsPath x
    · rfl
    · exact absurd ((signing.beginsPath x).mpr hb) h
  have entriesOk : ∀ e ∈ cert.certificateList, (∀ x ∈ e.extensions, Tls.AllowedIn .ct x.etype ∧
      (Tls.InScope x.etype → Tls.ExtBodyValid .ct x.etype x.data)) →
      Tls.NoDupExts e.extensions ∧ ∀ x ∈ e.extensions, x.etype ∈ Tls.extTypes cr.extensions ∧
        Tls.AllowedIn .ct x.etype ∧ (Tls.InScope x.etype → Tls.ExtBodyValid .ct x.etype x.data) := by
    intro e mem bodies
    have good := entryChecks e mem
    rw [es] at good
    refine ⟨good.fact (P := (extTypes e.extensions).Nodup) (a := 47) (by simp [extChecks]),
      fun x xm => ?_⟩
    have responses : Responses cr.extensions e.extensions := good.fact (a := 110) (by simp [extChecks])
    obtain ⟨allowed, body⟩ := bodies x xm
    rcases responses x xm with h | ⟨h, _⟩
    · exact ⟨h, allowed, body⟩
    · cases h
  rcases sender with ⟨empty, _⟩ | ⟨cred, credMem, chainEq, typeEq, _, inner, leafFacts⟩
  · -- An empty Certificate (section 4.4.2).
    refine ⟨[], c'.ownCertificateType, ee, Or.inl empty, eeMem, negotiated, cr, outstanding, ctxEq,
      by simpa [Tls.Body.syn] using cp.encodable.1, fun _ e mem => ?_, typeOk,
      fun _ => ⟨by rw [empty]; simp, fun e mem => ?_⟩, fun _ e mem => ?_, ctxEq.symm,
      fun ne => absurd empty ne, fun _ e mem => ?_, fun _ _ _ _ ne => absurd empty ne,
      fun e mem => ?_⟩ <;> rw [empty] at mem <;> cases mem
  · -- The credential's chain.
    rw [typeIs] at typeEq
    dsimp only at inner
    rw [es] at inner
    obtain ⟨clientFits, _, _, _, _, _, _, entryExts⟩ := inner
    obtain ⟨⟨leaf, rest, chainIs, _⟩, signedChain⟩ := clientFits client
    have certChain : ∀ e ∈ cert.certificateList, e.certData ∈ cred.chain := fun e mem =>
      chainEq ▸ List.mem_map_of_mem mem
    have headIs : cert.certificateList.head?.map (·.certData) = some leaf := by
      cases hl : cert.certificateList with
      | nil => rw [hl] at chainEq; rw [chainIs] at chainEq; cases chainEq
      | cons e more =>
        rw [hl, List.map_cons, chainIs, List.cons.injEq] at chainEq
        simp [chainEq.1]
    have leafFacts' := leafFacts leaf rest chainIs
    rw [es] at leafFacts'
    refine ⟨leaf, c'.ownCertificateType, ee, Or.inr ?_, eeMem, negotiated, cr, outstanding, ctxEq,
      by simpa [Tls.Body.syn] using cp.encodable.1, ?_, typeOk, ?_, ?_, ctxEq.symm,
      fun _ => headIs, ?_, ?_, fun e mem => entriesOk e mem (entryExts e mem)⟩
    · have := certEnv.owns cred credMem leaf rest chainIs
      rwa [own] at this
    · -- PSS certificate signatures
      intro _ e mem notBegins s hash pss hs hp
      rw [signing.sigScheme] at hs
      rw [certEnv.signerKeyParameters]
      exact services.2.2.1 e.certData s hash pss (nbp _ notBegins) hs hp
    · -- a raw public key: one SubjectPublicKeyInfo
      intro two
      refine ⟨rpkLen two, fun e mem => ?_⟩
      have := syntax_ e mem
      rw [two] at this
      exact (env.facts.subjectPublicKeyInfoSyntax _).mpr ((services.2.1 _).mp this)
    · -- X.509v3 certificates
      intro zero e mem
      have := syntax_ e mem
      rw [zero] at this
      exact (env.facts.x509v3Syntax _).mpr ((services.1 _).mp this)
    · -- signed with schemes the request advertised (sections 4.2.3, 4.4.2.3)
      intro zero e mem notBegins
      obtain ⟨ss, s, cs, hs, mem'⟩ := signedChain (typeEq.trans zero) e.certData (certChain e mem)
        (nbp _ notBegins)
      exact ⟨s, by rw [signing.sigScheme]; exact hs, advertised_of_certSigs ext cs mem'⟩
    · -- the recognized OID filters match (section 4.2.5)
      intro zero fs efs _ _ f fMem recognized
      have engineRec := certEnv.oidRecognized _ recognized
      exact certEnv.matchesFilter leaf f engineRec
        (leafFacts'.2.2 (typeEq.trans zero) fs efs f fMem engineRec)

#print axioms noClientCertificate
#print axioms mem_outstanding_of_noCert
#print axioms LabeledRun.clientCertificateEventOk

end TlsEngine
