import TlsCertificateRequest

/-! # The server's Certificate case of `Tls.SentHandshakeEventOk`

RFC 8446 sections 4.2.3, 4.4.2 and 4.4.2.2: the server's Certificate carries
its own end-entity certificate first, a chain from its locally available
chains, of the certificate type the EncryptedExtensions negotiated, signed
with schemes the client advertised when it can provide such a chain, without
SHA-1 unless no chain without it exists, and only extensions the
ClientHello requested.

The protocol reads the certificate facts off the handshake environment
(`Tls.CertFacts`). `SigningEnvironment` (TlsCertificateVerify) and
`CertificateEnvironment` below name what the theorem assumes of the
certificate service; `TlsServerCertificateExample` meets both.
-/

namespace TlsEngine

/-- The certificate facts of a protocol handshake environment agree with an
engine's credentials and certificate service. Each field is a named
contract on services outside RFC 8446.

* `owns`: the leaf of every configured credential is a certificate whose
  private key the endpoint owns (section 4.4.2).
* `available`: every configured X.509 credential's chain is a locally
  available chain (section 4.4.2.2).
* `signerKeyParameters`: the issuer key parameters are read alike (section
  4.2.3).
* `usesSha1`: a certificate's signature uses SHA-1 exactly when its scheme
  is a SHA-1 scheme (section 4.2.3).
* `signingAllowed`: a certificate the engine's service allows to sign, or a
  bare SubjectPublicKeyInfo (RFC 7250, which carries no Key Usage), may sign
  with any scheme (section 4.4.2.2).
* `oidRecognized`, `matchesFilter`: the engine recognizes every certificate
  extension OID the facts say the client recognizes, and for a recognized
  OID its filter matching is the facts' (section 4.2.5). -/
structure CertificateEnvironment (k : Crypto) (cfg : Config) (env : Tls.HandshakeEnvironment) :
    Prop where
  owns : ∀ cred ∈ cfg.credentials, ∀ leaf rest, cred.chain = leaf :: rest →
    leaf ∈ env.ownCertificates (fromServerOf cfg)
  available : ∀ cred ∈ cfg.credentials, cred.certificateType = 0 →
    cred.chain ∈ env.facts.availableChains
  /-- RFC 8446 section 4.2.3: the protocol's chain validity is the engine's
  certificate library on its own chains. -/
  validChain : ∀ cred ∈ cfg.credentials, cred.certificateType = 0 →
    (env.facts.validChain cred.chain ↔ k.ownChainValid cred.chain = true)
  signerKeyParameters : ∀ cert, env.facts.signerKeyParameters cert = k.signerKeyParameters cert
  usesSha1 : ∀ cert, env.facts.usesSha1 cert ↔ ∃ s, k.certScheme cert = some s ∧ sha1 s = true
  signingAllowed : ∀ cert s, (k.signingAllowed cert = true ∨ Tls.DerSubjectPublicKeyInfo cert) →
    env.facts.signingAllowed cert s
  oidRecognized : ∀ oid, env.facts.oidRecognized oid → k.oidRecognized oid = true
  matchesFilter : ∀ cert (f : Tls.OidFilter), k.oidRecognized f.oid = true →
    k.matchesFilter cert f = true → env.facts.matchesFilter cert f

/-- RFC 8446 section 4.2.3: a scheme the engine reads from
"signature_algorithms_cert", or without it from "signature_algorithms", is
one the protocol counts as advertised for certificates. -/
theorem advertised_of_certSigs {w : Codec} (ext : CodecExtensions w) {es : List Extension}
    {ss : List UInt16} (h : certSigs w es ss) {s : UInt16} (mem : s ∈ ss) :
    Tls.CertSigAdvertised es s := by
  rcases h with ev | ⟨no, ev⟩
  · have has : Tls.HasExt es Tls.ExtType.signatureAlgorithmsCert := by
      obtain ⟨d, found, _⟩ := ev
      exact (has_iff es 50).mp (by simp [Has, found])
    exact Or.inl ⟨has, ss, ExtIs.proto ext ev rfl (fun _ pv => pv.2.2), mem⟩
  · exact Or.inr ⟨fun has => no ((has_iff es 50).mpr has), ss,
      ExtIs.proto ext ev rfl (fun _ pv => pv.2.2), mem⟩

/-- Spec done check 2, the server's Certificate case of
`Tls.SentHandshakeEventOk` (RFC 8446 sections 4.2.3, 4.4.2 and 4.4.2.2): a
Certificate a server logged at index `i` was added by an earlier step `m`.
In every handshake environment whose certificate services agree with the
engine's (`SigningEnvironment`, `CertificateEnvironment`), the log before it
holds the server's EncryptedExtensions, whose negotiated certificate type
the Certificate has, and the Certificate meets `Tls.ServerCertificateOk`
for the last ClientHello with the server's own leaf certificate. -/
theorem LabeledRun.serverCertificateEventOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (server : cfg.side = .server) {n i : Nat} {cert : Certificate}
    (at_ : (hist (r.trace n))[i]? = some ⟨true, .certificate cert⟩) :
    ∃ m, m < n ∧ (hist (r.trace m)).length ≤ i ∧ i < (hist (r.trace (m + 1))).length ∧
      ∀ env : Tls.HandshakeEnvironment, SigningEnvironment k cfg env →
        CertificateEnvironment k cfg env →
        ∃ own certificateType ee,
          (cert.certificateList = [] ∨ own ∈ env.ownCertificates true) ∧
          (⟨true, .encryptedExtensions ee⟩ : Tls.HandshakeEvent) ∈ (hist (r.trace n)).take i ∧
          Tls.NegotiatedCertificateType ee true certificateType ∧
          ∃ ch advertised, (Tls.historyClientHellos ((hist (r.trace n)).take i)).getLast? = some ch ∧
            Tls.ServerCertificateOk ch env.facts own advertised cert certificateType := by
  have own : fromServerOf cfg = true := by simp [fromServerOf, server]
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
  obtain ⟨_, _, _, helloNone, held, _, _⟩ := cp.transcript cp.running
  obtain ⟨hello, decodes, _, _, _, _, _⟩ := cp.auth cp.running
  obtain ⟨_, _, after, types⟩ := cp.negotiation cp.running
  obtain ⟨phase, order⟩ := Option.isSome_iff_exists.mp cp.order
  have phases : c'.phase = .serverAuth ∨ c'.phase = .serverCertificate := by
    rcases nextPhase_certificate order with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · rw [server] at h; cases h
    · rw [server] at h; cases h
  -- The EncryptedExtensions and the negotiated type.
  have notEarly : ¬ BeforeExtensions c'.phase := by
    unfold BeforeExtensions
    rcases phases with h | h <;> rw [h] <;> simp
  obtain ⟨ee, eeMem⟩ := after notEarly
  have negotiated := (types ee eeMem).1
  rw [own] at negotiated
  -- The last ClientHello is the held one.
  have notEarly' : ¬ (c'.phase = .start ∨ c'.phase = .retryHello ∨ c'.phase = .answerHello) := by
    rcases phases with h | h <;> rw [h] <;> simp
  obtain ⟨sh, saved⟩ := Option.ne_none_iff_exists'.mp (fun none_ => notEarly' (helloNone.mpr none_))
  obtain ⟨_, shMem, _⟩ := held sh saved
  have nonempty : H ≠ [] := by
    rintro rfl
    simp [Tls.historyServerHellos] at shMem
  obtain ⟨ch, lastCh⟩ := cp.replays.lastHello nonempty
  have helloSome : c'.hello = some ch := by rw [hello, lastCh]
  have helloIs : helloOf c' = ch := by simp [helloOf, helloSome]
  have ok := decodes ch helloSome
  have es : certificateExtensions c' cfg.side cert = ch.exts := by
    simp [certificateExtensions, server, helloIs]
  have typeIs : certificateType cfg c' cfg.side = c'.ownCertificateType := by
    simp [certificateType]
  -- The engine's checks of its Certificate.
  have checked : Good (handshakeChecks w k cfg c' cfg.side (.certificate cert)) := cp.checked
  have ctxEmpty : if cfg.side = .server then cert.context = [] else
      (requestFor c' cfg.side cert.context).isSome :=
    checked_of checked (a := 47) (by simp [messageChecks, certificateChecks])
  have listNe : cfg.side = .server → cert.certificateList ≠ [] :=
    checked_of checked (a := 50) (by simp [messageChecks, certificateChecks])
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
  rw [server] at ctxEmpty
  simp only [↓reduceIte] at ctxEmpty
  -- The credential the engine sent.
  have sender : SenderChecks w k cfg c'.nowMs c' cfg.side (.certificate cert) := cp.sender
  unfold SenderChecks SentCertificate at sender
  rcases sender with ⟨_, client⟩ | ⟨cred, credMem, chainEq, typeEq, _, inner, leafFacts⟩
  · rw [server] at client; cases client
  rw [typeIs] at typeEq
  dsimp only at inner
  rw [es] at inner
  obtain ⟨_, serverFits, _, sha1Adv, _, signedClause, sha1Clause, entryExts⟩ := inner
  obtain ⟨leaf, rest, ss, scheme, chainIs, sigsSs, schemeSs, _, kc⟩ := serverFits server
  have certChain : ∀ e ∈ cert.certificateList, e.certData ∈ cred.chain := fun e mem =>
    chainEq ▸ List.mem_map_of_mem mem
  have headIs : cert.certificateList.head?.map (·.certData) = some leaf := by
    cases hl : cert.certificateList with
    | nil => rw [hl] at chainEq; rw [chainIs] at chainEq; cases chainEq
    | cons e more =>
      rw [hl, List.map_cons, chainIs, List.cons.injEq] at chainEq
      simp [chainEq.1]
  have inSigAlgs : Tls.InSigAlgs ch.exts scheme :=
    ⟨ss, ExtIs.proto ext sigsSs rfl (fun _ pv => pv.2.2), schemeSs⟩
  have nbp : ∀ x, ¬ env.facts.beginsPath x → k.beginsPath x = false := by
    intro x h
    cases hb : k.beginsPath x
    · rfl
    · exact absurd ((signing.beginsPath x).mpr hb) h
  open Classical in
  refine ⟨leaf, c'.ownCertificateType, ee, Or.inr ?_, eeMem, negotiated, ch,
    decide (∃ chain ∈ env.facts.availableChains, env.facts.validChain chain ∧ chain ≠ [] ∧
      ∀ cert ∈ chain, ¬ env.facts.beginsPath cert →
        ∃ s, env.facts.sigScheme cert = some s ∧ Tls.CertSigAdvertised ch.exts s),
    lastCh, ?_⟩
  · have := certEnv.owns cred credMem leaf rest chainIs
    rwa [own] at this
  refine ⟨by simpa [Tls.Body.syn] using cp.encodable.1, ?_, typeOk, ?_, ?_, fun _ => decide_eq_true_iff,
    ?_, ?_, ctxEmpty, listNe server, headIs, ⟨scheme, inSigAlgs, signing.keyCompatible _ _ kc⟩,
    ⟨scheme, Or.inl inSigAlgs, certEnv.signingAllowed _ _ ?_⟩, ?_, ?_, ?_⟩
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
  · -- the chain is a locally available one
    intro zero
    rw [chainEq]
    exact certEnv.available cred credMem (typeEq.trans zero)
  · -- X.509v3 certificates
    intro zero e mem
    have := syntax_ e mem
    rw [zero] at this
    exact (env.facts.x509v3Syntax _).mpr ((services.1 _).mp this)
  · -- no SHA-1 when a valid chain without it exists
    intro zero ⟨chain, chainMem, valid, ne, noSha1⟩ e mem notBegins usesSha1
    obtain ⟨c0, c0Mem, rfl, c0Type⟩ := signing.chains chain chainMem
    have c0None : NoSha1 k c0 := by
      intro x hx bp s hs
      cases h1 : sha1 s
      · rfl
      · exfalso
        have nb : ¬ env.facts.beginsPath x := by rw [signing.beginsPath]; simp [bp]
        exact noSha1 x hx nb ((certEnv.usesSha1 x).mpr ⟨s, hs, h1⟩)
    have credNone := sha1Clause server (typeEq.trans zero)
      ⟨c0, c0Mem, c0Type, ne, (certEnv.validChain c0 c0Mem c0Type).mp valid, c0None⟩
    obtain ⟨s, hs, s1⟩ := (certEnv.usesSha1 _).mp usesSha1
    have := credNone e.certData (certChain e mem) (nbp _ notBegins) s hs
    rw [s1] at this
    cases this
  · -- the leaf may sign
    rcases typeOk with zero | two
    · exact Or.inl ((leafFacts leaf rest chainIs).1 (typeEq.trans zero))
    · right
      have leafMem : leaf ∈ cred.chain := by rw [chainIs]; exact List.mem_cons_self
      rw [← chainEq] at leafMem
      obtain ⟨e, mem, rfl⟩ := List.mem_map.mp leafMem
      have := syntax_ e mem
      rw [two] at this
      exact (services.2.1 _).mp this
  · -- signed with advertised schemes when such a chain is available
    intro zero adv e mem notBegins
    obtain ⟨chain, chainMem, _, ne, signed⟩ := decide_eq_true_iff.mp adv
    obtain ⟨c0, c0Mem, rfl, c0Type⟩ := signing.chains chain chainMem
    have c0Signed : ChainSigned w k ch.exts c0 := by
      refine ⟨c0Type, ne, fun x hx bp => ?_⟩
      have nb : ¬ env.facts.beginsPath x := by rw [signing.beginsPath]; simp [bp]
      obtain ⟨s, hs, adv'⟩ := signed x hx nb
      rw [signing.sigScheme] at hs
      obtain ⟨ss', cs, mem'⟩ := certSigs_of_advertised ext ok adv'
      exact ⟨ss', s, cs, hs, mem'⟩
    obtain ⟨_, _, credSigned⟩ := signedClause server (typeEq.trans zero) ⟨c0, c0Mem, c0Signed⟩
    obtain ⟨ss', s, cs, hs, mem'⟩ := credSigned e.certData (certChain e mem) (nbp _ notBegins)
    exact ⟨s, by rw [signing.sigScheme]; exact hs, advertised_of_certSigs ext cs mem'⟩
  · -- the fallback chain uses SHA-1 only where the client advertised it
    intro zero _ e mem notBegins usesSha1
    obtain ⟨s, hs, s1⟩ := (certEnv.usesSha1 _).mp usesSha1
    obtain ⟨ss', cs, mem'⟩ := sha1Adv (typeEq.trans zero) e.certData (certChain e mem)
      (nbp _ notBegins) s hs s1
    exact ⟨s, by rw [signing.sigScheme]; exact hs, advertised_of_certSigs ext cs mem'⟩
  · -- the entry extensions answer the ClientHello
    intro e mem
    have good := entryChecks e mem
    rw [es] at good
    refine ⟨good.fact (P := (extTypes e.extensions).Nodup) (a := 47) (by simp [extChecks]),
      fun x xm => ?_⟩
    have responses : Responses ch.exts e.extensions := good.fact (a := 110) (by simp [extChecks])
    obtain ⟨allowed, body⟩ := entryExts e mem x xm
    rcases responses x xm with h | ⟨h, _⟩
    · exact ⟨h, allowed, body⟩
    · cases h

#print axioms advertised_of_certSigs
#print axioms LabeledRun.serverCertificateEventOk

end TlsEngine
