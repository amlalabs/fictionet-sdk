import TlsFinished

/-! # The server's CertificateVerify case of `Tls.SentHandshakeEventOk`

RFC 8446 section 4.4.3: a server's CertificateVerify signs
`0x20 * 64 || "TLS 1.3, server CertificateVerify" || 0 ||
Transcript-Hash(Handshake Context, Certificate)` with the key of its
end-entity certificate, using a scheme the client offered in
"signature_algorithms" "unless no valid certificate chain can be produced
without unsupported algorithms".

The protocol reads the offer, the certificate and the transcript off the
log (`Tls.HandshakeReceiver.certificateVerify`, `Tls.HistorySignatureSource`).
The engine reads them off its state; `AuthHeld` and `TranscriptHeld` join
the two. Signatures and certificate facts are cryptographic services, not
TLS: `SigningEnvironment` names what the theorem assumes of them, and
`TlsServerCertificateExample` shows each assumption is met.
-/

namespace TlsEngine

/-- The certificate and signature services of a protocol handshake
environment agree with an engine's crypto and credentials. Each field is a
named contract on services outside RFC 8446.

* `signs`: a signature the engine makes with a configured credential's key,
  for a scheme the credential lists, verifies under the credential's leaf
  certificate (RFC 8446 sections 4.2.3 and 4.4.3).
* `keyCompatible`: the engine's key-compatibility check is the
  certificate facts' (section 4.4.2.2).
* `chains`: the locally available certificate chains (section 4.4.2.2) are
  configured X.509 credential chains.
* `sigScheme`, `beginsPath`: the engine reads a certificate's signature
  scheme and whether it begins a path as the certificate facts do (section
  4.2.3). -/
structure SigningEnvironment (k : Crypto) (cfg : Config) (env : Tls.HandshakeEnvironment) :
    Prop where
  signs : ∀ cred ∈ cfg.credentials, ∀ leaf rest, cred.chain = leaf :: rest →
    ∀ s ∈ cred.schemes, ∀ content,
      Tls.TlsSignatureVerifies env.signaturePrimitives leaf s content (k.sign s cred.signingKey content)
  keyCompatible : ∀ leaf s, k.keyCompatible leaf s = true → env.facts.keyCompatible leaf s
  chains : ∀ chain ∈ env.facts.availableChains, ∃ cred ∈ cfg.credentials,
    cred.chain = chain ∧ cred.certificateType = 0
  sigScheme : ∀ cert, env.facts.sigScheme cert = k.certScheme cert
  beginsPath : ∀ cert, env.facts.beginsPath cert ↔ k.beginsPath cert = true

/-- RFC 8446 section 4.2.3: a scheme the engine rejects as legacy is neither
an RSASSA-PKCS1-v1_5 nor a SHA-1 scheme. -/
theorem legacy_sound {s : UInt16} (h : legacySignature s = false) :
    ¬ Tls.Sig.IsPkcs1 s ∧ ¬ Tls.Sig.IsLegacySha1 s := by
  constructor <;> intro hs
  · rcases hs with rfl | rfl | rfl | rfl <;> revert h <;> decide
  · rcases hs with rfl | rfl <;> revert h <;> decide

/-- RFC 8446 section 4.2.3: a scheme the protocol counts as advertised for
certificates is one the engine reads from "signature_algorithms_cert", or
without it from "signature_algorithms". -/
theorem certSigs_of_advertised {w : Codec} (ext : CodecExtensions w) {es : List Extension}
    (ok : ∀ e ∈ es, interpreted e.etype = true → (w.extension .ch e.etype e.data).isSome)
    {s : UInt16} (adv : Tls.CertSigAdvertised es s) : ∃ ss, certSigs w es ss ∧ s ∈ ss := by
  rcases adv with ⟨_, ss, h, mem⟩ | ⟨no, ss, h, mem⟩
  · exact ⟨ss, Or.inl (schemes_of_proto ext ok (Or.inr rfl) h), mem⟩
  · exact ⟨ss, Or.inr ⟨fun has => no ((has_iff _ _).mp has), schemes_of_proto ext ok (Or.inl rfl) h⟩,
      mem⟩

/-- A ClientHello whose extensions decode and that has
"signature_algorithms" carries one decoded list of schemes, and the protocol
reads the same list. -/
theorem offeredSchemes {w : Codec} (ext : CodecExtensions w) {es : List Extension}
    (ok : ∀ e ∈ es, interpreted e.etype = true → (w.extension .ch e.etype e.data).isSome)
    (has : Has es 13) :
    ∃ ss, sigs w es ss ∧ Tls.ExtIs es Tls.ExtType.signatureAlgorithms Tls.signatureSchemeListG ss := by
  obtain ⟨d, found⟩ := Option.isSome_iff_exists.mp has
  obtain ⟨v, ev, pv⟩ := decoded ext ok rfl found
  cases v <;> simp [ExtValue.Parses] at pv
  rename_i ss
  exact ⟨ss, ev, ExtIs.proto ext ev rfl (fun _ pv => pv.2.2)⟩

/-- The decoded "signature_algorithms" list is unique. -/
theorem sigs_unique {w : Codec} {es : List Extension} {a b : List UInt16}
    (ha : sigs w es a) (hb : sigs w es b) : a = b := by
  obtain ⟨d, fd, da⟩ := ha
  obtain ⟨d', fd', db⟩ := hb
  rw [fd] at fd'
  cases fd'
  have h1 : w.extension .ch 13 d = some (.schemes a) := da
  have h2 : w.extension .ch 13 d = some (.schemes b) := db
  rw [h1] at h2
  cases h2
  rfl

/-- Spec done check 2, the server's CertificateVerify case of
`Tls.SentHandshakeEventOk` (RFC 8446 sections 4.2.3, 4.4.2.2 and 4.4.3): a
CertificateVerify a server logged at index `i` was added by an earlier step
`m`. In every handshake environment that agrees with the engine
(`EngineEnvironment`) and whose certificate and signature services agree
with its crypto and credentials (`SigningEnvironment`), there is a
CertificateVerify context bound to the log before it, read from the
ClientHello's "signature_algorithms" and the server's last Certificate, and
the CertificateVerify meets `Tls.CertificateVerifyOk` for it. -/
theorem LabeledRun.serverVerifyEventOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (server : cfg.side = .server) {n i : Nat} {cv : CertificateVerify}
    (at_ : (hist (r.trace n))[i]? = some ⟨true, .certificateVerify cv⟩) :
    ∃ m, m < n ∧ (hist (r.trace m)).length ≤ i ∧ i < (hist (r.trace (m + 1))).length ∧
      ∀ env : Tls.HandshakeEnvironment, EngineEnvironment w k cfg env → SigningEnvironment k cfg env →
        ∃ ctx fallback extensions,
          (Tls.HandshakeReceiver.certificateVerify ctx).Bound env ((hist (r.trace n)).take i) true ∧
          Tls.HistorySignatureSource true ((hist (r.trace n)).take i) extensions ∧
          Tls.CertificateVerifyOk true ctx.offered fallback ctx.keyCompatible ctx.sigVerify
            ctx.hash ctx.context cv env.facts extensions := by
  have own : fromServerOf cfg = true := by simp [fromServerOf, server]
  obtain ⟨m, lt, le, atM, pre⟩ := r.eventStep at_
  have jlt : i - (hist (r.trace m)).length < (obsEvents (r.labels m)).length :=
    (List.getElem?_eq_some_iff.mp atM).1
  have succ : hist (r.trace (m + 1)) = hist (r.trace m) ++ obsEvents (r.labels m) := by
    rw [r.trace_succ, hist_pushAll]
  refine ⟨m, lt, le, by rw [succ, List.length_append]; omega, fun env agrees signing => ?_⟩
  obtain ⟨c', cp⟩ := r.commitAt atM (by rw [own])
  rw [← take_of_eventStep le jlt pre] at cp
  generalize hH : (hist (r.trace n)).take i = H at cp ⊢
  have ext := r.supported.codecExtensions
  obtain ⟨tx, _, _, helloNone, held, fits, resp⟩ := cp.transcript cp.running
  obtain ⟨hello, decodes, pskPhase, sigAlgs, ownCert⟩ := cp.auth cp.running
  -- A server sends its CertificateVerify in phase serverVerify.
  obtain ⟨phase, order⟩ := Option.isSome_iff_exists.mp cp.order
  have verifyPhase : c'.phase = .serverVerify := by
    rcases nextPhase_certificateVerify order with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · rw [server] at h; cases h
    · rw [server] at h; cases h
  have notConn : c'.phase ≠ .connected := by rw [verifyPhase]; exact fun h => by cases h
  have main : ¬ Tls.MainComplete H := by
    intro done
    exact notConn ((stageOf_connected c').mp (cp.replays.mainComplete_iff.mp done))
  -- The held ServerHello and its hash.
  obtain ⟨sh, saved⟩ := Option.ne_none_iff_exists'.mp (fun none_ => by
    rcases helloNone.mpr none_ with h | h | h <;> rw [verifyPhase] at h <;> cases h)
  obtain ⟨notRetry, shMem, info, suite, hash⟩ := held sh saved
  have nonempty : H ≠ [] := by
    rintro rfl
    simp [Tls.historyServerHellos] at shMem
  have services := r.supported.records
  -- No PSK: the ClientHello has signature_algorithms.
  have noPsk := pskPhase (Or.inr verifyPhase)
  have has13 : Has (helloOf c').exts 13 := sigAlgs (by simp [saved]) noPsk
  obtain ⟨ch, hch⟩ : ∃ ch, c'.hello = some ch := by
    cases hc : c'.hello with
    | some ch => exact ⟨ch, rfl⟩
    | none => exact absurd has13 (by simp [helloOf, hc, Has, findExt, Tls.ClientHello.exts])
  have helloIs : helloOf c' = ch := by simp [helloOf, hch]
  rw [helloIs] at has13
  have ok := decodes ch hch
  obtain ⟨offered, offeredSigs, offeredProto⟩ := offeredSchemes ext ok has13
  have source : Tls.HistorySignatureSource true H ch.exts := by
    simp only [Tls.HistorySignatureSource, ↓reduceIte]
    exact ⟨ch, by rw [← hello, hch], rfl⟩
  -- The engine's own checks and sender checks of its CertificateVerify.
  have checked : Good (handshakeChecks w k cfg c' cfg.side (.certificateVerify cv)) := cp.checked
  have legacy : legacySignature cv.algorithm = false ∧ unallocatedSignature cv.algorithm = false :=
    checked_of checked (a := 47) (by simp [messageChecks, cvChecks])
  have compatible : ∃ cert leaf rest, authenticationCertificate cfg c' cfg.side = some cert ∧
      cert.certificateList = leaf :: rest ∧ k.keyCompatible leaf.certData cv.algorithm = true :=
    checked_of checked (a := 47) (by simp [messageChecks, cvChecks])
  have sent : SentVerify w k cfg c' cfg.side cv := cp.sender
  obtain ⟨cred, credMem, cert, authCert, chainEq, algMem, sigEq, serverClause⟩ := sent
  obtain ⟨cert', leaf, rest, authCert', list, kc⟩ := compatible
  rw [authCert] at authCert'
  cases authCert'
  have ownIs : c'.ownCertificate = some cert := by
    simpa [authenticationCertificate, notConn] using authCert
  have lastCert : (Tls.historyCertificates true H).getLast? = some cert := by
    rw [← own]; exact ownCert notConn cert ownIs
  have credChain : cred.chain = leaf.certData :: rest.map Tls.CertificateEntry.certData := by
    rw [← chainEq, list]; rfl
  -- The context.
  set msgs := Tls.historyMessages (Tls.mainHistory H) with hmsgs
  open Classical in
  refine ⟨⟨true, offered, env.facts.keyCompatible leaf.certData,
    Tls.TlsSignatureVerifies env.signaturePrimitives leaf.certData, (env.hashFns c'.hash).hash,
    .main msgs, cp.replays.mainOrdered nonempty fits⟩,
    decide (¬ ∃ chain ∈ env.facts.availableChains, env.facts.validChain chain ∧ chain ≠ [] ∧
      ∀ cert ∈ chain, ¬ env.facts.beginsPath cert →
        ∃ s, env.facts.sigScheme cert = some s ∧ Tls.CertSigAdvertised ch.exts s),
    ch.exts, ⟨rfl, Or.inl ⟨main, rfl⟩, ⟨ch.exts, source, offeredProto⟩,
      ⟨c'.hash, ⟨sh, shMem, notRetry, by rw [hash]; exact services.suiteHash _ _ suite⟩, rfl⟩,
      cert, leaf.certData, lastCert, by simp [list], rfl, rfl⟩, source, ?_⟩
  obtain ⟨notPkcs1, notSha1⟩ := legacy_sound legacy.1
  refine ⟨fun _ => decide_eq_true_iff, cp.replays.mainOrdered nonempty fits, cp.encodable.1, ?_,
    notPkcs1, notSha1, unallocated_sound legacy.2, signing.keyCompatible _ _ kc, ?_⟩
  · -- an offered scheme, or no chain signed with advertised schemes
    rcases serverClause server with ⟨ss, hss, mem⟩ | noChain
    · rw [helloIs] at hss
      exact Or.inl (sigs_unique hss offeredSigs ▸ mem)
    · refine Or.inr ⟨rfl, decide_eq_true ?_⟩
      rintro ⟨chain, memChain, _, ne, signed⟩
      obtain ⟨c0, c0Mem, rfl, ty⟩ := signing.chains chain memChain
      refine noChain ⟨c0, c0Mem, ty, ne, fun x hx bp => ?_⟩
      have nbp : ¬ env.facts.beginsPath x := by rw [signing.beginsPath]; simp [bp]
      obtain ⟨s, hs, adv⟩ := signed x hx nbp
      rw [signing.sigScheme] at hs
      obtain ⟨ss, cs, mem⟩ := certSigs_of_advertised ext ok adv
      exact ⟨ss, s, by rw [helloIs]; exact cs, hs, mem⟩
  · -- the signature verifies over the content section 4.4.3 fixes
    have auth : authenticationTranscript c' = c'.transcript := by
      simp [authenticationTranscript, resp notConn]
    have content : Tls.signedContent Tls.serverCvContext
        (Tls.transcriptHash (env.hashFns c'.hash).hash msgs) = cvContent k c' cfg.side := by
      simp [Tls.signedContent, Tls.serverCvContext, Tls.transcriptHash, cvContent, server, text,
        auth, tx, agrees.hashFns, hmsgs]
    simp only [↓reduceIte, Tls.AuthContext.msgs]
    rw [content, sigEq]
    exact signing.signs cred credMem _ _ credChain _ algMem _

#print axioms LabeledRun.serverVerifyEventOk

end TlsEngine
