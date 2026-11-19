import TlsClientMessages
import TlsGrammarPrefix

/-! # The client's last flight has its messages: `client_messages_enabled`

Fable's `client_flight_enabled` decision (2026-11-18), "How this feeds
`quiet_reachable`": the message half, proved once on `State`. A client with
`ClientMessagesInv`, holding the server's Finished and not its own, has a
sequence of its own messages, each passing the checks `Step.send`,
`LocalFlight` and `EventStep.sent` share, that ends with its Finished
(RFC 8446 section 2, Figure 1; sections 4.4.2, 4.4.3, 4.4.4 and 4.5):

- EndOfEarlyData first when early data was accepted and not yet ended;
- then `{Certificate*} {CertificateVerify*} Finished`: the empty
  Certificate at `.clientStart` when the server asked for one (section
  4.4.2: "If the server requests client authentication but no suitable
  certificate is available, the client MUST send a Certificate message
  containing no certificates"), the CertificateVerify the sent Certificate
  promised at `.clientVerify` (`CredentialsOk` signs it), and the Finished.
-/

namespace TlsEngine

noncomputable section

/-- Own messages in order, with the checks `Step.send`, `LocalFlight`, and
`EventStep.sent` share. -/
inductive OwnMessages (w : Codec) (k : Crypto) (cfg : Config) : State → List Body → State → Prop
  | nil (c : State) : OwnMessages w k cfg c [] c
  | cons {c d : State} {m : Body} {p : Phase} {rest : List Body} :
      nextPhase w c cfg.side m = some p → Good (handshakeChecks w k cfg c cfg.side m) →
      SenderChecks w k cfg c.nowMs c cfg.side m → w.encodable m →
      OwnMessages w k cfg (commitMessage w k cfg c cfg.side m p) rest d →
      OwnMessages w k cfg c (m :: rest) d

theorem OwnMessages.append {w : Codec} {k : Crypto} {cfg : Config} {c d e : State}
    {ms ns : List Body} (first : OwnMessages w k cfg c ms d) (second : OwnMessages w k cfg d ns e) :
    OwnMessages w k cfg c (ms ++ ns) e := by
  induction first with
  | nil => exact second
  | cons order checked sender encodable _ ih => exact .cons order checked sender encodable (ih second)

/-- The client's own Finished value (RFC 8446 section 4.4.4). -/
def ownFinished (w : Codec) (k : Crypto) (c : State) : Bytes :=
  finished w k c.hash (finishedBase c .client) (authenticationTranscript c)

theorem hash_length_le (h : HashAlg) : h.length ≤ 48 := by
  cases h <;> simp [Tls.HashAlg.length]

/-- RFC 8446 section 4.4.4: the client's Finished from `.clientFinished`,
or from `.clientStart` with no request and no early data. -/
theorem finished_own {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (supported : Supported w k cfg) (client : cfg.side = .client)
    (order : nextPhase w c .client (.finished (ownFinished w k c)) = some .connected)
    (phase : c.phase ≠ .connected) :
    OwnMessages w k cfg c [.finished (ownFinished w k c)]
        (commitMessage w k cfg c .client (.finished (ownFinished w k c)) .connected) ∧
      (commitMessage w k cfg c .client (.finished (ownFinished w k c)) .connected).clientFinished =
        true ∧
      (commitMessage w k cfg c .client (.finished (ownFinished w k c)) .connected).failed =
        c.failed := by
  have length : (ownFinished w k c).length = c.hash.length :=
    supported.records.hmacLength _ _ _
  refine ⟨?_, ?_, commit_failed ..⟩
  · rw [← client]
    refine .cons (p := .connected) (by rw [client]; exact order) ?_ ?_ ?_ (by rw [client]; exact .nil _)
    · rw [client]
      simp only [Good, handshakeChecks, messageChecks, List.singleton_append, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, order, Option.isSome_some]
      exact ⟨trivial, length, rfl⟩
    · rw [client]
      simp [SenderChecks]
    · have := hash_length_le c.hash
      refine ⟨trivial, ?_⟩
      simp only [Tls.Body.enc, length]
      omega
  · rw [commitMessage_proj State.clientFinished (fun _ _ => rfl) (fun _ _ _ => rfl)]
    simp [applyMessage, phase, setTraffic]
    split <;> rfl

/-- RFC 8446 section 4.5: EndOfEarlyData from `.clientStart` with accepted
early data not yet ended (and so no request, section 4.3.2). -/
theorem endOfEarlyData_own {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (client : cfg.side = .client) (phase : c.phase = .clientStart)
    (accepted : c.earlyAccepted = true) (open_ : c.earlyEnded = false)
    (noRequest : c.initialRequest = none) :
    OwnMessages w k cfg c [.endOfEarlyData]
        (commitMessage w k cfg c .client .endOfEarlyData .clientFinished) := by
  have order : nextPhase w c .client .endOfEarlyData = some .clientFinished := by
    simp [nextPhase, phase, noRequest]
  rw [← client]
  refine .cons (p := .clientFinished) (by rw [client]; exact order) ?_ ?_ ?_
    (by rw [client]; exact .nil _)
  · rw [client]
    simp [Good, handshakeChecks, messageChecks, order, accepted, open_]
  · rw [client]
    simp [SenderChecks]
  · refine ⟨trivial, ?_⟩
    simp [Tls.Body.enc, Tls.endOfEarlyDataG, Tls.emptyG]

/-- The empty Certificate (RFC 8446 section 4.4.2). -/
def emptyCertificate : Certificate := ⟨[], []⟩

/-- RFC 8446 section 4.4.2: the empty Certificate from `.clientStart` when
the server asked for one. -/
theorem emptyCertificate_own {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (client : cfg.side = .client) (phase : c.phase = .clientStart)
    (accepted : c.earlyAccepted = false) {req : CertificateRequest}
    (request : c.initialRequest = some req) (context : req.context = [])
    (kind : c.ownCertificateType = 0 ∨ c.ownCertificateType = 2) :
    OwnMessages w k cfg c [.certificate emptyCertificate]
        (commitMessage w k cfg c .client (.certificate emptyCertificate) .clientFinished) := by
  have order : nextPhase w c .client (.certificate emptyCertificate) = some .clientFinished := by
    simp [nextPhase, phase, accepted, request, emptyCertificate]
  rw [← client]
  refine .cons (p := .clientFinished) (by rw [client]; exact order) ?_ ?_ ?_
    (by rw [client]; exact .nil _)
  · rw [client]
    have ne : c.phase ≠ .connected := by simp [phase]
    simp [Good, handshakeChecks, messageChecks, certificateChecks, certificateFailure,
      certificateType, requestFor, ne, request, context, emptyCertificate, client]
    exact ⟨by simpa [emptyCertificate] using congrArg Option.isSome order, kind⟩
  · rw [client]
    exact Or.inl ⟨rfl, rfl⟩
  · simp [Codec.encodable, Tls.Body.syn, Tls.Body.enc, Tls.certificateG, Tls.listVec, Tls.Bound.Holds, Tls.vec, Tls.lenWidth,
      emptyCertificate, Tls.length_be]

/-- RFC 8446 section 4.4.3: the CertificateVerify the sent Certificate
promised, at `.clientVerify`. `CredentialsOk` makes the signature verify
under the leaf key and fit `opaque signature<0..2^16-1>`. -/
theorem certificateVerify_own {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (supported : Supported w k cfg) (client : cfg.side = .client)
    (phase : c.phase = .clientVerify) (response : c.response = none)
    (promise : VerifyPromise w k cfg c) :
    ∃ cv, OwnMessages w k cfg c [.certificateVerify cv]
        (commitMessage w k cfg c .client (.certificateVerify cv) .clientFinished) := by
  obtain ⟨cert, cred, member, leaf, rest, req, ss, scheme, own, chain, hchain, request, hsigs,
    inSs, inSchemes, compatible⟩ := promise
  obtain ⟨notLegacy, notUnallocated, signs⟩ := supported.credentialsOk cred member scheme inSchemes
  obtain ⟨verifies, short⟩ := signs leaf rest hchain compatible (cvContent k c .client)
  obtain ⟨entry, entries, list, leafIs⟩ : ∃ entry entries,
      cert.certificateList = entry :: entries ∧ entry.certData = leaf := by
    cases hl : cert.certificateList with
    | nil => simp [hl, hchain] at chain
    | cons entry entries =>
      rw [hl, hchain] at chain
      simp only [List.map_cons, List.cons.injEq] at chain
      exact ⟨entry, entries, rfl, chain.1⟩
  obtain ⟨cv, hcv⟩ : ∃ cv : CertificateVerify,
      cv = ⟨scheme, k.sign scheme cred.signingKey (cvContent k c .client)⟩ := ⟨_, rfl⟩
  refine ⟨cv, ?_⟩
  have order : nextPhase w c .client (.certificateVerify cv) = some .clientFinished := by
    simp [nextPhase, phase]
  have ne : c.phase ≠ .connected := by simp [phase]
  have authCert : authenticationCertificate cfg c .client = some cert := by
    simp [authenticationCertificate, ne, client, own]
  have authKey : authenticationKey k cfg c .client = some (k.certKey leaf) := by
    simp [authenticationKey, ne, client, own, certificateKey, list, leafIs]
  rw [← client]
  refine .cons (p := .clientFinished) (by rw [client]; exact order) ?_ ?_ ?_
    (by rw [client]; exact .nil _)
  · rw [client]; subst hcv
    simp only [Good, handshakeChecks, messageChecks, cvChecks, order, List.singleton_append,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Option.isSome_some]
    refine ⟨trivial, ⟨notLegacy, notUnallocated⟩, ⟨cert, entry, entries, authCert, list, ?_⟩,
      fun _ => ⟨req, ss, by simp [response, request], hsigs, inSs⟩,
      ⟨k.certKey leaf, authKey, verifies⟩⟩
    rw [leafIs]; exact compatible
  · rw [client]; subst hcv
    exact ⟨cred, member, cert, authCert, chain.trans rfl, inSchemes, rfl, fun h => by cases h⟩
  · subst hcv; refine ⟨⟨Nat.zero_le _, by dsimp only; omega⟩, ?_⟩
    simp only [Tls.Body.enc, Tls.certificateVerifyG, Tls.u16, Tls.vec, List.length_append, Tls.length_be, Tls.lenWidth]
    norm_num
    omega

/-- Fable's `client_messages_enabled`. RFC 8446 section 2 (Figure 1) and
sections 4.4.2 to 4.4.4 and 4.5: a client with `ClientMessagesInv` that
holds the server's Finished and not its own has its own messages,
EndOfEarlyData first when owed, then a `ClientFlight`, ending with its
Finished, and no failure. -/
theorem client_messages_enabled {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (supported : Supported w k cfg) (inv : ClientMessagesInv w k cfg c)
    (client : cfg.side = .client)
    (owes : c.serverFinished = true ∧ c.clientFinished = false) (running : c.failed = false) :
    ∃ flight d, ClientFlight flight ∧
      OwnMessages w k cfg c
        ((if c.earlyAccepted = true ∧ c.earlyEnded = false then [.endOfEarlyData] else []) ++
          flight) d ∧
      d.clientFinished = true ∧ d.failed = false := by
  obtain ⟨phase, response, early, earlyRequest, ended, contexts, kind, promise⟩ := inv
  have _ := owes
  rcases phase with start | verify | fin
  · -- `.clientStart`
    by_cases accepted : c.earlyAccepted = true
    · have open_ : c.earlyEnded = false := by
        cases he : c.earlyEnded
        · rfl
        · exact absurd start (ended he)
      have noRequest := earlyRequest accepted
      let d := commitMessage w k cfg c .client .endOfEarlyData .clientFinished
      have eoed : OwnMessages w k cfg c [.endOfEarlyData] d :=
        endOfEarlyData_own client start accepted open_ noRequest
      have dPhase : d.phase = .clientFinished := rfl
      have dFailed : d.failed = false := by rw [commit_failed]; exact running
      have dOrder : nextPhase w d .client (.finished (ownFinished w k d)) = some .connected := by
        simp [nextPhase, dPhase]
      obtain ⟨fin, done, failed⟩ := finished_own supported client dOrder (by simp [dPhase])
      refine ⟨[.finished (ownFinished w k d)], _, by simp [ClientFlight], ?_, done, by rw [failed, dFailed]⟩
      simp only [accepted, open_, and_self, ↓reduceIte, List.singleton_append]
      exact eoed.append fin
    · have refused : c.earlyAccepted = false := by simpa using accepted
      simp only [refused, Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append]
      cases hr : c.initialRequest with
      | none =>
        have order : nextPhase w c .client (.finished (ownFinished w k c)) = some .connected := by
          simp [nextPhase, start, refused, hr]
        obtain ⟨fin, done, failed⟩ := finished_own supported client order (by simp [start])
        exact ⟨[.finished (ownFinished w k c)], _, by simp [ClientFlight], fin, done, by rw [failed, running]⟩
      | some req =>
        let d := commitMessage w k cfg c .client (.certificate emptyCertificate) .clientFinished
        have cert : OwnMessages w k cfg c [.certificate emptyCertificate] d :=
          emptyCertificate_own client start refused hr (contexts req hr) kind
        have dPhase : d.phase = .clientFinished := rfl
        have dFailed : d.failed = false := by rw [commit_failed]; exact running
        have dOrder : nextPhase w d .client (.finished (ownFinished w k d)) = some .connected := by
          simp [nextPhase, dPhase]
        obtain ⟨fin, done, failed⟩ := finished_own supported client dOrder (by simp [dPhase])
        exact ⟨[.certificate emptyCertificate, .finished (ownFinished w k d)], _, by simp [ClientFlight],
          cert.append fin, done, by rw [failed, dFailed]⟩
  · -- `.clientVerify`
    have notEarly : ¬ (c.earlyAccepted = true ∧ c.earlyEnded = false) := by
      rintro ⟨a, n⟩
      have := early a n
      simp [verify] at this
    simp only [notEarly, ↓reduceIte, List.nil_append]
    obtain ⟨cv, sent⟩ := certificateVerify_own supported client verify response (promise verify)
    let d := commitMessage w k cfg c .client (.certificateVerify cv) .clientFinished
    have dPhase : d.phase = .clientFinished := rfl
    have dFailed : d.failed = false := by rw [commit_failed]; exact running
    have dOrder : nextPhase w d .client (.finished (ownFinished w k d)) = some .connected := by
      simp [nextPhase, dPhase]
    obtain ⟨fin, done, failed⟩ := finished_own supported client dOrder (by simp [dPhase])
    exact ⟨[.certificateVerify cv, .finished (ownFinished w k d)], _, by simp [ClientFlight],
      sent.append fin, done, by rw [failed, dFailed]⟩
  · -- `.clientFinished`
    have notEarly : ¬ (c.earlyAccepted = true ∧ c.earlyEnded = false) := by
      rintro ⟨a, n⟩
      have := early a n
      simp [fin] at this
    simp only [notEarly, ↓reduceIte, List.nil_append]
    have order : nextPhase w c .client (.finished (ownFinished w k c)) = some .connected := by
      simp [nextPhase, fin]
    obtain ⟨sent, done, failed⟩ := finished_own supported client order (by simp [fin])
    exact ⟨[.finished (ownFinished w k c)], _, by simp [ClientFlight], sent, done, by rw [failed, running]⟩

#print axioms client_messages_enabled

end

end TlsEngine
