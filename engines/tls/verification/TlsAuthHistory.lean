import TlsPostHistory
import TlsServerHello

/-! # What a server's CertificateVerify reads, against the log

RFC 8446 sections 4.2.3, 4.4.2 and 4.4.3: a CertificateVerify is signed with
the key of the sender's last Certificate, with a scheme from the peer's
"signature_algorithms". The protocol reads both off the message log
(`Tls.HandshakeReceiver.certificateVerify`, `Tls.HistorySignatureSource`);
the engine reads them off its state (`State.ownCertificate`, the held
ClientHello). `AuthHeld` says the two agree, and every labeled step keeps
it:

* the held ClientHello is the log's last, and its extensions decode;
* certificate authentication (no PSK selected) comes with a ClientHello
  that has "signature_algorithms" (section 4.2.3: "If a server is
  authenticating via a certificate and the client has not sent a
  "signature_algorithms" extension, then the server MUST abort");
* the phases between EncryptedExtensions and the server's CertificateVerify
  that carry certificates are reached only without a PSK;
* before the connection is complete, the state's own certificate is the
  last Certificate this endpoint logged;
* the main handshake's CertificateRequest is one the server logged, with an
  empty certificate_request_context (section 4.3.2: "This field SHALL be
  zero length unless used for the post-handshake authentication"), and the
  own main-handshake Certificate has that same empty context (section
  4.4.2: in the server's Certificate it "SHALL be zero length"; in the
  client's it echoes the request's).
-/

namespace TlsEngine

/-- RFC 8446 sections 4.2.3, 4.4.2 and 4.4.3: the engine's view of the
certificate authentication it is in, against the log `history`. -/
def AuthHeld (w : Codec) (cfg : Config) (c : State) (history : List Tls.HandshakeEvent) : Prop :=
  c.failed = false →
    c.hello = (Tls.historyClientHellos history).getLast? ∧
    (∀ ch, c.hello = some ch → ∀ e ∈ ch.exts, interpreted e.etype = true →
      (w.extension .ch e.etype e.data).isSome) ∧
    (c.phase = .serverCertificate ∨ c.phase = .serverVerify → c.selectedPsk = none) ∧
    (c.serverHello.isSome → c.selectedPsk = none → Has (helloOf c).exts 13) ∧
    (c.phase ≠ .connected → ∀ cert, c.ownCertificate = some cert →
      (Tls.historyCertificates (fromServerOf cfg) history).getLast? = some cert) ∧
    (∀ req, c.initialRequest = some req → req ∈ Tls.historyRequests history ∧ req.context = []) ∧
    (∀ cert, c.ownCertificate = some cert → cert.context = [])

theorem AuthHeld.start (w : Codec) (cfg : Config) (now : Nat) :
    AuthHeld w cfg ({ nowMs := now } : State) [] :=
  fun _ => ⟨rfl, fun _ h => (by cases h), fun h => (by rcases h with h | h <;> cases h),
    fun h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => (by cases h)⟩

section Fields

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) (phase : Phase)

theorem commit_ownCertificate : (commitMessage w k cfg c s m phase).ownCertificate =
    match m with
    | .certificate cert =>
      if c.phase = .connected then c.ownCertificate
      else if s = cfg.side then some cert else c.ownCertificate
    | _ => c.ownCertificate := by
  rw [commitMessage_proj State.ownCertificate (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m <;>
    simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
      startResponse] <;>
    (repeat' split) <;> rfl

end Fields

/-- Section 4: only a CertificateRequest or a Certificate sent without a PSK
enters the phases where a server certificate is due; KeyUpdate and
NewSessionTicket keep the phase. -/
theorem nextPhase_certificatePhases {w : Codec} {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (hp : p = .serverCertificate ∨ p = .serverVerify) :
    (c.phase = .serverCertificate ∨ c.phase = .serverVerify) ∨
      (c.selectedPsk = none ∧ ∀ sh, m ≠ .serverHello sh) := by
  rcases hp with rfl | rfl <;>
  cases m <;> cases s <;> cases h : c.phase <;> simp only [nextPhase, h] at order <;>
    (try split_ifs at order) <;> simp_all

/-- The log's last certificate of a sender, after one more event that is not
that sender's Certificate. -/
theorem lastCertificate_other (fromServer : Bool) (h : List Tls.HandshakeEvent)
    (e : Tls.HandshakeEvent) (other : ∀ cert, e ≠ ⟨fromServer, .certificate cert⟩) :
    (Tls.historyCertificates fromServer (h ++ [e])).getLast? =
      (Tls.historyCertificates fromServer h).getLast? := by
  obtain ⟨f, b⟩ := e
  unfold Tls.historyCertificates
  rw [List.filterMap_append]
  cases b with
  | certificate cert =>
    have : f ≠ fromServer := fun eq => other cert (by rw [eq])
    simp [this]
  | _ => simp

section Commit

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- One committed message keeps `AuthHeld`. RFC 8446 sections 4.2.3, 4.4.2
and 4.4.3. -/
theorem AuthHeld.commit {c : State} {s : Side} {m : Body} {phase : Phase}
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (tinv : TranscriptHeld k c (hist tr)) (inv : AuthHeld w cfg c (hist tr))
    (running : c.failed = false) (order : nextPhase w c s m = some phase)
    (checked : Good (handshakeChecks w k cfg c s m)) :
    AuthHeld w cfg (commitMessage w k cfg c s m phase) (hist tr ++ [messageEvent s m]) := by
  intro _
  obtain ⟨hello, decodes, pskPhase, sigAlgs, own, initReq, ownCtx⟩ := inv running
  obtain ⟨_, _, _, helloNone, _, _, _⟩ := tinv running
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the held hello is the log's last
    rw [commit_hello]
    have single := historyClientHellos_event s m
    unfold Tls.historyClientHellos at single hello ⊢
    rw [List.filterMap_append, List.getLast?_append, single, ← hello]
    cases m with
    | clientHello ch => rw [(nextPhase_clientHello order).1]; rfl
    | _ => simp
  · -- its extensions decode
    rw [commit_hello]
    cases m with
    | clientHello ch =>
      intro ch' h
      simp only [Option.some.injEq] at h
      subst h
      exact helloChecks_decode checked
    | _ => exact decodes
  · -- the certificate phases have no PSK
    intro hp
    rw [commitMessage_phase] at hp
    rw [commit_selectedPsk]
    rcases nextPhase_certificatePhases order hp with old | ⟨none_, notSh⟩
    · have notSh : ∀ sh, m ≠ .serverHello sh := by
        rintro sh rfl
        have := (nextPhase_serverHello order).2.1
        rcases old with h | h <;> rw [h] at this <;> cases this
      cases m with
      | serverHello sh => exact absurd rfl (notSh sh)
      | _ => exact pskPhase old
    · cases m with
      | serverHello sh => exact absurd rfl (notSh sh)
      | _ => exact none_
  · -- certificate authentication has signature_algorithms
    rw [commit_savedServerHello, commit_selectedPsk]
    cases m with
    | clientHello ch =>
      obtain ⟨_, phases, _⟩ := nextPhase_clientHello order
      have none_ : c.serverHello = none :=
        helloNone.mp (by rcases phases with h | h <;> simp [h])
      simp [none_]
    | serverHello sh =>
      have hello' : helloOf (commitMessage w k cfg c s (.serverHello sh) phase) = helloOf c := by
        simp only [helloOf, commit_hello]
      rw [hello']
      by_cases retry : sh.random = w.retryRandom
      · simpa [retry] using sigAlgs
      · by_cases suite : (k.suite sh.cipherSuite).isSome = true
        · simp only [retry, suite, ↓reduceIte, Option.isSome_some, forall_const]
          intro none_
          simp only [handshakeChecks, messageChecks, retry, ↓reduceIte] at checked
          have sc : Good (ServerChecks w k cfg c sh) := fun x hx => checked x (by simp [hx])
          have decSh := sc.fact (P := ∀ e ∈ sh.exts, interpreted e.etype = true →
            (w.extension .sh e.etype e.data).isSome) (a := 50) (by simp [ServerChecks, extChecks])
          have certSigs := sc.fact (P := ¬ Has sh.exts 41 → Has (helloOf c).exts 13) (a := 109)
            (by simp [ServerChecks])
          exact certSigs (fun h => selectedIndex_none ext decSh none_ ((has_iff _ _).mp h))
        · simpa [retry, suite] using sigAlgs
    | _ =>
      all_goals first
        | (rw [show helloOf _ = helloOf c by simp only [helloOf, commit_hello]]; exact sigAlgs)
  · -- the own certificate is the last one logged
    intro notConn cert hcert
    rw [commit_ownCertificate] at hcert
    rw [commitMessage_phase] at notConn
    cases m with
    | certificate cert' =>
      have oldNotConn : c.phase ≠ .connected := by
        intro conn
        rcases nextPhase_certificate order with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
        · rcases h with h | h <;> rw [conn] at h <;> cases h
        · rcases h with h | h <;> rw [conn] at h <;> cases h
        · exact notConn h
      simp only [oldNotConn, ↓reduceIte] at hcert
      by_cases mine : s = cfg.side
      · simp only [mine, ↓reduceIte, Option.some.injEq] at hcert
        subst hcert mine
        simp [Tls.historyCertificates, messageEvent, fromServerOf]
      · simp only [mine, ↓reduceIte] at hcert
        rw [lastCertificate_other]
        · exact own oldNotConn cert hcert
        · intro cert'' eq
          simp only [messageEvent, Tls.HandshakeEvent.mk.injEq] at eq
          apply mine
          cases s <;> cases h : cfg.side <;> simp_all [fromServerOf]
    | _ =>
      have oldNotConn : c.phase ≠ .connected := by
        intro conn
        all_goals first
          | (have := nextPhase_keyUpdate order; simp_all)
          | (have := nextPhase_newSessionTicket order; simp_all)
          | (cases s <;> first | (simp [nextPhase, conn] at order; done) | (simp [nextPhase, conn] at order; simp_all))
      rw [lastCertificate_other]
      · exact own oldNotConn cert hcert
      · intro cert'' eq
        simp [messageEvent] at eq
  · -- the main handshake's request was logged, with an empty context
    intro req hreq
    rw [commit_initialRequest] at hreq
    have grow : ∀ x ∈ Tls.historyRequests (hist tr),
        x ∈ Tls.historyRequests (hist tr ++ [messageEvent s m]) := by
      intro x hx
      unfold Tls.historyRequests
      rw [List.filterMap_append]
      exact List.mem_append_left _ hx
    cases m with
    | certificateRequest cr =>
      by_cases conn : c.phase = .connected
      · simp only [conn, ↓reduceIte] at hreq
        obtain ⟨mem, ctx⟩ := initReq req hreq
        exact ⟨grow _ mem, ctx⟩
      · simp only [conn, ↓reduceIte, Option.some.injEq] at hreq
        subst hreq
        have server := (nextPhase_certificateRequest order).1
        subst server
        refine ⟨by simp [Tls.historyRequests, messageEvent], ?_⟩
        exact checked_of checked (p := c.phase ≠ .connected → cr.context = []) (a := 47)
          (by simp [messageChecks, requestChecks]) conn
    | _ =>
      obtain ⟨mem, ctx⟩ := initReq req hreq
      exact ⟨grow _ mem, ctx⟩
  · -- the own main-handshake certificate has an empty context
    intro cert hcert
    rw [commit_ownCertificate] at hcert
    cases m with
    | certificate cert' =>
      by_cases conn : c.phase = .connected
      · simp only [conn, ↓reduceIte] at hcert
        exact ownCtx cert hcert
      · simp only [conn, ↓reduceIte] at hcert
        by_cases mine : s = cfg.side
        · simp only [mine, ↓reduceIte, Option.some.injEq] at hcert
          subst hcert
          have first := checked_of checked
            (p := if s = .server then cert'.context = [] else (requestFor c s cert'.context).isSome)
            (a := 47) (by simp [messageChecks, certificateChecks])
          cases s with
          | server => simpa using first
          | client =>
            simp only [reduceCtorEq, ↓reduceIte, requestFor, conn] at first
            cases hi : c.initialRequest with
            | none => simp [hi] at first
            | some req =>
              simp only [hi, Option.isSome_filter, Option.any_some, beq_iff_eq] at first
              rw [← first]
              exact (initReq req hi).2
        · simp only [mine, ↓reduceIte] at hcert
          exact ownCtx cert hcert
    | _ => exact ownCtx cert hcert

end Commit

/-- The fields `AuthHeld` reads. -/
structure AKeeps (c d : State) : Prop where
  hello : d.hello = c.hello
  phase : d.phase = c.phase
  selectedPsk : d.selectedPsk = c.selectedPsk
  serverHello : d.serverHello = c.serverHello
  ownCertificate : d.ownCertificate = c.ownCertificate
  initialRequest : d.initialRequest = c.initialRequest

theorem AuthHeld.keep {w : Codec} {cfg : Config} {c d : State} {history : List Tls.HandshakeEvent}
    (inv : AuthHeld w cfg c history) (keep : d.failed = false → c.failed = false ∧ AKeeps c d) :
    AuthHeld w cfg d history := by
  intro f
  obtain ⟨cf, v⟩ := keep f
  obtain ⟨hello, decodes, pskPhase, sigAlgs, own, initReq, ownCtx⟩ := inv cf
  have helloEq : helloOf d = helloOf c := by simp only [helloOf, v.hello]
  refine ⟨v.hello ▸ hello, fun ch h => decodes ch (v.hello ▸ h),
    fun hp => by rw [v.selectedPsk]; exact pskPhase (v.phase ▸ hp),
    fun hs hn => by rw [helloEq]; exact sigAlgs (v.serverHello ▸ hs) (v.selectedPsk ▸ hn),
    fun hp cert h => own (v.phase ▸ hp) cert (v.ownCertificate ▸ h),
    fun req h => initReq req (v.initialRequest ▸ h),
    fun cert h => ownCtx cert (v.ownCertificate ▸ h)⟩

theorem AuthHeld.quiet {w : Codec} {cfg : Config} {c d : State} {tr : List Tls.RuntimeStep}
    {obs : List Obs} (inv : AuthHeld w cfg c (hist tr)) (quiet : obsEvents obs = [])
    (keep : d.failed = false → c.failed = false ∧ AKeeps c d) (snap : List Bytes) :
    AuthHeld w cfg d (hist (pushAll snap tr obs)) := by
  rw [hist_pushAll, quiet, List.append_nil]
  exact inv.keep keep

theorem AKeeps.write {c d : State} (same : SameButWrite c d) : AKeeps c d := by
  unfold SameButWrite at same
  rw [same]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem commit_akeeps {w : Codec} {k : Crypto} {cfg : Config} {c d : State} (s : Side) (m : Body)
    (phase : Phase) (same : SameButWrite c d) :
    AKeeps (commitMessage w k cfg c s m phase) (commitMessage w k cfg d s m phase) := by
  unfold SameButWrite at same
  rw [same]
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [commit_hello, commit_hello]
  · rw [commit_selectedPsk, commit_selectedPsk]
  · rw [commit_savedServerHello, commit_savedServerHello]
  · rw [commit_ownCertificate, commit_ownCertificate]
  · rw [commit_initialRequest, commit_initialRequest]

theorem AbortL.authHeld {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} {obs : List Obs} {tr : List Tls.RuntimeStep}
    (abort : AbortL w k cfg c a d effects obs) (inv : AuthHeld w cfg c (hist tr))
    (snap : List Bytes) : AuthHeld w cfg d (hist (pushAll snap tr obs)) :=
  inv.quiet (by cases abort <;> rfl) (fun f => by cases abort <;> simp [erase] at f) snap

section Steps

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem AuthHeld.committed {c : State} {s : Side} {m : Body} {phase : Phase}
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w) (tinv : TranscriptHeld k c (hist tr))
    (inv : AuthHeld w cfg c (hist tr)) (running : c.failed = false)
    (order : nextPhase w c s m = some phase) (checked : Good (handshakeChecks w k cfg c s m))
    (snap : List Bytes) :
    AuthHeld w cfg (commitMessage w k cfg c s m phase)
      (hist (pushAll snap tr (committedObs w cfg c s m))) := by
  rw [hist_pushAll, committed_events]
  exact inv.commit ext tinv running order checked

theorem ConsumeL.authHeld {c d : State} {bytes : Bytes} {effects : List Effect}
    {obs : List Obs} {work : Nat} (consumed : ConsumeL w k cfg c bytes d effects obs work)
    {tr : List Tls.RuntimeStep} (framing : CodecFraming w) (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (tinv : TranscriptHeld k c (hist tr)) (inv : AuthHeld w cfg c (hist tr))
    (running : c.failed = false) (snap : List Bytes) :
    AuthHeld w cfg d (hist (pushAll snap tr obs)) := by
  induction consumed generalizing tr with
  | empty c => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | «prefix» c bytes _ _ => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | message c d e bytes frame rest m first tail obs work _ decoded received _ ih =>
    cases received with
    | accept phase order checked _ =>
      rw [pushAll_append]
      exact ih (rep.commit ext retryRandom running order checked snap)
        (tinv.committed retryRandom rep running order checked (framing.1 _ _ _ decoded).2 snap)
        (inv.committed ext tinv running order checked snap)
        (by rw [commit_failed]; exact running)
  | malformed _ _ _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap
  | unknown _ _ _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap
  | rejected _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap
  | boundary _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap
  | optional _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap

theorem DeliverL.authHeld {c d : State} {kind : UInt8} {bytes : Bytes}
    {effects : List Effect} {obs : List Obs} (delivered : DeliverL w k cfg c kind bytes d effects obs)
    {tr : List Tls.RuntimeStep} (framing : CodecFraming w) (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (tinv : TranscriptHeld k c (hist tr)) (inv : AuthHeld w cfg c (hist tr))
    (running : c.failed = false) (snap : List Bytes) :
    AuthHeld w cfg d (hist (pushAll snap tr obs)) := by
  cases delivered with
  | handshake _ _ _ _ _ _ _ consumed =>
    exact consumed.authHeld framing ext retryRandom rep tinv inv running snap
  | application => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | canceledData => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | closure => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | canceled => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | fatal => exact inv.quiet rfl (fun f => by simp [erase] at f) snap
  | rejected _ _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap

theorem ReceiveRecordL.authHeld {c d : State} {r : TLSPlaintext} {effects : List Effect}
    {obs : List Obs} (received : ReceiveRecordL w k cfg c r d effects obs)
    {tr : List Tls.RuntimeStep} (framing : CodecFraming w) (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (tinv : TranscriptHeld k c (hist tr)) (inv : AuthHeld w cfg c (hist tr))
    (running : c.failed = false) (snap : List Bytes) :
    AuthHeld w cfg d (hist (pushAll snap tr obs)) := by
  cases received with
  | ccs => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | plain _ _ _ _ _ _ _ delivered =>
    exact delivered.authHeld framing ext retryRandom rep tinv inv running snap
  | encrypted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered =>
    have v : Keeps c (bumpRead cfg { c with earlySkipEnded := true }) := by
      unfold bumpRead; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have tv : TKeeps c (bumpRead cfg { c with earlySkipEnded := true }) := by
      unfold bumpRead; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have av : AKeeps c (bumpRead cfg { c with earlySkipEnded := true }) := by
      unfold bumpRead; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have f : (bumpRead cfg { c with earlySkipEnded := true }).failed = c.failed := by
      unfold bumpRead; split <;> rfl
    exact delivered.authHeld framing ext retryRandom (rep.keep v f)
      (tinv.keep (fun g => ⟨f ▸ g, tv⟩)) (inv.keep (fun g => ⟨f ▸ g, av⟩)) (f.trans running) snap
  | handshakeAlert _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered =>
    exact delivered.authHeld framing ext retryRandom
      (rep.keep (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl)
      (tinv.keep (fun g => ⟨g, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
      (inv.keep (fun g => ⟨g, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)) running snap
  | badHeader _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap
  | badMac _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap
  | badHandshakeAlert _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap
  | badInner _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap
  | skip => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | skipExceeded _ _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap
  | exhausted _ _ _ _ _ abort => exact abort.authHeld inv snap

theorem LocalFlightL.authHeld {c d : State} {messages : List Body} {effects : List Effect}
    {obs : List Obs} (flight : LocalFlightL w k cfg c messages d effects obs)
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (tinv : TranscriptHeld k c (hist tr)) (inv : AuthHeld w cfg c (hist tr))
    (running : c.failed = false) (snap : List Bytes) :
    AuthHeld w cfg d (hist (pushAll snap tr obs)) := by
  induction flight generalizing tr with
  | last c m phase order checked _ enc =>
    exact inv.committed ext tinv running order checked snap
  | more c d m rest phase effects obs _ order checked _ enc _ ih =>
    rw [pushAll_append]
    exact ih (rep.commit ext retryRandom running order checked snap)
      (tinv.committed retryRandom rep running order checked enc snap)
      (inv.committed ext tinv running order checked snap)
      (by rw [commit_failed]; exact running)

theorem StepL.authHeld {c d : State} {input : Input} {effects : List Effect}
    {obs : List Obs} (step : StepL w k cfg c input d effects obs) {tr : List Tls.RuntimeStep}
    (framing : CodecFraming w) (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (tinv : TranscriptHeld k c (hist tr)) (inv : AuthHeld w cfg c (hist tr))
    (snap : List Bytes) : AuthHeld w cfg d (hist (pushAll snap tr obs)) := by
  cases step with
  | receive _ _ _ _ _ running _ _ _ received =>
    exact received.authHeld framing ext retryRandom rep tinv inv running snap
  | malformedRecord _ _ _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap
  | ignored => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | send sent m phase _ running _ _ order checked _ enc chunks _ _ _ emit =>
    refine emit.preserve (fun s => AuthHeld w cfg s _) (fun _ _ h => h.keep (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)) ?_
    have committed := inv.committed ext tinv running order checked snap
    have v := commit_akeeps (w := w) (k := k) (cfg := cfg) cfg.side m phase chunks.same
    exact committed.keep (fun _ => ⟨by rw [commit_failed]; exact running, v⟩)
  | sendFlight planned sent _ _ _ _ running _ _ flight _ _ _ _ emit =>
    refine emit.preserve (fun s => AuthHeld w cfg s _) (fun _ _ h => h.keep (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)) ?_
    have held := flight.authHeld ext retryRandom rep tinv inv running snap
    exact held.keep (d := sentFlight c planned sent) (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
  | abortNegotiation _ _ _ _ _ _ abort => exact abort.authHeld inv snap
  | invalidSelectedBinder _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap
  | invalidSelectedBinderFlight _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.authHeld inv snap
  | share => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | flush => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | application d _ _ _ _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f, AKeeps.write sent.same⟩) snap
  | earlyApplication d _ _ _ _ _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f,
      by have := AKeeps.write sent.same; exact ⟨this.hello, this.phase, this.selectedPsk,
        this.serverHello, this.ownCertificate, this.initialRequest⟩⟩) snap
  | ccs => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | close d _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f,
      by have := AKeeps.write sent.same; exact ⟨this.hello, this.phase, this.selectedPsk,
        this.serverHello, this.ownCertificate, this.initialRequest⟩⟩) snap
  | cancel d _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f,
      by have := AKeeps.write sent.same; exact ⟨this.hello, this.phase, this.selectedPsk,
        this.serverHello, this.ownCertificate, this.initialRequest⟩⟩) snap
  | cleanEnd => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | truncatedEnd => exact inv.quiet rfl (fun f => by simp [erase] at f) snap
  | transportFailure =>
    exact inv.quiet (by split <;> rfl) (fun f => by simp [erase] at f) snap
  | internalFailure _ _ _ _ abort => exact abort.authHeld inv snap
  | tick =>
    exact inv.quiet (by simp [tickObs, obsEvents]) (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | exporter => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | earlyExporter => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap

end Steps

/-- RFC 8446 sections 4.2.3, 4.4.2 and 4.4.3: at every state of a run that
has not failed, the held ClientHello, the PSK choice and the own certificate
follow the run's log. -/
theorem LabeledRun.authHeld {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) : ∀ n, AuthHeld w cfg (r.states n) (hist (r.trace n))
  | 0 => by
    rw [r.initial]
    exact AuthHeld.start w cfg cfg.startTimeMs
  | n + 1 => (r.labeled n).authHeld r.supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      r.supported.codecExtensions r.supported.retryRandom (r.replays n) (r.transcriptHeld n)
      (LabeledRun.authHeld r n) _

#print axioms LabeledRun.authHeld

end TlsEngine
